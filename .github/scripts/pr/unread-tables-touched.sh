set -euo pipefail
# the interface this script needs of the base's guard, named here: a guard that implements another, or answers
# anything but true, stops the step
guard=base/tools/publish/checkout_inputs.py
if [ -e "$guard" ]; then
  narrow=$(python3 "$guard" --narrowing checkout-inputs/1)
  [ "$narrow" = true ] || { echo "::error::$guard --narrowing checkout-inputs/1 answered '$narrow', not true"; exit 1; }
  python3 "$guard" --repo head --commit "$(git -C head rev-parse HEAD)" --mode paths --walk dev/stream
fi
basic=$(printf 'x-access-token:%s' "$TOKEN" | base64 -w0)
echo "::add-mask::$basic"
export GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=http.https://github.com/.extraheader \
  GIT_CONFIG_VALUE_0="AUTHORIZATION: basic $basic"
[[ "$BASE" =~ ^[0-9a-f]{40}$ ]] || { echo "::error::the plan named no base commit ('$BASE')"; exit 1; }
[[ "$LEG" =~ ^[0-9]+$ && "$LEGS" =~ ^[1-9][0-9]*$ ]] && [ "$LEG" -lt "$LEGS" ] || {
  echo "::error::leg '$LEG' of '$LEGS' is no leg of this job"; exit 1; }
# the plan's legs: a JSON list of LEGS lists of fuzz targets, leg i's share at place i; or none, from a plan that
# gives no unread_units (one from before the plan packed the legs), and then the share below by place
if [ -n "${UNITS:-}" ]; then
  jq -e --argjson n "$LEGS" \
    'type == "array" and length == $n and all(.[]; type == "array" and all(.[]; type == "string"))' \
    <<< "$UNITS" > /dev/null 2>&1 || {
    echo "::error::the plan's legs ('$UNITS') are no list of $LEGS lists of fuzz targets"; exit 1; }
fi
for attempt in 1 2 3; do
  if git -C head fetch --no-tags --depth=1 --filter=blob:none origin "$BASE"; then break; fi
  [ "$attempt" != 3 ] || { echo "::error::the fetch of the base $BASE failed 3 times"; exit 1; }
  echo "::warning::the fetch of the base from origin failed (try $attempt of 3). The step tries again."
  sleep $((attempt == 1 ? 30 : 90))
done
list="$RUNNER_TEMP/unread-tables"
mkdir -p "$list/changed"
: > "$list/units"
# the two trees alone: a rename's detection would read blobs this checkout has not got
git -C head diff --no-renames --name-only -z "$BASE" HEAD > "$list/diff"
declare -A touched=()
while IFS= read -r -d '' path; do
  case $path in
    projects/*/*/*) rest=${path#projects/}; unit=${rest%%/*}; rest=${rest#*/}; unit=$unit/${rest%%/*} ;;
    dev/stream/data/unread-tables/*__*.tsv)
      unit=${path#dev/stream/data/unread-tables/}; unit=${unit%.tsv}
      case $unit in */*) continue ;; esac
      unit=${unit%%__*}/${unit#*__} ;;
    *) continue ;;
  esac
  # a name this step writes as a file's and as a pattern of the sparse checkout
  [[ "$unit" =~ ^[A-Za-z0-9._-]+/[A-Za-z0-9._-]+$ ]] || {
    echo "::error::this change touches $path, under a folder this job cannot name as a fuzz target"; exit 1; }
  touched[$unit]=1
  printf '%s\n' "$path" >> "$list/changed/${unit/\//__}.txt"
done < "$list/diff"
# The fuzz targets of git's index with a .v file under proofs/, as the plan's reach step reads them, and those with a
# harness.yaml: one read of the index each.
declare -A with_v=() harness=() share=()
while IFS= read -r unit; do with_v[$unit]=1; done < <(git -C head ls-files -z -- 'projects/*/*/proofs/*' |
  tr '\0' '\n' | sed -nE 's#^projects/([^/]+)/([^/]+)/proofs/(.+/)?[^/]*\.v$#\1/\2#p' | LC_ALL=C sort -u)
while IFS= read -r unit; do harness[$unit]=1; done < <(git -C head ls-files -- 'projects/*/*/harness.yaml' |
  sed -nE 's#^projects/([^/]+/[^/]+)/harness\.yaml$#\1#p')
mapfile -t units < <(printf '%s\n' "${!touched[@]}" | LC_ALL=C sort)
judged=()
for unit in "${units[@]}"; do [ -z "$unit" ] || [ -z "${with_v[$unit]:-}" ] || judged+=("$unit"); done
# This leg's share.  The plan's reach step packs each touched fuzz target with a .v file into one leg, and leg LEG
# ratchets those of place LEG in its list.  The legs must hold each of them once, and nothing else: a fuzz target that
# no leg holds would not be judged.  With no lists, leg LEG takes the fuzz targets whose place in the sorted list of
# them is LEG modulo LEGS, as before the plan packed the legs: each is still judged once.  One with no .v file is in
# no leg: the ratchet passes it at once, leg 0 alone lists it, and its folder stays out of the checkout.
if [ -z "${UNITS:-}" ]; then
  echo "the plan gives no lists of the legs (no unread_units): leg $LEG of $LEGS takes the places $LEG modulo $LEGS"
  for place in "${!judged[@]}"; do [ $((place % LEGS)) -ne "$LEG" ] || share[${judged[$place]}]=1; done
else
  want=$(printf '%s\n' "${judged[@]}")
  got=$(jq -r '.[][]' <<< "$UNITS" | LC_ALL=C sort)
  if [ "$got" != "$want" ]; then
    echo "::error::the plan's legs do not hold each fuzz target with a .v file that this change touches once"
    diff <(printf '%s\n' "$want") <(printf '%s\n' "$got") | sed -nE -e 's/^< /  in no leg: /p' \
      -e 's/^> /  in a leg, yet no touched fuzz target with a .v file, or in two legs: /p' || true
    exit 1
  fi
  while IFS= read -r unit; do share[$unit]=1; done < <(jq -r --argjson leg "$LEG" '.[$leg][]' <<< "$UNITS")
fi
dirs=() mine=0
for unit in "${units[@]}"; do
  [ -n "$unit" ] || continue
  if [ -n "${with_v[$unit]:-}" ]; then
    [ -n "${share[$unit]:-}" ] || continue
  else
    [ "$LEG" -eq 0 ] || continue
  fi
  mine=$((mine + 1))
  if [ -z "${harness[$unit]:-}" ]; then
    echo "$unit: no projects/$unit/harness.yaml at this change's head, so no fuzz target to ratchet"
    continue
  fi
  echo "$unit" >> "$list/units"
  [ -z "${with_v[$unit]:-}" ] || dirs+=("/projects/$unit/")
done
if [ ! -s "$list/units" ]; then
  if [ "$mine" -gt 0 ] || [ "${#judged[@]}" = 0 ]; then
    echo "this change touches no fuzz target"
  else
    echo "leg $LEG of $LEGS: none of the fuzz targets this change touches is this leg's to ratchet"
  fi
  exit 0
fi
if [ "${#dirs[@]}" -gt 0 ]; then
  if [ -e "$guard" ]; then
    (cd head && python3 "$GITHUB_WORKSPACE/base/tools/publish/pr_checkout.py" unread-blobs "$list/units")
  fi
  git -C head sparse-checkout add "${dirs[@]}"
fi
# the base's guard, which answered true above, checks the folders this leg added to the checkout
if [ -e "$guard" ]; then
  inputs=()
  for dir in "${dirs[@]}"; do inputs+=(--walk "${dir#/}"); done
  if [ "${#inputs[@]}" -gt 0 ]; then
    python3 "$guard" --repo head --commit "$(git -C head rev-parse HEAD)" --mode unit "${inputs[@]}"
  fi
fi
echo "the fuzz targets this change touches that leg $LEG of $LEGS ratchets:"
sed 's/^/  /' "$list/units"
