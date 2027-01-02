set -euo pipefail
tool=dev/stream/bin/ossv-unread-tables
list="$RUNNER_TEMP/unread-tables"
# the interface this script needs of the base's guard, named here: a guard that implements another, or answers
# anything but true, stops the step
guard="$GITHUB_WORKSPACE/base/tools/publish/checkout_inputs.py"
if [ -e "$guard" ]; then
  narrow=$(python3 "$guard" --narrowing checkout-inputs/1)
  [ "$narrow" = true ] || { echo "::error::$guard --narrowing checkout-inputs/1 answered '$narrow', not true"; exit 1; }
  python3 "$GITHUB_WORKSPACE/base/tools/publish/pr_checkout.py" unread "$list/units"
fi
refused=()
judged=0
while IFS= read -r unit; do
  if [ -z "$(find "projects/$unit/proofs" -type f -name '*.v' -print -quit 2> /dev/null)" ]; then
    echo "$unit: its proofs/ holds no .v file, so no numeral table to ratchet"
    continue
  fi
  judged=$((judged + 1))
  slug=${unit/\//__}
  rc=0
  python "$tool" ratchet "projects/$unit" --baseline "dev/stream/data/unread-tables/$slug.tsv" \
    --changed "$list/changed/$slug.txt" < /dev/null || rc=$?
  [ "$rc" = 0 ] || refused+=("$unit")
done < "$list/units"
echo "judged $judged fuzz target(s) whose proofs/ holds a .v file; refused ${#refused[@]}"
[ "${#refused[@]}" != 0 ] || exit 0
for unit in "${refused[@]}"; do
  echo "::error::the ratchet refused $unit (its lines above say why)"
  echo "the ratchet refused $unit" >> "$GITHUB_STEP_SUMMARY"
done
exit 1
