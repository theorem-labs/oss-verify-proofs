set -euo pipefail
basic=$(printf 'x-access-token:%s' "$TOKEN" | base64 -w0)
echo "::add-mask::$basic"
export GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=http.https://github.com/.extraheader \
  GIT_CONFIG_VALUE_0="AUTHORIZATION: basic $basic"
# the base has the job when its pr.yml, or a workflow file that pr.yml calls (`uses: ./.github/workflows/<file>`,
# followed through each called file too), holds the job's key; a call that a comment names is none
files=(.github/workflows/pr.yml) found=
declare -A seen=([.github/workflows/pr.yml]=1)
for ((i = 0; i < ${#files[@]}; i++)); do
  git -C head show "$BASE:${files[i]}" > "$RUNNER_TEMP/base-workflow.yml" ||
    { echo "::error::the base's ${files[i]} cannot be read at $BASE"; exit 1; }
  if grep -qx '  unread_tables:' "$RUNNER_TEMP/base-workflow.yml"; then found=${files[i]}; break; fi
  while read -r called; do
    [ -z "${seen[$called]:-}" ] || continue
    files+=("$called")
    seen[$called]=1
  done < <(sed -nE 's|^[^#]*uses: \./(\.github/workflows/[A-Za-z0-9._-]+).*|\1|p' "$RUNNER_TEMP/base-workflow.yml")
done
if [ -z "$found" ]; then
  echo "the base $BASE has no job unread_tables in its pr.yml or a workflow file it calls: its tools predate this job, so this change's own dev/stream/ judges it"
  exit 0
fi
echo "the base $BASE has its job unread_tables in $found"
git -C head restore --source="$BASE" --no-overlay -- dev/stream ':(exclude)dev/stream/data/unread-tables'
echo "dev/stream/ is the base's ($BASE), but dev/stream/data/unread-tables/, which is this change's"
