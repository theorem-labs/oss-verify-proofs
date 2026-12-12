set -euo pipefail
[[ "$GITHUB_RUN_ATTEMPT" =~ ^[1-9][0-9]*$ ]] || { echo "::error::not a run attempt: '$GITHUB_RUN_ATTEMPT'"; exit 1; }
jq -r '.[]' <<< "$DRAFTS" > "$RUNNER_TEMP/draft-files.txt"
mapfile -t files < "$RUNNER_TEMP/draft-files.txt"
[ "${#files[@]}" -gt 0 ] || { echo "::error::this group's plan entry names no draft file"; exit 1; }
[ "$(sort -u "$RUNNER_TEMP/draft-files.txt" | wc -l)" -eq "${#files[@]}" ] || {
  echo "::error::this group's plan entry names a draft file twice: $DRAFTS"; exit 1; }
jq -e 'type == "object"' <<< "${IDS:-null}" > /dev/null || { echo "::error::draft_ids gave no ids: '$IDS'"; exit 1; }
ids=()
for file in "${files[@]}"; do
  # the names fetch-drafts accepts (place-drafts' own check), so no glob character either
  [[ "$file" =~ ^([a-z0-9][a-z0-9_-]*-(bin|src|port)\.tar\.zst|[a-z0-9][a-z0-9_-]*-src\.MANIFEST\.tsv|recipe(-[0-9]+)?\.tar\.zst)$ ]] || { echo "::error::not the name of a file the facts pin: '$file'"; exit 1; }
  entry="$(jq -r --arg file "$file" '.[$file] | if type == "object" then "\(.id) \(.attempt)" else "" end' <<< "$IDS")"
  [ -n "$entry" ] || { echo "::error::$file, a draft this group needs, has no artifact id from draft_ids"; exit 1; }
  read -r id attempt <<< "$entry"
  [[ "$id" =~ ^[1-9][0-9]*$ ]] || { echo "::error::$file's artifact id from draft_ids is no id: '$id'"; exit 1; }
  [[ "$attempt" =~ ^[1-9][0-9]*$ ]] && [ "$attempt" -le "$GITHUB_RUN_ATTEMPT" ] || {
    echo "::error::$file's artifact id is of run attempt '$attempt', not one from 1 to this one ($GITHUB_RUN_ATTEMPT)"; exit 1; }
  [ "$attempt" -eq "$GITHUB_RUN_ATTEMPT" ] || echo "::notice::$file's artifact is of run attempt $attempt: fetch-drafts keeps it 1 day; if the next step cannot download it, re-run all jobs"
  ids+=("$id")
done
echo "ids=$(IFS=,; echo "${ids[*]}")" >> "$GITHUB_OUTPUT"
