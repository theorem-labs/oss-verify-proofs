set -euo pipefail
jq -r '.[]' <<< "$DRAFTS" > "$RUNNER_TEMP/draft-files.txt"
mapfile -t files < "$RUNNER_TEMP/draft-files.txt"
ids=()
for file in "${files[@]}"; do
  entry="$(jq -r --arg file "$file" '.[$file] | if type == "object" then "\(.id) \(.attempt)" else "" end' <<< "$IDS")"
  [ -n "$entry" ] || { echo "::error::$file, a draft this group needs, has no artifact id from draft_ids"; exit 1; }
  read -r id attempt <<< "$entry"
  [[ "$attempt" =~ ^[1-9][0-9]*$ ]] && [ "$attempt" -le "$GITHUB_RUN_ATTEMPT" ] || {
    echo "::error::$file's artifact id is of run attempt '$attempt', not one from 1 to this one ($GITHUB_RUN_ATTEMPT)"; exit 1; }
  [ "$attempt" -eq "$GITHUB_RUN_ATTEMPT" ] || echo "::notice::$file's artifact is of run attempt $attempt: fetch-drafts keeps it 1 day; if the next step cannot download it, re-run all jobs"
  ids+=("$id")
done
echo "ids=$(IFS=,; echo "${ids[*]}")" >> "$GITHUB_OUTPUT"
