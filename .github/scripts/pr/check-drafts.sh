set -euo pipefail
jq -r '.[]' <<< "$DRAFTS" > "$RUNNER_TEMP/draft-files.txt"
mapfile -t files < "$RUNNER_TEMP/draft-files.txt"
IFS=, read -r -a ids <<< "$IDS"
[ "${#ids[@]}" -eq "${#files[@]}" ] || { echo "::error::${#ids[@]} artifact ids for ${#files[@]} draft files"; exit 1; }
if [ ! -d "$STAGE" ] || [ -L "$STAGE" ]; then echo "::error::the download left no folder $STAGE"; exit 1; fi
mkdir -p -- "$ASSETS"
for k in "${!files[@]}"; do
  file="${files[$k]}" id="${ids[$k]}"
  find "$STAGE" -name "$file" > "$RUNNER_TEMP/draft-found.txt"
  mapfile -t found < "$RUNNER_TEMP/draft-found.txt"
  if [ "${#found[@]}" -ne 1 ] || [ -L "${found[0]}" ] || [ ! -f "${found[0]}" ]; then
    echo "::error::$file: the artifact of id $id gives ${#found[@]} entries of that name, not one regular file: ${found[*]}"; exit 1
  fi
  mv -f -- "${found[0]}" "$ASSETS/$file"
  echo "by artifact id $id: $file"
done
