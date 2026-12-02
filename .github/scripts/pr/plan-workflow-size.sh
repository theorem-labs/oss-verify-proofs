set -euo pipefail
set_limit=64000  # OSSV-299 R10, decision 31: pr.yml and each workflow file it calls
limit=490000  # 500,000 - 10,000
[ -f head/.github/workflows/pr.yml ] || {
  echo "::error::head/.github/workflows/pr.yml is not there: the checkout holds no workflow to measure"; exit 1; }
over=0 n=0
# pr.yml's set: pr.yml and each file that a `uses: ./.github/workflows/<file>` of a file of the set names, until no
# new file is found; called holds its order, in_set its names
form='^[[:space:]]*uses: \./\.github/workflows/([A-Za-z0-9._-]+)([[:space:]]+#.*|[[:space:]]*)$'
called=(pr.yml)
declare -A in_set=([pr.yml]=1)
for ((i = 0; i < ${#called[@]}; i++)); do
  f="head/.github/workflows/${called[i]}"
  [ ! -L "$f" ] || continue
  uses=$(grep -n '\./\.github/workflows/' "$f") || [ $? -eq 1 ]
  [ -n "$uses" ] || continue
  # a comment is no call; a line in any other form than this one (quoted, another character after the name, the path
  # on the line after its uses:) may be a call whose file would be left out of the set, so it is refused
  while IFS=: read -r line text; do
    [[ ! $text =~ ^[[:space:]]*# ]] || continue
    if [[ ! $text =~ $form ]]; then
      echo "::error file=${f#head/},line=$line::${f#head/} line $line has a uses: of ./.github/workflows/ that this step does not read: write it as uses: ./.github/workflows/<file>, a name of letters, digits, '.', '_' and '-', and after it nothing but a comment"
      over=1
      continue
    fi
    name=${BASH_REMATCH[1]}
    [ -z "${in_set[$name]:-}" ] || continue
    if [ ! -f "head/.github/workflows/$name" ] && [ ! -L "head/.github/workflows/$name" ]; then
      echo "::error file=${f#head/}::${f#head/} calls .github/workflows/$name, which is not there: the checkout holds no workflow to measure"
      over=1
      continue
    fi
    called+=("$name")
    in_set[$name]=1
  done <<< "$uses"
done
while IFS= read -r -d '' f; do
  n=$((n + 1))
  if [ -L "$f" ]; then
    echo "::error file=${f#head/}::${f#head/} is a symbolic link, which this step does not measure: commit the workflow as a file"
    over=1
    continue
  fi
  if [ -n "${in_set[${f##*/}]:-}" ]; then
    max=$set_limit why=", the limit for pr.yml and each workflow file it calls (GitHub's cap is 500 KB)"
  else
    max=$limit why=": GitHub starts no run of a workflow file over 500 KB"
  fi
  size=$(wc -c < "$f")
  if [ "$size" -gt "$max" ]; then
    echo "::error file=${f#head/}::${f#head/} is $size bytes, over $max$why, so move text out of it"
    over=1
  fi
done < <(find head/.github/workflows -maxdepth 1 \( -type f -o -type l \) \( -iname '*.yml' -o -iname '*.yaml' \) -print0 | sort -z)
[ "$over" = 0 ] || exit 1
echo "each of the $n workflow files is $limit bytes or less, and each of pr.yml's set (${called[*]}) $set_limit bytes or less"
