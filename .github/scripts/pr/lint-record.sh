set -euo pipefail
tools=$(git -C head rev-parse --verify --quiet "$BASE:tools") || tools=
[[ "$tools" =~ ^[0-9a-f]{40}$ ]] || { echo "the base has no tools/ tree: no record is kept"; exit 0; }
read -r -a parents <<< "$(git -C head cat-file -p HEAD | sed -n 's/^parent //p' | tr '\n' ' ')"
[ "${#parents[@]}" = 2 ] || { echo "HEAD is not a merge commit: no record is kept"; exit 0; }
tree=$(git -C head rev-parse 'HEAD^{tree}')
mkdir -p "$RUNNER_TEMP/lint-record"
printf 'pr %s\nkind %s\ninto %s\ntools %s\nparents %s %s\ntree %s\n' "$PR" "$KIND" "$INTO" "$tools" \
  "${parents[0]}" "${parents[1]}" "$tree" > "$RUNNER_TEMP/lint-record/record"
# a cache key holds no comma; the record names INTO as it is
echo "key=lint-pass-3-pr$PR-$KIND-${INTO//,/%2C}-$tools-$tree" >> "$GITHUB_OUTPUT"
echo "the record of this lint: $(tr '\n' ' ' < "$RUNNER_TEMP/lint-record/record")"
