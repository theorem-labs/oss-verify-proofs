set -euo pipefail
tools=$(git -C head rev-parse --verify --quiet "$BASE:tools") || tools=
[[ "$tools" =~ ^[0-9a-f]{40}$ ]] || { echo "the base has no tools/ tree: no lint record is read"; exit 0; }
# a cache key holds no comma; the record names INTO as it is
echo "prefix=lint-pass-3-pr$PR-$KIND-${INTO//,/%2C}-$tools-" >> "$GITHUB_OUTPUT"
