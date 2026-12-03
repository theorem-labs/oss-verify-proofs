set -euo pipefail
[[ "$BASE" =~ ^[0-9a-f]{40}$ ]] || { echo "::error::the plan named no base commit ('$BASE')"; exit 1; }
head_sha=$(git rev-parse HEAD)
git fetch --filter=blob:none --no-tags --unshallow origin "$BASE" "$head_sha" ||
  { echo "::error::origin did not give the history of the base $BASE and of this head $head_sha"; exit 1; }
[ "$(git rev-parse --is-shallow-repository)" = false ] ||
  { echo "::error::the clone is still shallow after the fetch of the history of the base $BASE"; exit 1; }
# GIT_NO_LAZY_FETCH: whether the fetch above brought the base, not whether origin still has it
GIT_NO_LAZY_FETCH=1 git cat-file -e "$BASE^{commit}" ||
  { echo "::error::the base $BASE is not in this clone after the fetch of its history"; exit 1; }
echo "history: $(git rev-list --count HEAD) commit(s) to this head $head_sha," \
     "$(git rev-list --count "$BASE") to the base $BASE"
