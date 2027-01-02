set -euo pipefail
# pr.yml's plan names the merge commit's first parent, the merge queue group's base or main before the
# push, and this very commit for a run with no base to compare with (a push that made the branch, or one
# whose base cannot be fetched); release-check.yml's names main before the push, or the parent, and nothing
# where the repository holds neither.  For a public release, both name the commit directly below it.
[[ "$BASE" =~ ^[0-9a-f]{40}([0-9a-f]{24})?$ ]] || {
  echo "::error::the plan named no commit before this change ('$BASE'): there are no requirements but the change's own to read release.yaml with, and this job runs none of the change's code before it judges the pins"
  exit 1; }
head=$(git -C head rev-parse HEAD)
[ "$BASE" != "$head" ] || {
  echo "::error::the plan's base is this run's own commit $head (no base to compare with): its requirements are the change's own, and this job runs none of the change's code before it judges the pins"
  exit 1; }
echo "the verifier's requirements come from $BASE, the commit before this change ($head)"
