set -euo pipefail
case "$REPIN" in
  false)
    echo "images.runner is unchanged by this change: its labels are not read here"
    exit 0 ;;
  true) ;;
  *) echo "::error::the plan answered runner_repin '$REPIN', neither true nor false"; exit 1 ;;
esac
labels=$(docker buildx imagetools inspect "$IMAGE" --format '{{json .Image.Config.Labels}}') || {
  echo "::error::the labels of the runner image $IMAGE cannot be read"; exit 1; }
tree=$(jq -r '."oss-fuzz-theorems.tools.tree" // "none"' <<< "$labels") || tree=none
[[ "$tree" =~ ^[0-9a-f]{40}$ ]] || {
  echo "::error::the runner image $IMAGE names no git tree of the tools/oft it carries: its label oss-fuzz-theorems.tools.tree is '$tree'"
  exit 1; }
echo "the runner image carries the tools/oft of git tree $tree (its label oss-fuzz-theorems.tools.tree)" |
  tee -a "$GITHUB_STEP_SUMMARY"
