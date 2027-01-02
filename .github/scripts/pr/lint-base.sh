[ -d base/tools/oft ] || { echo "::error::the base branch has no tools/oft: nothing trusted to judge with"; exit 1; }
# routing
if [ "$routed" = true ]; then
  # --no-renames: a renamed file is its old path and its new one; with renames, git lists only the new.
  # core.quotePath=false: a name with a byte above 0x7f is listed as it is, not quoted.
  git -c core.quotePath=false -C head diff --no-renames --name-only "$base" HEAD > "$RUNNER_TEMP/changed.txt"
else
  # every path of the tree, listed as the diff lists a changed one
  git -c core.quotePath=false -C head ls-tree -r --name-only HEAD > "$RUNNER_TEMP/changed.txt"
  echo "no base to compare with: every path of the tree counts as changed"
fi
{ echo "base=$base"; echo "routed=$routed"; } >> "$GITHUB_OUTPUT"
echo "changed paths: $(wc -l < "$RUNNER_TEMP/changed.txt"); kind of change: $KIND"
# end of routing
