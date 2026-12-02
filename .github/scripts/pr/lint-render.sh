set -euo pipefail
[ -e head/release.yaml ] || { echo "no facts yet: nothing is rendered"; exit 0; }
# A maintainer's change to the tools is rendered with the tools it brings,
# and reviewed; any other change, with the base's.
tools=base/tools
if [ "$KIND" != contributor ] && grep -q '^tools/oft/' "$RUNNER_TEMP/changed.txt"; then
  tools=head/tools
fi
# The shared generated files (tools/oft/paths.py SHARED) are rendered whole, in a checkout or by a release:
# no pull request, merge queue group or push carries them.  Tools older than --skip-shared compare every file.
skip=()
if grep -q -- '"--skip-shared"' "$tools/oft/__main__.py"; then skip=(--skip-shared); fi
PYTHONPATH="$tools" python -m oft --root head generate --check "${skip[@]}"
