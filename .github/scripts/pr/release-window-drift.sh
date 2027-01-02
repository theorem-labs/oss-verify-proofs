set -euo pipefail
# the base's overlay.py, which runs the base's oft: no code of this change runs here.  Each path as it is,
# ended by a NUL byte, the one byte no path holds: a path is this change's text and may hold a line break.
python -I - base head > "$RUNNER_TEMP/drift.txt" <<'PY'
import sys
sys.path.insert(0, "base/tools/publish")
import overlay
for path in overlay.platform_drift(sys.argv[1], sys.argv[2]):
    print(path, end="\0")
PY
if [ ! -s "$RUNNER_TEMP/drift.txt" ]; then
  echo "this change changes no path that only a platform release may change: it may merge while the release window is open" \
    | tee -a "$GITHUB_STEP_SUMMARY"
  exit 0
fi
# each path on one line, its \, CR and LF escaped, for the log and the summary alone
shown=() bs="\\"
while IFS= read -r -d '' path; do
  path="${path//"$bs"/"$bs$bs"}" && path="${path//$'\r'/"${bs}r"}" && path="${path//$'\n'/"${bs}n"}"
  shown+=("$path")
done < "$RUNNER_TEMP/drift.txt"
said="this change changes ${#shown[@]} path(s) that only a platform release may change"
said="$said (tools/publish/overlay.py platform_drift), and the release window (tag ossv/release-window) is"
said="$said open; it can merge after the release's content pull request merges and the tag"
said="$said ossv/release-window is deleted"
echo "::error::$said"
# The runner reads a line that starts with :: (after white space) or holds ##[ anywhere as a workflow
# command: the log's list sits between ::stop-commands:: and a random token that resumes them.
token=$(openssl rand -hex 16)
echo "::stop-commands::$token"
printf '  %s\n' "${shown[@]}"
echo "::$token::"
{ echo "$said:"; printf -- '- %s\n' "${shown[@]}"; } >> "$GITHUB_STEP_SUMMARY"
exit 1
