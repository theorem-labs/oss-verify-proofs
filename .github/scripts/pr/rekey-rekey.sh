set -euo pipefail
# keys.checker of a commit of head/, by the base's tools: one id of 64 hexadecimal characters, or a failure
checker_of() {
  local out
  out=$(PYTHONPATH=base/tools python -c 'import sys; from oft import keys
print(keys.checker(sys.argv[1], sys.argv[2]))' head "$1") || return 1
  [[ "$out" =~ ^[0-9a-f]{64}$ ]] || return 1
  echo "$out"
}
head=$(git -C head rev-parse HEAD)
# The re-key window: .github/rekey-window's entry in the base's tree and in the head's (the trees are local:
# the checkouts filter out blobs alone), then, for a regular file at the base, its blob (which the blobless
# checkout fetches now), whether it opens the window, and the line that shows it.
window=.github/rekey-window
# the file $1 on one line (git's message, in a state or an error)
one_line() { tr '\r\n' '  ' < "$1" | sed -e 's/  */ /g' -e 's/^ //' -e 's/ $//'; }
# the error $1, in the log and in the summary, and the step fails
fail() { echo "::error::$1"; echo "$1" >> "$GITHUB_STEP_SUMMARY"; exit 1; }
state='' open=false read_error='' head_error='' base_listed=true
# reported only where the same-change rule below needs the head's entry
head_entry=$(git -C head ls-tree "$head" -- "$window" 2> "$RUNNER_TEMP/rekey-window-head.err") ||
  head_error=$(one_line "$RUNNER_TEMP/rekey-window-head.err")
if ! base_entry=$(git -C head ls-tree "$BASE" -- "$window" 2> "$RUNNER_TEMP/rekey-window-base.err"); then
  base_listed=false
  read_error=$(one_line "$RUNNER_TEMP/rekey-window-base.err")
elif [ -z "$base_entry" ]; then
  state=missing
else
  # <mode> <type> <object id><TAB><path>
  read -r mode type oid _ <<< "$base_entry"
  if [ "$type" != blob ] || { [ "$mode" != 100644 ] && [ "$mode" != 100755 ]; }; then
    state="not a file ($type, mode $mode)"
  elif git -C head cat-file blob "$oid" > "$RUNNER_TEMP/rekey-window" \
       2> "$RUNNER_TEMP/rekey-window-blob.err"; then
    # Python, not bash, reads the bytes: $(...) drops a NUL byte, so `op\0en` would read as open.  It prints
    # ASCII alone, on one line: open or closed, then ascii() of at most 256 bytes.  ascii() can still hold
    # `::` or `##[`; the file is the base's, which main's own review admits.  -I -S: no site, PYTHONPATH or
    # working directory on its path.
    if read_out=$(python -I -S -c 'import sys
data = open(sys.argv[1], "rb").read()
print("open" if data.rstrip(b"\n") == b"open" else "closed")
print(ascii(data[:256]) + (" (%d bytes)" % len(data) if len(data) > 256 else ""))
' "$RUNNER_TEMP/rekey-window"); then
      if [ "${read_out%%$'\n'*}" = open ]; then open=true; fi
      state=${read_out#*$'\n'}
    else
      read_error="python could not read the blob $oid"
    fi
  else
    read_error=$(one_line "$RUNNER_TEMP/rekey-window-blob.err")
  fi
fi
if [ -n "$read_error" ]; then state="unreadable ($read_error)"; fi
from=$(checker_of "$BASE") ||
  { echo "::error::the base's tools could not compute keys.checker of the base $BASE"; exit 1; }
to_base=$(checker_of "$head") ||
  { echo "::error::the base's tools could not compute keys.checker of this change's head $head"; exit 1; }
echo "keys.checker of the base $BASE (the base's tools): $from"
echo "keys.checker of this change $head (the base's tools): $to_base"
{ echo "### keys.checker (rule D11)"
  echo "- the base $BASE, by the base's tools: \`$from\`"
  echo "- this change $head, by the base's tools: \`$to_base\`"; } >> "$GITHUB_STEP_SUMMARY"
# Whether a move of keys.checker may merge here, and the error it gets where it may not; the step after this
# one holds the change's own id to the same answer.  Rule D11 holds a merge into main of the internal
# repository alone: a pull request into another base, and theorem-labs/oss-verify-proofs, whose checker
# moves only by releases cut here, get the ids and a notice.  There, a change that also adds, edits or
# deletes the window file, or whose head's entry cannot be read, a window that cannot be read, and a window
# that is not open, each hold a move.
outside=false may_move=false why=''
if [ "$GITHUB_REPOSITORY" = theorem-labs/oss-verify-proofs ] ||
   { [ "$GITHUB_EVENT_NAME" = pull_request ] && [ "$BASE_REF" != main ]; }; then
  outside=true may_move=true
elif [ "$base_listed" = true ] && [ -n "$head_error" ]; then
  why="$window could not be read at this change's head $head, so whether it also changes the re-key window"
  why="$why is not known (rule D11): $head_error"
# the mode, type and object id of each entry (none: the file is missing)
elif [ "$base_listed" = true ] && [ "${base_entry%%$'\t'*}" != "${head_entry%%$'\t'*}" ]; then
  why="it also changes $window, and no change may both change the re-key window and move keys.checker"
  why="$why (rule D11)"
elif [ -n "$read_error" ]; then
  why="the re-key window, $window at the base $BASE, could not be read: $read_error"
elif [ "$open" = true ]; then
  may_move=true
else
  why="it can merge only in an announced re-key window (rule D11); ask the CI/CD lead"
fi
{ echo "from=$from"; echo "to_base=$to_base"; echo "outside=$outside"; echo "may_move=$may_move"
  echo "why=$why"; echo "state=$state"; } >> "$GITHUB_OUTPUT"
if [ "$from" = "$to_base" ]; then
  echo "keys.checker is unchanged by the base's tools at this change's head" | tee -a "$GITHUB_STEP_SUMMARY"
  exit 0
fi
moves="this change moves keys.checker from $from to $to_base (re-keys every unit)"
if [ "$outside" = true ]; then
  echo "::notice::$moves; rule D11 holds a merge into main of the internal repository, and this is none"
  echo "$moves; rule D11 holds a merge into main of the internal repository, and this is none" \
    >> "$GITHUB_STEP_SUMMARY"
  exit 0
fi
echo "the re-key window: $window at the base $BASE: $state" | tee -a "$GITHUB_STEP_SUMMARY"
if [ "$may_move" = true ]; then
  echo "::notice::$moves; the re-key window is open ($window at the base $BASE reads open)"
  echo "$moves; the re-key window is open ($window at the base $BASE reads open)" >> "$GITHUB_STEP_SUMMARY"
  exit 0
fi
fail "$moves; $why"
