set -euo pipefail
[[ "$BASE" =~ ^[0-9a-f]{40}$ ]] || { echo "::error::the plan named no base commit ('$BASE')"; exit 1; }
tag=refs/tags/ossv/release-window
window=.github/rekey-window
# the file $1 on one line (git's message, in a state or an error)
one_line() { tr '\r\n' '  ' < "$1" | sed -e 's/  */ /g' -e 's/^ //' -e 's/ $//'; }
# the error $1, in the log and in the summary, and the step fails; the error line escapes it as the runner's
# workflow-command rules say (`%` first, then CR and LF), since a state holds this change's text
fail() {
  local line="${1//%/%25}" && line="${line//$'\r'/%0D}" && line="${line//$'\n'/%0A}"
  echo "::error::$line"; echo "$1" >> "$GITHUB_STEP_SUMMARY"; exit 1
}
# the line $1 in the summary, and in the log between ::stop-commands:: and a random token that resumes them:
# a window's state is the ascii() of a window file's bytes, this change's text at its head, and the runner
# reads a line that starts with :: (after white space) or holds ##[ anywhere as a workflow command
show() {
  local token
  token=$(openssl rand -hex 16)
  echo "$1" >> "$GITHUB_STEP_SUMMARY"
  echo "::stop-commands::$token"; echo "$1"; echo "::$token::"
}
echo "### the release window (tag ossv/release-window) and the re-key window" >> "$GITHUB_STEP_SUMMARY"
# The tag, read first.  With --exit-code git exits 2 when the remote has no such ref; a failure to read it
# (the network, the token) exits with another code, so exit 2 alone is an absent tag.
rc=0
listed=$(git -C head ls-remote --exit-code origin "$tag" 2> "$RUNNER_TEMP/release-window.err") || rc=$?
case $rc in
  0) release=open state="open (the tag exists: $(tr '\t\n' '  ' <<< "$listed" | sed 's/ *$//'))" ;;
  2) release=closed state="closed (no such tag)" ;;
  *) release=unread error="git ls-remote exited $rc: $(one_line "$RUNNER_TEMP/release-window.err")"
     state="unreadable ($error)" ;;
esac
echo "the release window: $tag: $state" | tee -a "$GITHUB_STEP_SUMMARY"
git -C head fetch --no-tags --depth=1 --filter=blob:none origin "$BASE"
head=$(git -C head rev-parse HEAD)
# .github/rekey-window at the commit $1, read as the rekey job reads it: `state` is missing, not a file, the
# ascii() of its bytes, or unreadable with git's message (then `unread` is true); `open` is true only for a
# regular file whose bytes, trailing newlines removed, are exactly `open`.  The trees are local (the
# checkout filters out blobs alone); the blob of a regular file is fetched as it is read.
read_window() {
  local entry mode type oid out error=''
  state='' open=false unread=false
  if ! entry=$(git -C head ls-tree "$1" -- "$window" 2> "$RUNNER_TEMP/rekey-window.err"); then
    error=$(one_line "$RUNNER_TEMP/rekey-window.err")
  elif [ -z "$entry" ]; then
    state=missing
  else
    # <mode> <type> <object id><TAB><path>
    read -r mode type oid _ <<< "$entry"
    if [ "$type" != blob ] || { [ "$mode" != 100644 ] && [ "$mode" != 100755 ]; }; then
      state="not a file ($type, mode $mode)"
    elif git -C head cat-file blob "$oid" > "$RUNNER_TEMP/rekey-window" \
         2> "$RUNNER_TEMP/rekey-window.err"; then
      # Python, not bash, reads the bytes, as in the rekey job: $(...) drops a NUL byte, so `op\0en` would
      # read as open.  It prints ASCII alone, one line, which show() prints with workflow commands stopped.
      if out=$(python3 -I -S -c 'import sys
data = open(sys.argv[1], "rb").read()
print("open" if data.rstrip(b"\n") == b"open" else "closed")
print(ascii(data[:256]) + (" (%d bytes)" % len(data) if len(data) > 256 else ""))
' "$RUNNER_TEMP/rekey-window"); then
        if [ "${out%%$'\n'*}" = open ]; then open=true; fi
        state=${out#*$'\n'}
      else
        error="python could not read the blob $oid"
      fi
    else
      error=$(one_line "$RUNNER_TEMP/rekey-window.err")
    fi
  fi
  if [ -n "$error" ]; then state="unreadable ($error)" unread=true; fi
}
read_window "$BASE"
base_open=$open
show "the re-key window: $window at the base $BASE: $state"
read_window "$head"
head_open=$open head_unread=$unread head_state=$state
show "the re-key window: $window at this change's head $head: $state"
if [ "$GITHUB_REPOSITORY" = theorem-labs/oss-verify-proofs ] ||
   { [ "$GITHUB_EVENT_NAME" = pull_request ] && [ "$BASE_REF" != main ]; }; then
  said="the release-window rule holds a merge into main of the internal repository, and this is none"
  echo "::notice::$said"
  echo "$said" >> "$GITHUB_STEP_SUMMARY"
  exit 0
fi
case $release in
  unread) fail "the release window, $tag, could not be read (a failed read is never an absent tag): $error" ;;
  closed) echo "the release window is closed: this rule holds no change back" | tee -a "$GITHUB_STEP_SUMMARY"
          exit 0 ;;
esac
overlap="the release window (tag ossv/release-window) and a re-key window must not be open together"
if [ "$head_unread" = true ]; then
  said="the release window (tag ossv/release-window) is open, and $window could not be read at this"
  fail "$said change's head $head, so whether it opens a re-key window is not known: $head_state"
fi
if [ "$head_open" = true ]; then
  if [ "$base_open" = true ]; then
    said="$overlap: $window reads open at the base $BASE and at this change's head; only the change that"
    fail "$said closes the re-key window can merge until the tag is deleted"
  fi
  fail "$overlap: this change makes $window read open at its head $head, which opens a re-key window"
fi
if [ "$base_open" = true ]; then
  echo "this change closes the re-key window: $window reads open at the base and not at its head" \
    | tee -a "$GITHUB_STEP_SUMMARY"
fi
echo "the release window is open: the next steps compare the base and this change in what only a platform release may change" \
  | tee -a "$GITHUB_STEP_SUMMARY"
echo "release_window=open" >> "$GITHUB_OUTPUT"
