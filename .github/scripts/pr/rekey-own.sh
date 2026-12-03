set -euo pipefail
fail() { echo "::error::$1"; echo "$1" >> "$GITHUB_STEP_SUMMARY"; exit 1; }
head=$(git -C head rev-parse HEAD)
to_own=$(PYTHONPATH=head/tools python -c 'import sys; from oft import keys
print(keys.checker(sys.argv[1], sys.argv[2]))' head "$head") ||
  { echo "::error::this change's tools could not compute keys.checker of its head $head"; exit 1; }
[[ "$to_own" =~ ^[0-9a-f]{64}$ ]] ||
  { echo "::error::this change's tools could not compute keys.checker of its head $head"; exit 1; }
echo "keys.checker of this change $head (its own tools): $to_own"
echo "- this change $head, by its own tools: \`$to_own\`" >> "$GITHUB_STEP_SUMMARY"
if [ "$TO_BASE" != "$to_own" ]; then
  echo "::warning::the base's tools and this change's own give its head different ids: $TO_BASE and $to_own"
  echo "the base's tools and this change's own give its head different ids: $TO_BASE and $to_own" \
    >> "$GITHUB_STEP_SUMMARY"
fi
if [ "$to_own" = "$FROM" ] && [ "$TO_BASE" = "$FROM" ]; then
  echo "keys.checker is unchanged: this change re-keys no unit" | tee -a "$GITHUB_STEP_SUMMARY"
fi
# a move the base's tools saw is the verdict's, and no move by the change's own tools is none
if [ "$TO_BASE" != "$FROM" ] || [ "$to_own" = "$FROM" ]; then exit 0; fi
moves="this change moves keys.checker from $FROM to $to_own (re-keys every unit)"
if [ "$OUTSIDE" = true ]; then
  echo "::notice::$moves; rule D11 holds a merge into main of the internal repository, and this is none"
  echo "$moves; rule D11 holds a merge into main of the internal repository, and this is none" \
    >> "$GITHUB_STEP_SUMMARY"
  exit 0
fi
echo "the re-key window: .github/rekey-window at the base $BASE: $STATE" | tee -a "$GITHUB_STEP_SUMMARY"
case "$MAY_MOVE" in
  true)
    echo "::notice::$moves; the re-key window is open (.github/rekey-window at the base $BASE reads open)"
    echo "$moves; the re-key window is open (.github/rekey-window at the base $BASE reads open)" \
      >> "$GITHUB_STEP_SUMMARY" ;;
  false) fail "$moves; $WHY" ;;
  *) fail "the verdict gave no answer for whether keys.checker may move here ('$MAY_MOVE')" ;;
esac
