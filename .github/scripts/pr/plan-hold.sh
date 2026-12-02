set -euo pipefail
if [ "$GITHUB_EVENT_NAME" != pull_request ]; then
  { echo "hold=none"; echo "do_not_merge=false"; } >> "$GITHUB_OUTPUT"; exit 0
fi
if ! state="$(gh api "repos/$GITHUB_REPOSITORY/pulls/$PR" --jq '{draft, labels}')"; then
  echo "::warning::could not read pull request $PR: its draft state and labels are the event's"
  state="$(jq -n --arg d "$EVENT_DRAFT" --argjson l "$EVENT_LABELS" '{draft: ($d == "true"), labels: $l}')"
fi
hold="$(jq -r 'if .draft == true then "draft"
  elif any(.labels[]?; .name | ascii_downcase == "check") then "none" else "label" end' <<< "$state")"
do_not_merge="$(jq -r 'any(.labels[]?; .name | ascii_downcase == "do-not-merge")' <<< "$state")"
{ echo "hold=$hold"; echo "do_not_merge=$do_not_merge"; } >> "$GITHUB_OUTPUT"
[ "$do_not_merge" = false ] || echo "the label do-not-merge: required fails while the pull request has it"
case "$hold" in
  draft) echo "a draft: check waits until it is ready for review and labelled check" ;;
  label) echo "no label check: check waits until the label is added and this run re-run (or a push)" ;;
esac
