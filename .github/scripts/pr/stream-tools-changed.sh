set -euo pipefail
changed="$RUNNER_TEMP/stream-changed/stream-changed.txt"
if [ "$ROUTED" = true ]; then
  [[ "$BASE" =~ ^[0-9a-f]{40}$ ]] || { echo "::error::the plan named no base commit: '$BASE'"; exit 1; }
  git cat-file -e "$BASE^{commit}" 2> /dev/null || git fetch -q --filter=blob:none --no-tags origin "$BASE"
  python "$GITHUB_WORKSPACE/base/dev/stream/bin/ossv-tools-check" --root dev/stream --changed-since "$BASE" \
    --write-changed - >> "$changed"
fi
echo "the stream tools check reads $(grep -c ':[0-9]*-[0-9]*$' "$changed" || true) hunk(s)"
