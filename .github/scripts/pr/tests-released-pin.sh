set -euo pipefail
file=head/dev/stream/budgetwit-layer2/released.py
# the one line that assigns RELEASED_PIN, as released.py (ruff-formatted) writes it:
# RELEASED_PIN = "<40 hex digits>"
lines=$(grep -E '^RELEASED_PIN([^A-Za-z0-9_]|$)' "$file" || true)
pin='^RELEASED_PIN = "([0-9a-f]{40})"$'
if [ "$(printf '%s' "$lines" | grep -c '')" != 1 ] || ! [[ $lines =~ $pin ]]; then
  echo "$file holds no one line RELEASED_PIN = \"<40 hex digits>\" to read the census commit from" >&2
  exit 1
fi
echo "pin=${BASH_REMATCH[1]}" >> "$GITHUB_OUTPUT"
echo "BUDGETWIT_RELEASED_ROOT=$GITHUB_WORKSPACE/released" >> "$GITHUB_ENV"
