set -euo pipefail
changed="$RUNNER_TEMP/stream-changed/stream-changed.txt"
echo "the change touches $(grep -c . "$changed" || true) path(s) under dev/stream/"
"$GITHUB_WORKSPACE/base/dev/stream/bin/ossv-tools-check" --root dev/stream --require-tools --changed-paths "$changed" \
  --check manifest,modes,names,owners,python,shell,verdict-tests
