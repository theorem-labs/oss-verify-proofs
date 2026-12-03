set -euo pipefail
changed="$RUNNER_TEMP/stream-changed/stream-changed.txt"
"$GITHUB_WORKSPACE/base/dev/stream/bin/ossv-tools-check" --root dev/stream --require-tools --changed-paths "$changed" \
  --check tests-collect
