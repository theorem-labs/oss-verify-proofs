set -euo pipefail
[ "$DRAFT_LEGS" = '[]' ] || {
  echo "::error::this change needs draft binaries, which a pull request from a fork cannot read: its token is read-only. A maintainer runs the change again from a branch in this repository. A fork's pull request that needs no draft binary is unaffected."; exit 1; }
echo "fork=true" >> "$GITHUB_OUTPUT"
echo "a pull request from a fork, and no draft binary needed"
