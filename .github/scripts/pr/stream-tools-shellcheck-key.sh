set -euo pipefail
# The key names both halves of the pin, so raising either one asks for an entry that does not exist yet
# and no stale tarball can be served under it. There is no restore-keys prefix for the same reason: a
# near match is the wrong file, and the only thing to do with it would be to fail on its hash.
[[ "$VERSION" =~ ^[0-9]+(\.[0-9]+)*$ ]] || { echo "::error::not a shellcheck version: '$VERSION'"; exit 1; }
[[ "$SHA256" =~ ^[0-9a-f]{64}$ ]] || { echo "::error::not a sha256: '$SHA256'"; exit 1; }
echo "key=shellcheck-$VERSION-$SHA256" >> "$GITHUB_OUTPUT"
