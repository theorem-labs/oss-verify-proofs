set -euo pipefail
tarball="$STORE/shellcheck-v$VERSION.linux.x86_64.tar.xz"
hit=false
if [ -e "$tarball" ]; then
  hit=true
elif [ "$RESTORED" = true ]; then
  # The entry was restored and the file it is supposed to hold is not there: the two disagree, and
  # "nothing to find" is not the same answer as "not found". Downloading over it would hide that.
  echo "::error::the cache entry $KEY was restored and holds no $tarball"
  exit 1
fi
if [ "$hit" = false ]; then
  mkdir -p "$STORE"
  # --retry-all-errors, which `--retry` alone does not cover: curl retries a 5xx on its own, but not a
  # connection that was refused or reset, and the 504s of 2026-11-09 came back as both. --retry-max-time
  # bounds the whole sequence, so a release host that is down costs 120 s and a clear failure rather
  # than a step that hangs; --connect-timeout bounds each attempt's handshake.
  curl --silent --show-error --fail --location \
    --retry 5 --retry-all-errors --retry-delay 2 --retry-max-time 120 --connect-timeout 20 \
    --output "$tarball" \
    "https://github.com/koalaman/shellcheck/releases/download/v$VERSION/shellcheck-v$VERSION.linux.x86_64.tar.xz"
fi
# On a hit as on a miss. The two failures are not the same thing and do not read the same way: a bad
# download is the release host or the network, a bad entry is the cache serving bytes nobody pinned.
if ! echo "$SHA256  $tarball" | sha256sum --check --strict --status; then
  if [ "$hit" = true ]; then
    echo "::error::the cache entry $KEY holds a tarball that is not the pinned shellcheck"\
         "$VERSION: its sha256 is $(sha256sum < "$tarball" | cut -d' ' -f1), not $SHA256."\
         "Nothing is run from it; delete the entry (gh cache delete '$KEY') and run this job again."
  else
    echo "::error::the shellcheck $VERSION tarball downloaded from github.com is not the pinned file:"\
         "its sha256 is $(sha256sum < "$tarball" | cut -d' ' -f1), not $SHA256"
  fi
  exit 1
fi
mkdir -p "$BIN"
tar --extract --xz --file "$tarball" --directory "$BIN" \
  --strip-components=1 "shellcheck-v$VERSION/shellcheck"
# $GITHUB_PATH is read by the steps after this one, not by this one, so the version line below names the
# file itself: a PATH that did not take would otherwise be read here as the runner's shellcheck.
echo "$BIN" >> "$GITHUB_PATH"
echo "cache-hit=$hit" >> "$GITHUB_OUTPUT"
if [ "$hit" = true ]; then
  echo "shellcheck $VERSION out of the cache entry $KEY, sha256 checked"
else
  echo "shellcheck $VERSION downloaded from github.com, sha256 checked; kept as $KEY"
fi
"$BIN/shellcheck" --version
