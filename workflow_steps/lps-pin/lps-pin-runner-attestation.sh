set -euo pipefail
# KEY, which each step that runs this script names: runner, the image release.yaml's images.runner pins, built from
# toolchain/runner.Dockerfile and tests/toy/; or tests, the test image tests_image of Buck2's local configuration pins,
# built from buck2/python/image/, whose form the plan's tests-image.py holds (gh takes IMAGE only after oci://).
# may_lack: the one input of the image that may be missing on both sides of the comparison below.
case "${KEY:-}" in
  runner)
    what="the runner image" pin="release.yaml's images.runner" moved=runner_repin
    inputs=(toolchain/runner.Dockerfile tests/toy) may_lack=tests/toy
    unchanged="images.runner is unchanged by this change, and was held to its build definition when it was pinned"
    built_from="toolchain/runner.Dockerfile and tests/toy/" ;;
  tests)
    what="the test image" pin="tests_image of Buck2's local configuration" moved=tests_repin
    inputs=(buck2/python/image) may_lack=
    unchanged="tests_image is unchanged by this change, and was held to buck2/python/image/ when it was pinned"
    built_from="buck2/python/image/" ;;
  *) echo "::error::no image '${KEY:-}': runner or tests"; exit 1 ;;
esac
key=$KEY
case "$REPIN" in true|false) ;; *)
  echo "::error::the plan answered $moved '$REPIN', neither true nor false"; exit 1 ;; esac
# As for the checker image: the public repository holds no attestation, and takes release.yaml from this
# repository's main, by a release, where this step holds images.runner.
if [ "$GITHUB_REPOSITORY" = theorem-labs/oss-verify-proofs ]; then
  echo "theorem-labs/oss-verify-proofs holds no attestation of $IMAGE: the repository whose images.yml built it verifies it"
  echo "- $what's attestation: not read in theorem-labs/oss-verify-proofs, which holds none" >> "$GITHUB_STEP_SUMMARY"
  exit 0
fi
gh_version=$(gh --version)
echo "$gh_version"
gh_version=${gh_version%%$'\n'*}
if ! [[ "$gh_version" =~ ^gh\ version\ ([0-9]+)\.([0-9]+)\. ]] ||
   (( 10#${BASH_REMATCH[1]} < 2 || (10#${BASH_REMATCH[1]} == 2 && 10#${BASH_REMATCH[2]} < 67) )); then
  echo "::error::gh 2.67 or newer is needed, not '$gh_version': gh 2.49 to 2.66 could exit 0 for a digest" \
    "with no attestation of the predicate type asked for (CVE-2025-25204)"
  exit 1
fi
# The test image's package is private (images.yml's header), and gh reads an image's manifest from ghcr.io with the
# credentials that docker's sign-in stores.
if [ "$key" = tests ] && ! echo "$GH_TOKEN" | docker login ghcr.io --username "$GITHUB_ACTOR" --password-stdin; then
  echo "::error::the sign-in to ghcr.io failed: gh cannot read $IMAGE, of a private package, without it"
  echo "- $what's attestation: not read, since the sign-in to ghcr.io failed" >> "$GITHUB_STEP_SUMMARY"
  exit 1
fi
identity="https://github.com/$GITHUB_REPOSITORY/.github/workflows/images.yml@refs/heads/main"
# three tries, 10 and 20 s apart, for a passing error of the API or the registry
verified=
for try in 1 2 3; do
  if gh attestation verify "oci://$IMAGE" --repo "$GITHUB_REPOSITORY" --cert-identity "$identity" \
       --source-ref refs/heads/main --format json > "$RUNNER_TEMP/$key-attestation.json"; then
    verified=1
    break
  fi
  [ "$try" = 3 ] || sleep $((try * 10))
done
[ -n "$verified" ] || {
  echo "::error::gh attestation verify refused $IMAGE in 3 tries: $pin is no image images.yml built and attested on main"
  echo "- $what's attestation: refused" >> "$GITHUB_STEP_SUMMARY"
  exit 1; }
# An unchanged pin: gh's exit status is the verdict, and nothing it printed is read.
if [ "$REPIN" = false ]; then
  echo "attested: gh attestation verify passed $IMAGE, built by images.yml on refs/heads/main"
  echo "- $what's attestation: verified, images.yml on refs/heads/main" >> "$GITHUB_STEP_SUMMARY"
  echo "$unchanged: its attestation alone is verified here"
  exit 0
fi
# The commit each attestation names, read as the checker's step reads it.
commits=$(jq -r '[.[].verificationResult.signature.certificate.sourceRepositoryDigest] | unique | .[]' \
  "$RUNNER_TEMP/$key-attestation.json") || commits=
[ -n "$commits" ] || {
  echo "::error::gh attestation verify passed $IMAGE and named no commit images.yml built it at"; exit 1; }
for c in $commits; do
  [[ "$c" =~ ^[0-9a-f]{40}$ ]] || {
    echo "::error::the attestation of $IMAGE names '$c' as the commit images.yml built it at, not a commit"; exit 1; }
done
echo "attested: images.yml built $IMAGE on refs/heads/main at $commits"
echo "- $what's attestation: images.yml on refs/heads/main, at \`$commits\`" >> "$GITHUB_STEP_SUMMARY"
auth="AUTHORIZATION: basic $(printf 'x-access-token:%s' "$GH_TOKEN" | base64 -w0)"
built="$RUNNER_TEMP/$key-built-from"
git init -q "$built"
git -C "$built" remote add origin "$GITHUB_SERVER_URL/$GITHUB_REPOSITORY.git"
refused=0
for c in $commits; do
  GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0="http.$GITHUB_SERVER_URL/.extraheader" GIT_CONFIG_VALUE_0="$auth" \
    GIT_TERMINAL_PROMPT=0 git -C "$built" fetch -q --no-tags --depth=1 --filter=blob:none origin "$c" || {
      echo "::error::$c, the commit images.yml built $IMAGE at, cannot be fetched from $GITHUB_REPOSITORY"
      exit 1; }
  # each input's object id, a blob's or a tree's: the fetch above has every tree of the commit.  Each input must be
  # there, but may_lack, which may be missing on both sides.
  for f in "${inputs[@]}"; do
    there=$(git -C "$built" rev-parse -q --verify "$c:$f") || there=none
    here=$(git rev-parse -q --verify "HEAD:$f") || here=none
    if [ "$there" = "$here" ] && { [ "$here" != none ] || [ "$f" = "$may_lack" ]; }; then
      echo "$f: the one images.yml built $IMAGE from at $c ($here)"
    else
      echo "::error::$IMAGE was built from another $f than this change's: images.yml built it at $c, whose $f is $there, and this change's is $here"
      echo "- $f differs from the one the image was built from at \`$c\`" >> "$GITHUB_STEP_SUMMARY"
      refused=1
    fi
  done
done
[ "$refused" = 0 ] || exit 1
echo "the repinned ${what#the } was built from this change's $built_from" | tee -a "$GITHUB_STEP_SUMMARY"
[ "$key" = tests ] || exit 0
# The build service's router admits an image of 4 GiB at most by the sizes that its manifest gives, and images.yml's
# step "the test image is at most 4 GiB" reads the unpacked size alone.  The filter below refuses each manifest that
# lps-pin-manifest.sh refuses for the checker.  It is a filter of its own, since the script of a step names no other
# script's path (test_pr_scripts.py).
bound=4294967296
raw=$(docker buildx imagetools inspect --raw "$IMAGE") || {
  echo "::error::the manifest of the test image $IMAGE cannot be read"
  echo "- the test image's size: not read, since the registry gave no manifest" >> "$GITHUB_STEP_SUMMARY"
  exit 1; }
# One line: within or over, then the sum; or other, then what the answer is.
size=$(jq -rs --argjson bound "$bound" '
  def whole: type == "number" and . >= 0 and . == floor;
  if length != 1 then "other \(length) JSON values, not one"
  else .[0] |
    if type != "object" then "other a JSON \(type), not an object"
    elif has("mediaType") and .mediaType != "application/vnd.oci.image.manifest.v1+json"
         and .mediaType != "application/vnd.docker.distribution.manifest.v2+json" then
      "other mediaType \(.mediaType | tojson)"
    elif has("manifests") and (has("mediaType") | not) then "other no mediaType, with a manifests list"
    elif (.config | type) != "object" or (.layers | type) != "array" then "other no config, or no list of layers"
    else [.config, .layers[] | .size? // null] |
      if all(whole) then add | "\(if . > $bound then "over" else "within" end) \(.)"
      else "other a size of \(map(select(whole | not))[0] | tojson)" end
    end
  end' <<< "$raw" 2> /dev/null) || size="other not JSON"
case "$size" in within\ *|over\ *) ;; *)
  wrong="is not one image's, with a whole number for each size: ${size#* }"
  echo "::error::the manifest of the test image $IMAGE $wrong"
  echo "- the test image's size: not read, since its manifest $wrong" >> "$GITHUB_STEP_SUMMARY"
  exit 1 ;; esac
sum="its layers and its config are ${size#* } bytes together, ${size%% *} 4 GiB ($bound bytes), the bound of the build service's router"
[ "${size%% *}" = within ] || {
  echo "::error::$IMAGE: $sum"
  echo "- the test image's size: $sum" >> "$GITHUB_STEP_SUMMARY"
  exit 1; }
echo "$IMAGE: $sum" | tee -a "$GITHUB_STEP_SUMMARY"
