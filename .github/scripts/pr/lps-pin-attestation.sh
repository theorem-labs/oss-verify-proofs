set -euo pipefail
case "$REPIN" in true|false) ;; *)
  echo "::error::the plan answered checker_repin '$REPIN', neither true nor false"; exit 1 ;; esac
# images.yml stores each attestation in the repository it ran in and does not push it beside the image,
# since it names that private repository; a token of the public repository reads none of them.  The
# public repository takes release.yaml from that repository's main, by a release, and this step holds
# images.checker there.
if [ "$GITHUB_REPOSITORY" = theorem-labs/oss-verify-proofs ]; then
  echo "theorem-labs/oss-verify-proofs holds no attestation of $IMAGE: the repository whose images.yml built it verifies it"
  echo "- the checker image's attestation: not read in theorem-labs/oss-verify-proofs, which holds none" >> "$GITHUB_STEP_SUMMARY"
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
identity="https://github.com/$GITHUB_REPOSITORY/.github/workflows/images.yml@refs/heads/main"
# three tries, 10 and 20 s apart, for a passing error of the API or the registry
verified=
for try in 1 2 3; do
  if gh attestation verify "oci://$IMAGE" --repo "$GITHUB_REPOSITORY" --cert-identity "$identity" \
       --source-ref refs/heads/main --format json > "$RUNNER_TEMP/attestation.json"; then
    verified=1
    break
  fi
  [ "$try" = 3 ] || sleep $((try * 10))
done
[ -n "$verified" ] || {
  echo "::error::gh attestation verify refused $IMAGE in 3 tries: release.yaml's images.checker is no image images.yml built and attested on main"
  echo "- the checker image's attestation: refused" >> "$GITHUB_STEP_SUMMARY"
  exit 1; }
# An unchanged images.checker: gh's exit status is the verdict, and nothing it printed is read.
if [ "$REPIN" = false ]; then
  echo "attested: gh attestation verify passed $IMAGE, built by images.yml on refs/heads/main"
  echo "- the checker image's attestation: verified, images.yml on refs/heads/main" >> "$GITHUB_STEP_SUMMARY"
  echo "images.checker is unchanged by this change, and was held to its build definition when it was pinned: its attestation alone is verified here"
  exit 0
fi
# The commit each attestation says images.yml built the image at: its signing certificate's source
# repository digest.  With --format json, gh prints a JSON array on stdout, one object per verified
# attestation, whose verificationResult is sigstore-go's VerificationResult; its signature.certificate is
# the certificate's summary, with the Fulcio extensions inline (cli/cli v2.103.3, the runner image's gh:
# pkg/cmd/attestation/verification/sigstore.go:28-31 and verify/verify.go:321, and its log lines go to
# stderr, and only to a terminal, io/handler.go:45-50; sigstore-go v1.3.0, which that gh builds with:
# pkg/verify/signed_entity.go:256 and 263, pkg/fulcio/certificate/summarize.go:26-30 and extensions.go:111).
# A build of the same files gives another digest each time (images.yml's header), so one image has one
# such commit; each one named is held to the same rule.
commits=$(jq -r '[.[].verificationResult.signature.certificate.sourceRepositoryDigest] | unique | .[]' \
  "$RUNNER_TEMP/attestation.json") || commits=
[ -n "$commits" ] || {
  echo "::error::gh attestation verify passed $IMAGE and named no commit images.yml built it at"; exit 1; }
for c in $commits; do
  [[ "$c" =~ ^[0-9a-f]{40}$ ]] || {
    echo "::error::the attestation of $IMAGE names '$c' as the commit images.yml built it at, not a commit"; exit 1; }
done
echo "attested: images.yml built $IMAGE on refs/heads/main at $commits"
echo "- the checker image's attestation: images.yml on refs/heads/main, at \`$commits\`" >> "$GITHUB_STEP_SUMMARY"
echo "commits=${commits//$'\n'/ }" >> "$GITHUB_OUTPUT"
echo "the rollback rule below holds the repinned checker image to this change's build definition"
