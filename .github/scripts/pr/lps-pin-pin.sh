set -euo pipefail
read -r repo commit < <(python -c 'import yaml; s = yaml.safe_load(open("release.yaml"))["semantics"]; print(s["repository"], s["commit"])')
[ "$repo" = https://github.com/theorem-labs/rocq-linux-process-semantics ] ||
  { echo "::error::release.yaml's semantics.repository is '$repo'"; exit 1; }
[[ "$commit" =~ ^[0-9a-f]{40}$ ]] || { echo "::error::release.yaml's semantics.commit is '$commit'"; exit 1; }
# One ARG LPS_TREE_SHA256 line, and it is a sha256: a second line, empty or continued, would be the
# argument the image build actually hashes against, and a check of the first would say nothing of it.
declared=$(grep -c '^ARG LPS_TREE_SHA256' toolchain/checker.Dockerfile || true)
[ "$declared" = 1 ] ||
  { echo "::error::toolchain/checker.Dockerfile declares ARG LPS_TREE_SHA256 $declared time(s): the checker image pins one hash of the model's files"; exit 1; }
pin=$(sed -n 's/^ARG LPS_TREE_SHA256=\([0-9a-f]\{64\}\)$/\1/p' toolchain/checker.Dockerfile)
[ -n "$pin" ] ||
  { echo "::error::toolchain/checker.Dockerfile's ARG LPS_TREE_SHA256 is not one sha256 of 64 hexadecimal characters"; exit 1; }
# The model as the image build takes it: the commit release.yaml names, cut to the pathspecs of
# toolchain/lps-core.paths by `git archive` (the `lps` build context, images.yml's step of the same
# words), hashed as toolchain/checker.Dockerfile hashes that context before it pins the package.
git init -q "$RUNNER_TEMP/lps-repo"
git -C "$RUNNER_TEMP/lps-repo" fetch -q --depth=1 "$repo" "$commit"
mkdir "$RUNNER_TEMP/lps"
grep -v -e '^#' -e '^$' toolchain/lps-core.paths |
  xargs -d '\n' git -C "$RUNNER_TEMP/lps-repo" archive "$commit" -- | tar -x -C "$RUNNER_TEMP/lps"
files=$(find "$RUNNER_TEMP/lps" -type f | wc -l)
got=$(cd "$RUNNER_TEMP/lps" && find . -type f -printf '%P\n' | LC_ALL=C sort |
  xargs -d '\n' -r sha256sum | sha256sum | cut -c1-64)
echo "release.yaml's semantics.commit $commit, cut to toolchain/lps-core.paths ($files files), hashes to $got"
echo "toolchain/checker.Dockerfile pins LPS_TREE_SHA256 $pin"
{ echo "### the model this change's theories/ is compiled against"
  echo "- release.yaml \`semantics.commit\` \`$commit\`, cut to \`toolchain/lps-core.paths\` ($files files), hashes to \`$got\`"
  echo "- toolchain/checker.Dockerfile \`LPS_TREE_SHA256\`: \`$pin\`"; } >> "$GITHUB_STEP_SUMMARY"
[ "$got" = "$pin" ] || {
  echo "::error::the two pins name different models: release.yaml's semantics.commit $commit hashes to $got, and toolchain/checker.Dockerfile pins LPS_TREE_SHA256 $pin"
  echo "the two pins name different models: \`$got\` against \`$pin\`" >> "$GITHUB_STEP_SUMMARY"
  exit 1; }
echo "the two pins are one model"
echo "pin=$pin" >> "$GITHUB_OUTPUT"
