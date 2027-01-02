set -euo pipefail
case "$THEORIES $REPIN" in
  "false false")
    echo "theories/ unchanged and images.checker unchanged by this change: the image's model and theories/ are as they were before it"
    exit 0 ;;
  "true true" | "true false" | "false true") ;;
  *) echo "::error::the plan answered theories '$THEORIES' and checker_repin '$REPIN', each to be true or false"; exit 1 ;;
esac
[[ "$PIN" =~ ^[0-9a-f]{64}$ ]] || { echo "::error::the pin step gave no hash ('$PIN')"; exit 1; }
docker pull --quiet "$IMAGE"
# The image is pinned by digest and the pins agree, but a digest alone says nothing of the model inside
# it: a change could move semantics.commit and LPS_TREE_SHA256 together and leave images.checker at an
# image built from the model before them.  The image keeps the files it was built from, in ~opam/lps,
# and the build refused them unless they hashed to its LPS_TREE_SHA256, so hashing them here, the way
# that build does, ties the image to the commit release.yaml names.
got=$(docker run --rm --network none -u "$(id -u):$(id -g)" -e HOME=/tmp "$IMAGE" \
  bash -c 'cd ~opam/lps && find . -type f -printf "%P\n" | LC_ALL=C sort |
    xargs -d "\n" -r sha256sum | sha256sum | cut -c1-64') || {
      echo "::error::the model's files cannot be read in the checker image $IMAGE"; exit 1; }
echo "the checker image's own model files hash to $got"
echo "- the checker image's own model files hash to \`$got\`" >> "$GITHUB_STEP_SUMMARY"
[ "$got" = "$PIN" ] || {
  echo "::error::the checker image release.yaml pins was built from another model: its files hash to $got, and the pin is $PIN"
  echo "the checker image was built from another model: \`$got\` against \`$PIN\`" >> "$GITHUB_STEP_SUMMARY"
  exit 1; }
# The theory whole, not the changed files alone: a Rocq file compiles with its siblings or not at all.
# Every theories/*.v must leave its .vo: `dune build @theories/default` passes over a theories/ with no
# dune file, or over a file no stanza names, having compiled nothing, and on a draft this job is the
# only one that compiles theories/ at all.  No network, as every check of this repository compiles.
docker run --rm --network none -u "$(id -u):$(id -g)" -e HOME=/tmp \
  -v "$GITHUB_WORKSPACE/head:/work" -w /work "$IMAGE" \
  bash -c 'dune build --root . @theories/default &&
    for v in theories/*.v; do
      [ -f "_build/default/${v%.v}.vo" ] ||
        { echo "no _build/default/${v%.v}.vo: @theories/default compiled nothing for $v"; exit 1; }
    done &&
    echo "compiled: $(find _build/default/theories -name "*.vo" | wc -l) theory file(s)"' || {
    echo "::error::this change's theories/ does not compile against the model release.yaml and toolchain/checker.Dockerfile pin (the hashes are in the step above): it is written for another model, or theories/ builds nothing"
    echo "theories/ does not compile against the pinned model" >> "$GITHUB_STEP_SUMMARY"
    exit 1; }
echo "theories/ compiles against the pinned model"
echo "theories/ compiles against the pinned model" >> "$GITHUB_STEP_SUMMARY"
