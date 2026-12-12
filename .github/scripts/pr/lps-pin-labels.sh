# The lps_pin job's step "on a checker repin, the image's rocq labels name the release the record names", in pr.yml
# and in release-check.yml, runs this file from the base's checkout (pr.yml's header says why).
# images.yml labels each build of the checker from Theorem's fork of Rocq with the fork release it was built from
# (oss-fuzz-theorems.rocq.repository, .tag and .commit, its build step's list of how the fork build differs), and
# release.yaml records that build beside the pin (images.checker_build, as images.yml's step "the record of the
# fork build" writes it).  On a checker repin this step holds the two to one release: each label is the
# record's rocq value of the same name.  With no record, the image carries none of the three labels: an image
# of the fork's Rocq is pinned with its record, or not at all, so no check reads the stock Rocq's packages and
# words for an image that holds the fork's.  The labels are read from the registry, as the job's runner label step
# reads its own, before the image is pulled.
set -euo pipefail
case "$REPIN" in
  false)
    echo "images.checker is unchanged by this change, and was held to its record when it was pinned: its labels are not read here"
    exit 0 ;;
  true) ;;
  *) echo "::error::the plan answered checker_repin '$REPIN', neither true nor false"; exit 1 ;;
esac
# the record's rocq.repository, rocq.tag and rocq.commit, each by the label images.yml gives it, as one JSON
# object; {} where release.yaml records no fork build
named=$(python -c 'import json, yaml
b = yaml.safe_load(open("release.yaml", encoding="utf-8"))["images"].get("checker_build")
print(json.dumps({} if b is None else {"oss-fuzz-theorems.rocq." + k: b["rocq"][k]
                                       for k in ("repository", "tag", "commit")}))') || {
  echo "::error::release.yaml's images.checker_build names no rocq.repository, rocq.tag and rocq.commit to read"
  exit 1; }
labels=$(docker buildx imagetools inspect "$IMAGE" --format '{{json .Image.Config.Labels}}') || {
  echo "::error::the labels of the checker image $IMAGE cannot be read"; exit 1; }
# an image with no labels at all answers null
jq -e 'type == "object" or type == "null"' <<< "$labels" > /dev/null 2>&1 || {
  echo "::error::the labels of the checker image $IMAGE are not one JSON object: '$labels'"; exit 1; }
refused=0
for k in repository tag commit; do
  label="oss-fuzz-theorems.rocq.$k"
  # each value as JSON, null where there is none, so that no text stands for a missing value
  has=$(jq -c --arg l "$label" '(. // {})[$l]' <<< "$labels")
  want=$(jq -c --arg l "$label" '.[$l]' <<< "$named")
  if [ "$has" = "$want" ]; then
    echo "$label: $has"
  elif [ "$want" = null ]; then
    echo "::error::the checker image $IMAGE carries the label $label $has, and release.yaml records no fork build (images.checker_build): an image of Theorem's fork of Rocq is pinned with its record"
    refused=1
  elif [ "$has" = null ]; then
    echo "::error::the checker image $IMAGE carries no label $label, and release.yaml's images.checker_build names rocq.$k $want"
    refused=1
  else
    echo "::error::the checker image $IMAGE carries the label $label $has, and release.yaml's images.checker_build names rocq.$k $want"
    refused=1
  fi
done
[ "$refused" = 0 ] || {
  echo "- the checker image's rocq labels differ from release.yaml's images.checker_build" >> "$GITHUB_STEP_SUMMARY"
  exit 1; }
if [ "$named" = "{}" ]; then
  echo "release.yaml records no fork build, and the checker image carries no oss-fuzz-theorems.rocq label" |
    tee -a "$GITHUB_STEP_SUMMARY"
else
  echo "the checker image's oss-fuzz-theorems.rocq labels name the fork release release.yaml's images.checker_build names" |
    tee -a "$GITHUB_STEP_SUMMARY"
fi
