# The lps_pin job's step "on a checker repin, the image is pinned by the digest of one image manifest, not of an index
# or a list", in pr.yml and in release-check.yml, runs this file from the base's checkout (pr.yml's header says why).
# R3 of OSSV-135: the checker is pinned by the digest of one image manifest.  An image index (OCI) or a manifest
# list (Docker) names a child image manifest for each platform, so its digest can resolve to a different child
# image on each platform and pins no one image.  On a checker repin this step reads from the registry the raw
# manifest the digest names, the bytes that digest covers, and takes its kind from those bytes, never from a
# header: their own mediaType, or, where they have none, an index when they hold a manifests list (OCI allows an
# index with no mediaType) and one image when they hold a config and layers.  An index or a list is refused,
# and so is an answer of neither kind; one image manifest, OCI's or Docker's v2 (as ghcr.io served the fork
# checker 58cb12a9 and the stock checker dbe61061 on 2026-11-23), passes.  It runs after the sign-in to ghcr.io,
# which the registry's answer may need, and before every step that reads the image's labels or pulls it.  The
# project-models action holds each project checker image a change moves to the same rule, and
# test_workflow_verdicts.LpsPinTest holds both.
set -euo pipefail
case "$REPIN" in
  false)
    echo "images.checker is unchanged by this change: its manifest is read on a repin alone"
    exit 0 ;;
  true) ;;
  *) echo "::error::the plan answered checker_repin '$REPIN', neither true nor false"; exit 1 ;;
esac
raw=$(docker buildx imagetools inspect --raw "$IMAGE") || {
  echo "::error::the manifest of the checker image $IMAGE cannot be read"; exit 1; }
# One line: index, image or other, then the words that name its type.  jq reads every JSON value of the
# answer (--slurp), so that an answer of two is refused and never read as its first.
kind=$(jq -rs '
  if length != 1 then "other \(length) JSON values, not one"
  else .[0] |
    if type != "object" then "other a JSON \(type), not an object"
    elif has("mediaType") then
      if .mediaType == "application/vnd.oci.image.index.v1+json"
         or .mediaType == "application/vnd.docker.distribution.manifest.list.v2+json" then "index \(.mediaType)"
      elif .mediaType == "application/vnd.oci.image.manifest.v1+json"
           or .mediaType == "application/vnd.docker.distribution.manifest.v2+json" then "image \(.mediaType)"
      else "other mediaType \(.mediaType | tojson)" end
    elif has("manifests") then "index no mediaType, with a manifests list"
    elif (.config | type) == "object" and (.layers | type) == "array" then
      "image no mediaType, with a config and layers"
    else "other no mediaType, and neither a manifests list nor a config and layers" end
  end' <<< "$raw" 2> /dev/null) || kind="other not JSON"
what=${kind#* }
case "${kind%% *}" in
  image)
    echo "release.yaml's images.checker $IMAGE is one image manifest ($what)" | tee -a "$GITHUB_STEP_SUMMARY" ;;
  index)
    echo "::error::release.yaml's images.checker $IMAGE is an image index or a manifest list ($what), whose digest can resolve to a different child image on each platform: pin the digest of one image manifest in its place"
    echo "- the checker image's digest names an image index or a manifest list ($what), not one image manifest" >> "$GITHUB_STEP_SUMMARY"
    exit 1 ;;
  *)
    echo "::error::release.yaml's images.checker $IMAGE is neither an image index nor one image manifest ($what): pin the digest of one image manifest in its place"
    echo "- the checker image's digest names neither an image index nor one image manifest ($what)" >> "$GITHUB_STEP_SUMMARY"
    exit 1 ;;
esac
