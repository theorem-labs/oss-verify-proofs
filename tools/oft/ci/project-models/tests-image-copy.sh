#!/bin/bash
# tools/oft/ci/project-models/tests-image-copy.sh prepare DIR | copy IMAGE REPOSITORY TAG | read DIGEST REPOSITORY: the
# copy of OSS Verify's test image in Artifact Registry, which the build service's router reads
# (.github/workflows/images.yml's header says why).  images.yml's push job copies each test image it pushes, its copy
# job the digest that -f copy_digest names, and verify-pins reads the copy of the digest tests_image pins.
#
#   prepare  crane CRANE_VERSION in DIR, from its release archive, which must have the sha256 CRANE_SHA256 before
#            anything of it is extracted.
#   copy     IMAGE, a name and @sha256:<64 hex digits>, copied as it is (no platform is chosen, so an index keeps its
#            digest) to REPOSITORY:TAG, a tag no image has there yet (crane copy --no-clobber: no tag is ever moved).
#            Then TAG is read back and must name IMAGE's digest, and the copy is read by its digest, as `read` reads it.
#   read     REPOSITORY@DIGEST must be there and answer DIGEST.
#
# REPOSITORY is a registry's host and a path, with no tag or digest.  crane signs in with docker's credentials, so the
# caller signs in to the registries of IMAGE and REPOSITORY first.  Each verdict is one line; each failure is one
# ::error:: line and exit 1, and a wrong call exit 2.  It sits in the project-models action's folder because
# keys.NOT_THE_CHECKER leaves that folder out whole: no check opens it, and a change to it moves no unit's key.
set -euo pipefail

# A check reads these three as top-level assignments and holds the row crane of buck2/python/outside.bzl, the copy that
# the tests run, equal to them.
CRANE_VERSION=0.22.1
CRANE_SHA256=0ab7a1d6932a213aed964ce97666c3077fe691c8606413674a8b3e0b9ec4cda0
CRANE_URL=https://github.com/google/go-containerregistry/releases/download/v$CRANE_VERSION/go-containerregistry_Linux_x86_64.tar.gz

usage() {
  echo "::error::usage: tests-image-copy.sh prepare DIR | copy IMAGE REPOSITORY TAG | read DIGEST REPOSITORY"
  exit 2
}

check_repository() {
  [[ "$1" =~ ^[a-z0-9.-]+(:[0-9]+)?(/[a-z0-9]+([._-][a-z0-9]+)*)+$ ]] || {
    echo "::error::'$1' is no repository of a registry: a host and a path, with no tag or digest"
    exit 2
  }
}

# crane digest of a reference by digest refuses an answer of another digest itself; the comparison holds a crane that
# would not
read_copy() {
  local digest=$1 repository=$2 got
  got=$(crane digest "$repository@$digest") ||
    { echo "::error::$repository holds no copy of $digest that crane can read: its error is above"; exit 1; }
  [ "$got" = "$digest" ] || { echo "::error::$repository@$digest answers the digest $got, not $digest"; exit 1; }
  echo "$repository@$digest: the copy, read by its digest"
}

[ $# -ge 1 ] || usage
case $1 in
  prepare)
    [ $# = 2 ] || usage
    dir=$2
    mkdir -p "$dir"
    archive="$dir/go-containerregistry_Linux_x86_64.tar.gz"
    curl --fail --silent --show-error --location --retry 3 --output "$archive" "$CRANE_URL"
    got=$(sha256sum < "$archive" | cut -d' ' -f1)
    [ "$got" = "$CRANE_SHA256" ] ||
      { echo "::error::the crane $CRANE_VERSION archive's sha256 is $got, not $CRANE_SHA256"; exit 1; }
    tar --extract --gzip --file "$archive" --directory "$dir" crane
    rm -- "$archive"
    echo "crane $("$dir/crane" version) in $dir, from its release archive, sha256 $got"
    ;;
  copy)
    [ $# = 4 ] || usage
    image=$2 repository=$3 tag=$4
    [[ "$image" =~ ^[^@[:space:]]+@(sha256:[0-9a-f]{64})$ ]] ||
      { echo "::error::'$image' is no image by its digest, <name>@sha256:<64 hex digits>"; exit 2; }
    digest=${BASH_REMATCH[1]}
    check_repository "$repository"
    [[ "$tag" =~ ^[A-Za-z0-9_][A-Za-z0-9._-]{0,127}$ ]] || { echo "::error::'$tag' is no tag"; exit 2; }
    crane copy --no-clobber "$image" "$repository:$tag" ||
      { echo "::error::crane copy of $image to $repository:$tag failed: its error is above"; exit 1; }
    got=$(crane digest "$repository:$tag") ||
      { echo "::error::the copy $repository:$tag cannot be read back: crane's error is above"; exit 1; }
    [ "$got" = "$digest" ] ||
      { echo "::error::the copy $repository:$tag has the digest $got, not $digest, the digest of $image"; exit 1; }
    echo "$image copied to $repository:$tag, which names its digest"
    read_copy "$digest" "$repository"
    ;;
  read)
    [ $# = 3 ] || usage
    digest=$2 repository=$3
    [[ "$digest" =~ ^sha256:[0-9a-f]{64}$ ]] || { echo "::error::'$digest' is no digest, sha256:<64 hex digits>"; exit 2; }
    check_repository "$repository"
    read_copy "$digest" "$repository"
    ;;
  *) usage ;;
esac
