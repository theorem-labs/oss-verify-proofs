#!/bin/bash
# tools/oft/templates/source-archive.sh: the source archive of an OSS Verify platform release, the one recipe of its
# bytes (spec R14 of Dispatch issue OSSV-838).  The internal platform-release.yml builds the archive with it (through
# tools/publish/release_attest.py's archive_of) and keeps the archive's SHA-256 beside the record on the internal
# release v<release>; it puts the archive on no release.  Public release.yml's job attest builds it again from the tag,
# with the copy of the tag's tree, and attests it only when its SHA-256 is the one that the internal workflow sends in
# the event attest-release.  So every option that changes a byte is here, once.
#
#   source-archive.sh REPO COMMIT RELEASE OUT
#
# OUT gets `git archive --format=tar --prefix=oss-verify-proofs-RELEASE/ COMMIT` of the git repository REPO, through
# `gzip -9 -n`.  COMMIT is the full id of a commit object of REPO (`git cat-file -t` says commit), and RELEASE is a
# release YYYY.M.N.  A tree's id, a tag object's id and an id that REPO lacks are refused before git archive runs:
# git archive takes a tree too and gives each of its files the time of the run, so the bytes would depend on the
# clock, and a tag object's id would give its commit's bytes.  The bytes depend on COMMIT and on the
# attributes that REPO itself gives (its config and its info/attributes, which git archive reads for export-ignore,
# export-subst and line ends).  Both callers run this in a fresh repository that sets neither: the internal workflow in
# the scratch repository of `release archive`, and public release.yml's job attest in a fresh bare repository that
# `git init --bare` makes ($RUNNER_TEMP/tag.git).  Git archive gives each file the committer time of COMMIT and writes
# COMMIT's id in the archive's pax header (`git get-tar-commit-id` reads it); tar.umask is 0022, core.autocrlf false
# and core.eol lf (git archive writes a text file as a checkout would, so these two could change its line ends), and
# git reads no system or global configuration.  Git reads no attributes file of the machine either: the global one
# ($XDG_CONFIG_HOME/git/attributes, else $HOME/.config/git/attributes), which git reads whatever GIT_CONFIG_GLOBAL
# says, is off (core.attributesFile=/dev/null), and so is the system one, /etc/gitattributes (GIT_ATTR_NOSYSTEM=1).
# gzip writes no name and no time, and GZIP, which would give it options, is unset.
#
# It is in templates/ and it is no template, for the reason that tools/oft/pack.py gives for its two data files there:
# keys.NOT_THE_CHECKER leaves every file of templates/ but the two dune templates out of keys.checker, so this file
# moves no unit's key, and the release cut carries it to public main.  oft generate never reads it
# (tools/publish/plan.py's NOT_RENDERING names it).
#
# Exit codes: 0 done; 2 an argument is malformed, COMMIT is no commit of REPO, or git archive or gzip failed.
set -euo pipefail
if [ "$#" != 4 ]; then
  echo "usage: source-archive.sh REPO COMMIT RELEASE OUT" >&2
  exit 2
fi
repo=$1 commit=$2 release=$3 out=$4
[[ "$commit" =~ ^[0-9a-f]{40}$ ]] || { echo "source-archive.sh: '$commit' is no full commit id" >&2; exit 2; }
[[ "$release" =~ ^[0-9]{4}\.([1-9]|1[0-2])\.(0|[1-9][0-9]*)$ ]] || {
  echo "source-archive.sh: '$release' is no release YYYY.M.N" >&2; exit 2; }
kind=$(GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null git -C "$repo" cat-file -t "$commit" 2>/dev/null) || kind=
[ "$kind" = commit ] || {
  echo "source-archive.sh: $commit names no commit in $repo (git cat-file -t: ${kind:-no such object})" >&2; exit 2; }
GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null GIT_ATTR_NOSYSTEM=1 git -C "$repo" -c core.attributesFile=/dev/null \
  -c tar.umask=0022 -c core.autocrlf=false -c core.eol=lf archive --format=tar --prefix="oss-verify-proofs-$release/" \
  "$commit" | env -u GZIP gzip -9 -n > "$out" || {
  echo "source-archive.sh: git archive of $commit in $repo, through gzip, failed" >&2; exit 2; }
