# The lps_pin job's step "on a repin, the checker image holds each opam package toolchain/checker.Dockerfile pins, at
# its version", in pr.yml and in release-check.yml, runs this file from the base's checkout (pr.yml's header says why).
# On a repin, the image holds the opam packages this change's toolchain/checker.Dockerfile pins, each at its
# version: Rocq, its libraries and dune, as OPAM_PACKAGES lists them.  The image's own opam answers, run as the
# image's user, whose switch the build installed into, with no network.  The checker's attestation step and the
# rollback rule tie the image to the Dockerfile; this one reads what the image holds, so a list the build
# did not install as written, or an argument given to the build in its place, is named here package by package.
# A build from Theorem's fork of Rocq is given another list, by images.yml's rule (its step "the
# rocq-opam-released context of the fork build"): the default with rocq-runtime.9.2.0 and rocq-core.9.2.0 at the
# fork's opam version, and coq-core at it right after rocq-core.  Where release.yaml records such a build
# (images.checker_build), the image is held to the list the record names, build_args.OPAM_PACKAGES, and before
# the image is read that list is held to the Dockerfile's default by that rule at the record's
# rocq.opam_version: so a change to release.yaml alone cannot pin a package, or a version, toolchain/ does not
# name.
# That rule has three copies: this file, which the lps_pin jobs of pr.yml and of release-check.yml both run, the
# package step of tools/oft/ci/project-models/action.yml, which holds a project's checker to its own record, and
# tools/oft/lint.py fork_packages.  images.yml and each copy name 9.2.0, the stock Rocq of
# toolchain/checker.Dockerfile, so a change of that Rocq changes all four together.  The tests hold each copy to the
# real record (tools/oft/tests/fixtures/fork-build.json): test_workflow_verdicts.LpsPinTest holds this file (through
# pr.yml's step) and the action's step, and release-check.yml's lps_pin job equal to pr.yml's, and
# test_fork_pin.ForkPinLint holds fork_packages.
set -euo pipefail
case "$REPIN" in
  false)
    echo "images.checker is unchanged by this change, and was held to its build definition when it was pinned: its packages are not read here"
    exit 0 ;;
  true) ;;
  *) echo "::error::the plan answered checker_repin '$REPIN', neither true nor false"; exit 1 ;;
esac
# One ARG OPAM_PACKAGES with a value: a second would be the list a stage of the image build installs, and
# a check of the first would say nothing of it.
declared=$(grep -c '^ARG OPAM_PACKAGES=' toolchain/checker.Dockerfile || true)
[ "$declared" = 1 ] || {
  echo "::error::toolchain/checker.Dockerfile gives ARG OPAM_PACKAGES a value $declared time(s): the checker image pins one list of opam packages"
  exit 1; }
read -r -a pinned <<< "$(sed -n 's/^ARG OPAM_PACKAGES="\([^"]*\)"$/\1/p' toolchain/checker.Dockerfile)"
[ "${#pinned[@]}" -gt 0 ] || {
  echo "::error::toolchain/checker.Dockerfile's ARG OPAM_PACKAGES is not one quoted list of NAME.VERSION"; exit 1; }
by=toolchain/checker.Dockerfile list="toolchain/checker.Dockerfile's OPAM_PACKAGES"
# release.yaml's record of a fork build: its rocq.opam_version and build_args.OPAM_PACKAGES, a line each, or
# nothing where it records none
record=$(python -c 'import yaml
b = yaml.safe_load(open("release.yaml", encoding="utf-8"))["images"].get("checker_build")
if b is not None:
    v, p = b["rocq"]["opam_version"], b["build_args"]["OPAM_PACKAGES"]
    if not (isinstance(v, str) and isinstance(p, str) and v and p.strip()) or "\n" in v + p:
        raise SystemExit(1)
    print(v + "\n" + p)') || {
  echo "::error::release.yaml's images.checker_build names no rocq.opam_version and build_args.OPAM_PACKAGES, each one line of text"
  exit 1; }
if [ -n "$record" ]; then
  fork_version=${record%%$'\n'*}
  read -r -a recorded <<< "${record#*$'\n'}"
  # one opam version, which the rule puts in the names of three packages: a space in it would add a package
  [[ "$fork_version" =~ ^[0-9A-Za-z][0-9A-Za-z+._~-]*$ ]] || {
    echo "::error::release.yaml's images.checker_build names rocq.opam_version '$fork_version', not one opam version"
    exit 1; }
  # images.yml's rule, as that step applies it
  fork=() missing=() runtime=0 core=0
  for t in "${pinned[@]}"; do
    case $t in
      rocq-runtime.9.2.0) fork+=("rocq-runtime.$fork_version"); runtime=1 ;;
      rocq-core.9.2.0) fork+=("rocq-core.$fork_version" "coq-core.$fork_version"); core=1 ;;
      *) fork+=("$t") ;;
    esac
  done
  [ "$runtime" = 1 ] || missing+=(rocq-runtime.9.2.0)
  [ "$core" = 1 ] || missing+=(rocq-core.9.2.0)
  [ "${#missing[@]}" = 0 ] || {
    echo "::error::release.yaml records a fork build (images.checker_build), and toolchain/checker.Dockerfile's OPAM_PACKAGES lacks ${missing[*]}, which images.yml's rule replaces in a fork build: '${pinned[*]}'"
    exit 1; }
  [ "${recorded[*]}" = "${fork[*]}" ] || {
    echo "::error::release.yaml's images.checker_build.build_args.OPAM_PACKAGES is not toolchain/checker.Dockerfile's OPAM_PACKAGES by images.yml's rule at the record's rocq.opam_version $fork_version: the record lists '${recorded[*]}', and the rule gives '${fork[*]}'"
    echo "- release.yaml's images.checker_build.build_args.OPAM_PACKAGES is not toolchain/checker.Dockerfile's OPAM_PACKAGES by images.yml's rule" >> "$GITHUB_STEP_SUMMARY"
    exit 1; }
  echo "release.yaml records a fork build at opam version $fork_version, whose OPAM_PACKAGES are toolchain/checker.Dockerfile's by images.yml's rule"
  pinned=("${recorded[@]}")
  by="release.yaml's images.checker_build" list="release.yaml's images.checker_build.build_args.OPAM_PACKAGES"
fi
docker pull --quiet "$IMAGE"
installed=$(docker run --rm --network none "$IMAGE" opam list --installed --short --columns=package) || {
  echo "::error::opam cannot list the packages installed in the checker image $IMAGE"; exit 1; }
# `--short` prints no header, and `--columns=package` one NAME.VERSION per line, with no padding: opam pads
# every column but the last, and cuts a line only at a terminal's width, which this output is not (ocaml/opam
# 2.6.1 and 2.1.0, src/client/opamListCommand.ml's Package column and display, src/core/opamStd.ml's
# align_table and terminal_columns).  An opam package's name is letters, digits, '-', '_' and '+' (the opam
# manual), so NAME.VERSION splits at its first '.'.
declare -A have=()
while read -r line; do
  if [ -n "$line" ]; then have["${line%%.*}"]=${line#*.}; fi
done <<< "$installed"
refused=0
for p in "${pinned[@]}"; do
  name=${p%%.*} version=${p#*.}
  if [ "$name" = "$p" ] || [ -z "$name" ] || [ -z "$version" ]; then
    echo "::error::$list names '$p', not NAME.VERSION"
    refused=1
  elif [ -z "${have[$name]+set}" ]; then
    echo "::error::the checker image $IMAGE holds no opam package $name, and $by pins $p"
    refused=1
  elif [ "${have[$name]}" != "$version" ]; then
    echo "::error::the checker image $IMAGE holds $name.${have[$name]}, and $by pins $p"
    refused=1
  else
    echo "$p: installed"
  fi
done
[ "$refused" = 0 ] || {
  echo "- the checker image's opam packages differ from $list" >> "$GITHUB_STEP_SUMMARY"
  exit 1; }
echo "the checker image holds each of the ${#pinned[@]} opam packages $by pins, at its version" |
  tee -a "$GITHUB_STEP_SUMMARY"
