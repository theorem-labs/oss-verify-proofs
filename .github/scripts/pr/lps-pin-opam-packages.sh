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
    echo "::error::toolchain/checker.Dockerfile's OPAM_PACKAGES names '$p', not NAME.VERSION"
    refused=1
  elif [ -z "${have[$name]+set}" ]; then
    echo "::error::the checker image $IMAGE holds no opam package $name, and toolchain/checker.Dockerfile pins $p"
    refused=1
  elif [ "${have[$name]}" != "$version" ]; then
    echo "::error::the checker image $IMAGE holds $name.${have[$name]}, and toolchain/checker.Dockerfile pins $p"
    refused=1
  else
    echo "$p: installed"
  fi
done
[ "$refused" = 0 ] || {
  echo "- the checker image's opam packages differ from toolchain/checker.Dockerfile's OPAM_PACKAGES" >> "$GITHUB_STEP_SUMMARY"
  exit 1; }
echo "the checker image holds each of the ${#pinned[@]} opam packages toolchain/checker.Dockerfile pins, at its version" |
  tee -a "$GITHUB_STEP_SUMMARY"
