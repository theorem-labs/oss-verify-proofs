#!/bin/bash
# tools/oft/ci/model-cut.sh line|paths COMMIT DIR: the model at COMMIT, fetched one commit deep from its public
# repository, cut to the files a checker image is built from and held to the hash that image pins over them, before
# anything reads the cut (OSSV-769).  images.yml's line_model step builds a checker from the cut in DIR; weekly.yml's
# determinism job runs the model's tools/elf_snapshot.py from it.
#
#   line   the cut of COMMIT's line of tools/oft/model.yaml (model.required_cut), held to that line's sha256: a model a
#          project or a harness names, or images.yml's model input.  COMMIT must be the commit of a line whose cut is
#          pathspecs (`paths:`, or a file `cut:` names), not package/, which no checker image is built from.
#   paths  the cut toolchain/lps-core.paths names (model.cut_pathspecs), held to toolchain/checker.Dockerfile's one
#          LPS_TREE_SHA256 (model.pin): release.yaml's model.
#
# The hash is toolchain/checker.Dockerfile's own: sha256sum of each regular file of the cut, by its path in C order,
# then the sha256 of those lines.  Only a cut that hashes to what is wanted is moved to DIR, and that sha256 written
# to DIR.sha256; any other answer fails with an ::error:: line and leaves no DIR.  DIR must not be there yet; the
# fetch (DIR.git), the wanted sha256 and pathspecs (DIR.cut) and the cut before its check (DIR.new) are made beside
# it.  Run it from the root of a checkout, whose tools/oft (PYTHONPATH=tools), tools/oft/model.yaml and toolchain/
# it reads.  images.yml's step "the record of the fork build" reads DIR.cut on a line's leg (its first line the sha256,
# then one pathspec a line), so that file's form is part of what this script gives its callers.
set -euo pipefail

[ $# = 3 ] || { echo "::error::usage: tools/oft/ci/model-cut.sh line|paths COMMIT DIR"; exit 2; }
by=$1 commit=$2 dir=$3
case $by in
  line) held="the sha256 of its line of tools/oft/model.yaml" ;;
  paths) held="toolchain/checker.Dockerfile's LPS_TREE_SHA256" ;;
  *) echo "::error::model-cut.sh cuts a model by its line or by toolchain/lps-core.paths, not by '$by'"; exit 2 ;;
esac
[[ "$commit" =~ ^[0-9a-f]{40}$ ]] || { echo "::error::model-cut.sh: the model commit is '$commit'"; exit 2; }
[ ! -e "$dir" ] || { echo "::error::model-cut.sh: $dir is there already"; exit 2; }

git init -q "$dir.git"
git -C "$dir.git" fetch -q --depth=1 https://github.com/theorem-labs/rocq-linux-process-semantics "$commit"
PYTHONPATH=tools python - "$by" "$dir.git" "$commit" "$dir.cut" <<'PY'
import re
import sys

from oft import model

by, git_dir, commit, out = sys.argv[1:]
if by == "line":
    line, paths, sha256 = model.required_cut(git_dir, commit, ".")
    if line is None or line["commit"] != commit:
        print("::error::no line of tools/oft/model.yaml has the commit %s: a model other than release.yaml's is cut "
              "by its own line alone" % commit)
        sys.exit(1)
    if paths is None:
        print("::error::the line of tools/oft/model.yaml for %s cuts package/, which no checker image is built from"
              % commit)
        sys.exit(1)
    print("the line of tools/oft/model.yaml for %s: %s, sha256 %s" % (commit, model.cut_name(line), sha256))
else:
    with open("toolchain/checker.Dockerfile", encoding="utf-8") as f:
        sha256 = model.pin(f.read())
    if sha256 is None or not re.fullmatch(r"[0-9a-f]{64}", sha256):
        print("::error::toolchain/checker.Dockerfile does not pin one LPS_TREE_SHA256 of 64 hexadecimal characters")
        sys.exit(1)
    paths = model.cut_pathspecs({"cut": "toolchain/lps-core.paths"}, ".")
    print("toolchain/lps-core.paths, held to toolchain/checker.Dockerfile's LPS_TREE_SHA256 %s" % sha256)
# the sha256 the cut must hash to, then its pathspecs, a line each
with open(out, "w", encoding="utf-8") as f:
    f.write("".join(s + "\n" for s in [sha256] + paths))
PY

want=$(sed -n 1p "$dir.cut")
mapfile -t paths < <(sed 1d "$dir.cut")
mkdir "$dir.new"
git -C "$dir.git" archive "$commit" -- "${paths[@]}" | tar -x -C "$dir.new"
got=$(cd "$dir.new" &&
  find . -type f -printf '%P\n' | LC_ALL=C sort | xargs -d '\n' -r sha256sum | sha256sum | cut -c1-64)
echo "model $commit, cut to $(find "$dir.new" -type f | wc -l) files: sha256 $got"
[ "$got" = "$want" ] ||
  { echo "::error::the model $commit's cut hashes to $got, not to the $want the checker image pins ($held)"; exit 1; }
mv -- "$dir.new" "$dir"
echo "$got" > "$dir.sha256"
