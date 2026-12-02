#!/bin/bash
# Compile the split controls at the path-walk model, using the same wrapper,
# assumptions allowlist and mutation checks as the release-model controls.
set -euo pipefail
ulimit -s unlimited
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
mkdir -p "$work/tests/toy/ebreak" "$work/toolchain" "$work/theories"
cp dune-project "$work/"
cp theories/{dune,Images.v,Shapes.v} "$work/theories/"
cp toolchain/allowed-axioms.txt "$work/toolchain/"
cp tests/{dune,check.sh,mutate.py} "$work/tests/"
cp -r tests/scripted/{toy,proofs} "$work/tests/"
cp tests/toy/ebreak/Images.v "$work/tests/toy/ebreak/"
export PYTHONPATH="$PWD/tools${PYTHONPATH:+:$PYTHONPATH}"
cd "$work"
dune build --root . @theories/default @tests/default
./tests/check.sh --scripted
