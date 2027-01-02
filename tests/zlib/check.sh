#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Run from the repository root in the sysfail checker after the proof library build.
set -euo pipefail
build=$PWD/_build/default
target=projects/zlib/sysfail_fuzzer
lib=$target/proofs/lib
# The harness has its own model. Instantiate the test only in its proof
# library, leaving the repository's default test theory independent.
namespace=$(sed -n 's/^ *(name \([A-Za-z0-9_.]*\))$/\1/p' "$lib/dune")
theory=$(sed -n 's/^rocq: //p' "$target/harness.yaml")
[[ $theory =~ ^[a-zA-Z0-9_]+\.zlib\.sysfail_fuzzer$ ]]
[[ $namespace == "${theory%%.*}.Proofs.zlib.sysfail_fuzzer.lib" ]]
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
ulimit -s unlimited 2>/dev/null || true

python3 tests/zlib/check_contracts.py
python3 tests/zlib/shared.py
for example in Adler Compress Deflate; do
    sed "s/@LIBRARY@/$namespace/g" "tests/zlib/$example.v.tmpl" > "$work/$example.v"
done
mkdir "$work/replay"
cp "$lib/Model/spec/zmodel/ZChecksum.v" "$work/replay/"
cd "$work"
compile=(rocq compile -q -exclude-dir proofs
         -Q "$build/theories" "${theory%%.*}.Core"
         -Q "$build/$target" "$theory"
         -R "$build/$lib" "$namespace")
"${compile[@]}" -Q . "$namespace.Controls" Adler.v
"${compile[@]}" -Q . "$namespace.Controls" Compress.v
"${compile[@]}" -Q . "$namespace.Controls" Deflate.v
# Load one more dependency without changing the cached terms or their module path.
"${compile[@]}" -require "$namespace.Contracts.Adler.Spec" \
    -Q replay "$namespace.Model.spec.zmodel" replay/ZChecksum.v
