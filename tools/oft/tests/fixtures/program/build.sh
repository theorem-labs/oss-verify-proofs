#!/bin/sh
# Builds the toy whole program from a.c, b.c, c.c and start.S of the folder that holds this script, and writes into
# that folder lld's map (toy.map) and the bytes of the two ELF files as hex text (toy.unstripped.hex.txt,
# toy.stripped.hex.txt: lower-case, 32 hex digits a line; not .hex, which lint takes for a derived file, and not the
# ELF bytes, which lint.ELF_FIXTURES does not list).  README.md says why and what each output holds.  The objects,
# the archive and the ELF files are made in a new folder under $TMPDIR, which is removed at the end; the link runs
# inside it with relative paths, so the map names a.o and libtoy.a(c.o) and no path of the machine.
set -eu
here=$(cd -- "$(dirname -- "$0")" && pwd)
tmp=${TMPDIR:-/tmp}
export UV_CACHE_DIR="${UV_CACHE_DIR:-$tmp/uv-cache}"
export ZIG_GLOBAL_CACHE_DIR="${ZIG_GLOBAL_CACHE_DIR:-$tmp/zig-cache/global}"
export ZIG_LOCAL_CACHE_DIR="${ZIG_LOCAL_CACHE_DIR:-$tmp/zig-cache/local}"
Z='uvx --from ziglang==0.13.0.post1 python -m ziglang'
work=$(mktemp -d "$tmp/toy.XXXXXX")
trap 'rm -rf -- "$work"' EXIT
cp -- "$here/a.c" "$here/b.c" "$here/c.c" "$here/start.S" "$work/"
cd -- "$work"
for f in a.c b.c c.c start.S; do
    $Z cc -target riscv64-linux-musl -mcpu=baseline_rv64-c -mabi=lp64d -O2 -g0 -ffunction-sections \
        -fno-asynchronous-unwind-tables -c "$f" -o "${f%.*}.o"
done
$Z ar rcs libtoy.a c.o
$Z ld.lld -static --gc-sections -Map=toy.map start.o a.o b.o libtoy.a -o toy.unstripped
$Z ld.lld -static --gc-sections --strip-all start.o a.o b.o libtoy.a -o toy.stripped
hex() {
    od -An -v -tx1 "$1" | tr -d ' \n' | fold -w 32
    echo
}
hex toy.unstripped > "$here/toy.unstripped.hex.txt"
hex toy.stripped > "$here/toy.stripped.hex.txt"
cp -- toy.map "$here/toy.map"
