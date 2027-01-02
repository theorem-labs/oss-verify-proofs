# How the binaries of `libtasn1/asn1_get_length_ber_fuzzer` were built

Generated from `PROVENANCE.yaml` beside this file. The build files are in `recipe/` (`recipe/MANIFEST.tsv` lists them) and the licence texts in `LICENSES/`.

| | |
|---|---|
| Upstream | https://gitlab.com/gnutls/libtasn1 at `2b2065b2383aebe138c7d0f7b5646369e5f56ec3` |
| OSS-Fuzz project | https://github.com/google/oss-fuzz `projects/libtasn1` at `bd2ce21991a9` |
| Entry point | `LLVMFuzzerTestOneInput` |
| Harness | `source/asn1_get_length_ber_fuzzer.c` from https://gitlab.com/gnutls/libtasn1 `fuzz/asn1_get_length_ber_fuzzer.c` at `2b2065b2383a`; unmodified; licence LGPL-3.0-or-later |
| Recipe | `recipe.tar.zst` of release `v2026.10.0-src` (sha256 `0339bf3221b15cd39513d46abe99062bac9cce874ed7ba5947753f75b6219ae5`), target `libtasn1-asn1_get_length_ber_fuzzer` |
| Build system | autotools |
| Patches to the library | none |
| Compiler | clang 20.1.8 |
| Builder image | `ghcr.io/theorem-labs/oss-fuzz-theorems-toolchain@sha256:6a6b4816865c7ec61801ae0fcab6d9c81a599ffcb20616576a9c668abd8b0a7b` |
| Static AddressSanitizer | https://github.com/theorem-labs/static-asan at `b05061352064fa2be1813ac5429149f3de5f057d` (the published source of the compiler image's static AddressSanitizer: its toolchain/ and patches/ are those the image was built from, with comments and patch descriptions edited for publication (toolchain-src.tar.zst holds this commit). Building it gives the image's libclang_rt.builtins.a and musl libc.a byte for byte; its libclang_rt.asan.a and asan_cxx.a differ from the image's only in DWARF line tables, which --strip-all removes from the binaries) |
| Source code | https://github.com/theorem-labs/oss-verify-proofs/releases/tag/v2026.10.0-src: `libtasn1-src.tar.zst`, `libtasn1-src.MANIFEST.tsv`; https://github.com/theorem-labs/oss-verify-proofs/releases/tag/v2026.10.0-src: `recipe.tar.zst` |

## Binaries

| build | file | bytes | sha256 |
|---|---|---|---|
| plain | `asn1_get_length_ber_fuzzer.plain` | 43168 | `2e052bd024e19cb2dd60b382775b6a5b1d5bf9cefad5b4004c8d1bf7bbc938f5` |
| asan | `asn1_get_length_ber_fuzzer.asan` | 557736 | `8b264a95b67b15a1ba29e20c3cf909d84985c0ca4c02506bc9924e60fc0a20b7` |
| ubsan | `asn1_get_length_ber_fuzzer.ubsan` | 43496 | `56da392fb98bdd97dcc86884a5ed65ac362e420b5dc5e8a8fdd6aff63b21991c` |
| asan-ubsan | `asn1_get_length_ber_fuzzer.asan-ubsan` | 558056 | `37be8022a90bbd491801242c3c3df552ba9c21afb6d99041cd96af97dd815bad` |

## Licences

| component | licence | texts |
|---|---|---|
| libtasn1 library (lib/) | LGPL-2.1-or-later | LICENSES/libtasn1-COPYING.LESSERv2 |
| libtasn1 fuzz harness (fuzz/asn1_get_length_ber_fuzzer.c) | LGPL-3.0-or-later | LICENSES/libtasn1-COPYING, LICENSES/gnulib-COPYING.LESSERv3 |
| gnulib modules in lib/gl | LGPL-2.1-or-later | LICENSES/libtasn1-COPYING.LESSERv2 |
| musl libc (static) | MIT | LICENSES/musl-COPYRIGHT |
| LLVM runtimes: compiler-rt builtins; in ASan builds the sanitizer runtime and libunwind | Apache-2.0 WITH LLVM-exception | LICENSES/llvm-compiler-rt-LICENSE.TXT, LICENSES/llvm-libunwind-LICENSE.TXT |
| static-asan patches compiled into the ASan runtime and musl | MIT | LICENSES/static-asan-LICENSE |
| Theorem Labs file-input driver and build recipe (recipe/src/, recipe/targets/*/plugin.c) | MIT | LICENSES/oss-fuzz-theorems-LICENSE |

## Rebuild

- the four binaries are the ones release v2026.10.0 published, as projects/libtasn1/asn1_get_length_ber_fuzzer/harness.yaml pins them by sha256 and bytes, and this record's binaries block repeats those pins; this record was written without a rebuild of them

## The proofs' licence

The proof files of this entry point were contributed by KAI-YUE in https://github.com/theorem-labs/oss-verify-proofs/pull/77 (head d25c00ab8a93e19df73e6af368a34e8a20ca59c2). Most of its Rocq files are copies of files of two other fuzz targets of this repository, libtasn1/asn1_get_length_der_fuzzer and cgif/cgif_rgb_fuzzer, and the pull request's section on where the files come from gives the mapping, which proofs.sources below repeats. Most of the files of libtasn1/asn1_get_length_der_fuzzer come in turn from cgif/cgif_rgb_fuzzer and cjson/cjson_read_fuzzer, and through them from final-anthropic-opensource-formal-verification-proofs-package-2026-10-21 (sha256 4c6c152f61ce538e439b9d2adef439f4dbe1a2d446767d84ac7c3946d7c6687a), which the build records of those fuzz targets name as where their own Anthropic-headered files came from. Each Rocq file that carries Anthropic's copyright line and the tag Apache-2.0 OR MIT carries a `Modified by KAI-YUE, 2026-12` line as well.

Where the library comes from:

- `lib/C/<name>.v` (252 files): `projects/libtasn1/asn1_get_length_der_fuzzer/proofs/lib/C/<name>.v`. When this record was written (2027-01-02), 227 of them differed from it in module names only, 2 (YK0a.v and YL06.v) also in a comment, and 23 also in numbers, which are this binary's addresses and sizes, 2 of these (YH07.v and YO07.v) in comments too, each one's Modified by line saying which.
- `lib/J/<path>.v` (29 files): `projects/libtasn1/asn1_get_length_der_fuzzer/proofs/lib/J/<path>.v`, changed in module names only.
- lib/B/RegsExt.v, lib/B/Runs.v and lib/B/TopP.v: the files of the same names in projects/libtasn1/asn1_get_length_der_fuzzer/proofs/lib/B/, the first unchanged and the others changed in module names only.
- lib/B/LibP.v: projects/libtasn1/asn1_get_length_der_fuzzer/proofs/lib/B/LibP.v, with this binary's addresses, lib/H/BerPlain.v in place of GldUbsan.v, and 160 bytes of stack for the harness instead of 16.
- lib/B/HaltsSafe.v, lib/B/HaltsDriver.v and lib/B/HaltsTops.v: YN01.v, DriverClosedHalts.v and HaltsPlainFO.v, in this order, of projects/cgif/cgif_rgb_fuzzer/proofs/lib/ at theorem-labs/oss-verify-proofs@a8cc535bbc1c. The first two are changed in module names only. In the third the halting theorem is proved over lib/B/TopP.v, with RomStable.run_init and then HaltsFO.fo_exits_must_exit.
- lib/H/LenPlain.v: projects/libtasn1/asn1_get_length_der_fuzzer/proofs/lib/H/GldPlainProof.v and parts of GldProof.v beside it, with this binary's addresses and a bound on the length that asn1_get_length_der returns.
- lib/H/BerTag.v, lib/H/BerLoop.v, lib/H/BerHarness.v, lib/H/BerTop.v and lib/H/BerPlain.v: written for this fuzz target, with the tactic setup, two lemmas and the statement of the harness's contract from GldHarness.v and GldUbsan.v of projects/libtasn1/asn1_get_length_der_fuzzer/proofs/lib/H/.
- plain_halts/Proof.v: written for this fuzz target.

Their licence: Apache-2.0 OR MIT for the files that carry Anthropic's copyright line and that tag. MIT, this repository's licence (LICENSE), for those tagged MIT, lib/C/RomBase.v, lib/C/RomStable.v and lib/C/RomWritev.v. Of the files with no licence lines, lib/B/HaltsTops.v is cgif_rgb_fuzzer's HaltsPlainFO.v, which carries none either; that file was written in this repository, so both are MIT, this repository's LICENSE; lib/H/BerTag.v and lib/H/LenPlain.v restate instruction words of the program and so begin with the one-line comment of that kind and carry no licence lines of their own (requirement 7, case 1); the others (lib/B/RegsExt.v, lib/B/Runs.v, lib/H/BerLoop.v, lib/H/BerHarness.v, lib/H/BerTop.v, lib/H/BerPlain.v and plain_halts/Proof.v) were written by the contributors, under MIT, this repository's licence (LICENSE).

Apache-2.0 OR MIT is at the recipient's option: the licence texts and the notice are `LICENSES/anthropic-proofs-LICENSE`, `LICENSES/anthropic-proofs-LICENSE-MIT` and `LICENSES/anthropic-proofs-NOTICE` in the repository's top directory; each changed file that has licence lines carries one line under them saying so, and so do the files of lib/H/; lib/B/Runs.v and lib/B/HaltsTops.v, which have no licence lines, carry no such line, and what was changed in them is in proofs.sources above.

## Compiler and linker flags

As written in the recipe; a library's own build system adds its flags after these (e.g. CMake Release appends -O3 -DNDEBUG), see the pin and recipes.sh.

```
recipe/tools/build-body.sh:58: OFT_NO_BUILTIN_ALLOC="-fno-builtin-malloc -fno-builtin-calloc -fno-builtin-realloc -fno-builtin-reallocarray -fno-builtin-free -fno-builtin-aligned_alloc -fno-builtin-posix_memalign -fno-builtin-memalign -fno-builtin-valloc -fno-builtin-strdup -fno-builtin-strndup"
recipe/tools/build-body.sh:59: BASE_CFLAGS="-march=rv64g -mabi=lp64d -Os -g -ffunction-sections -fdata-sections -fno-stack-protector -fno-plt -Wdate-time $OFT_NO_BUILTIN_ALLOC"
recipe/tools/build-body.sh:65: SAN=""
recipe/tools/build-body.sh:560: SAN="-fsanitize=address"
recipe/tools/build-body.sh:577: SAN="-fsanitize=address -fsanitize=undefined -fno-sanitize-recover=all -fsanitize-trap=all -fno-sanitize=function"
recipe/tools/build-body.sh:586: SAN="-fsanitize=undefined -fno-sanitize-recover=all -fsanitize-trap=all -fno-sanitize=function"
recipe/tools/build-body.sh:590: SAN=""
recipe/tools/build-body.sh:618: CFLAGS="$BASE_CFLAGS $SAN -fmacro-prefix-map=$LIBROOT/=/work/build/lib/FLAVOUR/"
recipe/tools/build-body.sh:431: 'clang --config=/opt/asan-static/musl.cfg'
recipe/tools/build-body.sh:441: 'clang++ --config=/opt/asan-static/musl.cfg -stdlib=libc++'
recipe/tools/build-body.sh:478: SEALED_CFG=/opt/asan-static/asan-musl-sealed.cfg
recipe/tools/build-body.sh:1019: SILENT_LD=""
recipe/tools/build-body.sh:1021: SILENT_LD="-Wl,--defsym=__sanitizer_silent_reports=1"
recipe/tools/build-body.sh:1027: SILENT_LD=""
recipe/tools/build-body.sh:1049: "$CC" $BASE_CFLAGS -static -no-pie -Wl,--gc-sections ${OFT_STRIP--Wl,--strip-all} \
recipe/tools/build-body.sh:1054: "$CC" $BASE_CFLAGS -static -no-pie -Wl,--gc-sections ${OFT_STRIP--Wl,--strip-all} \
recipe/targets/libtasn1-asn1_get_length_ber_fuzzer/pin:40: LIB_CFLAGS=""
```
