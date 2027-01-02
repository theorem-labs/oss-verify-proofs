# How the binaries of `leptonica/pix_orient_fuzzer` were built

Generated from `PROVENANCE.yaml` beside this file. The build files are in `recipe/` (`recipe/MANIFEST.tsv` lists them) and the licence texts in `LICENSES/`.

| | |
|---|---|
| Upstream | https://github.com/DanBloomberg/leptonica at `10bdea2f19240ffe8c931701b0b7340f41c6b256` |
| OSS-Fuzz project | https://github.com/google/oss-fuzz `projects/leptonica` at `bd2ce21991a9` |
| Entry point | `LLVMFuzzerTestOneInput` |
| Harness | `source/pix_orient_fuzzer.cc` from https://github.com/DanBloomberg/leptonica `prog/fuzzing/pix_orient_fuzzer.cc` at `10bdea2f1924`; unmodified; licence BSD-2-Clause |
| Recipe | `recipe.tar.zst` of release `v2026.10.0-src` (sha256 `0339bf3221b15cd39513d46abe99062bac9cce874ed7ba5947753f75b6219ae5`), target `leptonica-pix_orient_fuzzer` |
| Build system | cmake |
| Patches to the library | none |
| Compiler | clang 20.1.8 |
| Builder image | `ghcr.io/theorem-labs/oss-fuzz-theorems-toolchain@sha256:6a6b4816865c7ec61801ae0fcab6d9c81a599ffcb20616576a9c668abd8b0a7b` |
| Static AddressSanitizer | https://github.com/theorem-labs/static-asan at `b05061352064fa2be1813ac5429149f3de5f057d` (the published source of the compiler image's static AddressSanitizer: its toolchain/ and patches/ are those the image was built from, with comments and patch descriptions edited for publication (toolchain-src.tar.zst holds this commit). Building it gives the image's libclang_rt.builtins.a and musl libc.a byte for byte; its libclang_rt.asan.a and asan_cxx.a differ from the image's only in DWARF line tables, which --strip-all removes from the binaries) |
| Source code | not required by the licences; the upstream source is `leptonica-src.tar.zst` of release `v2026.10.0-src` |

## Binaries

| build | file | bytes | sha256 |
|---|---|---|---|
| plain | `pix_orient_fuzzer.plain` | 1052480 | `239201d11211e77a1c1c4a7324c0121efb4b2e49501e5fb7c21bdd6bc2387a4d` |
| asan | `pix_orient_fuzzer.asan` | 2204424 | `18309fc49abe24b466feddca7b0725843c31a728f4fd09be474777fb67dd6e7b` |
| ubsan | `pix_orient_fuzzer.ubsan` | 1135608 | `6528f6046ffc1b6458d79415605ae13fb5dd6f9578d836c9a3d30a2bea549687` |
| asan-ubsan | `pix_orient_fuzzer.asan-ubsan` | 2288264 | `a83a50870929be1b351cce0fa658e12c1442d0c9513c27fc6fee611260ca25c7` |

## Licences

| component | licence | texts |
|---|---|---|
| Leptonica | BSD-2-Clause AND Leptonica | LICENSES/leptonica-license.txt, LICENSES/leptonica-encoding-Leptonica-notice.txt, LICENSES/leptonica-pngio-Milner-notice.txt |
| Paul Heckbert's seed fill (Graphics Gems, 1990), in Leptonica src/conncomp.c | Graphics-Gems | LICENSES/leptonica-conncomp-Graphics-Gems-notice.txt |
| libpng 1.6.44 (builder image sysroot, libpng16.a) | libpng-2.0 AND libpng-1.6.35 | LICENSES/libpng-LICENSE |
| LibTIFF 4.7.2 (builder image sysroot, libtiff.a) | libtiff AND BSD-4.3TAHOE AND MIT | LICENSES/libtiff-LICENSE.md, LICENSES/libtiff-file-headers-notice.txt |
| libjpeg-turbo 3.0.4 (builder image sysroot, libturbojpeg.a) | IJG | LICENSES/libjpeg-turbo-README.ijg, LICENSES/libjpeg-turbo-LICENSE.md |
| zlib 1.3.1 (builder image sysroot, libz.a) | Zlib | LICENSES/zlib-LICENSE |
| musl libc (static) | MIT | LICENSES/musl-COPYRIGHT |
| LLVM runtimes: compiler-rt builtins; in ASan builds the sanitizer runtime and libunwind; libc++/libc++abi in C++ programs | Apache-2.0 WITH LLVM-exception | LICENSES/llvm-compiler-rt-LICENSE.TXT, LICENSES/llvm-libunwind-LICENSE.TXT, LICENSES/llvm-libcxx-LICENSE.TXT, LICENSES/llvm-libcxxabi-LICENSE.TXT |
| static-asan patches compiled into the ASan runtime and musl | MIT | LICENSES/static-asan-LICENSE |
| Theorem Labs file-input driver and build recipe (recipe/src/, recipe/targets/*/plugin.c) | MIT | LICENSES/oss-fuzz-theorems-LICENSE |

## Rebuild

- rebuilt from this recipe and the source assets on a separate machine: plain identical, asan identical, ubsan identical, asan-ubsan identical

## The proofs' licence

The proof files of this entry point were made from final-anthropic-opensource-formal-verification-proofs-package-2026-10-21 (sha256 4c6c152f61ce538e439b9d2adef439f4dbe1a2d446767d84ac7c3946d7c6687a), libraries/leptonica/proofs/submission-10, libraries/openssl-b/proofs/submission-2, libraries/leptonica/proofs/submission-1, libraries/openssl-b/proofs/submission-1 and libraries/leptonica/proofs/submission-9 and are under Apache-2.0 OR MIT, at the recipient's option: the licence texts and the notice are `LICENSES/anthropic-proofs-LICENSE`, `LICENSES/anthropic-proofs-LICENSE-MIT` and `LICENSES/anthropic-proofs-NOTICE` in the repository's top directory; each changed file carries one line under its licence header saying so. The proofs of ubsan_agrees were written in this repository: the package has no complete proof of them.

Where the library comes from:

- `lib/K5/AS/AsanCheckSplit.v`: `lib/asan_agrees_alloc_forced_only/AS/AsanCheckSplit.v` of `zlib/example_large_fuzzer` (`projects/zlib/example_large_fuzzer/proofs/`), with the module names changed, with `check` without its CONFIG_RSEQ argument, and with `leaf_ok_fast`, the leaf test on `check_fast2`, added.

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
recipe/targets/leptonica-pix_orient_fuzzer/pin:41: LIB_CFLAGS=""
```

