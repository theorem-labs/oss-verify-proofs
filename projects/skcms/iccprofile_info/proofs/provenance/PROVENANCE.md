# How the binaries of `skcms/iccprofile_info` were built

Generated from `PROVENANCE.yaml` beside this file. The build files are in `recipe/` (`recipe/MANIFEST.tsv` lists them) and the licence texts in `LICENSES/`.

| | |
|---|---|
| Upstream | https://skia.googlesource.com/skcms at `9c10699e8884c14c3161b7afc5996d29b6cb7845` |
| OSS-Fuzz project | https://github.com/google/oss-fuzz `projects/skcms` at `bd2ce21991a9` |
| Entry point | `LLVMFuzzerTestOneInput` |
| Harness | `source/fuzz_iccprofile_info.c` from https://skia.googlesource.com/skcms `fuzz/fuzz_iccprofile_info.c` at `9c10699e8884`; unmodified; licence BSD-3-Clause |
| Recipe | `recipe.tar.zst` of release `v2026.10.0-src` (sha256 `0339bf3221b15cd39513d46abe99062bac9cce874ed7ba5947753f75b6219ae5`), target `skcms-fuzz_iccprofile_info` |
| Build system | custom |
| Patches to the library | `0001-fuzz-transform-assertion-abort.patch` (harness reporting) |
| Compiler | clang 20.1.8 |
| Builder image | `ghcr.io/theorem-labs/oss-fuzz-theorems-toolchain@sha256:6a6b4816865c7ec61801ae0fcab6d9c81a599ffcb20616576a9c668abd8b0a7b` |
| Static AddressSanitizer | https://github.com/theorem-labs/static-asan at `b05061352064fa2be1813ac5429149f3de5f057d` (the published source of the compiler image's static AddressSanitizer: its toolchain/ and patches/ are those the image was built from, with comments and patch descriptions edited for publication (toolchain-src.tar.zst holds this commit). Building it gives the image's libclang_rt.builtins.a and musl libc.a byte for byte; its libclang_rt.asan.a and asan_cxx.a differ from the image's only in DWARF line tables, which --strip-all removes from the binaries) |
| Source code | not required by the licences; the upstream source is `skcms-src.tar.zst` of release `v2026.10.0-src` |

## Binaries

| build | file | bytes | sha256 |
|---|---|---|---|
| plain | `iccprofile_info.plain` | 56760 | `68dd555c4966a2ecef562f3339a37a451eb20662d15e8be315b1235820760ecf` |
| asan | `iccprofile_info.asan` | 592632 | `2ae34987a7e4e95f3fd54449ec8ec36059946efaeeb38aa2b2b3cecd559c8f57` |
| ubsan | `iccprofile_info.ubsan` | 59568 | `2967ca23beb718512cae493466379b5e32339124f3fadf1ae75a427338b9bc52` |
| asan-ubsan | `iccprofile_info.asan-ubsan` | 596200 | `a4f4a6931c63f8edd3cc9491a543c87526901dbd501726c7b8edbf03f6434473` |

## Licences

| component | licence | texts |
|---|---|---|
| skcms | BSD-3-Clause | LICENSES/skcms-LICENSE |
| musl libc (static) | MIT | LICENSES/musl-COPYRIGHT |
| LLVM runtimes: compiler-rt builtins; in ASan builds the sanitizer runtime and libunwind; libc++/libc++abi in C++ programs | Apache-2.0 WITH LLVM-exception | LICENSES/llvm-compiler-rt-LICENSE.TXT, LICENSES/llvm-libunwind-LICENSE.TXT, LICENSES/llvm-libcxx-LICENSE.TXT, LICENSES/llvm-libcxxabi-LICENSE.TXT |
| static-asan patches compiled into the ASan runtime and musl | MIT | LICENSES/static-asan-LICENSE |
| Theorem Labs file-input driver and build recipe (recipe/src/, recipe/targets/*/plugin.c) | MIT | LICENSES/oss-fuzz-theorems-LICENSE |

## Rebuild

- rebuilt from this recipe and the source assets on a separate machine: plain identical, asan identical, ubsan identical, asan-ubsan identical

## The proofs' licence

The proof files of this entry point were made from final-anthropic-opensource-formal-verification-proofs-package-2026-10-21 (sha256 4c6c152f61ce538e439b9d2adef439f4dbe1a2d446767d84ac7c3946d7c6687a), libraries/skcms/proofs/submission-1, libraries/zstd/proofs/submission-4, libraries/leptonica/proofs/submission-7, libraries/leptonica/proofs/submission-1 and libraries/leptonica/proofs/submission-9 and are under Apache-2.0 OR MIT, at the recipient's option: the licence texts and the notice are `LICENSES/anthropic-proofs-LICENSE`, `LICENSES/anthropic-proofs-LICENSE-MIT` and `LICENSES/anthropic-proofs-NOTICE` in the repository's top directory; each changed file carries one line under its licence header saying so. The proofs of asan_agreement_decidable, asan_disagrees_at_most, asan_ubsan_agreement_decidable, asan_ubsan_disagrees_at_most, ubsan_agreement_decidable and ubsan_disagrees_at_most were written in this repository: they use lib/ConstAccept.v, a program that accepts every input, to decide where the builds agree and to bound their disagreement at 0.

Where the library comes from:

- Files of `lib/` whose licence lines name, as where they or the file they were made from came from, a file of each of these fuzz targets: `fast_float/from_chars` (`projects/fast_float/from_chars/proofs/`), `leptonica/bilateral_fuzzer` (`projects/leptonica/bilateral_fuzzer/proofs/`), `openssl/bndiv` (`projects/openssl/bndiv/proofs/`), `simdjson/fuzz_parser` (`projects/simdjson/fuzz_parser/proofs/`) and `simdjson/fuzz_utf8` (`projects/simdjson/fuzz_utf8/proofs/`). Files of `lib/` whose licence lines name a file of each of these fuzz targets in some other way than that: `coturn/FuzzStunClient` (`projects/coturn/FuzzStunClient/proofs/`), `jsoncons/fuzz_bigint` (`projects/jsoncons/fuzz_bigint/proofs/`) and `libpcap/fuzz_pcap` (`projects/libpcap/fuzz_pcap/proofs/`).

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
recipe/targets/skcms-fuzz_iccprofile_info/pin:40: LIB_CFLAGS=""
```

