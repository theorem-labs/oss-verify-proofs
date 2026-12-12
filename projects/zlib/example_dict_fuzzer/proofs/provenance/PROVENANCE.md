# How the binaries of `zlib/example_dict_fuzzer` were built

Generated from `PROVENANCE.yaml` beside this file. The build files are in `port/` (the OSS Verify port's files for the project and the manifest its `PYTHONPATH=src python3 -P -m oss_verify check --twice` wrote) and the licence texts in `LICENSES/`.

| | |
|---|---|
| Upstream | https://github.com/madler/zlib at `99623ef7097352da7993ba614161fd6a311e046e` (1.4) |
| OSS-Fuzz project | https://github.com/google/oss-fuzz `projects/zlib` at `bd2ce21991a9` |
| Entry point | `LLVMFuzzerTestOneInput` |
| Harness | `source/example_dict_fuzzer.c` from https://github.com/google/oss-fuzz `projects/zlib/example_dict_fuzzer.c` at `fadbcdfb9e96`; unmodified; licence Apache-2.0 |
| Port | theorem-labs/oss-verify `projects/zlib` at `4cea2ff5ab117cb371b28b88aa470d5e4e4485ea`; archive `zlib-port.tar.zst` (sha256 `4d030ba29325e7f19946cad0e4c1898b6d069d08312ae858bda8575f07808a1f`) |
| Build system | cmake (projects/zlib/build.sh of the port: oft_build_cmake) |
| Patches | `zlib-checksum_fuzzer.0001-inflate-memerr-totals.patch` (the harness of checksum_fuzzer), `zlib-gzio_fuzzer.0001-inflate-memerr-totals.patch` (the harness of gzio_fuzzer), `zlib-gzio_fuzzer.0002-gzseek-after-pushback.patch` (the harness of gzio_fuzzer), `zlib-compress_fuzzer.0001-oss-fuzz-16582.patch` (the harness of compress_fuzzer), `zlib-gzio_fuzzer.0003-oss-fuzz-16316.patch` (the harness of gzio_fuzzer), `zlib-gzio_fuzzer.0004-oss-fuzz-16411.patch` (the harness of gzio_fuzzer), `zlib-minigzip_fuzzer.0002-oss-fuzz-16428.patch` (the harness of minigzip_fuzzer), `zlib-minigzip_fuzzer.0003-oss-fuzz-16429.patch` (the harness of minigzip_fuzzer), `zlib-minigzip_fuzzer.0004-uncompress-failure-skips-check.patch` (the harness of minigzip_fuzzer), `zlib-sysfail_fuzzer.0001-inflate-memerr-totals.patch` (the harness of sysfail_fuzzer), `zlib-sysfail_fuzzer.0002-gz_fetch-copy-partial-output-after-read-error.patch` (the harness of sysfail_fuzzer), `zlib-sysfail_fuzzer.0003-gzseek64-overflow-after-initial-pushback.patch` (the harness of sysfail_fuzzer), `zlib-sysfail_fuzzer.0004-gzwrite-finish-reset-on-failed-write.patch` (the harness of sysfail_fuzzer), as the port's `series` lists them (`port.patches`) |
| Compilers | clang 20.1.8 |
| Builder image | `ghcr.io/theorem-labs/oss-fuzz-theorems-toolchain@sha256:6a6b4816865c7ec61801ae0fcab6d9c81a599ffcb20616576a9c668abd8b0a7b` |
| Source code | `zlib-src.tar.zst`, `zlib-src.MANIFEST.tsv`, `zlib-port.tar.zst` |

## Binaries

| build | file | bytes | sha256 |
|---|---|---|---|
| plain | `example_dict_fuzzer.plain` | 98048 | `33e3a6584ba195f8843f86e1ddd07275577373cf08f439f70e7a4e661741fa02` |
| ubsan | `example_dict_fuzzer.ubsan` | 110448 | `7d8b097d70ddf4a5d49732ae33139bc0044b358c37397a3cd544042852bc0a5f` |
| asan | `example_dict_fuzzer.asan` | 718952 | `a4853211643e20182542300930c6f5f9f93c05c1feeafdecd0557869fd702ac6` |
| asan-ubsan | `example_dict_fuzzer.asan-ubsan` | 729960 | `bff4c2ace624a312aa912dfbcd24be0b86769889f039fa3edb019fff97b5a650` |

## Licences

| component | licence | texts |
|---|---|---|
| zlib | Zlib | LICENSES/zlib-LICENSE |
| OSS-Fuzz harness | Apache-2.0 | LICENSES/oss-fuzz-LICENSE |
| musl libc (static) | MIT | LICENSES/musl-COPYRIGHT |
| LLVM runtimes: compiler-rt builtins; in ASan builds the sanitizer runtime and libunwind; libc++/libc++abi in C++ programs | Apache-2.0 WITH LLVM-exception | LICENSES/llvm-compiler-rt-LICENSE.TXT, LICENSES/llvm-libunwind-LICENSE.TXT, LICENSES/llvm-libcxx-LICENSE.TXT, LICENSES/llvm-libcxxabi-LICENSE.TXT |
| static-asan patches compiled into the ASan runtime and musl | MIT | LICENSES/static-asan-LICENSE |
| the OSS Verify port's driver (infra/base-builder/driver/: cli.c, adapter.c and the headers they include, and the seals wrap_getenv.c, wrap_mkstemp.c and wrap_getpid.c), linked into every build | MIT OR Apache-2.0 | LICENSES/oss-verify-MIT.txt, LICENSES/oss-verify-LICENSE |

## Rebuild

- the port's second build (port/manifest.yaml, rebuild: kind same-host, result identical) gave all 56 binaries of the 14 harnesses the SHA-256s of the first, these four among them

## The proofs' licence

7243 of this entry point's 7311 library files carry Anthropic's licence header: 1166 of the 1173 files of `lib/plain_halts_any_exit/`, 1642 of the 1650 of `lib/ubsan_halts_any_exit/`, 2 of the 4 of `lib/asan_halts/`, 2208 of the 2223 of `lib/asan_agrees_alloc_forced_only/` and 2225 of the 2250 of `lib/asan_ubsan_halts_any_exit/`. They are under Apache-2.0 OR MIT, at the recipient's option: the licence texts and the notice are `LICENSES/anthropic-proofs-LICENSE`, `LICENSES/anthropic-proofs-LICENSE-MIT` and `LICENSES/anthropic-proofs-NOTICE` in the repository's top directory; each changed file carries one line under its licence header saying so, and the 0 that are byte for byte their source carry none. The 7 proof files of `lib/asan_agrees_alloc_forced_only/` and the 11 of `lib/asan_ubsan_halts_any_exit/` whose first line says that they state or restate instruction words of the task's compiled program carry that line in place of a licence header: those instruction words are object code of the components in the Licences table above, and the licences of those components apply to them (`LICENSES/anthropic-proofs-NOTICE`, class 3). The other files (7 of `lib/plain_halts_any_exit/`, 8 of `lib/ubsan_halts_any_exit/`, 8 of `lib/asan_agrees_alloc_forced_only/`, 14 of `lib/asan_ubsan_halts_any_exit/`, 1 of `lib/ubsan_agrees_alloc_forced_only/`, 5 of `lib/ubsan_halts/`, 5 of `lib/plain_halts/`) were written for this repository, and they are under the repository's MIT licence (`LICENSE`). Of the files of `lib/asan_agrees_alloc_forced_only/`, 19 that came into this repository with Anthropic's licence header hold the code of a file on main that carries it, and they carry that file's licence lines and are counted above: `A/Zg_inffastA_dkitv.v` is copied from `projects/zlib/example_flush_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/A/Zg_inffastA_dkitv.v`, `TopLevelA.v` is made from `projects/zlib/example_small_fuzzer/proofs/lib/asan_halts_any_exit/TopLevelA.v`, and `A/Zg_infl_iface504A.v`, `A/ZA_itab_safe29.v`, `A/ZG_iinit_kit.v`, `A/Zg_infl_hdrJA.v`, `AS/AsanRenumLarge.v`, `AS/AsanStartupCertCut.v`, `AS/AsanStartupCertCut0.v`, `AS/AsanStartupCertCutL1.v`, `AS/AsanStartupCertCutL2.v`, `AS/AsanStartupCertCutL3.v`, `AS/AsanStartupCertCutL4.v`, `AS/AsanStartupCertCutL5.v`, `AS/AsanStartupCertCutL6.v`, `AS/AsanStartupCertCutS.v`, `Lib/R30qAdapt.v`, `Lib/RzMustExit.v` and `AS/StartupPlanAsan727.v` are copied from the files at the same paths in `projects/zlib/example_large_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/`. Each carries one line of its own under those lines saying what changed; the sources are not in a commit of the public repository yet, so the lines name no commit. `AS/NodesFO.v` is made from two files with Anthropic's licence header, `projects/jsoncons/fuzz_msgpack_encoder/proofs/lib/Mh_0109.v` on main and `AS/AsanNodesMmLib.v` of `lib/asan_agrees_alloc_forced_only/`: it carries the licence lines of both, each line one time, and one line of its own that names both. `FO/FOStep.v` is made from `projects/openssl/bndiv/proofs/lib/VCommon/ShapeAlgCfg.v`, a file on main with Anthropic's licence header: it carries that file's licence lines and one line of its own. Both are counted above, and every copy of them in `projects/zlib/` carries Anthropic's licence header too. `AS/AsanCheckSplit.v` was written for this repository: no file on main with its code carries Anthropic's lines, and it carries `SPDX-License-Identifier: MIT`. Of the files of `lib/asan_ubsan_halts_any_exit/`, 4 hold the code of a file with Anthropic's licence header in the public repository, and they carry that file's licence lines and are counted above: `FO/P04/Mprotect.v` and `FO/P04/Mmap.v` are copied from the files at the same paths in `projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/`, `Z/InflateFrameInD.v` is made from `projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/InflateFrameIn.v`, and `P/InitMem.v` is copied from `projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/P/InitMem.v`, each at theorem-labs/oss-verify-proofs@07c9dc0b0c67. Each carries one line of its own under those lines that names its source and that commit.

Where the library comes from:

- Files of `lib/` whose licence lines name, as where they or the file they were made from came from, a file of each of these fuzz targets: `boost-json/fuzz_parse` (`projects/boost-json/fuzz_parse/proofs/`), `bzip2/bzip2_compress_target` (`projects/bzip2/bzip2_compress_target/proofs/`), `coturn/FuzzStunClient` (`projects/coturn/FuzzStunClient/proofs/`), `jsoncons/fuzz_bigint` (`projects/jsoncons/fuzz_bigint/proofs/`), `leptonica/bilateral_fuzzer` (`projects/leptonica/bilateral_fuzzer/proofs/`), `libreac/fuzz_boxreg` (`projects/libreac/fuzz_boxreg/proofs/`), `openssl/bignum` (`projects/openssl/bignum/proofs/`), `simdjson/fuzz_atpointer` (`projects/simdjson/fuzz_atpointer/proofs/`), `simdjson/fuzz_dump` (`projects/simdjson/fuzz_dump/proofs/`), `simdjson/fuzz_dump_raw_tape` (`projects/simdjson/fuzz_dump_raw_tape/proofs/`), `simdjson/fuzz_ondemand` (`projects/simdjson/fuzz_ondemand/proofs/`) and `zlib/zlib_uncompress_fuzzer` (`projects/zlib/zlib_uncompress_fuzzer/proofs/`).
