# How the binaries of `zlib/gzio_fuzzer` were built

Generated from `PROVENANCE.yaml` beside this file. The build files are in `port/` (the OSS Verify port's files for the project and the manifest its `PYTHONPATH=src python3 -P -m oss_verify check --twice` wrote) and the licence texts in `LICENSES/`.

| | |
|---|---|
| Upstream | https://github.com/madler/zlib at `99623ef7097352da7993ba614161fd6a311e046e` (1.4) |
| OSS-Fuzz project | https://github.com/google/oss-fuzz `projects/zlib` at `bd2ce21991a9` |
| Entry point | `LLVMFuzzerTestOneInput` |
| Harness | `source/gzio_fuzzer.c` from https://github.com/google/oss-fuzz `projects/zlib/gzio_fuzzer.c` at `fadbcdfb9e96`; modified; licence Apache-2.0 |
| Port | theorem-labs/oss-verify `projects/zlib` at `4cea2ff5ab117cb371b28b88aa470d5e4e4485ea`; archive `zlib-port.tar.zst` (sha256 `4d030ba29325e7f19946cad0e4c1898b6d069d08312ae858bda8575f07808a1f`) |
| Build system | cmake (projects/zlib/build.sh of the port: oft_build_cmake) |
| Patches | `zlib-checksum_fuzzer.0001-inflate-memerr-totals.patch` (the harness of checksum_fuzzer), `zlib-gzio_fuzzer.0001-inflate-memerr-totals.patch` (the harness of gzio_fuzzer), `zlib-gzio_fuzzer.0002-gzseek-after-pushback.patch` (the harness of gzio_fuzzer), `zlib-compress_fuzzer.0001-oss-fuzz-16582.patch` (the harness of compress_fuzzer), `zlib-gzio_fuzzer.0003-oss-fuzz-16316.patch` (the harness of gzio_fuzzer), `zlib-gzio_fuzzer.0004-oss-fuzz-16411.patch` (the harness of gzio_fuzzer), `zlib-minigzip_fuzzer.0002-oss-fuzz-16428.patch` (the harness of minigzip_fuzzer), `zlib-minigzip_fuzzer.0003-oss-fuzz-16429.patch` (the harness of minigzip_fuzzer), `zlib-minigzip_fuzzer.0004-uncompress-failure-skips-check.patch` (the harness of minigzip_fuzzer), `zlib-sysfail_fuzzer.0001-inflate-memerr-totals.patch` (the harness of sysfail_fuzzer), `zlib-sysfail_fuzzer.0002-gz_fetch-copy-partial-output-after-read-error.patch` (the harness of sysfail_fuzzer), `zlib-sysfail_fuzzer.0003-gzseek64-overflow-after-initial-pushback.patch` (the harness of sysfail_fuzzer), `zlib-sysfail_fuzzer.0004-gzwrite-finish-reset-on-failed-write.patch` (the harness of sysfail_fuzzer), as the port's `series` lists them (`port.patches`) |
| Compilers | clang 20.1.8 |
| Builder image | `ghcr.io/theorem-labs/oss-fuzz-theorems-toolchain@sha256:6a6b4816865c7ec61801ae0fcab6d9c81a599ffcb20616576a9c668abd8b0a7b` |
| Source code | `zlib-src.tar.zst`, `zlib-src.MANIFEST.tsv`, `zlib-port.tar.zst` |

## Binaries

| build | file | bytes | sha256 |
|---|---|---|---|
| plain | `gzio_fuzzer.plain` | 114352 | `422241d8c41a29c9dcbdc3fd982615aa9bb222a7f6e843122422fe30cab67cc6` |
| ubsan | `gzio_fuzzer.ubsan` | 128336 | `6b00e7bb527f1b99f69898ecd6f492d21cc16d416cbf24bf6b16925acdb01ca5` |
| asan | `gzio_fuzzer.asan` | 758696 | `2ba17c6d4200b42164bf09e5f46006f9b54719d70916c7821a3ec0597f5381c5` |
| asan-ubsan | `gzio_fuzzer.asan-ubsan` | 769224 | `ad203ded4638fb44d1238b0ff1aed11a737a22b8a7418184dbfbe7701eddfe54` |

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

13404 of this entry point's 17034 library files carry Anthropic's licence header: 1207 of the 1468 files of `lib/plain_halts_any_exit/`, 1479 of the 1845 of `lib/ubsan_halts_any_exit/`, 1690 of the 2161 of `lib/ubsan_agrees_alloc_forced_only/`, 2055 of the 2586 of `lib/asan_halts_any_exit/`, 2447 of the 3149 of `lib/asan_agrees_alloc_forced_only/`, 2068 of the 2619 of `lib/asan_ubsan_halts_any_exit/` and 2458 of the 3184 of `lib/asan_ubsan_agrees_alloc_forced_only/`. They are under Apache-2.0 OR MIT, at the recipient's option: the licence texts and the notice are `LICENSES/anthropic-proofs-LICENSE`, `LICENSES/anthropic-proofs-LICENSE-MIT` and `LICENSES/anthropic-proofs-NOTICE` in the repository's top directory; each changed file carries one line under its licence header saying so, and the 0 that are byte for byte their source carry none. The 1 proof file of `lib/plain_halts_any_exit/`, the 1 of `lib/ubsan_halts_any_exit/`, the 1 of `lib/ubsan_agrees_alloc_forced_only/`, the 8 of `lib/asan_halts_any_exit/`, the 8 of `lib/asan_agrees_alloc_forced_only/`, the 13 of `lib/asan_ubsan_halts_any_exit/` and the 13 of `lib/asan_ubsan_agrees_alloc_forced_only/` whose first line says that they state or restate instruction words of the task's compiled program carry that line in place of a licence header: those instruction words are object code of the components in the Licences table above, and the licences of those components apply to them (`LICENSES/anthropic-proofs-NOTICE`, class 3). The other files (260 of `lib/plain_halts_any_exit/`, 365 of `lib/ubsan_halts_any_exit/`, 470 of `lib/ubsan_agrees_alloc_forced_only/`, 523 of `lib/asan_halts_any_exit/`, 694 of `lib/asan_agrees_alloc_forced_only/`, 538 of `lib/asan_ubsan_halts_any_exit/`, 713 of `lib/asan_ubsan_agrees_alloc_forced_only/`, 6 of `lib/plain_halts/`, 6 of `lib/ubsan_halts/`, 5 of `lib/asan_halts/`, 5 of `lib/asan_ubsan_halts/`) were written for this repository, and they are under the repository's MIT licence (`LICENSE`).
