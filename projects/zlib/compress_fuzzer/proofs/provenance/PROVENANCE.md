# How the binaries of `zlib/compress_fuzzer` were built

Generated from `PROVENANCE.yaml` beside this file. The build files are in `port/` (the OSS Verify port's files for the project and the manifest its `PYTHONPATH=src python3 -P -m oss_verify check --twice` wrote) and the licence texts in `LICENSES/`.

| | |
|---|---|
| Upstream | https://github.com/madler/zlib at `99623ef7097352da7993ba614161fd6a311e046e` (1.4) |
| OSS-Fuzz project | https://github.com/google/oss-fuzz `projects/zlib` at `bd2ce21991a9` |
| Entry point | `LLVMFuzzerTestOneInput` |
| Harness | `source/compress_fuzzer.c` from https://github.com/google/oss-fuzz `projects/zlib/compress_fuzzer.c` at `fadbcdfb9e96`; modified; licence Apache-2.0 |
| Port | theorem-labs/oss-verify `projects/zlib` at `4cea2ff5ab117cb371b28b88aa470d5e4e4485ea`; archive `zlib-port.tar.zst` (sha256 `4d030ba29325e7f19946cad0e4c1898b6d069d08312ae858bda8575f07808a1f`) |
| Build system | cmake (projects/zlib/build.sh of the port: oft_build_cmake) |
| Patches | `zlib-checksum_fuzzer.0001-inflate-memerr-totals.patch` (the harness of checksum_fuzzer), `zlib-gzio_fuzzer.0001-inflate-memerr-totals.patch` (the harness of gzio_fuzzer), `zlib-gzio_fuzzer.0002-gzseek-after-pushback.patch` (the harness of gzio_fuzzer), `zlib-compress_fuzzer.0001-oss-fuzz-16582.patch` (the harness of compress_fuzzer), `zlib-gzio_fuzzer.0003-oss-fuzz-16316.patch` (the harness of gzio_fuzzer), `zlib-gzio_fuzzer.0004-oss-fuzz-16411.patch` (the harness of gzio_fuzzer), `zlib-minigzip_fuzzer.0002-oss-fuzz-16428.patch` (the harness of minigzip_fuzzer), `zlib-minigzip_fuzzer.0003-oss-fuzz-16429.patch` (the harness of minigzip_fuzzer), `zlib-minigzip_fuzzer.0004-uncompress-failure-skips-check.patch` (the harness of minigzip_fuzzer), `zlib-sysfail_fuzzer.0001-inflate-memerr-totals.patch` (the harness of sysfail_fuzzer), `zlib-sysfail_fuzzer.0002-gz_fetch-copy-partial-output-after-read-error.patch` (the harness of sysfail_fuzzer), `zlib-sysfail_fuzzer.0003-gzseek64-overflow-after-initial-pushback.patch` (the harness of sysfail_fuzzer), `zlib-sysfail_fuzzer.0004-gzwrite-finish-reset-on-failed-write.patch` (the harness of sysfail_fuzzer), as the port's `series` lists them (`port.patches`) |
| Compilers | clang 20.1.8 |
| Builder image | `ghcr.io/theorem-labs/oss-fuzz-theorems-toolchain@sha256:6a6b4816865c7ec61801ae0fcab6d9c81a599ffcb20616576a9c668abd8b0a7b` |
| Source code | `zlib-src.tar.zst`, `zlib-src.MANIFEST.tsv`, `zlib-port.tar.zst` |

## Binaries

| build | file | bytes | sha256 |
|---|---|---|---|
| plain | `compress_fuzzer.plain` | 97480 | `73d5513c6945f587b2b26264e99a22a0d2d172aa3d48c966c39f02a6a011c0aa` |
| ubsan | `compress_fuzzer.ubsan` | 109760 | `0acfb271592f453012894e50fe4eca1276e0346ffd071dcfcd6746befa2bfee8` |
| asan | `compress_fuzzer.asan` | 714792 | `ab3cf3ac7239f5c5a68e3979d2ce84c8cc3580b41d10061069ba8b3129f9f43e` |
| asan-ubsan | `compress_fuzzer.asan-ubsan` | 725512 | `02f8453be3ad402402f5f62b6db917d68ec18908221f1161a5151cddc10fd43b` |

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

6944 of this entry point's 9547 library files carry Anthropic's licence header: 1122 of the 1760 files of `lib/plain_halts_any_exit/`, 1608 of the 2239 of `lib/ubsan_halts_any_exit/`, 2134 of the 2789 of `lib/asan_ubsan_halts_any_exit/`, 2072 of the 2739 of `lib/asan_halts_any_exit/`, 1 of the 5 of `lib/ubsan_halts/`, 1 of the 5 of `lib/plain_halts/`, 3 of the 5 of `lib/asan_halts/` and 3 of the 5 of `lib/asan_ubsan_halts/`. They are under Apache-2.0 OR MIT, at the recipient's option: the licence texts and the notice are `LICENSES/anthropic-proofs-LICENSE`, `LICENSES/anthropic-proofs-LICENSE-MIT` and `LICENSES/anthropic-proofs-NOTICE` in the repository's top directory; each changed file carries one line under its licence header saying so, and the 0 that are byte for byte their source carry none. The 12 proof files of `lib/asan_ubsan_halts_any_exit/` and the 7 of `lib/asan_halts_any_exit/` whose first line says that they state or restate instruction words of the task's compiled program carry that line in place of a licence header: those instruction words are object code of the components in the Licences table above, and the licences of those components apply to them (`LICENSES/anthropic-proofs-NOTICE`, class 3). The 72 files in `lib/plain_halts_any_exit/Huffman/`, `lib/ubsan_halts_any_exit/Huffman/`, `lib/asan_ubsan_halts_any_exit/Huffman/` and `lib/asan_halts_any_exit/Huffman/` (18 in each) are under LGPL-2.1-or-later, as the licence lines at the top of each file say. The other files (620 of `lib/plain_halts_any_exit/`, 613 of `lib/ubsan_halts_any_exit/`, 625 of `lib/asan_ubsan_halts_any_exit/`, 642 of `lib/asan_halts_any_exit/`, 4 of `lib/ubsan_halts/`, 4 of `lib/plain_halts/`, 2 of `lib/asan_halts/`, 2 of `lib/asan_ubsan_halts/`) were written for this repository, and they are under the repository's MIT licence (`LICENSE`).
