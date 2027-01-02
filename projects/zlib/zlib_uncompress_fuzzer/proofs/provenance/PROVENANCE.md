# How the binaries of `zlib/zlib_uncompress_fuzzer` were built

Generated from `PROVENANCE.yaml` beside this file. The build files are in `port/` (the OSS Verify port's files for the project and the manifest its `PYTHONPATH=src python3 -P -m oss_verify check --twice` wrote) and the licence texts in `LICENSES/`.

| | |
|---|---|
| Upstream | https://github.com/madler/zlib at `99623ef7097352da7993ba614161fd6a311e046e` (1.4) |
| OSS-Fuzz project | https://github.com/google/oss-fuzz `projects/zlib` at `bd2ce21991a9` |
| Entry point | `LLVMFuzzerTestOneInput` |
| Harness | `source/zlib_uncompress_fuzzer.cc` from https://github.com/google/oss-fuzz `projects/zlib/zlib_uncompress_fuzzer.cc` at `fadbcdfb9e96`; unmodified; licence Apache-2.0 |
| Port | theorem-labs/oss-verify `projects/zlib` at `4cea2ff5ab117cb371b28b88aa470d5e4e4485ea`; archive `zlib-port.tar.zst` (sha256 `4d030ba29325e7f19946cad0e4c1898b6d069d08312ae858bda8575f07808a1f`) |
| Build system | cmake (projects/zlib/build.sh of the port: oft_build_cmake) |
| Patches | `zlib-checksum_fuzzer.0001-inflate-memerr-totals.patch` (the harness of checksum_fuzzer), `zlib-gzio_fuzzer.0001-inflate-memerr-totals.patch` (the harness of gzio_fuzzer), `zlib-gzio_fuzzer.0002-gzseek-after-pushback.patch` (the harness of gzio_fuzzer), `zlib-compress_fuzzer.0001-oss-fuzz-16582.patch` (the harness of compress_fuzzer), `zlib-gzio_fuzzer.0003-oss-fuzz-16316.patch` (the harness of gzio_fuzzer), `zlib-gzio_fuzzer.0004-oss-fuzz-16411.patch` (the harness of gzio_fuzzer), `zlib-minigzip_fuzzer.0002-oss-fuzz-16428.patch` (the harness of minigzip_fuzzer), `zlib-minigzip_fuzzer.0003-oss-fuzz-16429.patch` (the harness of minigzip_fuzzer), `zlib-minigzip_fuzzer.0004-uncompress-failure-skips-check.patch` (the harness of minigzip_fuzzer), `zlib-sysfail_fuzzer.0001-inflate-memerr-totals.patch` (the harness of sysfail_fuzzer), `zlib-sysfail_fuzzer.0002-gz_fetch-copy-partial-output-after-read-error.patch` (the harness of sysfail_fuzzer), `zlib-sysfail_fuzzer.0003-gzseek64-overflow-after-initial-pushback.patch` (the harness of sysfail_fuzzer), `zlib-sysfail_fuzzer.0004-gzwrite-finish-reset-on-failed-write.patch` (the harness of sysfail_fuzzer), as the port's `series` lists them (`port.patches`) |
| Compilers | clang 20.1.8 |
| Builder image | `ghcr.io/theorem-labs/oss-fuzz-theorems-toolchain@sha256:6a6b4816865c7ec61801ae0fcab6d9c81a599ffcb20616576a9c668abd8b0a7b` |
| Source code | `zlib-src.tar.zst`, `zlib-src.MANIFEST.tsv`, `zlib-port.tar.zst` |

## Binaries

| build | file | bytes | sha256 |
|---|---|---|---|
| plain | `zlib_uncompress_fuzzer.plain` | 66368 | `3273b22cde6e0e547cdc71aa69b38768507bce8bf084e0ed5c77b1f2e0a7ba27` |
| ubsan | `zlib_uncompress_fuzzer.ubsan` | 71192 | `58c510ea94ad9ed5c89145ffff0b1880d01b53ec5745f238851fa28d73531598` |
| asan | `zlib_uncompress_fuzzer.asan` | 796168 | `b931481c1945d1b7a7478169c007d4cb12aa40beaf38fc9c7f2695321555d571` |
| asan-ubsan | `zlib_uncompress_fuzzer.asan-ubsan` | 801544 | `4868bf406fafe163b5d3665560f60e1466c2910c933eb5dce9a131e01de4b332` |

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

The library files of this entry point that carry Anthropic's licence header are under Apache-2.0 OR MIT, at the recipient's option: the licence texts and the notice are `LICENSES/anthropic-proofs-LICENSE`, `LICENSES/anthropic-proofs-LICENSE-MIT` and `LICENSES/anthropic-proofs-NOTICE` in the repository's top directory; each changed file carries one line under its licence header saying so, and a file that is byte for byte its source carries none. The library files copied from linux-process-semantics keep that project's MIT licence, whose text is that of `LICENSE`, and its copyright and licence lines, under which one line names the file and commit each comes from. The proof files whose first line says that they state or restate instruction words of the task's compiled program, or that they hold data computed from its program image, carry that line in place of a licence header: those instruction words and that data come from object code of the components in the Licences table above, and the licences of those components apply to them (`LICENSES/anthropic-proofs-NOTICE`, class 3). The other files were written for this repository, and they are under the repository's MIT licence (`LICENSE`).

Where the library comes from:

- Files of `lib/` whose licence lines name, as where they or the file they were made from came from, a file of each of these fuzz targets: `cgif/cgif_file_fuzzer` (`projects/cgif/cgif_file_fuzzer/proofs/`), `jsoncons/fuzz_bigint` (`projects/jsoncons/fuzz_bigint/proofs/`), `jsoncons/fuzz_msgpack_encoder` (`projects/jsoncons/fuzz_msgpack_encoder/proofs/`), `openssl/bndiv` (`projects/openssl/bndiv/proofs/`), `varnish/esi_parse_fuzzer` (`projects/varnish/esi_parse_fuzzer/proofs/`), `zlib/checksum_fuzzer` (`projects/zlib/checksum_fuzzer/proofs/`) and `zlib/zlib_uncompress2_fuzzer` (`projects/zlib/zlib_uncompress2_fuzzer/proofs/`).
