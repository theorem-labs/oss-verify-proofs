# How the binaries of `zlib/sysfail_fuzzer` were built

Generated from `PROVENANCE.yaml` beside this file. The build files are in `port/` (the OSS Verify port's files for the project and the manifest its `PYTHONPATH=src python3 -P -m oss_verify check --twice` wrote) and the licence texts in `LICENSES/`.

| | |
|---|---|
| Upstream | https://github.com/madler/zlib at `99623ef7097352da7993ba614161fd6a311e046e` (1.4) |
| OSS-Fuzz project | https://github.com/google/oss-fuzz `projects/zlib` at `bd2ce21991a9` |
| Entry point | `target_run` |
| Harness | `source/dsl.c` from https://github.com/theorem-labs/oss-verify `projects/zlib/sysfail_fuzzer.dsl.c` at `4cea2ff5ab11`; unmodified; licence MIT |
| Port | theorem-labs/oss-verify `projects/zlib` at `4cea2ff5ab117cb371b28b88aa470d5e4e4485ea`; archive `zlib-port.tar.zst` (sha256 `4d030ba29325e7f19946cad0e4c1898b6d069d08312ae858bda8575f07808a1f`) |
| Build system | cmake (projects/zlib/build.sh of the port: oft_build_cmake) |
| Patches | `zlib-checksum_fuzzer.0001-inflate-memerr-totals.patch` (the harness of checksum_fuzzer), `zlib-gzio_fuzzer.0001-inflate-memerr-totals.patch` (the harness of gzio_fuzzer), `zlib-gzio_fuzzer.0002-gzseek-after-pushback.patch` (the harness of gzio_fuzzer), `zlib-compress_fuzzer.0001-oss-fuzz-16582.patch` (the harness of compress_fuzzer), `zlib-gzio_fuzzer.0003-oss-fuzz-16316.patch` (the harness of gzio_fuzzer), `zlib-gzio_fuzzer.0004-oss-fuzz-16411.patch` (the harness of gzio_fuzzer), `zlib-minigzip_fuzzer.0002-oss-fuzz-16428.patch` (the harness of minigzip_fuzzer), `zlib-minigzip_fuzzer.0003-oss-fuzz-16429.patch` (the harness of minigzip_fuzzer), `zlib-minigzip_fuzzer.0004-uncompress-failure-skips-check.patch` (the harness of minigzip_fuzzer), `zlib-sysfail_fuzzer.0001-inflate-memerr-totals.patch` (the harness of sysfail_fuzzer), `zlib-sysfail_fuzzer.0002-gz_fetch-copy-partial-output-after-read-error.patch` (the harness of sysfail_fuzzer), `zlib-sysfail_fuzzer.0003-gzseek64-overflow-after-initial-pushback.patch` (the harness of sysfail_fuzzer), `zlib-sysfail_fuzzer.0004-gzwrite-finish-reset-on-failed-write.patch` (the harness of sysfail_fuzzer), as the port's `series` lists them (`port.patches`) |
| Compilers | clang 20.1.8 |
| Builder image | `ghcr.io/theorem-labs/oss-fuzz-theorems-toolchain@sha256:6a6b4816865c7ec61801ae0fcab6d9c81a599ffcb20616576a9c668abd8b0a7b` |
| Source code | `zlib-src.tar.zst`, `zlib-src.MANIFEST.tsv`, `zlib-port.tar.zst` |

## Binaries

| build | file | bytes | sha256 |
|---|---|---|---|
| plain | `sysfail_fuzzer.plain` | 160080 | `33d122366e28a7ce393e2560b4a09bba140244290bad960bc63e3630dbb439e2` |
| ubsan | `sysfail_fuzzer.ubsan` | 173696 | `156452c3eaef811d339fb3d0295f21739915b0df155f286d19dabb037d8877b7` |
| asan | `sysfail_fuzzer.asan` | 873224 | `4d62c1f67a693f277efafabd4c41662b8173ceb3b0d43fc7b9d53ea037aee664` |
| asan-ubsan | `sysfail_fuzzer.asan-ubsan` | 874056 | `81d0212ec9e9d768b0fafc2cd352b9208e0287b68f848b4057f9fbe6635311bc` |

## Licences

| component | licence | texts |
|---|---|---|
| zlib | Zlib | LICENSES/zlib-LICENSE |
| the fuzz target's source (Theorem Labs) | MIT | LICENSES/oss-verify-MIT.txt |
| musl libc (static) | MIT | LICENSES/musl-COPYRIGHT |
| LLVM runtimes: compiler-rt builtins; in ASan builds the sanitizer runtime and libunwind | Apache-2.0 WITH LLVM-exception | LICENSES/llvm-compiler-rt-LICENSE.TXT, LICENSES/llvm-libunwind-LICENSE.TXT |
| static-asan patches compiled into the ASan runtime and musl | MIT | LICENSES/static-asan-LICENSE |
| the OSS Verify port's driver (infra/base-builder/driver/: cli.c and the headers it includes, and the seals wrap_getenv.c, wrap_mkstemp.c and wrap_getpid.c), linked into every build | MIT OR Apache-2.0 | LICENSES/oss-verify-MIT.txt, LICENSES/oss-verify-LICENSE |

## Rebuild

- the port's second build (port/manifest.yaml, rebuild: kind same-host, result identical) gave all 56 binaries of the 14 harnesses the SHA-256s of the first, these four among them

## The proofs' licence

Files with Anthropic's copyright header are licensed under Apache-2.0 OR MIT.
The two licence texts and the notice are in `LICENSES/anthropic-proofs-LICENSE`,
`LICENSES/anthropic-proofs-LICENSE-MIT` and `LICENSES/anthropic-proofs-NOTICE`
at the repository root. Adapted files identify their modification in the header.

Files that record instructions or memory contents from a compiled image carry
the licences of the components listed above. The remaining proof sources carry
MIT licence headers. Their licence text is in `LICENSE` at the repository root.

Where the library comes from:

- Files of `lib/` whose licence lines name, as where they or the file they were made from came from, a file of each of these fuzz targets: `cgif/cgif_file_fuzzer` (`projects/cgif/cgif_file_fuzzer/proofs/`), `varnish/esi_parse_fuzzer` (`projects/varnish/esi_parse_fuzzer/proofs/`), `zlib/checksum_fuzzer` (`projects/zlib/checksum_fuzzer/proofs/`), `zlib/compress_fuzzer` (`projects/zlib/compress_fuzzer/proofs/`), `zlib/example_flush_fuzzer` (`projects/zlib/example_flush_fuzzer/proofs/`), `zlib/example_large_fuzzer` (`projects/zlib/example_large_fuzzer/proofs/`), `zlib/example_small_fuzzer` (`projects/zlib/example_small_fuzzer/proofs/`), `zlib/zlib_uncompress2_fuzzer` (`projects/zlib/zlib_uncompress2_fuzzer/proofs/`), `zlib/zlib_uncompress3_fuzzer` (`projects/zlib/zlib_uncompress3_fuzzer/proofs/`) and `zlib/zlib_uncompress_fuzzer` (`projects/zlib/zlib_uncompress_fuzzer/proofs/`).
