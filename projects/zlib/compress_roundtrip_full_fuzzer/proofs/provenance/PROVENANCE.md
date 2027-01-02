# How the binaries of `zlib/compress_roundtrip_full_fuzzer` were built

Generated from `PROVENANCE.yaml` beside this file. The build files are in `port/` (the OSS Verify port's files for the project and the manifest its `PYTHONPATH=src python3 -P -m oss_verify check --twice` wrote) and the licence texts in `LICENSES/`.

| | |
|---|---|
| Upstream | https://github.com/madler/zlib at `99623ef7097352da7993ba614161fd6a311e046e` (1.4) |
| OSS-Fuzz project | https://github.com/google/oss-fuzz `projects/zlib` at `bd2ce21991a9` |
| Entry point | `LLVMFuzzerTestOneInput` |
| Harness | `source/compress_roundtrip_full_fuzzer.c` from https://github.com/theorem-labs/oss-verify `projects/zlib/compress_roundtrip_full_fuzzer.c` at `4cea2ff5ab11`; unmodified; licence MIT |
| Port | theorem-labs/oss-verify `projects/zlib` at `4cea2ff5ab117cb371b28b88aa470d5e4e4485ea`; archive `zlib-port.tar.zst` (sha256 `4d030ba29325e7f19946cad0e4c1898b6d069d08312ae858bda8575f07808a1f`) |
| Build system | cmake (projects/zlib/build.sh of the port: oft_build_cmake) |
| Patches | `zlib-checksum_fuzzer.0001-inflate-memerr-totals.patch` (the harness of checksum_fuzzer), `zlib-gzio_fuzzer.0001-inflate-memerr-totals.patch` (the harness of gzio_fuzzer), `zlib-gzio_fuzzer.0002-gzseek-after-pushback.patch` (the harness of gzio_fuzzer), `zlib-compress_fuzzer.0001-oss-fuzz-16582.patch` (the harness of compress_fuzzer), `zlib-gzio_fuzzer.0003-oss-fuzz-16316.patch` (the harness of gzio_fuzzer), `zlib-gzio_fuzzer.0004-oss-fuzz-16411.patch` (the harness of gzio_fuzzer), `zlib-minigzip_fuzzer.0002-oss-fuzz-16428.patch` (the harness of minigzip_fuzzer), `zlib-minigzip_fuzzer.0003-oss-fuzz-16429.patch` (the harness of minigzip_fuzzer), `zlib-minigzip_fuzzer.0004-uncompress-failure-skips-check.patch` (the harness of minigzip_fuzzer), `zlib-sysfail_fuzzer.0001-inflate-memerr-totals.patch` (the harness of sysfail_fuzzer), `zlib-sysfail_fuzzer.0002-gz_fetch-copy-partial-output-after-read-error.patch` (the harness of sysfail_fuzzer), `zlib-sysfail_fuzzer.0003-gzseek64-overflow-after-initial-pushback.patch` (the harness of sysfail_fuzzer), `zlib-sysfail_fuzzer.0004-gzwrite-finish-reset-on-failed-write.patch` (the harness of sysfail_fuzzer), as the port's `series` lists them (`port.patches`) |
| Compilers | clang 20.1.8 |
| Builder image | `ghcr.io/theorem-labs/oss-fuzz-theorems-toolchain@sha256:6a6b4816865c7ec61801ae0fcab6d9c81a599ffcb20616576a9c668abd8b0a7b` |
| Source code | `zlib-src.tar.zst`, `zlib-src.MANIFEST.tsv`, `zlib-port.tar.zst` |

## Binaries

| build | file | bytes | sha256 |
|---|---|---|---|
| plain | `compress_roundtrip_full_fuzzer.plain` | 102584 | `ca903f2a5c5d18732b2b600e771fd0fa0a2c218c1ec8733092ee18ee83297393` |
| ubsan | `compress_roundtrip_full_fuzzer.ubsan` | 115488 | `9f694b6cdeabd811f7a9d6b9d2cdfa9982f96064ee8e32f73ab3d9f2e55843e5` |
| asan | `compress_roundtrip_full_fuzzer.asan` | 726216 | `6dc8a707ab619493c08fae814849f50aa1b0a6859a510a7daf00b9dea0888fd5` |
| asan-ubsan | `compress_roundtrip_full_fuzzer.asan-ubsan` | 737480 | `963f723ce1d506ca561ea3bd2f7040fdaf8952862055274121d3208a5b8f1660` |

## Licences

| component | licence | texts |
|---|---|---|
| zlib | Zlib | LICENSES/zlib-LICENSE |
| the fuzz target's source (Theorem Labs) | MIT OR Apache-2.0 | LICENSES/oss-verify-MIT.txt, LICENSES/oss-verify-LICENSE |
| musl libc (static), built by the port from musl f21a9653 (1.2.6 and 20 later commits) | MIT | LICENSES/musl-COPYRIGHT |
| the port's patches musl-0001-export-pthread-struct-size.diff and musl-0002-init-tls-check-mmap.diff, compiled into that musl | MIT | LICENSES/oss-verify-MIT.txt, LICENSES/musl-COPYRIGHT |
| LLVM runtimes: compiler-rt builtins; in ASan builds the sanitizer runtime and libunwind; libc++/libc++abi in C++ programs | Apache-2.0 WITH LLVM-exception | LICENSES/llvm-compiler-rt-LICENSE.TXT, LICENSES/llvm-libunwind-LICENSE.TXT, LICENSES/llvm-libcxx-LICENSE.TXT, LICENSES/llvm-libcxxabi-LICENSE.TXT |
| static-asan patches compiled into the ASan runtime and musl | MIT | LICENSES/static-asan-LICENSE |
| the OSS Verify port's driver (infra/base-builder/driver/: cli.c, adapter.c and the headers they include, and the seals wrap_getenv.c, wrap_mkstemp.c and wrap_getpid.c), linked into every build | MIT OR Apache-2.0 | LICENSES/oss-verify-MIT.txt, LICENSES/oss-verify-LICENSE |

## Rebuild

- the port's second build (port/manifest.yaml, rebuild: kind same-host, result identical) gave all 56 binaries of the 14 harnesses the SHA-256s of the first, these four among them

## The proofs' licence

The library files of this entry point that carry Anthropic's licence header are under Apache-2.0 OR MIT, at the recipient's option: the licence texts and the notice are `LICENSES/anthropic-proofs-LICENSE`, `LICENSES/anthropic-proofs-LICENSE-MIT` and `LICENSES/anthropic-proofs-NOTICE` in the repository's top directory; each changed file carries one line under its licence header saying so, and a file that is byte for byte its source carries none. The other files were written for this repository, and they are under the repository's MIT licence (`LICENSE`).

Where the library comes from:

- Files of `lib/` whose licence lines name, as where they or the file they were made from came from, a file of each of these fuzz targets: `cgif/cgif_file_fuzzer` (`projects/cgif/cgif_file_fuzzer/proofs/`), `varnish/esi_parse_fuzzer` (`projects/varnish/esi_parse_fuzzer/proofs/`) and `zlib/checksum_fuzzer` (`projects/zlib/checksum_fuzzer/proofs/`).

## The folders of the proof library

The target has four programs: plain, with UBSan, with ASan, and with ASan and UBSan. The names of these folders say which programs their proofs are about:

- `Core/`: programs with and without ASan. 3,037 of its 3,136 files serve all seven theorems.
- `NoAsan/`: the plain program and the one with UBSan. `Ubsan/`: the one with UBSan, for one or both of its theorems.
- `UbsanHalts/` and `UbsanAgrees/`: the program with UBSan, each for the one theorem of its name.
- `Asan/`: both programs with ASan. `AsanOnly/`: the one with ASan alone. `AsanUbsan/`: the one with ASan and UBSan.

`asan_agrees/`, `asan_ubsan_agrees/`, `plain_halts/`, `ubsan_agrees/`, `ubsan_halts/`, `Contracts/` and `SymAddr.v` are older. They hold 5,039 files that keep their path and every byte: stored proofs, which name other files by path, the files that these load, and eight more. Their names say nothing about their use:

- `ubsan_halts/` is the base of all seven theorems: each of them loads 858 or more of its 1,500 files. It is not `UbsanHalts/`, which only the theorem `ubsan_halts` loads.
- No theorem loads 3,488 of the 5,039 files. All but 22 files of `asan_agrees/`, `asan_ubsan_agrees/`, `plain_halts/` and `ubsan_agrees/` are among them. A change in such a file changes no theorem: edit the file with the same name in one of the folders of the first list, if there is one.
