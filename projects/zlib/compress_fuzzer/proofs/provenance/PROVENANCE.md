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

The library files of this entry point that carry Anthropic's licence header, in `lib/plain_halts_any_exit/`, `lib/ubsan_halts_any_exit/`, `lib/asan_ubsan_halts_any_exit/`, `lib/asan_halts_any_exit/`, `lib/ubsan_halts/`, `lib/plain_halts/`, `lib/asan_halts/` and `lib/asan_ubsan_halts/`, are under Apache-2.0 OR MIT, at the recipient's option: the licence texts and the notice are `LICENSES/anthropic-proofs-LICENSE`, `LICENSES/anthropic-proofs-LICENSE-MIT` and `LICENSES/anthropic-proofs-NOTICE` in the repository's top directory; each changed file carries one line under its licence header saying so, and a file that is byte for byte its source carries none. The proof files of `lib/asan_ubsan_halts_any_exit/` and `lib/asan_halts_any_exit/` whose first line says that they state or restate instruction words of the task's compiled program carry that line in place of a licence header: those instruction words are object code of the components in the Licences table above, and the licences of those components apply to them (`LICENSES/anthropic-proofs-NOTICE`, class 3). The files in `lib/plain_halts_any_exit/Huffman/`, `lib/ubsan_halts_any_exit/Huffman/`, `lib/asan_ubsan_halts_any_exit/Huffman/` and `lib/asan_halts_any_exit/Huffman/` are under LGPL-2.1-or-later, as the licence lines at the top of each file say. The other files (in `lib/plain_halts_any_exit/`, `lib/ubsan_halts_any_exit/`, `lib/asan_ubsan_halts_any_exit/`, `lib/asan_halts_any_exit/`, `lib/ubsan_halts/`, `lib/plain_halts/`, `lib/asan_halts/` and `lib/asan_ubsan_halts/`) were written for this repository, and they are under the repository's MIT licence (`LICENSE`).

Where the library comes from:

- Files of `lib/` whose licence lines name, as where they or the file they were made from came from, a file of each of these fuzz targets: `boost-beast/http_request` (`projects/boost-beast/http_request/proofs/`), `bzip2/bzip2_compress_target` (`projects/bzip2/bzip2_compress_target/proofs/`), `cjson/cjson_read_fuzzer` (`projects/cjson/cjson_read_fuzzer/proofs/`), `coturn/FuzzStunClient` (`projects/coturn/FuzzStunClient/proofs/`), `double-conversion/string_to_double_fuzzer` (`projects/double-conversion/string_to_double_fuzzer/proofs/`), `fast_float/from_chars` (`projects/fast_float/from_chars/proofs/`), `jsoncons/fuzz_bigint` (`projects/jsoncons/fuzz_bigint/proofs/`), `jsoncons/fuzz_json_cursor` (`projects/jsoncons/fuzz_json_cursor/proofs/`), `jsoncons/fuzz_msgpack_encoder` (`projects/jsoncons/fuzz_msgpack_encoder/proofs/`), `jsoncons/fuzz_ubjson_encoder` (`projects/jsoncons/fuzz_ubjson_encoder/proofs/`), `leptonica/bilateral_fuzzer` (`projects/leptonica/bilateral_fuzzer/proofs/`), `leptonica/colorfill_fuzzer` (`projects/leptonica/colorfill_fuzzer/proofs/`), `leptonica/pix_orient_fuzzer` (`projects/leptonica/pix_orient_fuzzer/proofs/`), `libreac/fuzz_boxreg` (`projects/libreac/fuzz_boxreg/proofs/`), `openssl/bignum` (`projects/openssl/bignum/proofs/`), `openssl/bndiv` (`projects/openssl/bndiv/proofs/`), `openssl/pem` (`projects/openssl/pem/proofs/`), `openssl/punycode` (`projects/openssl/punycode/proofs/`), `simdjson/fuzz_atpointer` (`projects/simdjson/fuzz_atpointer/proofs/`), `simdjson/fuzz_dump` (`projects/simdjson/fuzz_dump/proofs/`), `simdjson/fuzz_dump_raw_tape` (`projects/simdjson/fuzz_dump_raw_tape/proofs/`), `simdjson/fuzz_element` (`projects/simdjson/fuzz_element/proofs/`), `simdjson/fuzz_implementations` (`projects/simdjson/fuzz_implementations/proofs/`), `simdjson/fuzz_ondemand` (`projects/simdjson/fuzz_ondemand/proofs/`), `varnish/esi_parse_fuzzer` (`projects/varnish/esi_parse_fuzzer/proofs/`), `yajl-ruby/json_fuzzer` (`projects/yajl-ruby/json_fuzzer/proofs/`), `zlib/checksum_fuzzer` (`projects/zlib/checksum_fuzzer/proofs/`), `zlib/example_large_fuzzer` (`projects/zlib/example_large_fuzzer/proofs/`), `zlib/example_small_fuzzer` (`projects/zlib/example_small_fuzzer/proofs/`) and `zstd/huf_decompress` (`projects/zstd/huf_decompress/proofs/`).
