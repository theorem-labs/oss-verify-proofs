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

The library files of this entry point that carry Anthropic's licence header, in `lib/plain_halts_any_exit/`, `lib/ubsan_halts_any_exit/`, `lib/ubsan_agrees_alloc_forced_only/`, `lib/asan_halts_any_exit/`, `lib/asan_agrees_alloc_forced_only/`, `lib/asan_ubsan_halts_any_exit/` and `lib/asan_ubsan_agrees_alloc_forced_only/`, are under Apache-2.0 OR MIT, at the recipient's option: the licence texts and the notice are `LICENSES/anthropic-proofs-LICENSE`, `LICENSES/anthropic-proofs-LICENSE-MIT` and `LICENSES/anthropic-proofs-NOTICE` in the repository's top directory; each changed file carries one line under its licence header saying so, and a file that is byte for byte its source carries none. The proof files of `lib/plain_halts_any_exit/`, `lib/ubsan_halts_any_exit/`, `lib/ubsan_agrees_alloc_forced_only/`, `lib/asan_halts_any_exit/`, `lib/asan_agrees_alloc_forced_only/`, `lib/asan_ubsan_halts_any_exit/` and `lib/asan_ubsan_agrees_alloc_forced_only/` whose first line says that they state or restate instruction words of the task's compiled program carry that line in place of a licence header: those instruction words are object code of the components in the Licences table above, and the licences of those components apply to them (`LICENSES/anthropic-proofs-NOTICE`, class 3). The other files (in `lib/plain_halts_any_exit/`, `lib/ubsan_halts_any_exit/`, `lib/ubsan_agrees_alloc_forced_only/`, `lib/asan_halts_any_exit/`, `lib/asan_agrees_alloc_forced_only/`, `lib/asan_ubsan_halts_any_exit/`, `lib/asan_ubsan_agrees_alloc_forced_only/`, `lib/plain_halts/`, `lib/ubsan_halts/`, `lib/asan_halts/` and `lib/asan_ubsan_halts/`) were written for this repository, and they are under the repository's MIT licence (`LICENSE`).

Where the library comes from:

- Files of `lib/` whose licence lines name, as where they or the file they were made from came from, a file of each of these fuzz targets: `boost-beast/http_request` (`projects/boost-beast/http_request/proofs/`), `boost-json/fuzz_parse` (`projects/boost-json/fuzz_parse/proofs/`), `bzip2/bzip2_compress_target` (`projects/bzip2/bzip2_compress_target/proofs/`), `cjson/cjson_read_fuzzer` (`projects/cjson/cjson_read_fuzzer/proofs/`), `coturn/FuzzStunClient` (`projects/coturn/FuzzStunClient/proofs/`), `curl/fuzz_bufq` (`projects/curl/fuzz_bufq/proofs/`), `double-conversion/string_to_double_fuzzer` (`projects/double-conversion/string_to_double_fuzzer/proofs/`), `fast_float/from_chars` (`projects/fast_float/from_chars/proofs/`), `jsoncons/fuzz_bigint` (`projects/jsoncons/fuzz_bigint/proofs/`), `jsoncons/fuzz_bson_parser_max` (`projects/jsoncons/fuzz_bson_parser_max/proofs/`), `jsoncons/fuzz_json_cursor` (`projects/jsoncons/fuzz_json_cursor/proofs/`), `jsoncons/fuzz_json_encoder` (`projects/jsoncons/fuzz_json_encoder/proofs/`), `jsoncons/fuzz_msgpack_encoder` (`projects/jsoncons/fuzz_msgpack_encoder/proofs/`), `jsoncons/fuzz_ubjson_encoder` (`projects/jsoncons/fuzz_ubjson_encoder/proofs/`), `leptonica/bilateral_fuzzer` (`projects/leptonica/bilateral_fuzzer/proofs/`), `leptonica/colorfill_fuzzer` (`projects/leptonica/colorfill_fuzzer/proofs/`), `leptonica/pix_orient_fuzzer` (`projects/leptonica/pix_orient_fuzzer/proofs/`), `libpcap/fuzz_pcap` (`projects/libpcap/fuzz_pcap/proofs/`), `libreac/fuzz_boxreg` (`projects/libreac/fuzz_boxreg/proofs/`), `libreac/fuzz_ctrl` (`projects/libreac/fuzz_ctrl/proofs/`), `libreac/fuzz_pcap` (`projects/libreac/fuzz_pcap/proofs/`), `mbedtls/fuzz_pkcs7` (`projects/mbedtls/fuzz_pkcs7/proofs/`), `msgpack-c/unpack_pack_fuzzer` (`projects/msgpack-c/unpack_pack_fuzzer/proofs/`), `openssl/bignum` (`projects/openssl/bignum/proofs/`), `openssl/bndiv` (`projects/openssl/bndiv/proofs/`), `openssl/ct` (`projects/openssl/ct/proofs/`), `openssl/hashtable` (`projects/openssl/hashtable/proofs/`), `openssl/pem` (`projects/openssl/pem/proofs/`), `openssl/punycode` (`projects/openssl/punycode/proofs/`), `plugin-hostd/fuzz_reply` (`projects/plugin-hostd/fuzz_reply/proofs/`), `pupnp/FuzzHttp` (`projects/pupnp/FuzzHttp/proofs/`), `simdjson/fuzz_atpointer` (`projects/simdjson/fuzz_atpointer/proofs/`), `simdjson/fuzz_dump` (`projects/simdjson/fuzz_dump/proofs/`), `simdjson/fuzz_dump_raw_tape` (`projects/simdjson/fuzz_dump_raw_tape/proofs/`), `simdjson/fuzz_element` (`projects/simdjson/fuzz_element/proofs/`), `simdjson/fuzz_implementations` (`projects/simdjson/fuzz_implementations/proofs/`), `simdjson/fuzz_minifyimpl` (`projects/simdjson/fuzz_minifyimpl/proofs/`), `simdjson/fuzz_ondemand` (`projects/simdjson/fuzz_ondemand/proofs/`), `varnish/esi_parse_fuzzer` (`projects/varnish/esi_parse_fuzzer/proofs/`), `yajl-ruby/json_fuzzer` (`projects/yajl-ruby/json_fuzzer/proofs/`), `zlib/example_flush_fuzzer` (`projects/zlib/example_flush_fuzzer/proofs/`), `zlib/example_small_fuzzer` (`projects/zlib/example_small_fuzzer/proofs/`) and `zlib/zlib_uncompress2_fuzzer` (`projects/zlib/zlib_uncompress2_fuzzer/proofs/`). Files of `lib/` whose licence lines name a file of each of these fuzz targets in some other way than that: `zlib/checksum_fuzzer` (`projects/zlib/checksum_fuzzer/proofs/`), `zlib/compress_fuzzer` (`projects/zlib/compress_fuzzer/proofs/`) and `zlib/example_large_fuzzer` (`projects/zlib/example_large_fuzzer/proofs/`).
