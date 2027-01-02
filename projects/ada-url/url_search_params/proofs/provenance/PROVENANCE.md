# How the binaries of `ada-url/url_search_params` were built

Generated from `PROVENANCE.yaml` beside this file. The build files are in `port/` (the OSS Verify port's files for the project and the manifest its `PYTHONPATH=src python3 -P -m oss_verify check --twice` wrote) and the licence texts in `LICENSES/`.

| | |
|---|---|
| Upstream | https://github.com/ada-url/ada at `e67544784e8df244a7d999f7423bc8680b9ccdca` (4.0.0) |
| OSS-Fuzz project | https://github.com/google/oss-fuzz `projects/ada-url` at `bd2ce21991a9` |
| Entry point | `LLVMFuzzerTestOneInput` |
| Harness | `source/url_search_params.cc` from https://github.com/ada-url/ada `fuzz/url_search_params.cc` at `e67544784e8d`; unmodified; licence NOASSERTION |
| Port | `theorem-labs/oss-verify` `projects/ada-url` at `010be1d8e98ed9e3e973f8ce8c05e0c7aee9e295`, with `src/`, `seeds/` and `infra/` of main at `ebc7b7f23463ea90c7cae01e0afb0143db7ff06d`; archive `ada-url-port.tar.zst` (sha256 `f20873e49b73d8539c9510b3c1ae4d589a9176317c47c24afdb4c57c63f4088c`) |
| Build system | build.sh (clang++; each fuzz target is compiled as one translation unit that includes the library's sources, and ada's CMake build is not used) |
| Patches to the library | none |
| Compilers | clang 20.1.8 |
| Builder image | `ghcr.io/theorem-labs/oss-fuzz-theorems-toolchain@sha256:6a6b4816865c7ec61801ae0fcab6d9c81a599ffcb20616576a9c668abd8b0a7b` |
| Source code | `ada-url-src.tar.zst`, `ada-url-src.MANIFEST.tsv`, `ada-url-port.tar.zst` |

## Binaries

| build | file | bytes | sha256 |
|---|---|---|---|
| plain | `url_search_params.plain` | 675896 | `3e9e10bf92fda038038a949916c0bf841a8390ee36c1d0f7ce5fd6a290eccfcc` |
| ubsan | `url_search_params.ubsan` | 741528 | `fb340917e08f8367035037202147ac4a342b6af23b03e16ffaa3af9bd179b0ba` |
| asan | `url_search_params.asan` | 1566936 | `100d5bea23863b53cc5e3fa7e47bb37a6a0712319a7a47ca33416e028103b2dc` |
| asan-ubsan | `url_search_params.asan-ubsan` | 1635480 | `cf748dd030985d99b19568527fd8899ff2d3761fe0c5074146fd8987d9d4a72c` |

## Licences

| component | licence | texts |
|---|---|---|
| ada-url | Apache-2.0 OR MIT | LICENSES/ada-url-LICENSE-APACHE, LICENSES/ada-url-LICENSE-MIT |
| musl libc (static) | MIT | LICENSES/musl-COPYRIGHT |
| LLVM runtimes: compiler-rt builtins and libunwind; in ASan builds the sanitizer runtime; libc++ and libc++abi in every build | Apache-2.0 WITH LLVM-exception | LICENSES/llvm-compiler-rt-LICENSE.TXT, LICENSES/llvm-libunwind-LICENSE.TXT, LICENSES/llvm-libcxx-LICENSE.TXT, LICENSES/llvm-libcxxabi-LICENSE.TXT |
| static-asan patches compiled into the ASan runtime and musl | MIT | LICENSES/static-asan-LICENSE |
| the OSS Verify port's driver (infra/base-builder/driver/: cli.c, adapter.c and the headers they include, and the seals wrap_getenv.c, wrap_mkstemp.c and wrap_getpid.c), linked into every build | MIT OR Apache-2.0 | LICENSES/oss-verify-MIT.txt, LICENSES/oss-verify-LICENSE |

## Rebuild

- the port's projects/ada-url/ at 010be1d8 with src/, seeds/ and infra/ of oss-verify's main at ebc7b7f2 (the commit b1696660 port-commit makes of them; oss_verifier.modified: false), PYTHONPATH=src python3 -P -m oss_verify check --twice ada-url on the builder image: all 36 binaries of the 9 harnesses identical in the second build (port/manifest.yaml, rebuild.result identical), with these SHA-256s
- ada-url-bin.tar.zst and the source assets packed by tools/enroll/assets.py from those files; every member of ada-url-src.tar.zst is a git blob of an upstream tree its MANIFEST names
- each build's uninstrumented list in projects/ada-url/url_search_params/harness.yaml is the base's, carried from that file at a commit the public repository does not hold, because every build's SHA-256 equals the one the base pins: the lists the port's PYTHONPATH=src python3 -P -m oss_verify check --twice made for this build are in port/manifest.yaml
