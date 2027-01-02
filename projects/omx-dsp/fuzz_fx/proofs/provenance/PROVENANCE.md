# How the binaries of `omx-dsp/fuzz_fx` were built

Generated from `PROVENANCE.yaml` beside this file. The build files are in `port/` (the OSS Verify port's files for the project and the manifest its `tools/check --twice` wrote) and the licence texts in `LICENSES/`.

| | |
|---|---|
| Upstream | https://github.com/FreeMixer/omx-dsp at `a0ee1dfeefff63c25bf37e95d31683ec12c0f690` (0.27.0) |
| OSS-Fuzz project | none |
| Entry point | `LLVMFuzzerTestOneInput` |
| Harness | `source/fuzz_fx.c` from https://github.com/FreeMixer/omx-dsp `fuzz/fuzz_fx.c` at `a0ee1dfeefff`; unmodified; licence GPL-3.0-or-later |
| Port | `theorem-labs/oss-verify` `projects/omx-dsp` at `e50b6f9cb4bf28b71ec22ad478d23f15406164f5`, with `tools/` and `infra/` of main at `3237208ba06d5849cf6b7f5fcb5ab96746629cde`; archive `omx-dsp-port.tar.zst` (sha256 `123b5f6071ee37e1a5d80ecff8d7617d7ea699a026d4466178a86404524ad266`) |
| Build system | build.sh (clang, ar; omx-dsp's Makefile is not used) |
| Patches to the library | none |
| Compilers | clang 20.1.8 |
| Builder image | `ghcr.io/theorem-labs/oss-fuzz-theorems-toolchain@sha256:6a6b4816865c7ec61801ae0fcab6d9c81a599ffcb20616576a9c668abd8b0a7b` |
| Source code | `omx-dsp-src.tar.zst`, `omx-dsp-src.MANIFEST.tsv`, `omx-dsp-port.tar.zst` |

## Binaries

| build | file | bytes | sha256 |
|---|---|---|---|
| plain | `fuzz_fx.plain` | 375984 | `1083e4d883d0c42f4434ef619122cc97e3891d849d2f20c0851667f54108e46e` |
| ubsan | `fuzz_fx.ubsan` | 418080 | `b17d82540ad0871e2e74c10bb8afda0838c09d3b9f8e71dbba792256337b640f` |
| asan | `fuzz_fx.asan` | 1357288 | `be8b0c8fb7a21c6f3934e3bcf2492d7708ca7fcf56e62f8ef81190a91ee79ef9` |
| asan-ubsan | `fuzz_fx.asan-ubsan` | 1392424 | `ac9de8da282e15d45d424cd3194a816aebbb95e0c95b8074d194dc9c68848f17` |

## Licences

| component | licence | texts |
|---|---|---|
| omx-dsp | GPL-3.0-or-later | LICENSES/omx-dsp-LICENSE |
| omx-contract | GPL-3.0-or-later | LICENSES/omx-contract-LICENSE |
| musl libc (static) | MIT | LICENSES/musl-COPYRIGHT |
| LLVM runtimes: compiler-rt builtins; in ASan builds the sanitizer runtime and libunwind | Apache-2.0 WITH LLVM-exception | LICENSES/llvm-compiler-rt-LICENSE.TXT, LICENSES/llvm-libunwind-LICENSE.TXT |
| static-asan patches compiled into the ASan runtime and musl | MIT | LICENSES/static-asan-LICENSE |
| the OSS Verify port's driver (infra/base-builder/driver/: cli.c, adapter.c and the headers they include, and the seals wrap_getenv.c, wrap_mkstemp.c and wrap_getpid.c), linked into every build | MIT OR Apache-2.0 | LICENSES/oss-verify-MIT.txt, LICENSES/oss-verify-LICENSE |

## Rebuild

- the port's projects/omx-dsp/ at e50b6f9c with tools/ and infra/ of oss-verify's main at 3237208b (the commit c6468ed8 port-commit makes of them; oss_verifier.modified: false), tools/check --twice omx-dsp on the builder image: all 24 binaries of the 6 harnesses identical in the second build (port/manifest.yaml, rebuild.result identical), with these SHA-256s
- omx-dsp-bin.tar.zst and the source assets packed by tools/enroll/assets.py from those files; every member of omx-dsp-src.tar.zst is a git blob of an upstream tree its MANIFEST names
