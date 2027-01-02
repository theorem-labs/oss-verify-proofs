# How the binaries of `ffmpeg/ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer` were built

Generated from `PROVENANCE.yaml` beside this file. The build files are in `recipe/` (`recipe/MANIFEST.tsv` lists them) and the licence texts in `LICENSES/`.

| | |
|---|---|
| Upstream | https://github.com/FFmpeg/FFmpeg at `bbd37149e4b1bd9730a70f06b72d1c1f9b95bc0f` |
| OSS-Fuzz project | https://github.com/google/oss-fuzz `projects/ffmpeg` at `bd2ce21991a9` |
| Entry point | `LLVMFuzzerTestOneInput` |
| Harness | `source/target_dec_fuzzer.c` from https://github.com/FFmpeg/FFmpeg `tools/target_dec_fuzzer.c` at `bbd37149e4b1`; unmodified; licence LGPL-2.1-or-later |
| Recipe | `recipe.tar.zst` of release `v2026.10.0-src` (sha256 `0339bf3221b15cd39513d46abe99062bac9cce874ed7ba5947753f75b6219ae5`), target `ffmpeg-ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer` |
| Build system | custom |
| Patches to the library | none |
| Compiler | clang 20.1.8 |
| Builder image | `ghcr.io/theorem-labs/oss-fuzz-theorems-toolchain@sha256:6a6b4816865c7ec61801ae0fcab6d9c81a599ffcb20616576a9c668abd8b0a7b` |
| Static AddressSanitizer | https://github.com/theorem-labs/static-asan at `b05061352064fa2be1813ac5429149f3de5f057d` (the published source of the compiler image's static AddressSanitizer: its toolchain/ and patches/ are those the image was built from, with comments and patch descriptions edited for publication (toolchain-src.tar.zst holds this commit). Building it gives the image's libclang_rt.builtins.a and musl libc.a byte for byte; its libclang_rt.asan.a and asan_cxx.a differ from the image's only in DWARF line tables, which --strip-all removes from the binaries) |
| Source code | https://github.com/theorem-labs/oss-verify-proofs/releases/tag/v2026.10.0-src: `ffmpeg-src.tar.zst`, `ffmpeg-src.MANIFEST.tsv`; https://github.com/theorem-labs/oss-verify-proofs/releases/tag/v2026.10.0-src: `recipe.tar.zst` |

## Binaries

| build | file | bytes | sha256 |
|---|---|---|---|
| plain | `ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.plain` | 1981112 | `81a22ee1c4874e99f0d43dcb308c21ce491d207bbed42299a0defc74a28ced45` |
| asan | `ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.asan` | 5614296 | `4df29ad4a33fb1ea7f8a7dd1224555dd72730acc51c7ddb9c52ab3855a4ecc39` |
| ubsan | `ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.ubsan` | 2280760 | `122ee170bca4340e882ed1ce74a59c410edd78f8bbbbea4ee825c488bcd7f087` |
| asan-ubsan | `ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.asan-ubsan` | 5853368 | `dfbb7b4ab8b35d5227275321e4418d425cca091aeba4cbd412645779b20a6343` |

## Licences

| component | licence | texts |
|---|---|---|
| FFmpeg (libavcodec, libavutil, libswresample, and the harness tools/target_dec_fuzzer.c) | GPL-2.0-or-later | LICENSES/ffmpeg-COPYING.GPLv2, LICENSES/ffmpeg-COPYING.LGPLv2.1 |
| musl libc (static) | MIT | LICENSES/musl-COPYRIGHT |
| LLVM runtimes: compiler-rt builtins; in ASan builds the sanitizer runtime and libunwind | Apache-2.0 WITH LLVM-exception | LICENSES/llvm-compiler-rt-LICENSE.TXT, LICENSES/llvm-libunwind-LICENSE.TXT |
| static-asan patches compiled into the ASan runtime and musl | MIT | LICENSES/static-asan-LICENSE |
| Theorem Labs file-input driver and build recipe (recipe/src/, recipe/targets/*/plugin.c) | MIT | LICENSES/oss-fuzz-theorems-LICENSE |

## Rebuild

- the four binaries are the ones release v2026.10.0 published, as projects/ffmpeg/ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer/harness.yaml pins them by sha256 and bytes, and this record's binaries block repeats those pins; this record was written without a rebuild of them

## The proofs' licence

The proof files of this entry point were contributed by Trevor Hansen in https://github.com/theorem-labs/oss-verify-proofs/pull/53 (head e4a2a07ac1376eb33b746437774c3a1165a0c649). Theorem Labs has changed comments of these files since then, licence lines among them, and nothing else. Part of its Rocq files are copies, whole or in part, of files of other fuzz targets of this repository, which proofs.sources below names; the others were written for this fuzz target or come from the contributor's own proofs about other FFmpeg fuzz targets, which this repository does not hold. The files of ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer come in turn mostly from zlib/checksum_fuzzer and, through it, from cgif/cgif_file_fuzzer and cgif/cgif_rgb_fuzzer, as the lines under the licence lines of each file say; the build record of ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer says from which package those cgif files came.

Where the library comes from:

- lib/Reusable/, lib/NativeWorld/, lib/ProofKit/, lib/Exp/, lib/RunSegmentsPrototype/NativeSuffix.v, lib/VFinish/ExactBlocks.v, lib/ZImage.v, lib/ZTraceSpec.v and lib/TraceHalting.v: the files whose first lines name a file of the fuzz target ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer (projects/ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer/proofs/) were copied or adapted from it, whole or in part, as it stood at theorem-labs/oss-verify-proofs@4da4174b4167 or before. Most of those under lib/NativeWorld/ are also restated over a context, lib/NativeWorld/NativeRunImage.v, that holds the run's image.
- lib/Exp/Rea*.v and lib/NativeWorld/Exp/Rea*.v: the files with a line that begins `Rea port:` were copied or restated from the fuzz target omx-clap-core/fuzz_state (projects/omx-clap-core/fuzz_state/proofs/lib/).
- lib/Exp/EngAmo.v: its theorem amo_step_sound was made from sym_step_sh_soundP of omx-clap-core/fuzz_state (projects/omx-clap-core/fuzz_state/proofs/lib/Reusable/YP0i.v).
- lib/NativeWorld/Exp/CfgSnd.v: its lemma u64r is u64_range' of cgif/cgif_file_fuzzer (projects/cgif/cgif_file_fuzzer/proofs/lib/UI1y.v).
- lib/NativeWorld/Exp/Canon/OkHelpP.v: its lemmas in_wrange_agree and all_disjoint_app are those of omx-clap-core/fuzz_state (projects/omx-clap-core/fuzz_state/proofs/lib/Reusable/YCbn.v and A/AFhm.v).
- lib/NativeWorld/Exp/DrvSound.v: its lemma tset_const04 was copied from cgif/cgif_file_fuzzer (projects/cgif/cgif_file_fuzzer/proofs/lib/YO01.v).
- files of lib/ whose licence lines name, as where the file they were made from came from, a file of each of these fuzz targets: zlib/checksum_fuzzer (projects/zlib/checksum_fuzzer/proofs/), cgif/cgif_file_fuzzer (projects/cgif/cgif_file_fuzzer/proofs/), cgif/cgif_rgb_fuzzer (projects/cgif/cgif_rgb_fuzzer/proofs/), omx-clap-core/fuzz_preset (projects/omx-clap-core/fuzz_preset/proofs/) and libreac/fuzz_boxreg (projects/libreac/fuzz_boxreg/proofs/).
- the other files of lib/, and plain_halts/Proof.v: from the contributor. Where one of them carries Anthropic's copyright line, its comments say which proofs it follows.

Their licence: Apache-2.0 OR MIT for the files that carry Anthropic's copyright line and that tag. MIT, this repository's licence (LICENSE), for those tagged MIT and for the files with no licence lines, but for the ones that open with the one-line comment `Machine-generated data computed from the task's compiled program image`. Those hold data of the program and carry no licence lines of their own (requirement 7 of docs/adding-a-proof.md, case 1).

Apache-2.0 OR MIT is at the recipient's option: the licence texts and the notice are `LICENSES/anthropic-proofs-LICENSE`, `LICENSES/anthropic-proofs-LICENSE-MIT` and `LICENSES/anthropic-proofs-NOTICE` in the repository's top directory; each changed file that carries Anthropic's copyright line says so in a comment. Most say it in a line under the licence lines. Some files lib/NativeWorld/Exp/Rea*.v say it further down, in a line that begins with the words Rea port. lib/ProofKit/Allocator/PlacementCapacity.v says from which proofs it was extracted.

## Compiler and linker flags

As written in the recipe; a library's own build system adds its flags after these (e.g. CMake Release appends -O3 -DNDEBUG), see the pin and recipes.sh.

```
recipe/tools/build-body.sh:58: OFT_NO_BUILTIN_ALLOC="-fno-builtin-malloc -fno-builtin-calloc -fno-builtin-realloc -fno-builtin-reallocarray -fno-builtin-free -fno-builtin-aligned_alloc -fno-builtin-posix_memalign -fno-builtin-memalign -fno-builtin-valloc -fno-builtin-strdup -fno-builtin-strndup"
recipe/tools/build-body.sh:59: BASE_CFLAGS="-march=rv64g -mabi=lp64d -Os -g -ffunction-sections -fdata-sections -fno-stack-protector -fno-plt -Wdate-time $OFT_NO_BUILTIN_ALLOC"
recipe/tools/build-body.sh:65: SAN=""
recipe/tools/build-body.sh:560: SAN="-fsanitize=address"
recipe/tools/build-body.sh:577: SAN="-fsanitize=address -fsanitize=undefined -fno-sanitize-recover=all -fsanitize-trap=all -fno-sanitize=function"
recipe/tools/build-body.sh:586: SAN="-fsanitize=undefined -fno-sanitize-recover=all -fsanitize-trap=all -fno-sanitize=function"
recipe/tools/build-body.sh:590: SAN=""
recipe/tools/build-body.sh:618: CFLAGS="$BASE_CFLAGS $SAN -fmacro-prefix-map=$LIBROOT/=/work/build/lib/FLAVOUR/"
recipe/tools/build-body.sh:431: 'clang --config=/opt/asan-static/musl.cfg'
recipe/tools/build-body.sh:441: 'clang++ --config=/opt/asan-static/musl.cfg -stdlib=libc++'
recipe/tools/build-body.sh:478: SEALED_CFG=/opt/asan-static/asan-musl-sealed.cfg
recipe/tools/build-body.sh:1019: SILENT_LD=""
recipe/tools/build-body.sh:1021: SILENT_LD="-Wl,--defsym=__sanitizer_silent_reports=1"
recipe/tools/build-body.sh:1027: SILENT_LD=""
recipe/tools/build-body.sh:1049: "$CC" $BASE_CFLAGS -static -no-pie -Wl,--gc-sections ${OFT_STRIP--Wl,--strip-all} \
recipe/tools/build-body.sh:1054: "$CC" $BASE_CFLAGS -static -no-pie -Wl,--gc-sections ${OFT_STRIP--Wl,--strip-all} \
recipe/targets/ffmpeg-ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer/pin:40: LIB_CFLAGS=""
recipe/targets/ffmpeg-ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer/pin:77: FF_DEFINES="-DFFMPEG_DECODER=zero12v"
recipe/targets/ffmpeg-ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer/pin:83: cfg="--enable-gpl --enable-nonfree"
recipe/targets/ffmpeg-ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer/pin:84: cfg="$cfg --disable-libdrm --disable-muxers --disable-protocols --disable-demuxer=rtp,rtsp,sdp"
recipe/targets/ffmpeg-ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer/pin:85: cfg="$cfg --disable-devices --enable-demuxers"
recipe/targets/ffmpeg-ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer/pin:94: && ./configure --enable-cross-compile --target-os=linux --arch=riscv64 \
recipe/targets/ffmpeg-ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer/pin:95: --cc="$CC" --cxx="$(oft_cxx)" --ar="$CHOST-ar" --nm="$CHOST-nm" \
recipe/targets/ffmpeg-ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer/pin:96: --ranlib="$CHOST-ranlib" --strip="$CHOST-strip" --pkg-config=pkg-config \
recipe/targets/ffmpeg-ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer/pin:97: --host-cc=/usr/bin/cc --extra-cflags="$CFLAGS" --extra-cxxflags="$(oft_cxxflags)" \
recipe/targets/ffmpeg-ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer/pin:98: --prefix="${OFT_PREFIX:?build.sh sets the flavour-independent install prefix}" \
recipe/targets/ffmpeg-ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer/pin:99: --pkg-config-flags=--static --enable-ossfuzz --optflags=-O1 \
recipe/targets/ffmpeg-ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer/pin:100: --disable-shared --disable-doc --disable-programs --disable-asm $cfg \
```
