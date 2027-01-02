(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/World/Src_zlib_checksum_fuzzer_repro.v,
   SHA-256 076f61933f59f1bf648f68df8bf444180ca8fe253476407057cccfb905bcbc19; only the target's name and the library's
   path. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/World/Src_zlib_zlib_uncompress2_fuzzer_repro.v,
   SHA-256 f5f472a0a546bf40848cb74e66a90a8f6778123ee8776994f6f4ce7c8eca5bb1; with the module paths of this target. *)
(** [Src_zlib_zlib_uncompress3_fuzzer_repro]: the names that the texts of this proof library use for the memory image of the Plain build.
    Each is an alias of the repository's image of that build, [OSSVerify.zlib.zlib_uncompress3_fuzzer.images.Plain], which the build makes
    from the ELF file that harness.yaml pins.  This file defines nothing new. *)
From OSSVerify.zlib.zlib_uncompress3_fuzzer.images Require Plain.
Module M := Plain.M.
Notation Src_zlib_zlib_uncompress3_fuzzer_repro_loaded_segments := Plain.Plain_loaded_segments (only parsing).
Notation Src_zlib_zlib_uncompress3_fuzzer_repro_seg_bytes_003 := Plain.Plain_seg_bytes_003 (only parsing).
Notation Src_zlib_zlib_uncompress3_fuzzer_repro_segment_000 := Plain.Plain_segment_000 (only parsing).
Notation Src_zlib_zlib_uncompress3_fuzzer_repro_segment_001 := Plain.Plain_segment_001 (only parsing).
Notation Src_zlib_zlib_uncompress3_fuzzer_repro_segment_002 := Plain.Plain_segment_002 (only parsing).
Notation Src_zlib_zlib_uncompress3_fuzzer_repro_segment_003 := Plain.Plain_segment_003 (only parsing).
