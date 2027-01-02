(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/World/SrcO_zlib_zlib_uncompress2_fuzzer_repro.v,
   SHA-256 20fb9ae2c0f8a9468abf2a909d7892514cf7fef5777bce7f324ebf9ddfa224ae; stated over the image's own segments in
   place of one run's. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/World/SrcO_zlib_zlib_uncompress2_fuzzer_repro.v,
   SHA-256 c033ffa59ea5f7f6a3b9d5f916f536325d93be9de6487f387dc4761f696e3de7; with the module paths of this target. *)
(** [SrcO_zlib_zlib_uncompress3_fuzzer_repro]: the names that the texts of this proof library use for the memory image of the PlainOriginal build.
    Each is an alias of the repository's image of that build, [OSSVerify.zlib.zlib_uncompress3_fuzzer.images.PlainOriginal], which the build makes
    from the ELF file that harness.yaml pins.  This file defines nothing new. *)
From OSSVerify.zlib.zlib_uncompress3_fuzzer.images Require PlainOriginal.
Module M := PlainOriginal.M.
Notation SrcO_zlib_zlib_uncompress3_fuzzer_repro_loaded_segments := PlainOriginal.PlainOriginal_loaded_segments (only parsing).
Notation SrcO_zlib_zlib_uncompress3_fuzzer_repro_seg_bytes_003 := PlainOriginal.PlainOriginal_seg_bytes_003 (only parsing).
Notation SrcO_zlib_zlib_uncompress3_fuzzer_repro_segment_000 := PlainOriginal.PlainOriginal_segment_000 (only parsing).
Notation SrcO_zlib_zlib_uncompress3_fuzzer_repro_segment_001 := PlainOriginal.PlainOriginal_segment_001 (only parsing).
Notation SrcO_zlib_zlib_uncompress3_fuzzer_repro_segment_002 := PlainOriginal.PlainOriginal_segment_002 (only parsing).
Notation SrcO_zlib_zlib_uncompress3_fuzzer_repro_segment_003 := PlainOriginal.PlainOriginal_segment_003 (only parsing).
