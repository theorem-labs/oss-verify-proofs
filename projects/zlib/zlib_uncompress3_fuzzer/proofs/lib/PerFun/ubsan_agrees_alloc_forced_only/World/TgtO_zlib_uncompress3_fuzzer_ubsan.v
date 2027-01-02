(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/World/TgtO_zlib_uncompress2_fuzzer_ubsan.v,
   SHA-256 12cfad3f61b7128da918fa8cb61beb731e4b6b152ff789601026ae9ed245345a; stated over the image's own segments in
   place of one run's. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/World/TgtO_zlib_uncompress2_fuzzer_ubsan.v,
   SHA-256 36420ef60cd2a643f6ac3e170dc18160ad0b8a6d213d61644a7158b9748b32aa; with the module paths of this target. *)
(** [TgtO_zlib_uncompress3_fuzzer_ubsan]: the names that the texts of this proof library use for the memory image of the UbsanOriginal build.
    Each is an alias of the repository's image of that build, [OSSVerify.zlib.zlib_uncompress3_fuzzer.images.UbsanOriginal], which the build makes
    from the ELF file that harness.yaml pins.  This file defines nothing new. *)
From OSSVerify.zlib.zlib_uncompress3_fuzzer.images Require UbsanOriginal.
Module M := UbsanOriginal.M.
Notation TgtO_zlib_uncompress3_fuzzer_ubsan_loaded_segments := UbsanOriginal.UbsanOriginal_loaded_segments (only parsing).
Notation TgtO_zlib_uncompress3_fuzzer_ubsan_seg_bytes_003 := UbsanOriginal.UbsanOriginal_seg_bytes_003 (only parsing).
Notation TgtO_zlib_uncompress3_fuzzer_ubsan_segment_000 := UbsanOriginal.UbsanOriginal_segment_000 (only parsing).
Notation TgtO_zlib_uncompress3_fuzzer_ubsan_segment_001 := UbsanOriginal.UbsanOriginal_segment_001 (only parsing).
Notation TgtO_zlib_uncompress3_fuzzer_ubsan_segment_002 := UbsanOriginal.UbsanOriginal_segment_002 (only parsing).
Notation TgtO_zlib_uncompress3_fuzzer_ubsan_segment_003 := UbsanOriginal.UbsanOriginal_segment_003 (only parsing).
