(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/World/Tgt_checksum_fuzzer_ubsan.v, SHA-256
   254dcd195c7f3c2ca2b88fa33e77e2dd71b02c5f0565c0f4707d2f165ce120fc; only the target's name and the library's path. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/World/Tgt_zlib_uncompress2_fuzzer_ubsan.v,
   SHA-256 5cd60150b9a6ebc616d9b1ff99e88f001dc31892e6b70b6288a2a9fca4e83d71; with the module paths of this target. *)
(** [Tgt_zlib_uncompress3_fuzzer_ubsan]: the names that the texts of this proof library use for the memory image of the Ubsan build.
    Each is an alias of the repository's image of that build, [OSSVerify.zlib.zlib_uncompress3_fuzzer.images.Ubsan], which the build makes
    from the ELF file that harness.yaml pins.  This file defines nothing new. *)
From OSSVerify.zlib.zlib_uncompress3_fuzzer.images Require Ubsan.
Module M := Ubsan.M.
Notation Tgt_zlib_uncompress3_fuzzer_ubsan_loaded_segments := Ubsan.Ubsan_loaded_segments (only parsing).
Notation Tgt_zlib_uncompress3_fuzzer_ubsan_seg_bytes_003 := Ubsan.Ubsan_seg_bytes_003 (only parsing).
Notation Tgt_zlib_uncompress3_fuzzer_ubsan_segment_000 := Ubsan.Ubsan_segment_000 (only parsing).
Notation Tgt_zlib_uncompress3_fuzzer_ubsan_segment_001 := Ubsan.Ubsan_segment_001 (only parsing).
Notation Tgt_zlib_uncompress3_fuzzer_ubsan_segment_002 := Ubsan.Ubsan_segment_002 (only parsing).
Notation Tgt_zlib_uncompress3_fuzzer_ubsan_segment_003 := Ubsan.Ubsan_segment_003 (only parsing).
