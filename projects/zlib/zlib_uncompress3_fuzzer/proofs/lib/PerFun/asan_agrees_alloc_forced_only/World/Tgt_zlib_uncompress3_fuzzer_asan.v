(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/World/Tgt_checksum_fuzzer_asan.v, SHA-256
   1442f998ab9233f858bc1c3f75b198621fb6bf0885b7de0e31191a30f8060401; only the target's name and the library's path. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/World/Tgt_zlib_uncompress2_fuzzer_asan.v,
   SHA-256 f7cf319cb80bf91ec717f3d3cf7f3a42851de97b4644c0d5e05b3248ac65cd23; with the module paths of this target. *)
(** [Tgt_zlib_uncompress3_fuzzer_asan]: the names that the texts of this proof library use for the memory image of the Asan build.
    Each is an alias of the repository's image of that build, [OSSVerify.zlib.zlib_uncompress3_fuzzer.images.Asan], which the build makes
    from the ELF file that harness.yaml pins.  This file defines nothing new. *)
From OSSVerify.zlib.zlib_uncompress3_fuzzer.images Require Asan.
Module M := Asan.M.
Notation Tgt_zlib_uncompress3_fuzzer_asan_loaded_segments := Asan.Asan_loaded_segments (only parsing).
Notation Tgt_zlib_uncompress3_fuzzer_asan_seg_bytes_002 := Asan.Asan_seg_bytes_002 (only parsing).
Notation Tgt_zlib_uncompress3_fuzzer_asan_seg_bytes_003 := Asan.Asan_seg_bytes_003 (only parsing).
Notation Tgt_zlib_uncompress3_fuzzer_asan_segment_000 := Asan.Asan_segment_000 (only parsing).
Notation Tgt_zlib_uncompress3_fuzzer_asan_segment_001 := Asan.Asan_segment_001 (only parsing).
Notation Tgt_zlib_uncompress3_fuzzer_asan_segment_002 := Asan.Asan_segment_002 (only parsing).
Notation Tgt_zlib_uncompress3_fuzzer_asan_segment_003 := Asan.Asan_segment_003 (only parsing).
