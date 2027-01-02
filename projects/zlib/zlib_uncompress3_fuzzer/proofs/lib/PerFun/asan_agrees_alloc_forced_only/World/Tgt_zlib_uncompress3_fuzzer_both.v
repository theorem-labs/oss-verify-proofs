(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/World/Tgt_checksum_fuzzer_both.v, SHA-256
   dfe6672fd4fda0ee47f7d9a9efbb804f569fc8ef7bd869f60ccf7b1e0e2b2009; only the target's name and the library's path. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/World/Tgt_zlib_uncompress2_fuzzer_both.v,
   SHA-256 670a6199a180ad35184f3447fa03dd5698e7f9c046118e93baa1ce15d3d0ce65; with the module paths of this target. *)
(** [Tgt_zlib_uncompress3_fuzzer_both]: the names that the texts of this proof library use for the memory image of the AsanUbsan build.
    Each is an alias of the repository's image of that build, [OSSVerify.zlib.zlib_uncompress3_fuzzer.images.AsanUbsan], which the build makes
    from the ELF file that harness.yaml pins.  This file defines nothing new. *)
From OSSVerify.zlib.zlib_uncompress3_fuzzer.images Require AsanUbsan.
Module M := AsanUbsan.M.
Notation Tgt_zlib_uncompress3_fuzzer_both_loaded_segments := AsanUbsan.AsanUbsan_loaded_segments (only parsing).
Notation Tgt_zlib_uncompress3_fuzzer_both_seg_bytes_002 := AsanUbsan.AsanUbsan_seg_bytes_002 (only parsing).
Notation Tgt_zlib_uncompress3_fuzzer_both_seg_bytes_003 := AsanUbsan.AsanUbsan_seg_bytes_003 (only parsing).
Notation Tgt_zlib_uncompress3_fuzzer_both_segment_000 := AsanUbsan.AsanUbsan_segment_000 (only parsing).
Notation Tgt_zlib_uncompress3_fuzzer_both_segment_001 := AsanUbsan.AsanUbsan_segment_001 (only parsing).
Notation Tgt_zlib_uncompress3_fuzzer_both_segment_002 := AsanUbsan.AsanUbsan_segment_002 (only parsing).
Notation Tgt_zlib_uncompress3_fuzzer_both_segment_003 := AsanUbsan.AsanUbsan_segment_003 (only parsing).
