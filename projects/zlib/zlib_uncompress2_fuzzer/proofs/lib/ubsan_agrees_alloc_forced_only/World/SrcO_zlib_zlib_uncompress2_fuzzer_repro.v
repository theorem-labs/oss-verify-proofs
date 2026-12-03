(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs *)
(** [SrcO_zlib_zlib_uncompress2_fuzzer_repro]: the names that the texts of this proof library use for the memory image of the PlainOriginal build.
    Each is an alias of the repository's image of that build, [OSSVerify.zlib.zlib_uncompress2_fuzzer.images.PlainOriginal], which the build makes
    from the ELF file that harness.yaml pins.  This file defines nothing new. *)
From OSSVerify.zlib.zlib_uncompress2_fuzzer.images Require PlainOriginal.
Module M := PlainOriginal.M.
Notation SrcO_zlib_zlib_uncompress2_fuzzer_repro_init_pc := PlainOriginal.PlainOriginal_init_pc (only parsing).
Notation SrcO_zlib_zlib_uncompress2_fuzzer_repro_loaded_segments := PlainOriginal.PlainOriginal_loaded_segments (only parsing).
Notation SrcO_zlib_zlib_uncompress2_fuzzer_repro_phdrs := PlainOriginal.PlainOriginal_phdrs (only parsing).
Notation SrcO_zlib_zlib_uncompress2_fuzzer_repro_seg_bytes_000 := PlainOriginal.PlainOriginal_seg_bytes_000 (only parsing).
Notation SrcO_zlib_zlib_uncompress2_fuzzer_repro_seg_bytes_001 := PlainOriginal.PlainOriginal_seg_bytes_001 (only parsing).
Notation SrcO_zlib_zlib_uncompress2_fuzzer_repro_seg_bytes_002 := PlainOriginal.PlainOriginal_seg_bytes_002 (only parsing).
Notation SrcO_zlib_zlib_uncompress2_fuzzer_repro_seg_bytes_003 := PlainOriginal.PlainOriginal_seg_bytes_003 (only parsing).
Notation SrcO_zlib_zlib_uncompress2_fuzzer_repro_segment_000 := PlainOriginal.PlainOriginal_segment_000 (only parsing).
Notation SrcO_zlib_zlib_uncompress2_fuzzer_repro_segment_001 := PlainOriginal.PlainOriginal_segment_001 (only parsing).
Notation SrcO_zlib_zlib_uncompress2_fuzzer_repro_segment_002 := PlainOriginal.PlainOriginal_segment_002 (only parsing).
Notation SrcO_zlib_zlib_uncompress2_fuzzer_repro_segment_003 := PlainOriginal.PlainOriginal_segment_003 (only parsing).
