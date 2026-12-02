(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs *)
(** [Clb_zlib_uncompress2_fuzzer_ubsan]: the names that the texts of this proof library use for the memory image of the ClassifierBUbsan build.
    Each is an alias of the repository's image of that build, [OSSVerify.zlib.zlib_uncompress2_fuzzer.images.ClassifierBUbsan], which the build makes
    from the ELF file that harness.yaml pins.  This file defines nothing new. *)
From OSSVerify.zlib.zlib_uncompress2_fuzzer.images Require ClassifierBUbsan.
Module M := ClassifierBUbsan.M.
Notation Clb_zlib_uncompress2_fuzzer_ubsan_init_pc := ClassifierBUbsan.ClassifierBUbsan_init_pc (only parsing).
Notation Clb_zlib_uncompress2_fuzzer_ubsan_loaded_segments := ClassifierBUbsan.ClassifierBUbsan_loaded_segments (only parsing).
Notation Clb_zlib_uncompress2_fuzzer_ubsan_phdrs := ClassifierBUbsan.ClassifierBUbsan_phdrs (only parsing).
Notation Clb_zlib_uncompress2_fuzzer_ubsan_seg_bytes_000 := ClassifierBUbsan.ClassifierBUbsan_seg_bytes_000 (only parsing).
Notation Clb_zlib_uncompress2_fuzzer_ubsan_seg_bytes_001 := ClassifierBUbsan.ClassifierBUbsan_seg_bytes_001 (only parsing).
Notation Clb_zlib_uncompress2_fuzzer_ubsan_seg_bytes_002 := ClassifierBUbsan.ClassifierBUbsan_seg_bytes_002 (only parsing).
Notation Clb_zlib_uncompress2_fuzzer_ubsan_seg_bytes_003 := ClassifierBUbsan.ClassifierBUbsan_seg_bytes_003 (only parsing).
Notation Clb_zlib_uncompress2_fuzzer_ubsan_segment_000 := ClassifierBUbsan.ClassifierBUbsan_segment_000 (only parsing).
Notation Clb_zlib_uncompress2_fuzzer_ubsan_segment_001 := ClassifierBUbsan.ClassifierBUbsan_segment_001 (only parsing).
Notation Clb_zlib_uncompress2_fuzzer_ubsan_segment_002 := ClassifierBUbsan.ClassifierBUbsan_segment_002 (only parsing).
Notation Clb_zlib_uncompress2_fuzzer_ubsan_segment_003 := ClassifierBUbsan.ClassifierBUbsan_segment_003 (only parsing).
