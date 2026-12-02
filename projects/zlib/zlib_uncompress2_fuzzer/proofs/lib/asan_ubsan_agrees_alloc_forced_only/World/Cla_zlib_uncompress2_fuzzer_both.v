(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs *)
(** [Cla_zlib_uncompress2_fuzzer_both]: the names that the texts of this proof library use for the memory image of the ClassifierAAsanUbsan build.
    Each is an alias of the repository's image of that build, [OSSVerify.zlib.zlib_uncompress2_fuzzer.images.ClassifierAAsanUbsan], which the build makes
    from the ELF file that harness.yaml pins.  This file defines nothing new. *)
From OSSVerify.zlib.zlib_uncompress2_fuzzer.images Require ClassifierAAsanUbsan.
Module M := ClassifierAAsanUbsan.M.
Notation Cla_zlib_uncompress2_fuzzer_both_init_pc := ClassifierAAsanUbsan.ClassifierAAsanUbsan_init_pc (only parsing).
Notation Cla_zlib_uncompress2_fuzzer_both_loaded_segments := ClassifierAAsanUbsan.ClassifierAAsanUbsan_loaded_segments (only parsing).
Notation Cla_zlib_uncompress2_fuzzer_both_phdrs := ClassifierAAsanUbsan.ClassifierAAsanUbsan_phdrs (only parsing).
Notation Cla_zlib_uncompress2_fuzzer_both_seg_bytes_000 := ClassifierAAsanUbsan.ClassifierAAsanUbsan_seg_bytes_000 (only parsing).
Notation Cla_zlib_uncompress2_fuzzer_both_seg_bytes_001 := ClassifierAAsanUbsan.ClassifierAAsanUbsan_seg_bytes_001 (only parsing).
Notation Cla_zlib_uncompress2_fuzzer_both_seg_bytes_002 := ClassifierAAsanUbsan.ClassifierAAsanUbsan_seg_bytes_002 (only parsing).
Notation Cla_zlib_uncompress2_fuzzer_both_seg_bytes_003 := ClassifierAAsanUbsan.ClassifierAAsanUbsan_seg_bytes_003 (only parsing).
Notation Cla_zlib_uncompress2_fuzzer_both_segment_000 := ClassifierAAsanUbsan.ClassifierAAsanUbsan_segment_000 (only parsing).
Notation Cla_zlib_uncompress2_fuzzer_both_segment_001 := ClassifierAAsanUbsan.ClassifierAAsanUbsan_segment_001 (only parsing).
Notation Cla_zlib_uncompress2_fuzzer_both_segment_002 := ClassifierAAsanUbsan.ClassifierAAsanUbsan_segment_002 (only parsing).
Notation Cla_zlib_uncompress2_fuzzer_both_segment_003 := ClassifierAAsanUbsan.ClassifierAAsanUbsan_segment_003 (only parsing).
