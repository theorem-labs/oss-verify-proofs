(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs *)
(** [Cla_zlib_uncompress2_fuzzer_ubsan]: the names that the texts of this proof library use for the memory image of the ClassifierAUbsan build.
    Each is an alias of the repository's image of that build, [OSSVerify.zlib.zlib_uncompress2_fuzzer.images.ClassifierAUbsan], which the build makes
    from the ELF file that harness.yaml pins.  This file defines nothing new. *)
From OSSVerify.zlib.zlib_uncompress2_fuzzer.images Require ClassifierAUbsan.
Module M := ClassifierAUbsan.M.
Notation Cla_zlib_uncompress2_fuzzer_ubsan_init_pc := ClassifierAUbsan.ClassifierAUbsan_init_pc (only parsing).
Notation Cla_zlib_uncompress2_fuzzer_ubsan_loaded_segments := ClassifierAUbsan.ClassifierAUbsan_loaded_segments (only parsing).
Notation Cla_zlib_uncompress2_fuzzer_ubsan_phdrs := ClassifierAUbsan.ClassifierAUbsan_phdrs (only parsing).
Notation Cla_zlib_uncompress2_fuzzer_ubsan_seg_bytes_000 := ClassifierAUbsan.ClassifierAUbsan_seg_bytes_000 (only parsing).
Notation Cla_zlib_uncompress2_fuzzer_ubsan_seg_bytes_001 := ClassifierAUbsan.ClassifierAUbsan_seg_bytes_001 (only parsing).
Notation Cla_zlib_uncompress2_fuzzer_ubsan_seg_bytes_002 := ClassifierAUbsan.ClassifierAUbsan_seg_bytes_002 (only parsing).
Notation Cla_zlib_uncompress2_fuzzer_ubsan_seg_bytes_003 := ClassifierAUbsan.ClassifierAUbsan_seg_bytes_003 (only parsing).
Notation Cla_zlib_uncompress2_fuzzer_ubsan_segment_000 := ClassifierAUbsan.ClassifierAUbsan_segment_000 (only parsing).
Notation Cla_zlib_uncompress2_fuzzer_ubsan_segment_001 := ClassifierAUbsan.ClassifierAUbsan_segment_001 (only parsing).
Notation Cla_zlib_uncompress2_fuzzer_ubsan_segment_002 := ClassifierAUbsan.ClassifierAUbsan_segment_002 (only parsing).
Notation Cla_zlib_uncompress2_fuzzer_ubsan_segment_003 := ClassifierAUbsan.ClassifierAUbsan_segment_003 (only parsing).
