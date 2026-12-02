(* SPDX-License-Identifier: MIT *)
(** [Tgt_checksum_fuzzer_dsl_asan_ubsan]: the names that the r2 proof texts use for the memory image of the AsanUbsan build.
    Each is an alias of the repository's image of that build, [OSSVerify.zlib.api_driver.images.AsanUbsan], which the
    build makes from the ELF file that harness.yaml pins.  This file defines nothing new. *)
From OSSVerify.zlib.api_driver.images Require AsanUbsan.
Module M := AsanUbsan.M.
Notation Tgt_checksum_fuzzer_dsl_asan_ubsan_init_pc := AsanUbsan.AsanUbsan_init_pc (only parsing).
Notation Tgt_checksum_fuzzer_dsl_asan_ubsan_loaded_segments := AsanUbsan.AsanUbsan_loaded_segments (only parsing).
Notation Tgt_checksum_fuzzer_dsl_asan_ubsan_phdrs := AsanUbsan.AsanUbsan_phdrs (only parsing).
Notation Tgt_checksum_fuzzer_dsl_asan_ubsan_segment_000 := AsanUbsan.AsanUbsan_segment_000 (only parsing).
Notation Tgt_checksum_fuzzer_dsl_asan_ubsan_segment_001 := AsanUbsan.AsanUbsan_segment_001 (only parsing).
Notation Tgt_checksum_fuzzer_dsl_asan_ubsan_segment_002 := AsanUbsan.AsanUbsan_segment_002 (only parsing).
Notation Tgt_checksum_fuzzer_dsl_asan_ubsan_segment_003 := AsanUbsan.AsanUbsan_segment_003 (only parsing).
Notation Tgt_checksum_fuzzer_dsl_asan_ubsan_seg_bytes_000 := AsanUbsan.AsanUbsan_seg_bytes_000 (only parsing).
Notation Tgt_checksum_fuzzer_dsl_asan_ubsan_seg_bytes_001 := AsanUbsan.AsanUbsan_seg_bytes_001 (only parsing).
Notation Tgt_checksum_fuzzer_dsl_asan_ubsan_seg_bytes_002 := AsanUbsan.AsanUbsan_seg_bytes_002 (only parsing).
Notation Tgt_checksum_fuzzer_dsl_asan_ubsan_seg_bytes_003 := AsanUbsan.AsanUbsan_seg_bytes_003 (only parsing).
