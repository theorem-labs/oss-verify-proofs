(* SPDX-License-Identifier: MIT *)

From OSSVerify.zlib.example_small_fuzzer.images Require AsanUbsan.
Module M := AsanUbsan.M.
Notation Tgt_example_small_fuzzer_both_init_pc := AsanUbsan.AsanUbsan_init_pc (only parsing).
Notation Tgt_example_small_fuzzer_both_loaded_segments := AsanUbsan.AsanUbsan_loaded_segments (only parsing).
Notation Tgt_example_small_fuzzer_both_phdrs := AsanUbsan.AsanUbsan_phdrs (only parsing).
Notation Tgt_example_small_fuzzer_both_seg_bytes_000 := AsanUbsan.AsanUbsan_seg_bytes_000 (only parsing).
Notation Tgt_example_small_fuzzer_both_seg_bytes_001 := AsanUbsan.AsanUbsan_seg_bytes_001 (only parsing).
Notation Tgt_example_small_fuzzer_both_seg_bytes_002 := AsanUbsan.AsanUbsan_seg_bytes_002 (only parsing).
Notation Tgt_example_small_fuzzer_both_seg_bytes_003 := AsanUbsan.AsanUbsan_seg_bytes_003 (only parsing).
Notation Tgt_example_small_fuzzer_both_segment_000 := AsanUbsan.AsanUbsan_segment_000 (only parsing).
Notation Tgt_example_small_fuzzer_both_segment_001 := AsanUbsan.AsanUbsan_segment_001 (only parsing).
Notation Tgt_example_small_fuzzer_both_segment_002 := AsanUbsan.AsanUbsan_segment_002 (only parsing).
Notation Tgt_example_small_fuzzer_both_segment_003 := AsanUbsan.AsanUbsan_segment_003 (only parsing).
