(* SPDX-License-Identifier: MIT *)

From OSSVerify.zlib.example_small_fuzzer.images Require Asan.
Module M := Asan.M.
Notation Tgt_example_small_fuzzer_asan_init_pc := Asan.Asan_init_pc (only parsing).
Notation Tgt_example_small_fuzzer_asan_loaded_segments := Asan.Asan_loaded_segments (only parsing).
Notation Tgt_example_small_fuzzer_asan_phdrs := Asan.Asan_phdrs (only parsing).
Notation Tgt_example_small_fuzzer_asan_seg_bytes_000 := Asan.Asan_seg_bytes_000 (only parsing).
Notation Tgt_example_small_fuzzer_asan_seg_bytes_001 := Asan.Asan_seg_bytes_001 (only parsing).
Notation Tgt_example_small_fuzzer_asan_seg_bytes_002 := Asan.Asan_seg_bytes_002 (only parsing).
Notation Tgt_example_small_fuzzer_asan_seg_bytes_003 := Asan.Asan_seg_bytes_003 (only parsing).
Notation Tgt_example_small_fuzzer_asan_segment_000 := Asan.Asan_segment_000 (only parsing).
Notation Tgt_example_small_fuzzer_asan_segment_001 := Asan.Asan_segment_001 (only parsing).
Notation Tgt_example_small_fuzzer_asan_segment_002 := Asan.Asan_segment_002 (only parsing).
Notation Tgt_example_small_fuzzer_asan_segment_003 := Asan.Asan_segment_003 (only parsing).
