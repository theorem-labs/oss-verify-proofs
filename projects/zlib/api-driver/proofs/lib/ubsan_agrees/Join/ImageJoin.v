(* SPDX-License-Identifier: MIT *)
(** The image join: for each build, the memory image of the repository's image module
    [OSSVerify.zlib.api_driver.images.<X>] (made by the build from the pinned ELF) equals the image of the r2 world
    module the r2 proof library reads.  Both come from the same generator and the same bytes, so each equality
    holds by conversion. *)
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.zlib.api_driver.images Require Plain Ubsan Asan AsanUbsan.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.World Require Src_zlib_checksum_fuzzer_dsl.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.World Require Tgt_checksum_fuzzer_dsl_ubsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.World Require Tgt_checksum_fuzzer_dsl_asan Tgt_checksum_fuzzer_dsl_asan_ubsan.
Lemma image_join_plain :
  mkImage Plain.M.loaded_segments Plain.M.init_pc Plain.M.phdrs =
  mkImage Src_zlib_checksum_fuzzer_dsl.M.loaded_segments Src_zlib_checksum_fuzzer_dsl.M.init_pc Src_zlib_checksum_fuzzer_dsl.M.phdrs.
Proof. reflexivity. Qed.
Lemma image_join_ubsan :
  mkImage Ubsan.M.loaded_segments Ubsan.M.init_pc Ubsan.M.phdrs =
  mkImage Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments Tgt_checksum_fuzzer_dsl_ubsan.M.init_pc Tgt_checksum_fuzzer_dsl_ubsan.M.phdrs.
Proof. reflexivity. Qed.
Lemma image_join_asan :
  mkImage Asan.M.loaded_segments Asan.M.init_pc Asan.M.phdrs =
  mkImage Tgt_checksum_fuzzer_dsl_asan.M.loaded_segments Tgt_checksum_fuzzer_dsl_asan.M.init_pc Tgt_checksum_fuzzer_dsl_asan.M.phdrs.
Proof. reflexivity. Qed.
Lemma image_join_asan_ubsan :
  mkImage AsanUbsan.M.loaded_segments AsanUbsan.M.init_pc AsanUbsan.M.phdrs =
  mkImage Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments Tgt_checksum_fuzzer_dsl_asan_ubsan.M.init_pc Tgt_checksum_fuzzer_dsl_asan_ubsan.M.phdrs.
Proof. reflexivity. Qed.
Print Assumptions image_join_plain.
Print Assumptions image_join_ubsan.
Print Assumptions image_join_asan.
Print Assumptions image_join_asan_ubsan.
