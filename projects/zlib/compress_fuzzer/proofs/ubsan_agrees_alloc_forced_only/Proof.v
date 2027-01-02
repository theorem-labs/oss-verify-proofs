(* SPDX-License-Identifier: MIT *)
(** [Statements.ubsan_agrees_alloc_forced_only], from a theorem of this proof library.  The library states that theorem over
    its own names for the memory images; the alias texts in its World folder make each of them the
    repository's image of the same build, which [world_*_is_images] below checks by computation. *)
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.zlib.compress_fuzzer Require Statements Images.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.World Require Src_zlib_compress_fuzzer_repro Tgt_compress_fuzzer_ubsan.
Require OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.FO.Thm_eq_ubsan_U OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.FO.NoCkStandIn.

Lemma world_plain_is_images :
  mkImage Src_zlib_compress_fuzzer_repro.M.loaded_segments Src_zlib_compress_fuzzer_repro.M.init_pc Src_zlib_compress_fuzzer_repro.M.phdrs = Images.plain.
Proof. reflexivity. Qed.

Lemma world_ubsan_is_images :
  mkImage Tgt_compress_fuzzer_ubsan.M.loaded_segments Tgt_compress_fuzzer_ubsan.M.init_pc Tgt_compress_fuzzer_ubsan.M.phdrs = Images.ubsan.
Proof. reflexivity. Qed.

Theorem ubsan_agrees_alloc_forced_only_holds : Statements.ubsan_agrees_alloc_forced_only.
Proof.
  unfold Statements.ubsan_agrees_alloc_forced_only. rewrite <- world_plain_is_images, <- world_ubsan_is_images.
  exact ((OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.FO.Thm_eq_ubsan_U.eq_ubsan_budgets OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.FO.NoCkStandIn.no_ckfail)).
Qed.
