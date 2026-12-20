(* SPDX-License-Identifier: MIT *)
(** [Statements.asan_halts], from [halts_asan_closedB] of lib/asan_halts_any_exit/AsanW/AMain_final.v: the halting walk of
    [asan_halts_any_exit] with the exit set [Z_to_bv 64 0; Z_to_bv 64 2] (= [Exits.ok_or_refused]).  The library
    states it over its own name for the image; [world_asan_is_images] checks by computation that the alias text
    is the repository's image of the ASan build. *)
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.zlib.checksum_fuzzer Require Statements Images.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Tgt_checksum_fuzzer_asan.
Require OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.AMain_final.

Lemma world_asan_is_images :
  mkImage Tgt_checksum_fuzzer_asan.M.loaded_segments Tgt_checksum_fuzzer_asan.M.init_pc Tgt_checksum_fuzzer_asan.M.phdrs = Images.asan.
Proof. reflexivity. Qed.

Theorem asan_halts_holds : Statements.asan_halts.
Proof.
  unfold Statements.asan_halts. rewrite <- world_asan_is_images.
  exact ((OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.AMain_final.halts_asan_closedB)).
Qed.
