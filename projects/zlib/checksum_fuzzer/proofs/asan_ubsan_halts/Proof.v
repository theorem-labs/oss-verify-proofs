(* SPDX-License-Identifier: MIT *)
(** [Statements.asan_ubsan_halts], from [halts_both_closedB] of lib/asan_ubsan_halts_any_exit/BothW/AMain_final.v: the halting walk
    of [asan_ubsan_halts_any_exit] with the exit set [Z_to_bv 64 0; Z_to_bv 64 2] (= [Exits.ok_or_refused]).  The
    library states it over its own name for the image; [world_asan_ubsan_is_images] checks by computation that
    the alias text is the repository's image of the ASan+UBSan build. *)
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.zlib.checksum_fuzzer Require Statements Images.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Tgt_checksum_fuzzer_both.
Require OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.AMain_final.

Lemma world_asan_ubsan_is_images :
  mkImage Tgt_checksum_fuzzer_both.M.loaded_segments Tgt_checksum_fuzzer_both.M.init_pc Tgt_checksum_fuzzer_both.M.phdrs = Images.asan_ubsan.
Proof. reflexivity. Qed.

Theorem asan_ubsan_halts_holds : Statements.asan_ubsan_halts.
Proof.
  unfold Statements.asan_ubsan_halts. rewrite <- world_asan_ubsan_is_images.
  exact ((OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.AMain_final.halts_both_closedB)).
Qed.
