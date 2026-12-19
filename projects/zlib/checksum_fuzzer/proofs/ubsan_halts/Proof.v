(* SPDX-License-Identifier: MIT *)
(** [Statements.ubsan_halts], from [halts_ubsan_okr_forced_only] of lib/ubsan_halts/Thm_halts_ubsan_fo_okr.v (the halting walk
    of [ubsan_halts_any_exit] with its exit set narrowed to [Exits.ok_or_refused], as [plain_halts]).
    [world_ubsan_is_images] checks by computation that the alias text is the repository's image of the UBSan
    build. *)
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.zlib.checksum_fuzzer Require Statements Images.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Tgt_checksum_fuzzer_ubsan.
Require OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ubsan_halts.Thm_halts_ubsan_fo_okr.

Lemma world_ubsan_is_images :
  mkImage Tgt_checksum_fuzzer_ubsan.M.loaded_segments Tgt_checksum_fuzzer_ubsan.M.init_pc Tgt_checksum_fuzzer_ubsan.M.phdrs = Images.ubsan.
Proof. reflexivity. Qed.

Theorem ubsan_halts_holds : Statements.ubsan_halts.
Proof.
  unfold Statements.ubsan_halts. rewrite <- world_ubsan_is_images.
  exact ((OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ubsan_halts.Thm_halts_ubsan_fo_okr.halts_ubsan_okr_forced_only)).
Qed.
