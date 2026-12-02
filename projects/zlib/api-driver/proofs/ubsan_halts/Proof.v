(* SPDX-License-Identifier: MIT *)
(** [Statements.ubsan_halts], from the proof library: [HaltsR3Uj.ubsan_halts_of_trun] (lib/ubsan_halts) at the UBSan
    build's target_run walk [U_C_inst1.target_run_instU1] of the agreement library.  The library states the row over
    the repository image [Images.ubsan]: [HaltsJTop.world_ubsan_is_images] takes it from the shared join lemma
    [ImageJoin.image_join_ubsan], which checks by computation that the library's world image of the UBSan build is the
    repository's image of that build. *)
From OSSVerify.zlib.api_driver Require Statements.
Require OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.U_C_inst1.
Require OSSVerify.Proofs.zlib.api_driver.lib.ubsan_halts.HaltsR3Uj.

Theorem ubsan_halts_holds : Statements.ubsan_halts.
Proof.
  exact (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_halts.HaltsR3Uj.ubsan_halts_of_trun
           (fun rc => @OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.U_C_inst1.target_run_instU1 rc)).
Qed.
