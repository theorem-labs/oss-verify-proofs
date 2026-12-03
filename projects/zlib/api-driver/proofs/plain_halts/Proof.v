(* SPDX-License-Identifier: MIT *)
(** [Statements.plain_halts], from the proof library: [HaltsR3Pj.plain_halts_of_trun] (lib/plain_halts) at the plain
    build's target_run walk [P_C_inst1.target_run_instP1] of the agreement library.  The library states the row over
    the repository image [Images.plain]: [HaltsJTop.world_plain_is_images] takes it from the shared join lemma
    [ImageJoin.image_join_plain], which checks by computation that the library's world image of the plain build is the
    repository's image of that build. *)
From OSSVerify.zlib.api_driver Require Statements.
Require OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Pf.P_C_inst1.
Require OSSVerify.Proofs.zlib.api_driver.lib.plain_halts.HaltsR3Pj.

Theorem plain_halts_holds : Statements.plain_halts.
Proof.
  exact (OSSVerify.Proofs.zlib.api_driver.lib.plain_halts.HaltsR3Pj.plain_halts_of_trun
           (fun rc => @OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Pf.P_C_inst1.target_run_instP1 rc)).
Qed.
