(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith NArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokLogicSA MokCapsSA MokRoomSA MokReqSA MokRulesSA MokPrimSA MokInvSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require OperationWalk SystemWalk ModelLeaves DriverWalk WalkRules.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslZlibD.
Local Open Scope Z_scope.
Section Operations.
  Context {rc : runConstT}.
  Variables (resv : list (Z * Z)) (sc B6 L6 B8 NL0 NA0 N0 Y0 : Z).
  Hypothesis room : MokInvSA.ROOM_MAX MokRoomSA.NMAX_A NL0 NA0 N0 Y0 MokRoomSA.CARVE_MAX_A
    MokRoomSA.PTR_MAX_A MokRoomSA.SEC_MAX_A MokPrimSA.K_SEC_SA MokRoomSA.RMAP_MAX_A MokRoomSA.LIM_A.
  #[local] Abbreviation cert := (DriverWalk.certified resv sc B6 L6 B8 NL0 NA0 N0 Y0).
  Local Opaque MokRoomSA.NMAX_A.
  Lemma ready_25 : cert 25%N.
  Proof.
    apply (ModelLeaves.from_graded resv sc B6 L6 B8 NL0 NA0 N0 Y0 25%N 15); [lia|lia|].
    intros X kb d0. rewrite DriverWalk.library_arm by discriminate.
    cbn [ZArmsModelSA.ZSTEPSA ZArmsModelSA.z_stepSA_all ZArmsGen.z_stepD_all].
    unfold ZArmsGen.op_end, DslZlibD.znote.
    pose proof (MokPrimSA.fl_vm _ _ _ _ (WalkRules.frame_laws X)) as V.
    pose proof (MokPrimSA.vstable_and _ _ V (MokPrimSA.WTA_vm 0 d0)) as V0.
    pose proof (MokPrimSA.vstable_and _ _ V (MokPrimSA.WTA_vm 15 d0)) as V15.
    eapply MokLogicSA.dspecT_bind; [eapply MokPrimSA.VMP_flag; exact V0|]. intro which.
    eapply MokLogicSA.dspecT_bind.
    { eapply MokPrimSA.hdrop_DB with (c:=8) (k:=0) (d00:=d0);
        first [apply (WalkRules.replay B6 L6 B8 NL0 NA0 N0 Y0 resv room)|apply WalkRules.frame_laws|cbv;discriminate|lia]. }
    intro dropped. eapply MokLogicSA.dspecT_bind; [eapply MokPrimSA.VMP_note;
      first [exact (WalkRules.io B6 L6 B8 NL0 NA0 N0 Y0)|exact (MokRulesSA.OWNA_A_so MokRoomSA.LIM_A)|exact V15]|].
    intros u. eapply MokPrimSA.ret_frame; [lia|intros d H;exact H].
  Qed.
End Operations.
