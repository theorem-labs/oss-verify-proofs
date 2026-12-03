(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith NArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokArmsZcSA MokArmsMutSA MokRoomSA MokReqSA MokRulesSA MokPrimSA MokInvSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require OperationWalk SystemWalk ModelLeaves DriverWalk WalkRules.
Local Open Scope Z_scope.
Section Operations.
  Context {rc : runConstT}.
  Variables (resv : list (Z * Z)) (sc B6 L6 B8 NL0 NA0 N0 Y0 : Z).
  Hypothesis room : MokInvSA.ROOM_MAX MokRoomSA.NMAX_A NL0 NA0 N0 Y0 MokRoomSA.CARVE_MAX_A
    MokRoomSA.PTR_MAX_A MokRoomSA.SEC_MAX_A MokPrimSA.K_SEC_SA MokRoomSA.RMAP_MAX_A MokRoomSA.LIM_A.
  #[local] Abbreviation cert := (DriverWalk.certified resv sc B6 L6 B8 NL0 NA0 N0 Y0).
  Local Opaque MokRoomSA.NMAX_A.
  Lemma ready_26 : cert 26%N.
  Proof.
    apply ModelLeaves.from_private; [lia|].
    exact (MokPrimSA.VMP_arm26 MokRoomSA.NMAX_A resv B6 L6 B8 NL0 NA0 N0 Y0 MokPrimSA.K_SEC_SA
      MokRoomSA.H_A (MokRulesSA.OWNA_A MokRoomSA.LIM_A) (WalkRules.io B6 L6 B8 NL0 NA0 N0 Y0)
      (MokRulesSA.OWNA_A_so MokRoomSA.LIM_A)).
  Qed.
  Lemma ready_0 : cert 0%N.
  Proof.
    apply ModelLeaves.from_private; [lia|].
    exact (MokPrimSA.VMP_arm0 MokRoomSA.NMAX_A resv B6 L6 B8 NL0 NA0 N0 Y0 MokPrimSA.K_SEC_SA
      MokRoomSA.H_A (MokRulesSA.OWNA_A MokRoomSA.LIM_A) (WalkRules.io B6 L6 B8 NL0 NA0 N0 Y0)
      (MokRulesSA.OWNA_A_so MokRoomSA.LIM_A)).
  Qed.
  Lemma ready_1 : cert 1%N.
  Proof.
    apply (ModelLeaves.from_graded resv sc B6 L6 B8 NL0 NA0 N0 Y0 1%N 20).
    - lia.
    - lia.
    - intros X kb d0.
      exact (MokArmsZcSA.zc_arm1_DB MokRoomSA.NMAX_A resv B6 L6 B8 NL0 NA0 N0 Y0 MokPrimSA.K_SEC_SA
        MokRoomSA.H_A (MokRulesSA.OWNA_A MokRoomSA.LIM_A) MokReqSA.REQOK_A
        (WalkRules.io B6 L6 B8 NL0 NA0 N0 Y0) (WalkRules.malloc_fds B6 L6 B8 NL0 NA0 N0 Y0 resv room)
        (WalkRules.replay B6 L6 B8 NL0 NA0 N0 Y0 resv room) (MokRulesSA.OWNA_A_so MokRoomSA.LIM_A)
        MokReqSA.req_room_A WalkRules.frame_laws X kb d0).
  Qed.
  Lemma ready_2 : cert 2%N.
  Proof.
    apply (ModelLeaves.from_graded resv sc B6 L6 B8 NL0 NA0 N0 Y0 2%N 17).
    - lia.
    - lia.
    - intros X kb d0.
      exact (MokArmsZcSA.zc_arm2_DB MokRoomSA.NMAX_A resv B6 L6 B8 NL0 NA0 N0 Y0 MokPrimSA.K_SEC_SA
        MokRoomSA.H_A (MokRulesSA.OWNA_A MokRoomSA.LIM_A) MokReqSA.REQOK_A
        (WalkRules.io B6 L6 B8 NL0 NA0 N0 Y0) (WalkRules.malloc_fds B6 L6 B8 NL0 NA0 N0 Y0 resv room)
        (WalkRules.replay B6 L6 B8 NL0 NA0 N0 Y0 resv room) (MokRulesSA.OWNA_A_so MokRoomSA.LIM_A)
        MokReqSA.req_room_A WalkRules.frame_laws X kb d0).
  Qed.
  Lemma mutate_origin : DriverWalk.arm resv sc 27%N = DriverWalk.arm resv AddrAS.d_sc_io 27%N.
  Proof.
    unfold DriverWalk.arm. cbn [N.eqb Pos.eqb]. unfold DslZlibDSA.zlib_targetSA, DslZlibDS.zlib_targetS, DslZlibDS.zlib_targetS_e.
    cbn [DslRunD.dtD_step]. unfold DslZlibDS.z_stepS. cbn [N.eqb Pos.eqb]. reflexivity.
  Qed.
  Lemma ready_27 : cert 27%N.
  Proof.
    apply (ModelLeaves.from_graded resv sc B6 L6 B8 NL0 NA0 N0 Y0 27%N 15).
    - lia.
    - lia.
    - intros X kb d0.
      rewrite mutate_origin. exact (MokArmsMutSA.mut_arm27_DB MokRoomSA.NMAX_A resv B6 L6 B8 NL0 NA0 N0 Y0 MokPrimSA.K_SEC_SA
        MokRoomSA.H_A (MokRulesSA.OWNA_A MokRoomSA.LIM_A) MokReqSA.REQOK_A
        (WalkRules.io B6 L6 B8 NL0 NA0 N0 Y0) (WalkRules.malloc_fds B6 L6 B8 NL0 NA0 N0 Y0 resv room)
        (WalkRules.replay B6 L6 B8 NL0 NA0 N0 Y0 resv room) (MokRulesSA.OWNA_A_so MokRoomSA.LIM_A)
        WalkRules.frame_laws X kb d0).
  Qed.
  Lemma ready_28 : cert 28%N.
  Proof. apply (ModelLeaves.from_events resv sc B6 L6 B8 NL0 NA0 N0 Y0 28%N (fun _ => True)); [lia|intros; exact I|apply SystemWalk.sys_28; exact room]. Qed.
  Lemma ready_29 : cert 29%N.
  Proof. apply (ModelLeaves.from_events resv sc B6 L6 B8 NL0 NA0 N0 Y0 29%N (fun _ => True)); [lia|intros; exact I|apply SystemWalk.sys_29; exact room]. Qed.
  Lemma ready_30 : cert 30%N.
  Proof. apply (ModelLeaves.from_events resv sc B6 L6 B8 NL0 NA0 N0 Y0 30%N (fun _ => True)); [lia|intros; exact I|apply SystemWalk.sys_30; exact room]. Qed.
  Lemma ready_31 : cert 31%N.
  Proof. apply (ModelLeaves.from_events resv sc B6 L6 B8 NL0 NA0 N0 Y0 31%N (fun _ => True)); [lia|intros; exact I|apply SystemWalk.sys_31; exact room]. Qed.
  Lemma ready_32 : cert 32%N.
  Proof. apply (ModelLeaves.from_events resv sc B6 L6 B8 NL0 NA0 N0 Y0 32%N (fun _ => True)); [lia|intros; exact I|apply SystemWalk.sys_32; exact room]. Qed.
  Lemma ready_33 : cert 33%N.
  Proof. apply (ModelLeaves.from_events resv sc B6 L6 B8 NL0 NA0 N0 Y0 33%N (fun _ => True)); [lia|intros; exact I|apply SystemWalk.sys_33; exact room]. Qed.
  Lemma ready_34 : cert 34%N.
  Proof. apply (ModelLeaves.from_events resv sc B6 L6 B8 NL0 NA0 N0 Y0 34%N (fun _ => True)); [lia|intros; exact I|apply SystemWalk.sys_34; exact room]. Qed.
  Lemma ready_35 : cert 35%N.
  Proof. apply (ModelLeaves.from_events resv sc B6 L6 B8 NL0 NA0 N0 Y0 35%N (fun _ => True)); [lia|intros; exact I|apply OperationWalk.gzip_35; exact room]. Qed.
  Lemma ready_36 : cert 36%N.
  Proof. apply (ModelLeaves.from_events resv sc B6 L6 B8 NL0 NA0 N0 Y0 36%N (fun _ => True)); [lia|intros; exact I|apply OperationWalk.gzip_36; exact room]. Qed.
  Lemma ready_37 : cert 37%N.
  Proof. apply (ModelLeaves.from_events resv sc B6 L6 B8 NL0 NA0 N0 Y0 37%N (fun _ => True)); [lia|intros; exact I|apply OperationWalk.gzip_37; exact room]. Qed.
  Lemma ready_52 : cert 52%N.
  Proof. apply (ModelLeaves.from_events resv sc B6 L6 B8 NL0 NA0 N0 Y0 52%N (fun _ => True)); [lia|intros; exact I|apply OperationWalk.gzip_52; exact room]. Qed.
  Lemma ready_53 : cert 53%N.
  Proof. apply (ModelLeaves.from_events resv sc B6 L6 B8 NL0 NA0 N0 Y0 53%N (fun _ => True)); [lia|intros; exact I|apply OperationWalk.gzip_53; exact room]. Qed.
  Lemma ready_54 : cert 54%N.
  Proof. apply (ModelLeaves.from_events resv sc B6 L6 B8 NL0 NA0 N0 Y0 54%N (fun _ => True)); [lia|intros; exact I|apply OperationWalk.gzip_54; exact room]. Qed.
  Lemma ready_56 : cert 56%N.
  Proof. apply (ModelLeaves.from_events resv sc B6 L6 B8 NL0 NA0 N0 Y0 56%N (fun _ => True)); [lia|intros; exact I|apply OperationWalk.gzip_56; exact room]. Qed.
  Lemma ready_57 : cert 57%N.
  Proof. apply (ModelLeaves.from_events resv sc B6 L6 B8 NL0 NA0 N0 Y0 57%N (fun _ => True)); [lia|intros; exact I|apply OperationWalk.gzip_57; exact room]. Qed.
  Lemma ready_58 : cert 58%N.
  Proof. apply (ModelLeaves.from_events resv sc B6 L6 B8 NL0 NA0 N0 Y0 58%N (ZtInvU.GZ_SLOT_MODE)); [lia|intros; assumption|apply OperationWalk.gzip_58; exact room]. Qed.
End Operations.
