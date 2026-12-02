(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith NArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokLogicSA MokPrimSA MokTickKitSA MokArmsSysSA MokRulesSA MokInvSA MokRoomSA MokReqSA MokCapsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require OperationWalk WalkRules.
Local Open Scope Z_scope.

Section SystemOperations.
  Context {rc : runConstT}.
  Variables (resv : list (Z * Z)) (sc B6 L6 B8 NL0 NA0 N0 Y0 : Z).
  Hypothesis room : MokInvSA.ROOM_MAX MokRoomSA.NMAX_A NL0 NA0 N0 Y0 MokRoomSA.CARVE_MAX_A
    MokRoomSA.PTR_MAX_A MokRoomSA.SEC_MAX_A MokPrimSA.K_SEC_SA MokRoomSA.RMAP_MAX_A MokRoomSA.LIM_A.
  #[local] Abbreviation op k := (OperationWalk.operation resv sc B6 L6 B8 NL0 NA0 N0 Y0 k (fun _ => True)).
  #[local] Abbreviation nm := MokRoomSA.NMAX_A.
  #[local] Abbreviation ks := MokPrimSA.K_SEC_SA.
  #[local] Abbreviation h := MokRoomSA.H_A.
  #[local] Abbreviation own := (MokRulesSA.OWNA_A MokRoomSA.LIM_A).
  #[local] Abbreviation io := (WalkRules.io B6 L6 B8 NL0 NA0 N0 Y0).
  #[local] Abbreviation malloc := (WalkRules.malloc_fds B6 L6 B8 NL0 NA0 N0 Y0 resv room).
  #[local] Abbreviation replay := (WalkRules.replay B6 L6 B8 NL0 NA0 N0 Y0 resv room).
  #[local] Abbreviation so := (MokRulesSA.OWNA_A_so MokRoomSA.LIM_A).
  Local Opaque MokRoomSA.NMAX_A.
  Local Ltac drop_frame :=
intros x d s mo R A n (HD & _ & B & Ksec); split; [exact HD|lia].
  Local Ltac true_frame :=
intros d s mo R A n (HD & ? & B & Ksec & ?);
    split; [exact HD|split; [exact I|split; assumption]].
  Local Ltac tick_zero TK :=
    eapply MokTickKitSA.TICK_T_of_TK with (n := 0);
      [apply MokTickKitSA.TKP_of_TK; apply TK|lia].
  Local Ltac private_op k V VP TK :=
    constructor;
      [intros X kb; pose proof (MokPrimSA.KS_SA_le k) as [K _];
       eapply MokLogicSA.dspecT_conseq;
         [exact (V nm B6 L6 B8 NL0 NA0 N0 Y0 ks h own io so X kb (MokPrimSA.KS_SA k) _ MokArmsSysSA.vstable_True)
         |true_frame|drop_frame]
      |intros X d s HC L H F S; exact (MokArmsSysSA.CAPS_of_VMPt _ VP X d s HC)
      |tick_zero TK].
  Lemma sys_28 : op 28.
  Proof. private_op 28%N MokArmsSysSA.VMP_op28 MokArmsSysSA.VMPt_op28 MokArmsSysSA.TK_op28. Qed.
  Lemma sys_29 : op 29.
  Proof. private_op 29%N MokArmsSysSA.VMP_op29 MokArmsSysSA.VMPt_op29 MokArmsSysSA.TK_op29. Qed.
  Lemma sys_31 : op 31.
  Proof. private_op 31%N MokArmsSysSA.VMP_op31 MokArmsSysSA.VMPt_op31 MokArmsSysSA.TK_op31. Qed.
  Lemma sys_32 : op 32.
  Proof. private_op 32%N MokArmsSysSA.VMP_op32 MokArmsSysSA.VMPt_op32 MokArmsSysSA.TK_op32. Qed.

  Local Ltac allocating_op k D C T :=
    constructor;
      [intros X kb; apply MokPrimSA.dspecT_pt; intros d0;
       assert (K : MokPrimSA.KGZ_KS <= MokPrimSA.KS_SA k) by (apply Z.leb_le; vm_compute; reflexivity);
       eapply MokLogicSA.dspecT_conseq;
[first [exact (D nm rc resv B6 L6 B8 NL0 NA0 N0 Y0 ks h own MokReqSA.REQOK_A
                         io malloc replay so WalkRules.frame_laws X kb d0)
                |exact (D nm rc resv B6 L6 B8 NL0 NA0 N0 Y0 ks h own MokReqSA.REQOK_A
                         io replay so WalkRules.frame_laws X kb d0)]
         |intros d s mo R A n (-> & HD & HC & B & KB & L & H & F);
          split; [exact HD|split; [split; [exact HC|apply MokPrimSA.WTA_start; unfold MokPrimSA.HR; lia]|split; lia]]
         |drop_frame]
|intros X d s HC L H F S; exact (C resv MokReqSA.REQOK_A WalkRules.frame_laws X d s (conj HC (conj L H)))
      |eapply MokTickKitSA.TICK_T_of_TK with (n := MokPrimSA.KGZ_TK);
       [eapply MokTickKitSA.TKP_mono with (n := MokPrimSA.KGZ_TK);
        [intros d [H _]; exact H|apply T|lia]
|unfold ArmSpecSA.GZCLOSE_TICKS_S; lia]].
  Lemma sys_30 : op 30.
  Proof. allocating_op 30%N MokArmsSysSA.DBT_op30 MokArmsSysSA.KEEPS2_CAPS_op30 MokArmsSysSA.TKP_op30. Qed.
  Lemma sys_33 : op 33.
  Proof. allocating_op 33%N MokArmsSysSA.DBT_op33 MokArmsSysSA.KEEPS2_CAPS_op33 MokArmsSysSA.TKP_op33. Qed.
  Lemma sys_34 : op 34.
  Proof.
    constructor.
    - intros X kb. pose proof (MokPrimSA.KS_SA_le 34) as [K _].
      eapply MokLogicSA.dspecT_conseq;
        [exact (MokArmsSysSA.DBT_op34 nm B6 L6 B8 NL0 NA0 N0 Y0 ks h own io so X kb (MokPrimSA.KS_SA 34))
        |true_frame|drop_frame].
    - intros X d s HC L H F S. exact (MokArmsSysSA.KEEPS_CAPS_op34 X d s HC).
    - tick_zero MokArmsSysSA.TK_op34.
  Qed.
End SystemOperations.
