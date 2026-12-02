(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith NArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslPrimD DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SysOkD SysWfKeepD SysWfKillD SysOkKillD SysWfOpsD ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokLogicSA MokPrimSA MokCapsSA MokRoomSA MokReqSA MokRulesSA MokInvSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require GzipInputs GzipGrant SlotBudget SlotCopies WalkRules RepeatSystem.
Local Open Scope Z_scope.
Section Actions.
  Context {rc : runConstT}.
  Variables (resv : list (Z * Z)) (B6 L6 B8 NL0 NA0 N0 Y0 : Z).
  #[local] Abbreviation nm := MokRoomSA.NMAX_A.
  #[local] Abbreviation ks := MokPrimSA.K_SEC_SA.
  #[local] Abbreviation h := MokRoomSA.H_A.
  #[local] Abbreviation own := (MokRulesSA.OWNA_A MokRoomSA.LIM_A).
  #[local] Abbreviation db := (MokPrimSA.DB nm B6 L6 B8 NL0 NA0 N0 Y0 ks h own).
  Hypothesis room : MokInvSA.ROOM_MAX nm NL0 NA0 N0 Y0 MokRoomSA.CARVE_MAX_A MokRoomSA.PTR_MAX_A MokRoomSA.SEC_MAX_A
      ks MokRoomSA.RMAP_MAX_A MokRoomSA.LIM_A.
  Local Opaque MokRoomSA.NMAX_A.
  Lemma keep p X kb c ceiling j : ceiling < 2^31 -> 0 <= c -> 15<=j<=64 ->
    MokLogicSA.dspecT nm (db X kb (c+16) (GzipGrant.account X ceiling j))
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.keepD (amallocD resv) afreeD DslZlib.K_RAW p)
      (fun _ => db X kb c (GzipGrant.account X ceiling (j-15))).
  Proof.
    intros L C J. eapply MokLogicSA.dspecT_conseq.
    - eapply RepeatSystem.attach.
      + eapply SlotCopies.keep with (F:=MokCapsSA.CAPS X) (ceiling:=ceiling) (j:=j) (kb:=kb) (c:=c) (req:=MokReqSA.REQOK_A).
        all: first [apply WalkRules.malloc, room|apply WalkRules.replay, room|apply WalkRules.frame_laws|exact L|exact C|exact J|discriminate].
      + apply SysWfOpsD.KW_keep; [apply SysWfKillD.KW_hput, SysOkKillD.KW_zkill_gz_okD|left; reflexivity].
    - intros d s mo R ar n (D & (Cap & T & W) & B). split; [exact (conj D (conj (conj Cap T) B))|].
      split; [exact W|apply RepeatSystem.closable; exact (MokCapsSA.cp_okh _ _ _ Cap)].
    - intros x d s mo R ar n [(D & [Cap T] & B) W]. exact (conj D (conj (conj Cap (conj T W)) B)).
  Qed.
  Lemma slot {A} m (out : A -> GzStateS.gzst) i e g ticks X kb c ceiling j :
    h_p e = Some (DslZlibS.ZO_gz g) -> 0<=c -> 0<=ticks<=25 -> ticks<=j -> ceiling<2^31 ->
    GzipGrant.returns ticks g m out ->
    MokLogicSA.dspecT nm (db X kb (c+ticks) (fun d => GzipGrant.account X ceiling j d /\ GzipInputs.location (Some (i,e)) d))
      (ZHooksS.zliftS (amallocD resv) afreeD ZHooksD.G0 m) (fun a => db X kb c (GzipGrant.pending X ceiling (j-ticks) i (out a))).
  Proof.
    intros Eq C N J L G. eapply MokLogicSA.dspecT_conseq; [exact (GzipGrant.acquire resv B6 L6 B8 NL0 NA0 N0 Y0 room m out i g ticks X kb c ceiling j C N J L G)| |].
    - intros d s mo R ar n (D & [Cap E] & B). split; [exact D|]. split; [split; [exact Cap|]|exact B].
      unfold GzipGrant.filed. change (e=nthN i (d_h d) h_empty) in E. now rewrite <- E.
    - intros; assumption.
  Qed.
End Actions.

Ltac stable := first [apply GzipInputs.account_stable|apply GzipInputs.location_stable|apply GzipInputs.named_stable|
  apply GzipInputs.and_stable; stable].
Ltac read_private VM S := eapply MokLogicSA.dspecT_bind;
  [eapply GzipInputs.simple; [apply VM|apply S|stable]|].
Ltac choice := read_private MokPrimSA.VMP_choice SysWfKeepD.KHS_choice.
Ltac flag := read_private MokPrimSA.VMP_flag SysWfKeepD.KHS_flag.
Ltac raw := eapply MokLogicSA.dspecT_bind; [apply GzipInputs.raw_get; stable|].
Ltac bounded x H := eapply MokLogicSA.dspecT_bind; [apply GzipInputs.bounded; stable|intros x];
  apply MokPrimSA.dspecT_pure_pre; intro H.
Ltac store := eapply MokLogicSA.dspecT_bind; [apply GzipGrant.store|intros ?].
Ltac note := eapply MokLogicSA.dspecT_bind; [apply GzipInputs.note; stable|intros ?].
Ltac report := eapply MokLogicSA.dspecT_bind; [eapply GzipInputs.simple;
  [eapply MokPrimSA.VMP_report; [apply WalkRules.io|apply MokRulesSA.OWNA_A_so]|apply SysWfKeepD.KHS_report|stable]|intros ?].
Ltac finish := eapply GzipInputs.finish; [lia| |intros d ?H; first [exact H|exact (proj1 H)]]; lia.
