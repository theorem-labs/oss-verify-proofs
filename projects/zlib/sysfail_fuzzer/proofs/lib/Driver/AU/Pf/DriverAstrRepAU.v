(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Spec Require GzipRepAU.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU LibRepFullA AstrZeroA AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA KeepDefsSAU ArmLocalKitSA SAU_fr_RK LawsGlueA LawsGlueAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
Local Open Scope Z_scope.

Definition rep {rc : runConstT} := @GzipRepAU.rep rc.

Local Notation ordinary := LibRepFullA.librepFullA.
Local Notation invariant := KeepDefsSAU.astr_okSAU.
Local Notation HP := LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.

Section Driver.
Context {rc : runConstT}.
Local Notation laws := LibRepFullA.lib_lawsA_full.
Local Ltac with_rep field :=
  let T := type of field in let abstracted := eval pattern ordinary in T in
  lazymatch abstracted with ?body _ => exact (body rep) end.

Definition frame_law : Prop := ltac:(with_rep (LibRepA.ll_frameA _ _ laws)).
Lemma frame : frame_law.
Proof.
  intros m m' d ps arena library [obj valid] same allocated.
  split; [exact (LibRepA.ll_frameA _ _ laws _ _ _ _ _ _ obj same allocated)|].
  eapply SAU_fr_RK.astr_ok_keepSAU; [|exact valid].
  intros a inside. apply same.
  - change (0 <= a < 2^64). change (AddrAUS.d_sc_astr <= a < AddrAUS.d_sc_astr + 40001) in inside.
    assert (0 <= AddrAUS.d_sc_astr) by (apply Z.leb_le;reflexivity).
    assert (AddrAUS.d_sc_astr+40001 < 2^64) by (apply Z.ltb_lt;reflexivity). lia.
  - right; right; left.
    assert (ArmStmtSAU.A_DSLC_LO <= AddrAUS.d_sc_astr) by (apply Z.leb_le;reflexivity).
    assert (AddrAUS.d_sc_astr+40001 <= ArmStmtSAU.A_DSLC_HI) by (apply Z.leb_le;reflexivity). lia.
Qed.

Definition vm_law : Prop := ltac:(with_rep (LibRepA.ll_vmA _ _ laws)).
Lemma vm : vm_law.
Proof. intros m d d' ps arena library [obj valid] H T B A. split; [eapply (LibRepA.ll_vmA _ _ laws);eassumption|exact valid]. Qed.

Lemma kinds : LawsGlueA.LR_KINDS_lawA rep HP.
Proof. intros m d ps LA LBL e [obj _] member. eapply (LibRepA.ll_kindsA _ _ laws); eassumption. Qed.

Definition ready_law : Prop := ltac:(with_rep (LibRepA.ll_fa_readyA _ _ laws)).
Lemma ready : ready_law.
Proof. intros m d ps arena library [obj _]. exact (LibRepA.ll_fa_readyA _ _ laws _ _ _ _ _ obj). Qed.
Lemma statics : LawsGlueAU.LR_STATICS_lawA rep.
Proof. intros m d ps arena library [obj _]. exact (LawsGlueAU.LR_STATICS_lawA_of _ _ laws _ _ _ _ _ obj). Qed.
Lemma empty : LawsGlueAU.LR_EMPTY_lawA rep.
Proof. intros m d ps arena library [obj _]. exact (LawsGlueAU.LR_EMPTY_lawA_of _ _ laws _ _ _ _ _ obj). Qed.

Lemma begun m : AstrZeroA.ASTRZA m -> invariant m.
Proof. exact (AstrZeroA.astrzA_ok m). Qed.

Lemma cells F R d s m c :
  ArmStmtSAU.MemInvAc rep HP AI F R d s m c <->
  ArmStmtSAU.MemInvAc ordinary HP AI F R d s m c /\ invariant m.
Proof.
  split.
  - intros (arena & library & err & vat & rel & wf & chain & scratch & heap & [obj valid] & rest).
    split; [exists arena,library,err; tauto|exact valid].
  - intros [(arena & library & err & vat & rel & wf & chain & scratch & heap & obj & rest) valid].
    exists arena,library,err. split; [exact vat|]. split; [exact rel|]. split; [exact wf|].
    split; [exact chain|]. split; [exact scratch|]. split; [exact heap|].
    split; [exact (conj obj valid)|exact rest].
Qed.
Lemma slot F FB R d s m c sv off k cl shadows :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slotA rep HP AI F FB R d s m c sv off k cl shadows <->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slotA ordinary HP AI F FB R d s m c sv off k cl shadows /\ invariant m.
Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slotA. rewrite cells. tauto. Qed.

Lemma memory F R d s m :
  ArmStmtSAU.MemInvA rep HP AI F R d s m <->
  ArmStmtSAU.MemInvA ordinary HP AI F R d s m /\ invariant m.
Proof.
  split.
  - intros [c valid]. apply cells in valid. destruct valid as [state buffer]. split; [now exists c|exact buffer].
  - intros [[c state] buffer]. exists c. apply cells. now split.
Qed.
End Driver.
