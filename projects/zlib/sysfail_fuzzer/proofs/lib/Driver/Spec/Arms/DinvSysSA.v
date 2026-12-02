(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzCloseRunS GzCloseRunNoWf.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DinvLift DinvKeepD DinvKeepW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SpinePure ZArmsD DinvKeepGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA SpinePureSA DinvLiftA ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA DinvKeepDA DinvKeepGzA DinvKeepWA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require DinvSysS.

Section DinvSysSA_R.
  Context {rcA0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).    
#[local] Abbreviation DSA := (dstate OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj).

#[local] Abbreviation MDA := (DslMonad.MD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj).


Lemma dT_keepsSA : forall {A} (P : DSA -> Prop) (m : MDA A), dT P m (fun _ d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.keeps_dinvA P m.
Proof. intros A P m H. exact H. Qed.


Definition ad_step_31_stmtA : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.keeps_dinvA (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) (@SysArmsS.op_file_unlink OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa).


Lemma ad_step_31A : ad_step_31_stmtA.
Proof.
  unfold ad_step_31_stmtA. apply dT_keepsSA. apply dT_at. intros d0 (D & R & P).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_okg d0 P) as O. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.W_startA d0 D O R) as W0.
  unfold SysArmsS.op_file_unlink.
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.stepW_atA _ _ 0 0 d0 d0 (fun t => t = d_t d0) _ W0 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.tget_JSA d0 D O)).
  intros t d1 Et W1. subst t. cbv beta.
  destruct (SysState.sysm_unlink (zt_sys (d_t d0))) as [r s'].
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.stepWA _ _ 0 (0 + 0) d0 d1 _ _ W1 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.tput_JA _)).
  intros [] d2 _ W2.
  unfold DslZlibDS.znote. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.noteWSA _ _ (0 + 0 + 0) d0 d2 _ W2); [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX; lia|].
  intros d3 W3. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.retWA _ _ d0 d3 W3).
Qed.


Definition ad_step_32_stmtA : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.keeps_dinvA (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) (@SysArmsS.op_sys_stat OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa).


Lemma ad_step_32A : ad_step_32_stmtA.
Proof.
  unfold ad_step_32_stmtA. apply dT_keepsSA. apply dT_at. intros d0 (D & R & P).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_okg d0 P) as O. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.W_startA d0 D O R) as W0.
  unfold SysArmsS.op_sys_stat.
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.stepW_atA _ _ 0 0 d0 d0 (fun t => t = d_t d0) _ W0 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.tget_JSA d0 D O)).
  intros t d1 Et W1. subst t. cbv beta zeta.
  unfold DslZlibDS.znote. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.noteWSA _ _ (0 + 0) d0 d1 _ W1); [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX; lia|].
  intros d2 W2. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.retWA _ _ d0 d2 W2).
Qed.


Definition ad_step_28_stmtA : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.keeps_dinvA (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) (@SysArmsS.op_sys_plan OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa).


Lemma ad_step_28A : ad_step_28_stmtA.
Proof.
  unfold ad_step_28_stmtA. apply dT_keepsSA. apply dT_at. intros d0 (D & R & P).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_okg d0 P) as O. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.W_startA d0 D O R) as W0.
  unfold SysArmsS.op_sys_plan.
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.stepWA _ _ 0 _ d0 d0 _ _ W0 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.choice_JA 7)). intros k d1 _ W1.
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.stepWA _ _ 0 _ d0 d1 _ _ W1 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.take_JA _)). intros e d2 _ W2.
  pose proof W2 as ((D2 & O2 & _) & _).
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.stepW_atA _ _ 0 _ d0 d2 (fun t => t = d_t d2) _ W2 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.tget_JSA d2 D2 O2)).
  intros t d3 Et W3. subst t. cbv beta.
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.stepWA _ _ 0 _ d0 d3 _ _ W3 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.tput_JA _)). intros [] d4 _ W4.
  unfold DslZlibDS.zreport, dsl_report. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.noteWSA _ _ _ d0 d4 _ W4); [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX; lia|].
  intros d5 W5. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.retWA _ _ d0 d5 W5).
Qed.


Definition ad_step_29_stmtA : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.keeps_dinvA (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) (@SysArmsS.op_file_set OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa).


Lemma ad_step_29A : ad_step_29_stmtA.
Proof.
  unfold ad_step_29_stmtA. apply dT_keepsSA. apply dT_at. intros d0 (D & R & P).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_okg d0 P) as O. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.W_startA d0 D O R) as W0.
  unfold SysArmsS.op_file_set.
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.stepWA _ _ 0 _ d0 d0 _ _ W0 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.choice_JA 4)). intros src d1 _ W1.
  eapply (dT_bind _ _ _ (fun _ d2 => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.WA 0 d0 d2)).
  - destruct (src =? 0)%N; [| destruct (src =? 1)%N].
    + eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.stepWA _ _ 0 _ d0 d1 _ _ W1 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.take_JA _)). intros e d2 _ W2.
      apply dT_ret. intros d ->. exact W2.
    + eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.stepWA _ _ 0 _ d0 d1 _ _ W1 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.bounded_JA _)). intros n d2 _ W2.
      destruct (n =? 0)%N.
      * apply dT_ret. intros d ->. exact W2.
      * eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.stepWA _ _ 0 _ d0 d2 _ _ W2 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.fill_JA _)). intros bs d3 _ W3.
        apply dT_ret. intros d ->. exact W3.
    + eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.stepWA _ _ 0 _ d0 d1 _ _ W1 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.hget_JA _)). intros w d2 _ W2.
      apply dT_ret. intros d ->. exact W2.
  - intros po. apply dT_at. intros d2 W2. destruct po as [p|]; [| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.retWA _ _ d0 d2 W2)].
    pose proof W2 as ((D2 & O2 & _) & _).
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.stepW_atA _ _ 0 _ d0 d2 (fun t => t = d_t d2) _ W2 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.tget_JSA d2 D2 O2)).
    intros t d3 Et W3. subst t. cbv beta.
    destruct (SysState.sysm_file_set (zt_sys (d_t d2)) p (Z.of_nat (length p)) false) as [r s'].
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.stepWA _ _ 0 _ d0 d3 _ _ W3 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.tput_JA _)). intros [] d4 _ W4.
    destruct (negb (r =? 0)); [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.retWA _ _ d0 d4 W4)|].
    unfold DslZlibDS.znote. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.noteWSA _ _ _ d0 d4 _ W4); [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX; lia|].
    intros d5 W5. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.retWA _ _ d0 d5 W5).
Qed.


Lemma forget_fdWA : forall k (d0 d : DSA) fd, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.WA k d0 d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.WA k d0 (sd_h d (DslZlibS.forget_fd fd (d_h d))).
Proof.
  intros k d0 d fd ((D & O & F) & R & K). unfold DslZlibS.forget_fd.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.DinvSysS.forget_first_casesS K_FD (DslZlibS.same_fd fd) (d_h d)) as [E | (i & E)]; rewrite E.
  - assert (Ed : sd_h d (d_h d) = d) by (destruct d; reflexivity). rewrite Ed.
    split; [split; [exact D| split; [exact O| exact F]]| split; [exact R| exact K]].
  - split; [split; [| split]| split; [exact R| exact K]].
    + exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.dinv_clear_slot d i D).
    + apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.OKG_setA; [exact O| cbn; intros g Eg; discriminate Eg].
    + apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.mf_set_hA; [exact F| exact K].
Qed.


Definition ad_step_34_stmtA : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.keeps_dinvA (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) (@SysArmsS.op_fd_close OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa).


Lemma ad_step_34A : ad_step_34_stmtA.
Proof.
  unfold ad_step_34_stmtA. apply dT_keepsSA. apply dT_at. intros d0 (D & R & P).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_okg d0 P) as O. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.W_startA d0 D O R) as W0.
  unfold SysArmsS.op_fd_close.
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.stepWA _ _ 0 _ d0 d0 _ _ W0 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.hget_JA _)). intros w d1 _ W1.
  destruct w as [[slot e]|]; [destruct (h_p e) as [o|]|]; cbv zeta; [| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.retWA _ _ d0 d1 W1)| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.retWA _ _ d0 d1 W1)].
  pose proof W1 as ((D1 & O1 & _) & _).
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.stepW_atA _ _ 0 _ d0 d1 (fun t => t = d_t d1) _ W1 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.tget_JSA d1 D1 O1)).
  intros t d2 Et W2. subst t. cbv beta.
  destruct (SysState.sysm_close (zt_sys (d_t d1)) 0 (h_n e)) as [[r e'] s'].
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.stepWA _ _ 0 _ d0 d2 _ _ W2 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.tput_JA _)). intros [] d3 _ W3. cbv zeta.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.dT_modify_bindA. cbv beta.
  pose proof (forget_fdWA _ d0 d3 (match o with ZO_fd x => x | _ => h_n e end) W3) as W4.
  unfold DslZlibDS.znote. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.noteWSA _ _ _ d0 _ _ W4); [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX; lia|].
  intros d5 W5. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.retWA _ _ d0 d5 W5).
Qed.


Lemma keep_capWA : forall kind cap p k (d0 d1 : DSA), ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.KGZ_JA RESV ) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.WA k d0 d1 -> k + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX ->
  1 <= kind <= 64 -> (kind = K_RAW \/ kind = K_ZBUF) -> Z.of_N cap < 2^64 ->
  dT (fun d => d = d1) (@ZArmsD.keep_capD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD kind cap p)
     (fun _ d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.WA (k + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S) d0 d).
Proof.
  intros kind cap p k d0 d1 KG W1 Hk Hkind Hk2 Hcap. unfold ZArmsD.keep_capD, DslPrimD.ret.
  assert (HG0 : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia).
  destruct p as [|x p']; [apply dT_ret; intros d ->; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.W_monoA; [exact W1| lia]|]. cbv zeta.
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.stepWA _ _ 0 k d0 d1 _ _ W1 ltac:(lia) (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.dup_JA RESV ) _ _)). intros q d2 Hq W2.
  destruct q as [bs|]; [| apply dT_ret; intros d ->; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.W_monoA; [exact W2| lia]].
  assert (Hbs : Forall (fun b => 0 <= b < 256) bs).
  { rewrite (Hq bs eq_refl), repeatN_repeat. apply Forall_app. split; [apply DslPrimD.map_byte_of_bytes| constructor]. }
  eapply (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.hputWA RESV ) _ _ _ _ (k + 0) d0 d2 _ KG W2 ltac:(lia) Hkind).
  - assert (HL : (length bs <= N.to_nat cap)%nat).
    { rewrite (Hq bs eq_refl), repeatN_repeat. cbn [N.to_nat repeat]. rewrite app_nil_r, length_map. apply length_ltakeN_le. }
    apply Nat2Z.inj_le in HL. rewrite N_nat_Z in HL. rewrite lengthN_length, nat_N_Z. lia.
  - intros bs' [E|E]; cbn [h_p] in E; unfold obj_of_kind in E; destruct (_ =? K_ZBUF); inversion E; subst; exact Hbs.
  - intros g E. unfold obj_of_kind in E. destruct (_ =? K_ZBUF); discriminate E.
  - intros slot d3 W3. apply dT_ret. intros d ->. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.W_monoA; [exact W3| lia].
Qed.


Definition ad_step_30_stmtA : Prop :=
  GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.keeps_dinvA (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) (@SysArmsS.op_file_get OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa).


Lemma ad_step_30A : ad_step_30_stmtA.
Proof.
  unfold ad_step_30_stmtA. intros RUN. pose proof (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepGzA.KGZ_J_of_runA RESV ) RUN) as KG.
  apply dT_keepsSA. apply dT_at. intros d0 (D & R & P).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_okg d0 P) as O. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.W_startA d0 D O R) as W0.
  unfold SysArmsS.op_file_get.
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.stepWA _ _ 0 _ d0 d0 _ _ W0 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.choice_JA 2)). intros c d1 _ W1. cbv zeta.
  pose proof W1 as ((D1 & O1 & _) & _).
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.stepW_atA _ _ 0 _ d0 d1 (fun t => t = d_t d1) _ W1 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.tget_JSA d1 D1 O1)).
  intros t d2 Et W2. subst t. cbv beta zeta.
  match goal with |- context [SysState.sysm_file_get ?s ?n ?b] => destruct (SysState.sysm_file_get s n b) as [r bs] end.
  unfold DslZlibDS.znote. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.noteWSA _ _ _ d0 d2 _ W2); [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX; lia|]. intros d3 W3.
  unfold DslZlibDS.zreport, dsl_report. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.noteWSA _ _ _ d0 d3 _ W3); [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX; lia|]. intros d4 W4.
  eapply dT_bind.
  { eapply (keep_capWA _ _ _ _ d0 d4 KG W4).
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX; lia.
    - destruct (c =? 0)%N; cbv; split; discriminate.
    - destruct (c =? 0)%N; [left| right]; reflexivity.
    - vm_compute; reflexivity. }
  intros u. apply dT_at. intros d5 W5. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.retWA _ _ d0 d5 W5).
Qed.


Definition ad_step_33_stmtA : Prop :=
  GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.keeps_dinvA (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) (@SysArmsS.op_fd_open OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa).


Lemma ad_step_33A : ad_step_33_stmtA.
Proof.
  unfold ad_step_33_stmtA. intros RUN. pose proof (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepGzA.KGZ_J_of_runA RESV ) RUN) as KG.
  apply dT_keepsSA. apply dT_at. intros d0 (D & R & P).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_okg d0 P) as O. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.W_startA d0 D O R) as W0.
  unfold SysArmsS.op_fd_open.
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.stepWA _ _ 0 _ d0 d0 _ _ W0 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.choice_JA 3)). intros acc d1 _ W1.
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.stepWA _ _ 0 _ d0 d1 _ _ W1 ltac:(lia) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.u8_JA). intros b d2 _ W2. cbv zeta.
  pose proof W2 as ((D2 & O2 & _) & _).
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.stepW_atA _ _ 0 _ d0 d2 (fun t => t = d_t d2) _ W2 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.tget_JSA d2 D2 O2)).
  intros t d3 Et W3. subst t. cbv beta.
  match goal with |- context [SysState.sysm_open ?s ?e ?f] => destruct (SysState.sysm_open s e f) as [[r e'] s'] eqn:EO end.
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.stepWA _ _ 0 _ d0 d3 _ _ W3 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.tput_JA _)). intros [] d4 _ W4. cbv zeta.
  unfold DslZlibDS.znote. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.noteWSA _ _ _ d0 d4 _ W4); [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX; lia|]. intros d5 W5.
  destruct (r <? 0) eqn:Er; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.retWA _ _ d0 d5 W5)|].
  apply Z.ltb_ge in Er. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.DinvSysS.sysm_open_fd_lt _ _ _ _ _ _ EO) as Hr.
  eapply (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.hputWA RESV ) _ _ _ _ _ d0 d5 _ KG W5).
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX; lia.
  - cbv; split; discriminate.
  - lia.
  - intros bs' [E|E]; cbn [h_p] in E; discriminate E.
  - intros g E. discriminate E.
  - intros slot d6 W6. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.retWA _ _ d0 d6 W6).
Qed.

End DinvSysSA_R.
