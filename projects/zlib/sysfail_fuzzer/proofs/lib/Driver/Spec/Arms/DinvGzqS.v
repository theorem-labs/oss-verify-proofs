(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzqS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).

 
Lemma dT_keeps : forall {A} (P : DS -> Prop) (m : MDP A), dT P m (fun _ d => dinv d) -> keeps_dinv P m.
Proof. intros A P m H. exact H. Qed.

 
Lemma gzq_handle_W : forall {B} (g : option (N * Z * GzStateS.gzst) -> MDP B) k (d0 d1 : DS) (Q : B -> DS -> Prop),
  W k d0 d1 -> (forall h d2, W k d0 d2 -> dT (fun d => d = d2) (g h) Q) ->
  dT (fun d => d = d1) (bindD (@ArmsGzqS.gzq_handle PState bptr) g) Q.
Proof.
  intros B g k d0 d1 Q W1 Hg. unfold ArmsGzqS.gzq_handle.
  eapply (dT_bind _ g _ (fun _ d2 => W k d0 d2)).
  - eapply (stepW _ _ 0 k d0 d1 _ _ W1 ltac:(lia) (hget_J K_GZ)).
    intros w d2 _ W2. rewrite Z.add_0_r in W2.
    destruct w as [[slot e]|]; [destruct (h_p e) as [o|]; [destruct o|]|];
      apply dT_ret; intros d E; subst d; exact W2.
  - intros h. apply dT_at. intros d2 W2. exact (Hg h d2 W2).
Qed.

 
 
 
Definition ad_step_52_stmt : Prop :=
  keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d) (@ArmsGzqS.op_gz_tell PState bptr ps_so set_so_ps).

Lemma ad_step_52 : ad_step_52_stmt.
Proof.
  unfold ad_step_52_stmt. apply dT_keeps. apply dT_at. intros d0 (D & R & (_ & O & _)).
  pose proof (W_start d0 D O R) as W0.
  unfold ArmsGzqS.op_gz_tell.
  apply (gzq_handle_W _ 0 d0 d0 _ W0).
  intros h d2 W2. destruct h as [[[slot n] g]|]; cbv zeta.
  - unfold DslZlibDS.znote. eapply (noteW _ _ 0 d0 d2 _ W2); [unfold ARM_TICKS_MAX; lia|].
    intros d3 W3. exact (retW _ _ d0 d3 W3).
  - exact (retW _ _ d0 d2 W2).
Qed.

 
 
 
Definition ad_step_54_stmt : Prop :=
  keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d) (@ArmsGzqS.op_gz_eof PState bptr ps_so set_so_ps).

Lemma ad_step_54 : ad_step_54_stmt.
Proof.
  unfold ad_step_54_stmt. apply dT_keeps. apply dT_at. intros d0 (D & R & (_ & O & _)).
  pose proof (W_start d0 D O R) as W0.
  unfold ArmsGzqS.op_gz_eof.
  apply (gzq_handle_W _ 0 d0 d0 _ W0).
  intros h d2 W2. destruct h as [[[slot n] g]|]; cbv zeta.
  - unfold DslZlibDS.znote. eapply (noteW _ _ 0 d0 d2 _ W2); [unfold ARM_TICKS_MAX; lia|].
    intros d3 W3. exact (retW _ _ d0 d3 W3).
  - exact (retW _ _ d0 d2 W2).
Qed.

 
 
 
Definition ad_step_57_stmt : Prop :=
  keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d) (@ArmsGzqS.op_gz_error PState bptr ps_so set_so_ps).

Lemma ad_step_57 : ad_step_57_stmt.
Proof.
  unfold ad_step_57_stmt. apply dT_keeps. apply dT_at. intros d0 (D & R & (_ & O & _)).
  pose proof (W_start d0 D O R) as W0.
  unfold ArmsGzqS.op_gz_error.
  apply (gzq_handle_W _ 0 d0 d0 _ W0).
  intros h d2 W2. destruct h as [[[slot n] g]|]; cbv zeta.
  - unfold DslZlibDS.znote. eapply (noteW _ _ 0 d0 d2 _ W2); [unfold ARM_TICKS_MAX; lia|].
    intros d3 W3.
    destruct (GzqS.gz_msgstr g) as [bs|].
    + unfold DslZlibDS.zreport, dsl_report. eapply (noteW _ _ (0 + 1) d0 d3 _ W3); [unfold ARM_TICKS_MAX; lia|].
      intros d4 W4. exact (retW _ _ d0 d4 W4).
    + eapply (dT_bind _ _ _ (fun _ d4 => W (0 + 1) d0 d4)).
      * apply dT_ret. intros d E; subst d; exact W3.
      * intros u. apply dT_at. intros d4 W4. exact (retW _ _ d0 d4 W4).
  - exact (retW _ _ d0 d2 W2).
Qed.
