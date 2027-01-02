(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv KEvP ModelInv
     MI_Inv MI_Cnt LB_Tables LB_Inv LB_Sum LB_StmtA LB_Raw LB_Logic LB_Alloc LB_Hist LB_PTarget.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslLogic VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LiveD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftZCFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).

 
 
 
Lemma zapplyZC_nodeny : zapplyZC_nodeny_stmt.
Proof. intros l ps g d H. unfold zapplyZC. rewrite H. reflexivity. Qed.
Lemma zapplyZC_deny : zapplyZC_deny_stmt.
Proof. intros l ps g d H. unfold zapplyZC. rewrite H. reflexivity. Qed.
Lemma zapplyZC_blocks : zapplyZC_blocks_stmt.
Proof. intros l ps g d. unfold zapplyZC, zapply. destruct (has_deny (zg_log g)); destruct d; reflexivity. Qed.
Lemma zapplyZC_alloc_n : zapplyZC_alloc_n_stmt.
Proof. intros l ps g d. unfold zapplyZC, zapply. destruct (has_deny (zg_log g)); destruct d; reflexivity. Qed.
Lemma zapplyZC_h : zapplyZC_h_stmt.
Proof. intros l ps g d. unfold zapplyZC, zapply. destruct (has_deny (zg_log g)); destruct d; reflexivity. Qed.
Lemma zt_set_sys_same : zt_set_sys_same_stmt.
Proof. intros t. destruct t; reflexivity. Qed.

 
 
 
Lemma zliftZC_G : zliftZC_G_stmt.
Proof.
  unfold zliftZC_G_stmt. intros A X d0 req garb m a g Hm Hok. unfold zliftZC.
  eapply bind_G; [apply getD_G|]. rewrite Hm.
  eapply dspecP_bind.
  { eapply dspecP_pre; [apply (replayD_G (rev (zg_log g)) X d0 (d_blocks d0)); apply Forall_rev; exact Hok|].
    intros d s mo [-> HG]. split; [symmetry; apply sd_blocks_same| exact HG]. }
  intros []. cbv beta. apply dspecP_pointwise. intros d1 s1 mo1 (ps & Hlen & -> & HG1).
  eapply dspecP_pre with (P := atG X (sd_blocks d0 (rapply (rev (zg_log g)) ps (d_blocks d0))));
    [| intros d s mo (-> & -> & ->); split; [reflexivity| exact HG1]].
  eapply bind_G; [apply modify_G; reflexivity|].
  destruct (has_deny (zg_log g)) eqn:Hdn; cbv iota.
  - eapply bind_G; [apply modify_G; reflexivity|].
    eapply dspecP_post; [apply ret_G|]. intros a' d s mo (-> & -> & HG). split; [reflexivity|]. split; [| exact HG].
    exists ps. split; [rewrite Hlen; apply nZA_rev| unfold zapplyZC, zapply; rewrite Hdn; reflexivity].
  - eapply bind_G; [apply ret_G|].
    eapply dspecP_post; [apply ret_G|]. intros a' d s mo (-> & -> & HG). split; [reflexivity|]. split; [| exact HG].
    exists ps. split; [rewrite Hlen; apply nZA_rev| unfold zapplyZC, zapply; rewrite Hdn; reflexivity].
Qed.

Lemma zliftZC_L : zliftZC_L_stmt.
Proof.
  unfold zliftZC_L_stmt. intros A X d0 req garb m a g Hm Hok Hd HT. unfold zliftZC.
  eapply bind_Q; [apply getD_Q|]. rewrite Hm.
  eapply dspecL_bind.
  { eapply dspecL_pre; [apply (replayD_L (rev (zg_log g)) X d0 (d_blocks d0)); [apply Forall_rev; exact Hok| exact Hd| rewrite nZA_rev; exact HT]|].
    intros d s mo [-> HQ]. split; [symmetry; apply sd_blocks_same| exact HQ]. }
  intros []. cbv beta. apply dspecL_pointwise. intros d1 s1 mo1 (ps & Hlen & -> & HQ1).
  eapply dspecL_pre with (P := atQ X (sd_blocks d0 (rapply (rev (zg_log g)) ps (d_blocks d0))));
    [| intros d s mo (-> & -> & ->); split; [reflexivity| exact HQ1]].
  eapply bind_Q; [apply modify_Q; rewrite !held_blocks; destruct d0; reflexivity|].
  destruct (has_deny (zg_log g)) eqn:Hdn; cbv iota.
  - eapply bind_Q; [apply modify_Q; destruct d0; reflexivity|].
    eapply dspecL_post; [apply ret_Q|]. intros a' d s mo (-> & -> & HQ). split; [reflexivity|]. split; [| exact HQ].
    exists ps. split; [rewrite Hlen; apply nZA_rev| unfold zapplyZC, zapply; rewrite Hdn; reflexivity].
  - eapply bind_Q; [apply ret_Q|].
    eapply dspecL_post; [apply ret_Q|]. intros a' d s mo (-> & -> & HQ). split; [reflexivity|]. split; [| exact HQ].
    exists ps. split; [rewrite Hlen; apply nZA_rev| unfold zapplyZC, zapply; rewrite Hdn; reflexivity].
Qed.
