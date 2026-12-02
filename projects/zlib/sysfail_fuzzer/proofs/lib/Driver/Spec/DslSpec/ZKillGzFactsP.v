(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv KEvP ModelInv LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslLogic VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LiveD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzCloseRunS GzCloseRunNoWf GzCloseOI.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD LibInvX OIdef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZKillGzFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsD.    
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).

 
 
 
Lemma nodup_incl_filter_len {A} (f : A -> bool) (l1 l2 : list A) :
  List.NoDup l1 -> incl l1 l2 -> (length (List.filter f l1) <= length (List.filter f l2))%nat.
Proof.
  intros ND I. apply NoDup_incl_length; [apply NoDup_filter; exact ND|].
  intros x Hx. apply filter_In in Hx as [Hx Hf]. apply filter_In. split; [apply I; exact Hx| exact Hf].
Qed.

 
Lemma slot_in_range (h : list (handle zobj)) i o : h_p (nthN i h h_empty) = Some o -> (N.to_nat i < length h)%nat.
Proof.
  intros Hp. destruct (Nat.lt_ge_cases (N.to_nat i) (length h)) as [Hi|Hi]; [exact Hi|].
  rewrite nthN_nth, (LibInvD.nth_oob h (N.to_nat i) h_empty Hi) in Hp. discriminate Hp.
Qed.

 
 
 
Lemma LIBG_libinvD : LIBG_libinvD_stmt.
Proof.
  intros OI HOI d i g Hd (P & O & S & B) Hp.
  pose proof (slot_in_range (d_h d) i _ Hp) as Hi.
  split.
  - assert (H1 : OI (ZO_gz g)).
    { rewrite nthN_nth in Hp. apply (proj1 (Forall_forall _ _) O (nth (N.to_nat i) (d_h d) h_empty)); [apply nth_In; exact Hi| exact Hp| reflexivity]. }
    apply GzCloseOI.gzclose_ok_of_OI_D. apply HOI. exact H1.
  - exists (LibInvD.slots_blks (set_nthN i (d_h d) h_empty)).
    pose proof (LibInvD.slots_blks_set_nthN (d_h d) i h_empty Hi) as HP. rewrite Hp in HP. cbn [h_p LibInvD.obj_blks] in HP.
    rewrite app_nil_r in HP.
    etransitivity; [exact P|]. symmetry. exact HP.
Qed.

Lemma LIBK_gz_libinvD : LIBK_gz_libinvD_stmt.
Proof.
  intros OI d i g d' Hd (P & O & S & B) Hp [Heq Hsub Htk] Hb.
  pose proof (slot_in_range (d_h d) i _ Hp) as Hi.
  assert (Hh : d_h d' = set_nthN i (d_h d) h_empty) by (rewrite Heq; destruct d; reflexivity).
  assert (Hbl : d_blocks (hclr i d) = d_blocks d) by (destruct d; reflexivity).
  rewrite Hbl in Hsub.
  pose proof (di_ids _ Hd) as [_ NDd].
  assert (ND' : List.NoDup (map fst (d_blocks d'))).
  { apply (Permutation_NoDup (Permutation_sym Hb)) in NDd. eapply NoDup_app_remove_r. exact NDd. }
  unfold LibInvD.libinvD. rewrite Hh. split; [| split; [| split]].
  - pose proof (LibInvD.slots_blks_set_nthN (d_h d) i h_empty Hi) as HP. rewrite Hp in HP. cbn [h_p LibInvD.obj_blks] in HP.
    rewrite app_nil_r in HP.
    apply (Permutation_app_inv_r (GzStateS.gz_blks g)).
    etransitivity; [exact Hb|]. etransitivity; [exact P|]. symmetry. exact HP.
  - rewrite set_nthN_set_nth. apply LibInvD.Forall_set_nth; [exact O| cbn; intros o E; discriminate E].
  - eapply incl_Forall; [exact Hsub| exact S].
  - eapply LibInvD.big_set_nonlib; [| reflexivity]. eapply Forall_impl; [| exact B]. intros e He.
    eapply Nat.le_trans; [| exact He]. unfold LibInvD.nbigE. apply nodup_incl_filter_len; [| exact Hsub].
    eapply NoDup_map_inv. exact ND'.
Qed.

 
 
 
Lemma LIBG_libinvX : LIBG_libinvX_stmt.
Proof.
  intros OI HOI nb d i g Hd (P & O & S & B) Hp.
  pose proof (slot_in_range (d_h d) i _ Hp) as Hi.
  split.
  - assert (H1 : OI (ZO_gz g)).
    { rewrite nthN_nth in Hp. apply (proj1 (Forall_forall _ _) O (nth (N.to_nat i) (d_h d) h_empty)); [apply nth_In; exact Hi| exact Hp| reflexivity]. }
    apply GzCloseOI.gzclose_ok_of_OI_D. apply HOI. exact H1.
  - exists (nb ++ LibInvD.slots_blks (set_nthN i (d_h d) h_empty)).
    pose proof (LibInvD.slots_blks_set_nthN (d_h d) i h_empty Hi) as HP. rewrite Hp in HP. cbn [h_p LibInvD.obj_blks] in HP.
    rewrite app_nil_r in HP.
    etransitivity; [exact P|]. rewrite <- app_assoc. apply Permutation_app_head. symmetry. exact HP.
Qed.

Lemma LIBK_gz_libinvX : LIBK_gz_libinvX_stmt.
Proof.
  intros OI nb d i g d' Hd (P & O & S & B) Hp [Heq Hsub Htk] Hb.
  pose proof (slot_in_range (d_h d) i _ Hp) as Hi.
  assert (Hh : d_h d' = set_nthN i (d_h d) h_empty) by (rewrite Heq; destruct d; reflexivity).
  assert (Hbl : d_blocks (hclr i d) = d_blocks d) by (destruct d; reflexivity).
  rewrite Hbl in Hsub.
  pose proof (di_ids _ Hd) as [_ NDd].
  assert (ND' : List.NoDup (map fst (d_blocks d'))).
  { apply (Permutation_NoDup (Permutation_sym Hb)) in NDd. eapply NoDup_app_remove_r. exact NDd. }
  unfold LibInvX.libinvX. rewrite Hh. split; [| split; [| split]].
  - pose proof (LibInvD.slots_blks_set_nthN (d_h d) i h_empty Hi) as HP. rewrite Hp in HP. cbn [h_p LibInvD.obj_blks] in HP.
    rewrite app_nil_r in HP.
    apply (Permutation_app_inv_r (GzStateS.gz_blks g)).
    etransitivity; [exact Hb|]. etransitivity; [exact P|]. rewrite <- app_assoc. apply Permutation_app_head. symmetry. exact HP.
  - rewrite set_nthN_set_nth. apply LibInvD.Forall_set_nth; [exact O| cbn; intros o E; discriminate E].
  - eapply incl_Forall; [exact Hsub| exact S].
  - eapply LibInvD.big_set_nonlib; [| reflexivity]. eapply Forall_impl; [| exact B]. intros e He.
    eapply Nat.le_trans; [| exact He]. unfold LibInvD.nbigE. apply nodup_incl_filter_len; [| exact Hsub].
    eapply NoDup_map_inv. exact ND'.
Qed.
