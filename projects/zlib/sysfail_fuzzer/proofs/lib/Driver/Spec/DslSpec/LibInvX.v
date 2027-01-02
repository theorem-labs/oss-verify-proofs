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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv KEvP ModelInv
     MI_Inv MI_Cnt LB_Tables LB_Inv LB_Sum LB_StmtA LB_Raw LB_Logic LB_Alloc LB_Hist.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslLogic VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts ZHooksD ZLogFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZKillFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).

Section LibInvX.
  Variable OI : zobj -> Prop.
  Hypothesis OI_def : forall z ds, OI (ZO_def z ds) -> deflateStateCheck ds = false.
  Hypothesis OI_inf : forall z st, OI (ZO_inf z st) -> inflateStateCheck st = false.

   
  Definition libinvX (nb : list N) (d : DS) : Prop :=
    Permutation (map fst (d_blocks d)) (nb ++ slots_blks (d_h d))
    /\ Forall (fun e => forall o, h_p e = Some o -> lib_payload (Some o) = true -> OI o) (d_h d)
    /\ Forall (fun b => 1 <= snd (snd b) <= LIBREQ_MAX) (d_blocks d)
    /\ Forall (fun e => (nbigE (d_blocks d) (obj_blks (h_p e)) <= 5)%nat) (d_h d).

  Lemma libinvX_nil : forall d, libinvX [] d <-> libinvD OI d.
  Proof. intros d. unfold libinvX, libinvD. cbn [app]. tauto. Qed.

  Theorem LIX_vm : forall nb d d', libinvX nb d -> d_h d' = d_h d -> d_blocks d' = d_blocks d -> libinvX nb d'.
  Proof. intros nb d d' (P & O & S & B) Eh Eb. unfold libinvX. rewrite Eh, Eb. auto. Qed.

  Theorem LIX_perm : forall nb nb' d, libinvX nb d -> Permutation nb nb' -> libinvX nb' d.
  Proof. intros nb nb' d (P & O & S & B) HP. split; [| auto]. etransitivity; [exact P|]. apply Permutation_app_tail. exact HP. Qed.

  Theorem LIX_clear : forall nb d i, libinvX nb d -> lib_payload (h_p (nthN i (d_h d) h_empty)) = false -> libinvX nb (hclr i d).
  Proof.
    intros nb d i (P & O & S & B) Hnl. unfold libinvX, hclr in *. destruct d; cbn [DState.d_h DState.d_blocks DState.sd_h] in *.
    split; [| split; [| split; [exact S| apply big_set_nonlib; [exact B| reflexivity]]]].
    - destruct (Nat.lt_ge_cases (N.to_nat i) (length d_h)) as [Hi|Hi].
      + pose proof (slots_blks_set_nthN d_h i h_empty Hi) as HP. cbn [h_p obj_blks] in HP. rewrite (obj_blks_nonlib _ Hnl), !app_nil_r in HP.
        etransitivity; [exact P|]. apply Permutation_app_head. symmetry; exact HP.
      + rewrite set_nthN_set_nth, set_nth_oob by exact Hi. exact P.
    - rewrite set_nthN_set_nth. destruct (Nat.lt_ge_cases (N.to_nat i) (length d_h)) as [Hi|Hi]; [| rewrite set_nth_oob by exact Hi; exact O].
      apply Forall_set_nth; [exact O| cbn; intros o E; discriminate E].
  Qed.

   
  Theorem LIBKX_def : forall nb d i z ds, dinv d -> libinvX nb d -> h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
    libinvX nb (kill_effect_def ds (hclr i d)).
  Proof.
    intros nb d i z ds Hd (P & O & S & B) Hp.
    assert (Hi : (N.to_nat i < length (d_h d))%nat).
    { destruct (Nat.lt_ge_cases (N.to_nat i) (length (d_h d))) as [Hi|Hi]; [exact Hi|]. rewrite nthN_nth, nth_oob in Hp by exact Hi. discriminate Hp. }
    assert (HOI : OI (ZO_def z ds)).
    { rewrite nthN_nth in Hp. apply (proj1 (Forall_forall _ _) O (nth (N.to_nat i) (d_h d) h_empty)); [apply nth_In; exact Hi| exact Hp| reflexivity]. }
    unfold kill_effect_def, dend_log, zapply, hclr, libinvX in *. rewrite (OI_def _ _ HOI), rev_dend_frees.
    destruct d; cbn [DState.d_h DState.d_blocks DState.sd_h DState.sd_blocks DState.sd_alloc_n DState.d_alloc_n] in *.
    split; [| split; [| split]].
    - pose proof (slots_blks_set_nthN d_h i h_empty Hi) as HP. rewrite Hp in HP. cbn [h_p obj_blks] in HP. rewrite app_nil_r in HP.
      apply (rapply_frees_perm (rev (def_blks ds)) [] d_blocks).
      etransitivity; [exact P|]. etransitivity; [apply Permutation_app_head; symmetry; exact HP|].
      rewrite app_assoc. etransitivity; [apply Permutation_app_comm|]. apply Permutation_app_tail. apply Permutation_rev.
    - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact O| cbn; intros o E; discriminate E].
    - eapply incl_Forall; [apply rapply_frees_incl; apply frees_onlyZ_map| exact S].
    - apply big_set_nonlib; [| reflexivity]. eapply Forall_impl; [| exact B]. intros e He. eapply Nat.le_trans; [apply nbigE_frees_le| exact He].
  Qed.

  Theorem LIBKX_inf : forall nb d i z st, dinv d -> libinvX nb d -> h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
    libinvX nb (kill_effect_inf st (hclr i d)).
  Proof.
    intros nb d i z st Hd (P & O & S & B) Hp.
    assert (Hi : (N.to_nat i < length (d_h d))%nat).
    { destruct (Nat.lt_ge_cases (N.to_nat i) (length (d_h d))) as [Hi|Hi]; [exact Hi|]. rewrite nthN_nth, nth_oob in Hp by exact Hi. discriminate Hp. }
    assert (HOI : OI (ZO_inf z st)).
    { rewrite nthN_nth in Hp. apply (proj1 (Forall_forall _ _) O (nth (N.to_nat i) (d_h d) h_empty)); [apply nth_In; exact Hi| exact Hp| reflexivity]. }
    unfold kill_effect_inf, iend_log, zapply, hclr, libinvX in *. rewrite (OI_inf _ _ HOI), rev_iend_frees.
    destruct d; cbn [DState.d_h DState.d_blocks DState.sd_h DState.sd_blocks DState.sd_alloc_n DState.d_alloc_n] in *.
    split; [| split; [| split]].
    - pose proof (slots_blks_set_nthN d_h i h_empty Hi) as HP. rewrite Hp in HP. cbn [h_p obj_blks] in HP. rewrite app_nil_r in HP.
      apply (rapply_frees_perm (rev (inf_blks st)) [] d_blocks).
      etransitivity; [exact P|]. etransitivity; [apply Permutation_app_head; symmetry; exact HP|].
      rewrite app_assoc. etransitivity; [apply Permutation_app_comm|]. apply Permutation_app_tail. apply Permutation_rev.
    - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact O| cbn; intros o E; discriminate E].
    - eapply incl_Forall; [apply rapply_frees_incl; apply frees_onlyZ_map| exact S].
    - apply big_set_nonlib; [| reflexivity]. eapply Forall_impl; [| exact B]. intros e He. eapply Nat.le_trans; [apply nbigE_frees_le| exact He].
  Qed.

  

  Theorem LIX_file : forall nb d i (e' : handle zobj),
    libinvX nb d -> (N.to_nat i < length (d_h d))%nat ->
    (forall o', h_p e' = Some o' -> lib_payload (Some o') = true -> OI o') ->
    Permutation (nb ++ obj_blks (h_p (nthN i (d_h d) h_empty))) (obj_blks (h_p e')) ->
    (nbigE (d_blocks d) (obj_blks (h_p e')) <= 5)%nat ->       
    libinvD OI (sd_h d (set_nthN i (d_h d) e')).
  Proof.
    intros nb d i e' (P & O & S & B) Hi HOI HP HB. unfold libinvX, libinvD in *.
    destruct d; cbn [DState.d_h DState.d_blocks DState.sd_h] in *.
    split; [| split; [| split; [exact S| rewrite set_nthN_set_nth; apply Forall_set_nth; [exact B| exact HB]]]].
    - pose proof (slots_blks_set_nthN d_h i e' Hi) as HQ.
      apply Permutation_app_inv_r with (l := obj_blks (h_p (nthN i d_h h_empty))).
      etransitivity; [apply Permutation_app_tail; exact P|].
      etransitivity; [apply Permutation_app_tail; apply Permutation_app_comm|]. rewrite <- app_assoc.
      etransitivity; [apply Permutation_app_head; exact HP|]. symmetry; exact HQ.
    - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact O| exact HOI].
  Qed.
End LibInvX.
