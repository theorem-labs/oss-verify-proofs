(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA kill_stmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import LibRepA PendingStreamA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteS RuntimeInsertionA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Open Scope Z_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).

Lemma cleared_slot l j : h_p (nth j (set_nth j l (@h_empty zobj)) h_empty) = None.
Proof.
  destruct (Nat.lt_ge_cases j (length l)) as [Hin|Hout].
  - rewrite nth_set_nth_same by exact Hin. reflexivity.
  - rewrite nth_overflow by (rewrite length_set_nth; exact Hout). reflexivity.
Qed.

Lemma clear o pv n nb m d ps LA LBL i : librepPendA o pv n nb m d ps LA LBL ->
  lib_payload (h_p (nthN i (d_h d) h_empty)) = false ->
  librepPendA o pv n nb m (hclr i d) (set_nthN i ps 0) LA LBL.
Proof.
  intros (NL & LBL0 & bl0 & HA & -> & GR & EB & LR & LP & PM & FR & IA & PV & SR & TA & DW & ZO) NP.
  exists NL, LBL0, bl0, HA. split; [reflexivity|]. split; [exact GR|]. split; [exact EB|].
  split.
  { pose proof (ll_clearA _ _ (LibRepFullA.lib_lawsAH_full HA) m (sd_blocks d bl0) ps LA LBL0 i LR NP) as C.
    unfold hclr in C |- *. destruct d; exact C. }
  split; [exact LP|]. split; [exact PM|]. split; [exact FR|]. split; [exact IA|]. split; [exact PV|].
  split; [exact SR|]. split; [exact TA|]. split; [|exact ZO].
  intros j Hj H.
  assert (E : d_h (hclr i d) = set_nth (N.to_nat i) (d_h d) h_empty) by (unfold hclr; rewrite <- set_nthN_set_nth; reflexivity).
  rewrite E in H. rewrite set_nthN_set_nth. destruct (Nat.eq_dec j (N.to_nat i)) as [->|NE].
  - exfalso. exact (H (cleared_slot _ _)).
  - rewrite nth_set_nth_other in H by exact NE. rewrite nth_set_nth_other by exact NE. exact (DW j Hj H).
Qed.

Lemma restore nb (d : DS) bl X : d_blocks d = nb ++ bl ->
  sd_blocks (sd_h (sd_blocks d bl) X) (nb ++ d_blocks (sd_blocks d bl)) = sd_h d X.
Proof. destruct d. cbn. intro H. rewrite H. reflexivity. Qed.

Lemma file o pv n nb m d ps LA LBL i : librepPendA o pv n nb m d ps LA LBL -> (i < 16)%N ->
  nthN i (d_h d) h_empty = h_empty ->
  LibRepFullA.librepFullA m (sd_h d (set_nthN i (d_h d) (A_hsiteS.hput_eA (kind_ofA (Some o)) o n)))
    (set_nthN i ps pv) LA LBL.
Proof.
  intros (NL & LBL0 & bl0 & HA & -> & GR & EB & LR & LP & PM & FR & IA & PV & SR & TA & DW & ZO) Hi HE.
  exists HA. rewrite nthN_nth in HE.
  pose proof (FILE_PEND_A_ok m (sd_blocks d bl0) ps LA LBL0 HA (N.to_nat i) (A_hsiteS.hput_eA (kind_ofA (Some o)) o n)
    pv nb NL o LR ltac:(lia) HE GR FR PM eq_refl eq_refl LP IA PV SR TA ltac:(intros j Hj _ H; exact (DW j Hj H)) ZO) as X.
  rewrite (restore nb d bl0 _ EB) in X. rewrite !set_nthN_set_nth. exact X.
Qed.

Section Laws.
  Context {rc : runConstT}.
  Lemma laws kit killD killI killG AI close_depth resv o pv n nb : 0 < pv < 2^64 ->
    (forall F d i victim, RuntimeInsertionA.kill_at kit killD killI killG hpA AI close_depth resv
       (librepPendA o pv n nb) victim F i d) ->
    RuntimeInsertionA.pend_lawsA kit killD killI killG LibRepFullA.librepFullA hpA AI close_depth resv
      (librepPendA o pv n nb) (kind_ofA (Some o)) o pv n.
  Proof.
    intros PV kill. constructor.
    - exact PV.
    - exact (PEND_FRAME_A_ok o pv n nb).
    - exact (PEND_VM_A_ok o pv n nb).
    - intros m d ps LA LBL e (NL & LBL0 & bl0 & HA & _ & _ & _ & LR & _) Hin.
      exact (ll_kindsA _ _ (LibRepFullA.lib_lawsAH_full HA) m (sd_blocks d bl0) ps LA LBL0 e LR Hin).
    - intros m d ps LA LBL i old (NL & LBL0 & bl0 & HA & _ & _ & _ & LR & _) Hi HS HO.
      exact (ll_zstrmA _ _ (LibRepFullA.lib_lawsAH_full HA) m (sd_blocks d bl0) ps LA LBL0 i old LR Hi HS HO).
    - exact (clear o pv n nb).
    - exact kill.
    - exact (file o pv n nb).
  Qed.
End Laws.
