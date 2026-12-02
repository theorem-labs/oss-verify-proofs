(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvKeepJ.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).

Section Blocks.
Variables (d d' : DS) (nb : list (N*(AsanCtrl.aptr*Z))) (k : Z).
Hypotheses (inv : dinv d) (room : d_alloc_n d + k < 2^31)
  (state : d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d'))
  (ticks : d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + k)
  (fresh : forall id, In id (map fst nb) -> d_alloc_n d <= Z.of_N id < d_alloc_n d')
  (distinct : NoDup (map fst nb)).
Lemma disjoint id x : In id (map fst nb) -> In x (d_blocks d) -> fst x <> id.
Proof.
  intros new old same. destruct (di_ids _ inv) as (bound & _). apply Forall_forall with (x:=x) in bound;[|exact old].
  pose proof (fresh id new). rewrite same in bound;lia.
Qed.
Lemma valid : dinv d'.
Proof.
  pose proof disjoint as sep.
  remember (d_alloc_n d') as n eqn:num. rewrite state. destruct inv as [wf live ar h0 bs (bounds & nd)].
  assert (num_range : 0<=n<2^31) by (pose proof (vw_alloc_n _ wf);lia).
  constructor;[destruct wf;constructor;first [assumption|exact num_range]|exact live|exact ar|exact h0|exact bs|].
  split.
  - apply Forall_app. split;apply Forall_forall;intros x here.
    + exact (proj2 (fresh _ (in_map fst nb x here))).
    + apply Forall_forall with (x:=x) in bounds;[|exact here]. exact (Z.lt_le_trans _ _ _ bounds (proj1 ticks)).
  - change (NoDup (map fst (nb ++ d_blocks d))). rewrite map_app. apply DinvKeepJ.NoDup_app_dis;[exact distinct|exact nd|].
    intros id new old. apply in_map_iff in old as (x & eq & here). exact (sep id x new here eq).
Qed.
Lemma relation hp pay cfg c : vm_rel hp pay cfg d c -> vm_rel hp pay cfg d' c.
Proof. intro rel. rewrite state;exact rel. Qed.
Lemma frame : mfSA k d d'.
Proof.
  pose proof (vw_cur _ (di_wf _ inv)) as cur. pose proof (mf_reflA k d ltac:(lia) ltac:(lia)) as same.
  remember (d_alloc_n d') as n eqn:num. rewrite state. destruct same;constructor;first [assumption|exact ticks].
Qed.
End Blocks.
