(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvKeepJ.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require PendingPrefix PendingGzip.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KillKitSA.
Local Open Scope Z_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).

Lemma restore nb (d : DS) bl : d_blocks d = nb ++ bl -> PendingPrefix.addnb nb (sd_blocks d bl) = d.
Proof. destruct d; cbn; intro E. unfold PendingPrefix.addnb; cbn. now rewrite E. Qed.

Lemma remove nb (d : DS) bl : d_blocks d = nb ++ bl -> dinv d -> dinv (sd_blocks d bl).
Proof.
  intros B inv. apply KillKitSA.dinv_blocksA; [exact inv|]. pose proof (di_ids _ inv) as [low uniq].
  rewrite B in low, uniq. apply Forall_app in low. rewrite map_app in uniq. split; [exact (proj2 low)|now apply NoDup_app_remove_l in uniq].
Qed.

Lemma bounds nb (d : DS) bl i : d_blocks d = nb ++ bl -> dinv d -> PendingGzip.gzP nb (hclr i (sd_blocks d bl)).
Proof.
  intros B inv. split; [exact (VmRepA.vw_alloc_n _ (di_wf _ inv))|].
  apply Forall_map. pose proof (proj1 (di_ids _ inv)) as H. rewrite B, Forall_app in H. exact (proj1 H).
Qed.

Lemma reattach nb (d dk : DS) bl i : d_blocks d = nb ++ bl -> dinv d -> dinv dk ->
  kill_frame_gz (hclr i (sd_blocks d bl)) dk ->
  (forall b x, In b (map fst nb) -> In x bl -> fst x <> b) -> dinv (PendingPrefix.addnb nb dk).
Proof.
  intros B inv inv' frame fresh. apply KillKitSA.dinv_blocksA; [exact inv'|].
  pose proof (kg_ticks _ _ frame) as ticks. change (d_alloc_n d <= d_alloc_n dk <= d_alloc_n d + GZCLOSE_TICKS_S) in ticks.
  pose proof (ids_ok_mono _ _ _ (di_ids _ inv) (proj1 ticks)) as [H ND]. rewrite B, Forall_app in H. rewrite B, map_app in ND.
  pose proof (di_ids _ inv') as [H' ND']. split; [apply Forall_app; tauto|].
  rewrite map_app. apply DinvKeepJ.NoDup_app_dis; [exact (NoDup_app_remove_r _ _ ND)|exact ND'|].
  intros b Hb Hx. apply in_map_iff in Hx as (x & E & Hx). exact (fresh b x Hb (kg_sub _ _ frame x Hx) E).
Qed.
