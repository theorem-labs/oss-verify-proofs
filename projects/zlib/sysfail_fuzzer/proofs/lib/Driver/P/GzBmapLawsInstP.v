(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps MallocBlocks MallocFacts_inv MallocFacts_inv2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap LibBlkMapKeep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzBmapLawsP.
Import ListNotations.

 
Lemma bmap_in_ids : forall bl LBL x k, LibBlkMap.bmap bl LBL x = Some k -> In x (map fst bl).
Proof.
  induction bl as [|[b' pn] bl IH]; intros [|blk LBL] x k H; cbn in H; try discriminate H.
  cbn. revert H. destruct (b' =? x)%N eqn:E; intros H.
  - left. apply N.eqb_eq in E. exact E.
  - right. exact (IH LBL x k H).
Qed.

Lemma bmap_lookup_inst : GzBmapLawsP.GZ_BMAP_LOOKUP LibBlkMap.lbl_rel LibBlkMap.bmap.
Proof. exact LibBlkMapKeep.bmap_lookup. Qed.

Lemma lbl_named_inst : GzBmapLawsP.GZ_LBL_NAMED LibBlkMap.lbl_rel LibBlkMap.bmap.
Proof.
  unfold GzBmapLawsP.GZ_LBL_NAMED.
  induction bl as [|[b' [p n]] bl IH]; intros [|blk LBL] k Hr ND Hin; cbn in Hr; try contradiction.
  cbn [map fst] in ND. apply NoDup_cons_iff in ND. destruct ND as (NI & ND').
  destruct Hin as [<- | Hin].
  - exists b'. cbn. rewrite N.eqb_refl. reflexivity.
  - destruct (IH LBL k (proj2 (proj2 Hr)) ND' Hin) as (x & Hx).
    exists x. cbn.
    assert (NE : (b' =? x)%N = false).
    { apply N.eqb_neq. intros <-. apply NI. exact (bmap_in_ids _ _ _ _ Hx). }
    rewrite NE. exact Hx.
Qed.

 
Lemma lbl_named_needs_nodup : forall p : bptr,
  exists bl LBL k, LibBlkMap.lbl_rel bl LBL /\ In k LBL /\ forall x, LibBlkMap.bmap bl LBL x <> Some k.
Proof.
  intros p. exists [(5%N, (p, 1%Z)); (5%N, (p, 2%Z))], [(p, 0%Z, 1%Z); (p, 0%Z, 2%Z)], (p, 0%Z, 2%Z).
  split; [cbn; repeat split; reflexivity |].
  split; [right; left; reflexivity |].
  intros x. cbn [LibBlkMap.bmap]. destruct (5 =? x)%N; cbv iota; congruence.
Qed.

 
Lemma nodup_slot_id : forall l : list block, NoDup (map blk_slot l) -> NoDup (map blk_id l).
Proof. intros l H. apply (NoDup_map_inv fst). rewrite map_map. exact H. Qed.

Section HeapInst.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

  Lemma rheap_nodup_P : GzBmapLawsP.GZ_RHEAP_NODUP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RHEAP.
  Proof.
    intros s LB m (st & LB0 & HP & _ & _ & (_ & AR)).
    destruct (areach_inv _ _ _ AR) as (L & LS & BL & INV & _ & _ & _ & CR).
    apply (Permutation_NoDup (Permutation_map blk_id HP)).
    apply nodup_slot_id. eapply LB_nodup.
    all: first [exact INV | exact CR | reflexivity].
  Qed.

  Lemma rheap_nodup_U : GzBmapLawsP.GZ_RHEAP_NODUP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP.
  Proof.
    intros s LB m (st & LB0 & HP & _ & _ & (_ & AR)).
    destruct (areach_inv _ _ _ AR) as (L & LS & BL & INV & _ & _ & _ & CR).
    apply (Permutation_NoDup (Permutation_map blk_id HP)).
    apply nodup_slot_id. eapply LB_nodup.
    all: first [exact INV | exact CR | reflexivity].
  Qed.
End HeapInst.
