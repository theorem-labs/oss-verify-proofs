(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzBmapLawsP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section GzGrantLaws.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.

  Definition GZ_GRANT_UNKEPT : Prop :=
    forall (st' : PState) (LB LBL LBL' : list block) (m' : mem) (d d' : DS) (x : N) (k : block),
      RHEAP st' (LB ++ LBL') m' -> lbl_relS (DState.d_blocks d) LBL -> lbl_relS (DState.d_blocks d') LBL' ->
      List.NoDup (map fst (DState.d_blocks d')) ->
      GzCallP.gz_ids_ok (DState.d_blocks d) (DState.d_alloc_n d) -> DState.d_alloc_n d <= Z.of_N x ->
      bmapS (DState.d_blocks d') LBL' x = Some k ->
      ~ In k LB
      /\ (forall (y : N) (e : bptr * Z), ZHooksD.blk_lookup y (DState.d_blocks d) = Some e ->
            ZHooksD.blk_lookup y (DState.d_blocks d') = Some e -> bmapS (DState.d_blocks d) LBL y <> Some k).
End GzGrantLaws.

Lemma grant_lookup_in : forall (bl : list (N * (bptr * Z))) (y : N) (e : bptr * Z),
  ZHooksD.blk_lookup y bl = Some e -> In (y, e) bl.
Proof.
  induction bl as [|[b' pq] bl IH]; intros y e H; cbn in H; [discriminate|].
  destruct (b' =? y)%N eqn:E.
  - apply N.eqb_eq in E. subst b'. injection H as <-. left. reflexivity.
  - right. apply IH. exact H.
Qed.

Lemma grant_lookup_id : forall (bl : list (N * (bptr * Z))) (LBL : list block) (y : N) (p : bptr) (n0 : Z) (k : block),
  LibBlkMap.lbl_rel bl LBL -> ZHooksD.blk_lookup y bl = Some (p, n0) -> LibBlkMap.bmap bl LBL y = Some k -> blk_id k = p.
Proof.
  induction bl as [|[b' [p' n']] bl IH]; intros [|blk LBL] y p n0 k HR HL HM; cbn in HR, HL, HM;
    try discriminate; try contradiction.
  destruct HR as (HI & _ & HR).
  destruct (b' =? y)%N.
  - injection HL as <- <-. injection HM as <-. exact HI.
  - eapply IH; eassumption.
Qed.

Lemma grant_lookup_bmap : forall (bl : list (N * (bptr * Z))) (LBL : list block) (y : N) (e : bptr * Z),
  LibBlkMap.lbl_rel bl LBL -> ZHooksD.blk_lookup y bl = Some e ->
  exists k, LibBlkMap.bmap bl LBL y = Some k /\ blk_id k = fst e.
Proof.
  induction bl as [|[b' [p' n']] bl IH]; intros [|blk LBL] y e HR HL; cbn in HR, HL |- *;
    try discriminate; try contradiction.
  destruct HR as (HI & _ & HR).
  destruct (b' =? y)%N.
  - injection HL as <-. exists blk. split; [reflexivity| exact HI].
  - eapply IH; eassumption.
Qed.

Lemma grant_bmap_same_id : forall (bl : list (N * (bptr * Z))) (LBL : list block) (x y : N) (k k2 : block),
  LibBlkMap.lbl_rel bl LBL -> List.NoDup (map blk_id LBL) -> LibBlkMap.bmap bl LBL x = Some k ->
  LibBlkMap.bmap bl LBL y = Some k2 -> blk_id k = blk_id k2 -> x = y.
Proof.
  induction bl as [|[b' [p' n']] bl IH]; intros [|blk LBL] x y k k2 HR ND HX HY HE; cbn in HR, HX, HY;
    try discriminate; try contradiction.
  destruct HR as (_ & _ & HR).
  change (List.NoDup (blk_id blk :: map blk_id LBL)) in ND. apply NoDup_cons_iff in ND as [NI ND].
  destruct (b' =? x)%N eqn:Ex; destruct (b' =? y)%N eqn:Ey.
  - apply N.eqb_eq in Ex, Ey. congruence.
  - injection HX as <-. exfalso. apply NI. rewrite HE. apply in_map. eapply LibBlkMap.bmap_In. exact HY.
  - injection HY as <-. exfalso. apply NI. rewrite <- HE. apply in_map. eapply LibBlkMap.bmap_In. exact HX.
  - eapply IH; eassumption.
Qed.

Lemma grant_nodup_app_r : forall (A : Type) (l1 l2 : list A), List.NoDup (l1 ++ l2) -> List.NoDup l2.
Proof.
  intros A l1 l2. induction l1 as [|a l1 IH]; intros ND; [exact ND|].
  apply NoDup_cons_iff in ND as [_ ND]. apply IH. exact ND.
Qed.

Lemma grant_nodup_app_both : forall (A : Type) (l1 l2 : list A) (a : A),
  List.NoDup (l1 ++ l2) -> In a l1 -> In a l2 -> False.
Proof.
  intros A l1 l2 a. induction l1 as [|b l1 IH]; intros ND H1 H2; [destruct H1|].
  apply NoDup_cons_iff in ND as [NI ND]. destruct H1 as [<-|H1].
  - apply NI. apply in_or_app. right. exact H2.
  - exact (IH ND H1 H2).
Qed.

 
Theorem gz_grant_unkept_of : forall (RHEAP : PState -> list block -> mem -> Prop),
  GzBmapLawsP.GZ_RHEAP_NODUP RHEAP -> GZ_GRANT_UNKEPT RHEAP LibBlkMap.lbl_rel LibBlkMap.bmap.
Proof.
  intros RHEAP NODUP st' LB LBL LBL' m' d d' x k HR R R' _ IDS NX HK.
  pose proof (NODUP st' (LB ++ LBL') m' HR) as ND. rewrite map_app in ND.
  pose proof (LibBlkMap.bmap_In _ _ _ _ HK) as INK.
  split.
  - intros INL. apply (grant_nodup_app_both _ (map blk_id LB) (map blk_id LBL') (blk_id k) ND);
      apply in_map; assumption.
  - intros y [p n0] LY LY' HY.
    destruct (grant_lookup_bmap (DState.d_blocks d') LBL' y (p, n0) R' LY') as (k2 & HK2 & ID2). cbn in ID2.
    pose proof (grant_lookup_id (DState.d_blocks d) LBL y p n0 k R LY HY) as ID1.
    pose proof (grant_nodup_app_r _ (map blk_id LB) (map blk_id LBL') ND) as NDL'.
    assert (E : x = y)
      by (apply (grant_bmap_same_id (DState.d_blocks d') LBL' x y k k2 R' NDL' HK HK2); congruence).
    subst y. destruct IDS as [FA _]. rewrite Forall_forall in FA.
    pose proof (FA (x, (p, n0)) (grant_lookup_in (DState.d_blocks d) x (p, n0) LY)) as LT. cbn in LT. lia.
Qed.
