(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMap LibBlkMapKeep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzCallConcP GzStateP GzBmapLawsP GzBmapLawsInstP
  GzFpResultP RMalloc_iface.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Lemma in_blks_dec : forall (L : list block) (a : Z), {GzCallP.gz_in_blks L a} + {~ GzCallP.gz_in_blks L a}.
Proof.
  induction L as [|k L IH]; intros a.
  - right. intros (k & [] & _).
  - destruct (IH a) as [H|H].
    + left. destruct H as (k' & Hk & Hr). exists k'. split; [right; exact Hk| exact Hr].
    + destruct (Z_le_dec (blk_addr k) a) as [H1|H1]; [destruct (Z_lt_dec a (blk_addr k + blk_size k)) as [H2|H2]|].
      * left. exists k. split; [left; reflexivity| lia].
      * right. intros (k' & [<-|Hk] & Hr); [lia| exact (H (ex_intro _ k' (conj Hk Hr)))].
      * right. intros (k' & [<-|Hk] & Hr); [lia| exact (H (ex_intro _ k' (conj Hk Hr)))].
Qed.

Lemma nodup_map_app_neq : forall {A B} (f : A -> B) (L1 L2 : list A) x y,
  List.NoDup (map f (L1 ++ L2)) -> In x L1 -> In y L2 -> f x <> f y.
Proof.
  intros A B f L1 L2 x y ND Hx Hy E. rewrite map_app in ND.
  induction L1 as [|z L1 IH]; [contradiction|].
  cbn [map app] in ND. inversion ND as [|w l Hn ND1 Ew]; subst.
  destruct Hx as [<-|Hx].
  - apply Hn. apply in_or_app. right. rewrite E. apply in_map. exact Hy.
  - exact (IH ND1 Hx).
Qed.

Lemma nodup_map_eq : forall {A B} (f : A -> B) (L : list A) x y,
  List.NoDup (map f L) -> In x L -> In y L -> f x = f y -> x = y.
Proof.
  intros A B f L x y ND. induction L as [|z L IH]; [intros []|].
  cbn [map] in ND. inversion ND as [|w l Hn ND1 Ew]; subst.
  intros [<-|Hx] [<-|Hy] E; auto.
  - exfalso. apply Hn. rewrite E. apply in_map. exact Hy.
  - exfalso. apply Hn. rewrite <- E. apply in_map. exact Hx.
Qed.

Lemma bmap_key : forall bl (LBL : list block) x k, LibBlkMap.bmap bl LBL x = Some k -> In x (map fst bl).
Proof.
  induction bl as [|[b' e] bl IH]; intros LBL x k H; [discriminate|].
  cbn [LibBlkMap.bmap] in H. destruct LBL as [|blk LBL']; [discriminate|].
  destruct (N.eqb_spec b' x) as [E|E]; [left; exact E| right; exact (IH LBL' x k H)].
Qed.

Lemma bmap_named : forall bl (LBL : list block) k, LibBlkMap.lbl_rel bl LBL -> List.NoDup (map fst bl) -> In k LBL ->
  exists x, LibBlkMap.bmap bl LBL x = Some k.
Proof.
  induction bl as [|[b' [q n]] bl IH]; intros LBL k HR ND Hk.
  - cbn in HR. destruct LBL; [contradiction| contradiction].
  - destruct LBL as [|blk LBL']; [contradiction|]. cbn in HR. destruct HR as (_ & _ & HR).
    cbn [map fst] in ND. inversion ND as [|w l Hn ND1 Ew]; subst.
    destruct Hk as [<-|Hk].
    + exists b'. cbn [LibBlkMap.bmap]. rewrite N.eqb_refl. reflexivity.
    + destruct (IH LBL' k HR ND1 Hk) as (x & Ex). exists x. cbn [LibBlkMap.bmap].
      destruct (N.eqb_spec b' x) as [E|E]; [| exact Ex].
      exfalso. apply Hn. subst x. exact (bmap_key bl LBL' b' k Ex).
Qed.

Lemma bmap_inj : forall bl (LBL : list block) x y k, LibBlkMap.lbl_rel bl LBL -> List.NoDup (map fst bl) ->
  List.NoDup (map blk_id LBL) -> LibBlkMap.bmap bl LBL x = Some k -> LibBlkMap.bmap bl LBL y = Some k -> x = y.
Proof.
  induction bl as [|[b' [q n]] bl IH]; intros LBL x y k HR ND NDL Hx Hy; [discriminate|].
  destruct LBL as [|blk LBL']; [contradiction|]. cbn in HR. destruct HR as (_ & _ & HR).
  cbn [map fst] in ND. inversion ND as [|w l Hn ND1 Ew]; subst.
  cbn [map] in NDL. inversion NDL as [|w l Hn2 NDL1 Ew2]; subst.
  cbn [LibBlkMap.bmap] in Hx, Hy.
  destruct (N.eqb_spec b' x) as [Ex|Ex]; destruct (N.eqb_spec b' y) as [Ey|Ey].
  - congruence.
  - injection Hx as <-. exfalso. apply Hn2. apply in_map. exact (LibBlkMap.bmap_In bl LBL' y blk Hy).
  - injection Hy as <-. exfalso. apply Hn2. apply in_map. exact (LibBlkMap.bmap_In bl LBL' x blk Hx).
  - exact (IH LBL' x y k HR ND1 NDL1 Hx Hy).
Qed.

 
Lemma gz_fp_keep_of : forall RHEAP, GzFpResultP.gz_fp_keep_of_stmt RHEAP.
Proof.
  intros RHEAP DISJ NODUP st' d d' LB LBL LBL' m' p gc g2 X RH HR ND HR' ND2 LV BK IDS Eself RR a
    [Hpa|(b & k' & Hb & Hns & Ek' & Hak')]; [left; left; exact Hpa|].
  destruct (in_blks_dec (LB ++ LBL) a) as [(k0 & Hk0 & Ha0)|Hn]; [|right; right; exact Hn].
  pose proof (NODUP _ _ _ RH) as ND'.
  pose proof (LibBlkMap.bmap_In _ _ _ _ Ek') as Ik'.
  assert (NDL' : List.NoDup (map blk_id LBL')) by (rewrite map_app in ND'; exact (NoDup_app_remove_l _ _ ND')).
  assert (SAME : forall k1, In k1 (LB ++ LBL') -> blk_addr k1 <= a < blk_addr k1 + blk_size k1 ->
                 blk_id k1 = blk_id k').
  { intros k1 Hk1 Ha1. destruct (decide (blk_id k1 = blk_id k')) as [E|E]; [exact E|].
    exfalso. destruct (DISJ st' (LB ++ LBL') m' k1 k' RH Hk1 ltac:(apply in_or_app; right; exact Ik') E); lia. }
  apply in_app_or in Hk0. destruct Hk0 as [Hk0|Hk0].
  - exfalso. apply (nodup_map_app_neq blk_id LB LBL' k0 k' ND' Hk0 Ik').
    exact (SAME k0 ltac:(apply in_or_app; left; exact Hk0) Ha0).
  - destruct (LV k0 Hk0) as [Hk0'|HX]; [| right; left; exact (HX a Ha0)].
    assert (E0 : k0 = k').
    { apply (nodup_map_eq blk_id LBL' k0 k' NDL' Hk0' Ik').
      exact (SAME k0 ltac:(apply in_or_app; right; exact Hk0') Ha0). }
    subst k0.
    destruct (bmap_named _ _ k' HR ND Hk0) as (x & Ex).
    pose proof (LibBlkMapKeep.bmap_lookup _ _ _ _ HR Ex) as Lx.
    destruct (BK x _ Lx) as [Lx'|HXk]; [| right; left; exact (HXk k' Hk0 eq_refl a Ha0)].
    assert (Ex' : LibBlkMap.bmap (DState.d_blocks d') LBL' x = Some k').
    { apply (LibBlkMapKeep.bmap_keep _ _ _ _ x k' HR HR' NDL' Ex); [rewrite Lx', Lx; reflexivity| exact Ik']. }
    assert (Exb : x = b) by exact (bmap_inj _ _ x b k' HR' ND2 NDL' Ex' Ek').
    subst x.
    destruct (RR b Hb) as [Hbc|Hfresh].
    + left. right. exists b, k'. split; [exact Hbc|]. split; [rewrite <- Eself; exact Hns|].
      split; [exact Ex| exact Hak'].
    + exfalso. destruct IDS as [IDF _]. pose proof (bmap_key _ _ _ _ Ex) as Kb.
      apply in_map_iff in Kb. destruct Kb as ([b0 e0] & Eb0 & Ib0). cbn [fst] in Eb0. subst b0.
      rewrite Forall_forall in IDF. pose proof (IDF _ Ib0) as Hlt. cbn [fst] in Hlt. lia.
Qed.

Section InstP.
  Context {rc : runConstT}.

   
  Lemma gz_fp_keepP : GzFpResultP.GZ_FP_KEEP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RHEAP.
  Proof.
    exact (gz_fp_keep_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RHEAP GzCallConcP.gzc_rheap_disj
             GzBmapLawsInstP.rheap_nodup_P).
  Qed.
End InstP.
