(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMap.
Import ListNotations.

 
Lemma bmap_lookup : forall (bl : list (N * (bptr * Z))) (LBL : list block) (x : N) (k : block),
    lbl_rel bl LBL -> bmap bl LBL x = Some k -> blk_lookup x bl = Some (blk_id k, blk_size k).
Proof.
  induction bl as [|[b [p n]] bl IH]; intros [|k0 LBL] x k Hr Hm; cbn in Hr, Hm |- *; try contradiction; try discriminate Hm.
  destruct (b =? x)%N.
  - injection Hm as <-. destruct Hr as (E1 & E2 & _). rewrite E1, E2. reflexivity.
  - eapply IH; [exact (proj2 (proj2 Hr))| exact Hm].
Qed.

 
Lemma lookup_bmap : forall (bl : list (N * (bptr * Z))) (LBL : list block) (x : N) (e : bptr * Z),
    lbl_rel bl LBL -> blk_lookup x bl = Some e ->
    exists k, bmap bl LBL x = Some k /\ blk_id k = fst e /\ blk_size k = snd e.
Proof.
  induction bl as [|[b [p n]] bl IH]; intros [|k0 LBL] x e Hr Hl; cbn in Hr, Hl |- *; try contradiction; try discriminate Hl.
  destruct (b =? x)%N.
  - injection Hl as <-. exists k0. destruct Hr as (E1 & E2 & _). cbn. split; [reflexivity| split; assumption].
  - eapply IH; [exact (proj2 (proj2 Hr))| exact Hl].
Qed.

 
Lemma NoDup_map_eq_in : forall (A : Type) (f : block -> A) (l : list block) (a b : block),
    List.NoDup (map f l) -> In a l -> In b l -> f a = f b -> a = b.
Proof.
  intros A f. induction l as [|c l IH]; intros a b ND Ha Hb E; [destruct Ha|].
  cbn in ND. apply NoDup_cons_iff in ND. destruct ND as [NI ND'].
  destruct Ha as [Ha|Ha], Hb as [Hb|Hb]; subst.
  - reflexivity.
  - exfalso. apply NI. rewrite E. apply in_map. exact Hb.
  - exfalso. apply NI. rewrite <- E. apply in_map. exact Ha.
  - apply IH; assumption.
Qed.

 
Lemma bmap_keep : forall (bl : list (N * (bptr * Z))) (LBL : list block) (bl' : list (N * (bptr * Z))) (LBL' : list block)
                         (x : N) (k : block),
    lbl_rel bl LBL -> lbl_rel bl' LBL' -> List.NoDup (map blk_id LBL') -> bmap bl LBL x = Some k ->
    blk_lookup x bl' = blk_lookup x bl -> In k LBL' -> bmap bl' LBL' x = Some k.
Proof.
  intros bl LBL bl' LBL' x k R R' ND M L I.
  pose proof (bmap_lookup bl LBL x k R M) as L0.
  rewrite L0 in L.
  destruct (lookup_bmap bl' LBL' x _ R' L) as (k' & M' & E1 & _).
  cbn in E1. rewrite M'. f_equal.
  exact (NoDup_map_eq_in _ blk_id LBL' k' k ND (bmap_In _ _ _ _ M') I E1).
Qed.
