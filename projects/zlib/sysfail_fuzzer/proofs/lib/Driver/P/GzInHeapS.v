(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Permutation.
From stdpp Require base.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
Import ListNotations.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Definition gz_in_heap_slotS_stmt : Prop :=
  forall (d : DS) (LB LBL : list block) (i : N) (g : GzStateS.gzst),
    h_p (nthN i (d_h d) h_empty) = Some (DslZlibS.ZO_gz g) ->
    List.NoDup (map fst (d_blocks d)) ->                                   
    Permutation (map fst (d_blocks d)) (LibInvD.slots_blks (d_h d)) ->     
    LibBlkMap.lbl_rel (d_blocks d) LBL ->                                  
    List.NoDup (map blk_id LBL) ->                                         
    GzStateP.gz_in_heap (LibBlkMap.bmap (d_blocks d) LBL) g (LB ++ LBL).

 
 
Lemma nthN_in_ne : forall (A : Type) (l : list A) (n : N) (d0 x : A), nthN n l d0 = x -> x <> d0 -> In x l.
Proof.
  intros A l. induction l as [|y l IH]; intros n d0 x Hx Hne; cbn in Hx.
  - subst x. contradiction (Hne eq_refl).
  - destruct (n =? 0)%N.
    + left. exact Hx.
    + right. exact (IH _ _ _ Hx Hne).
Qed.

 
Lemma nodup_app_split : forall (A : Type) (l1 l2 : list A), List.NoDup (l1 ++ l2) -> List.NoDup l1 /\ List.NoDup l2.
Proof.
  intros A l1. induction l1 as [|a l1 IH]; intros l2 H; cbn in H.
  - split; [constructor | exact H].
  - apply NoDup_cons_iff in H as [Hn H]. destruct (IH l2 H) as [H1 H2]. split; [| exact H2].
    apply NoDup_cons_iff. split; [| exact H1]. intro Ha. apply Hn. apply in_or_app. left. exact Ha.
Qed.

Lemma nodup_flat_map_in : forall (A B : Type) (f : A -> list B) (l : list A) (x : A),
    In x l -> List.NoDup (flat_map f l) -> List.NoDup (f x).
Proof.
  intros A B f l. induction l as [|y l IH]; intros x Hin ND; [destruct Hin|].
  cbn in ND. destruct (nodup_app_split _ _ _ ND) as [ND1 ND2]. destruct Hin as [<-|Hin].
  - exact ND1.
  - exact (IH x Hin ND2).
Qed.

 
Lemma bmap_some_of_in : forall (bl : list (N * (bptr * Z))) (LBL : list block) (b : N),
    LibBlkMap.lbl_rel bl LBL -> In b (map fst bl) -> exists k, LibBlkMap.bmap bl LBL b = Some k.
Proof.
  intros bl. induction bl as [|[b' [p n]] bl IH]; intros LBL b HR Hin.
  - destruct Hin.
  - destruct LBL as [|k LBL]; cbn in HR; [contradiction|].
    cbn in Hin |- *. destruct (N.eqb b' b) eqn:E; [exists k; reflexivity|].
    destruct Hin as [Hb|Hin].
    + subst b'. rewrite N.eqb_refl in E. discriminate E.
    + destruct HR as (_ & _ & HR). exact (IH LBL b HR Hin).
Qed.

 
Lemma bmap_blk_id_inj : forall (bl : list (N * (bptr * Z))) (LBL : list block) (b1 b2 : N) (k1 k2 : block),
    List.NoDup (map blk_id LBL) -> LibBlkMap.bmap bl LBL b1 = Some k1 -> LibBlkMap.bmap bl LBL b2 = Some k2 ->
    blk_id k1 = blk_id k2 -> b1 = b2.
Proof.
  intros bl. induction bl as [|[b' pn] bl IH]; intros LBL b1 b2 k1 k2 ND H1 H2 E; [discriminate H1|].
  destruct LBL as [|k LBL]; [discriminate H1|].
  cbn in ND. apply NoDup_cons_iff in ND as [Hnin ND'].
  cbn in H1, H2. revert H1 H2.
  destruct (N.eqb b' b1) eqn:E1, (N.eqb b' b2) eqn:E2; intros H1 H2; cbn in H1, H2.
  - apply N.eqb_eq in E1. apply N.eqb_eq in E2. subst. reflexivity.
  - injection H1 as Hk. subst k1. exfalso. apply Hnin. rewrite E. apply in_map. exact (LibBlkMap.bmap_In _ _ _ _ H2).
  - injection H2 as Hk. subst k2. exfalso. apply Hnin. rewrite <- E. apply in_map. exact (LibBlkMap.bmap_In _ _ _ _ H1).
  - exact (IH LBL b1 b2 k1 k2 ND' H1 H2 E).
Qed.

 
Lemma gz_in_heap_slotS : gz_in_heap_slotS_stmt.
Proof.
  unfold gz_in_heap_slotS_stmt. intros d LB LBL i g Hslot NDid HP HR NDk.
  assert (He : In (nthN i (d_h d) h_empty) (d_h d)).
  { apply (nthN_in_ne _ (d_h d) i h_empty _ eq_refl). intro Heq. rewrite Heq in Hslot. cbn in Hslot. discriminate Hslot. }
  assert (Hsub : forall b, In b (GzStateS.gz_blks g) -> In b (map fst (d_blocks d))).
  { intros b Hb. eapply Permutation_in; [apply Permutation_sym; exact HP|]. unfold LibInvD.slots_blks. apply in_flat_map.
    exists (nthN i (d_h d) h_empty). split; [exact He|]. cbn beta. rewrite Hslot. exact Hb. }
  unfold GzStateP.gz_in_heap. split; [| split].
  -  
    assert (NDs : List.NoDup (LibInvD.slots_blks (d_h d))) by (eapply Permutation_NoDup; [exact HP | exact NDid]).
    unfold LibInvD.slots_blks in NDs.
    pose proof (nodup_flat_map_in _ _ (fun e => LibInvD.obj_blks (h_p e)) _ _ He NDs) as Hn.
    cbn beta in Hn. rewrite Hslot in Hn. apply (proj2 (stdpp.base.NoDup_ListNoDup _)). exact Hn.
  -  
    intros b Hb. destruct (bmap_some_of_in _ _ _ HR (Hsub b Hb)) as [k Hk].
    exists k. split; [exact Hk|]. apply in_or_app. right. exact (LibBlkMap.bmap_In _ _ _ _ Hk).
  -  
    intros b1 b2 k1 k2 _ _ H1 H2 E. exact (bmap_blk_id_inj _ _ _ _ _ _ NDk H1 H2 E).
Qed.
