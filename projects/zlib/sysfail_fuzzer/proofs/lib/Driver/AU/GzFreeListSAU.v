(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.

 
Lemma lb_remove_notinS : forall (p : aptrA) (LB : list ablock),
  ~ In p (ABase.hb_ids LB) -> ABase.lb_remove p LB = LB.
Proof.
  intros p LB. unfold ABase.lb_remove. induction LB as [|b LB IH]; intros H; [reflexivity|].
  rewrite filter_cons. destruct (decide _) as [Y|Nd].
  - f_equal. apply IH. intros X. apply H. destruct b as [[q|c] a n]; cbn; [right|]; exact X.
  - exfalso. apply Nd. destruct b as [[q|c] a n]; cbn.
    + destruct (N.eqb_spec q p) as [E|NE]; [| exact I]. exfalso. apply H. cbn. left. exact E.
    + exact I.
Qed.

Lemma lb_remove_appS : forall (p : aptrA) (L1 L2 : list ablock),
  ABase.lb_remove p (L1 ++ L2) = ABase.lb_remove p L1 ++ ABase.lb_remove p L2.
Proof.
  intros p L1 L2. unfold ABase.lb_remove. induction L1 as [|a L1 IH]; [reflexivity|].
  cbn [app]. rewrite !filter_cons. destruct (decide _); cbn [app]; [f_equal|]; exact IH.
Qed.

 
Lemma lb_remove_midS : forall (p : aptrA) (L1 L2 : list ablk3) A t (FK : list ablock),
  List.NoDup (ABase.hb_ids (map GzCallAU.to_ablockS (L1 ++ (p, A, t) :: L2) ++ FK)) ->
  ABase.lb_remove p (map GzCallAU.to_ablockS (L1 ++ (p, A, t) :: L2) ++ FK) = map GzCallAU.to_ablockS (L1 ++ L2) ++ FK.
Proof.
  intros p L1 L2 A t FK ND.
  rewrite !map_app in *. cbn [map] in *. rewrite <- !app_assoc in *. cbn [app] in *.
  unfold ABase.hb_ids in ND. rewrite !flat_map_app in ND.
  cbn [flat_map GzCallAU.to_ablockS fst snd ABase.ab_kind app] in ND.
  pose proof (List.NoDup_remove_2 _ _ _ ND) as NI. rewrite in_app_iff in NI.
  assert (E : ABase.lb_remove p (GzCallAU.to_ablockS (p, A, t) :: (map GzCallAU.to_ablockS L2 ++ FK))
              = ABase.lb_remove p (map GzCallAU.to_ablockS L2 ++ FK)).
  { unfold ABase.lb_remove. rewrite filter_cons. destruct (decide _) as [Y|_]; [| reflexivity].
    exfalso. cbn in Y. rewrite N.eqb_refl in Y. exact Y. }
  rewrite lb_remove_appS, E.
  rewrite !lb_remove_notinS; [reflexivity| |];
    unfold ABase.hb_ids; intros X; apply NI; first [left; exact X | right; exact X].
Qed.

 
Lemma lremA_splitS : forall (bl : list (N * (aptrA * Z))) (LBL : list ablk3) (b : N) (blk : ablk3),
  lbl_relA bl LBL -> bmapA bl LBL b = Some blk ->
  exists L1 L2, LBL = L1 ++ blk :: L2 /\ lremA b bl LBL = L1 ++ L2.
Proof.
  induction bl as [|[i [p n]] bl IH]; intros [|blk0 LBL] b blk Hr H; cbn in Hr, H |- *;
    try discriminate H; try contradiction.
  destruct Hr as (_ & _ & Hr). destruct (i =? b)%N.
  - injection H as <-. exists [], LBL. split; reflexivity.
  - destruct (IH LBL b blk Hr H) as (L1 & L2 & E1 & E2). exists (blk0 :: L1), L2. rewrite E2, E1. split; reflexivity.
Qed.

 
Lemma lb_remove_lremS : forall (bl : list (N * (aptrA * Z))) (LBL : list ablk3) (b : N) (blk : ablk3)
    (LO : list ablk3) (FK : list ablock),
  lbl_relA bl LBL -> bmapA bl LBL b = Some blk ->
  List.NoDup (ABase.hb_ids (GzCallAU.gz_blocksA LO LBL FK)) ->
  ABase.lb_remove (fst (fst blk)) (GzCallAU.gz_blocksA LO LBL FK) = GzCallAU.gz_blocksA LO (lremA b bl LBL) FK.
Proof.
  intros bl LBL b blk LO FK Hr H ND. unfold GzCallAU.gz_blocksA in *.
  destruct (lremA_splitS bl LBL b blk Hr H) as (L1 & L2 & E1 & E2). rewrite E2. subst LBL.
  destruct blk as [[p A] t]. cbn [fst].
  rewrite app_assoc in ND |- *. rewrite app_assoc.
  exact (lb_remove_midS p (LO ++ L1) L2 A t FK ND).
Qed.

 
Lemma NoDup_mid_neS : forall (T : Type) (l l' : list T) (b b0 : T),
  NoDup (l ++ b :: l') -> In b0 (l ++ l') -> b0 <> b.
Proof.
  intros T l l' b b0 ND Hin E. subst b0. apply NoDup_ListNoDup in ND. exact (List.NoDup_remove_2 _ _ _ ND Hin).
Qed.

Lemma NoDup_mid_dropS : forall (T : Type) (l l' : list T) (b : T), NoDup (l ++ b :: l') -> NoDup (l ++ l').
Proof.
  intros T l l' b ND. apply NoDup_ListNoDup. apply NoDup_ListNoDup in ND. exact (List.NoDup_remove_1 _ _ _ ND).
Qed.
