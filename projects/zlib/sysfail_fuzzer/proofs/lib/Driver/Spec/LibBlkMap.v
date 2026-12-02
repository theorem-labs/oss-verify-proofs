(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.    
Import ListNotations.

 
Fixpoint lbl_rel (bl : list (N * (bptr * Z))) (LBL : list block) : Prop :=
  match bl, LBL with
  | [], [] => True
  | (b, (p, n)) :: bl', blk :: LBL' => blk_id blk = p /\ blk_size blk = n /\ lbl_rel bl' LBL'
  | _, _ => False
  end.
Fixpoint bmap (bl : list (N * (bptr * Z))) (LBL : list block) (b : N) : option block :=
  match bl, LBL with
  | (b', _) :: bl', blk :: LBL' => if (b' =? b)%N then Some blk else bmap bl' LBL' b
  | _, _ => None
  end.

Lemma lbl_rel_nil_inv LBL : lbl_rel [] LBL -> LBL = [].
Proof. destruct LBL; cbn; [reflexivity| intros []]. Qed.
Lemma lbl_rel_length : forall bl LBL, lbl_rel bl LBL -> length LBL = length bl.
Proof.
  induction bl as [|[b [p n]] bl IH]; intros [|blk LBL] H; cbn in H |- *; try reflexivity; try contradiction.
  f_equal. apply IH. tauto.
Qed.
Lemma bmap_In : forall bl LBL b blk, bmap bl LBL b = Some blk -> In blk LBL.
Proof.
  induction bl as [|[b' pn] bl IH]; intros [|blk0 LBL] b blk H; cbn in H; try discriminate H.
  destruct (b' =? b)%N; [injection H as ->; left; reflexivity| right; eapply IH; exact H].
Qed.
Lemma lbl_rel_app : forall a A b B, lbl_rel a A -> lbl_rel b B -> lbl_rel (a ++ b) (A ++ B).
Proof.
  induction a as [|[i [p n]] a IH]; intros [|blk A] b B Ha Hb; cbn in Ha |- *; try contradiction; [exact Hb|].
  destruct Ha as (E1 & E2 & Ha). repeat split; auto.
Qed.
 
Lemma bmap_app_new : forall nb NL bl LBL b, lbl_rel nb NL -> ~ In b (map fst nb) -> bmap (nb ++ bl) (NL ++ LBL) b = bmap bl LBL b.
Proof.
  induction nb as [|[i [p n]] nb IH]; intros [|blk NL] bl LBL b Hr Hn; cbn in Hr |- *; try contradiction; [reflexivity|].
  destruct (N.eqb_spec i b) as [->|NE]; [exfalso; apply Hn; left; reflexivity|].
  apply IH; [tauto| intros Hin; apply Hn; right; exact Hin].
Qed.
 
Fixpoint lrem (b : N) (bl : list (N * (bptr * Z))) (LBL : list block) : list block :=
  match bl, LBL with
  | (b', _) :: bl', blk :: LBL' => if (b' =? b)%N then LBL' else blk :: lrem b bl' LBL'
  | _, _ => LBL
  end.
Definition brem (b : N) (bl : list (N * (bptr * Z))) : list (N * (bptr * Z)) :=
  match blk_lookup b bl with Some _ => blk_remove b bl | None => bl end.
Lemma blk_remove_notin : forall b (bl : list (N * (bptr * Z))), blk_lookup b bl = None -> blk_remove b bl = bl.
Proof.
  induction bl as [|[b' pq] bl IH]; cbn; intros H; [reflexivity|].
  destruct (b' =? b)%N; [discriminate H| rewrite IH; [reflexivity| exact H]].
Qed.
Lemma brem_remove : forall b (bl : list (N * (bptr * Z))), brem b bl = blk_remove b bl.
Proof. intros b bl. unfold brem. destruct (blk_lookup b bl) eqn:E; [reflexivity| symmetry; apply blk_remove_notin; exact E]. Qed.
Lemma lbl_rel_rem : forall b (bl : list (N * (bptr * Z))) LBL, lbl_rel bl LBL -> lbl_rel (blk_remove b bl) (lrem b bl LBL).
Proof.
  induction bl as [|[i [p n]] bl IH]; intros [|blk LBL] Hr; cbn in Hr |- *; try contradiction; [exact I|].
  destruct (i =? b)%N; [tauto| cbn; repeat split; try tauto]. apply IH. tauto.
Qed.
Lemma bmap_rem : forall b (bl : list (N * (bptr * Z))) LBL x, List.NoDup (map fst bl) -> x <> b -> lbl_rel bl LBL ->
  bmap (blk_remove b bl) (lrem b bl LBL) x = bmap bl LBL x.
Proof.
  induction bl as [|[i [p n]] bl IH]; intros [|blk LBL] x ND NE Hr; cbn in Hr |- *; try contradiction; [reflexivity|].
  inversion ND as [|i0 l0 NI ND']; subst.
  destruct (N.eqb_spec i b) as [->|NEb].
  - cbn. destruct (N.eqb_spec b x) as [->|_]; [exfalso; exact (NE eq_refl)| reflexivity].
  - cbn. destruct (i =? x)%N; [reflexivity|]. apply IH; [exact ND'| exact NE| tauto].
Qed.
Lemma lrem_perm : forall b bl LBL blk, lbl_rel bl LBL -> bmap bl LBL b = Some blk -> Permutation (blk :: lrem b bl LBL) LBL.
Proof.
  induction bl as [|[i [p n]] bl IH]; intros [|blk0 LBL] blk Hr Hm; cbn in Hr, Hm |- *; try contradiction; try discriminate Hm.
  destruct (i =? b)%N; [injection Hm as ->; apply Permutation_refl|].
  etransitivity; [apply perm_swap|]. apply perm_skip. apply IH; [tauto| exact Hm].
Qed.
Lemma lrem_none : forall b bl LBL, lbl_rel bl LBL -> bmap bl LBL b = None -> lrem b bl LBL = LBL.
Proof.
  induction bl as [|[i [p n]] bl IH]; intros [|blk0 LBL] Hr Hm; cbn in Hr, Hm |- *; try contradiction; try reflexivity.
  destruct (i =? b)%N; [discriminate Hm|]. f_equal. apply IH; [tauto| exact Hm].
Qed.
 
Fixpoint lrems (F : list N) (bl : list (N * (bptr * Z))) (LBL : list block) : list block :=
  match F with [] => LBL | b :: F' => lrems F' (brem b bl) (lrem b bl LBL) end.
Fixpoint brems (F : list N) (bl : list (N * (bptr * Z))) : list (N * (bptr * Z)) :=
  match F with [] => bl | b :: F' => brems F' (brem b bl) end.
Lemma lrem_brem_rel : forall b bl LBL, lbl_rel bl LBL -> lbl_rel (brem b bl) (lrem b bl LBL).
Proof. intros b bl LBL Hr. rewrite brem_remove. apply lbl_rel_rem. exact Hr. Qed.
Lemma lbl_rel_rems : forall F bl LBL, lbl_rel bl LBL -> lbl_rel (brems F bl) (lrems F bl LBL).
Proof. induction F as [|b F IH]; intros bl LBL Hr; cbn; [exact Hr|]. apply IH. apply lrem_brem_rel. exact Hr. Qed.
Lemma NoDup_brem : forall b (bl : list (N * (bptr * Z))), List.NoDup (map fst bl) -> List.NoDup (map fst (brem b bl)).
Proof.
  intros b bl ND. rewrite brem_remove. revert ND. induction bl as [|[i pq] bl IH]; cbn; intros ND; [constructor|].
  inversion ND as [|i0 l0 NI ND']; subst. destruct (i =? b)%N; [exact ND'|]. cbn. constructor; [| apply IH; exact ND'].
  intros Hin. apply NI. clear -Hin. induction bl as [|[i' pq'] bl IH]; cbn in *; [exact Hin|].
  destruct (i' =? b)%N; [right; exact Hin| destruct Hin as [Hin|Hin]; [left; exact Hin| right; apply IH; exact Hin]].
Qed.
Lemma bmap_rems : forall F bl LBL x, List.NoDup (map fst bl) -> ~ In x F -> lbl_rel bl LBL ->
  bmap (brems F bl) (lrems F bl LBL) x = bmap bl LBL x.
Proof.
  induction F as [|b F IH]; intros bl LBL x ND NI Hr; cbn; [reflexivity|].
  rewrite IH; [| apply NoDup_brem; exact ND| intros Hin; apply NI; right; exact Hin| apply lrem_brem_rel; exact Hr].
  rewrite brem_remove. apply bmap_rem; [exact ND| intros ->; apply NI; left; reflexivity| exact Hr].
Qed.
