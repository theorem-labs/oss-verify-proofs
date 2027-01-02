(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
Import ListNotations.

 
Definition ab3_addr (b : ablk3) : Z := snd (fst b).
Definition ab3_size (b : ablk3) : Z := snd b.
Definition in_ablk3 (LB : list ablk3) (a : Z) : Prop :=
  exists b, In b LB /\ (ab3_addr b <= a < ab3_addr b + ab3_size b)%Z.

Fixpoint lbl_relA (bl : list (N * (aptrA * Z))) (LBL : list ablk3) : Prop :=
  match bl, LBL with
  | [], [] => True
  | (b, (p, n)) :: bl', blk :: LBL' => fst (fst blk) = p /\ ab3_size blk = n /\ lbl_relA bl' LBL'
  | _, _ => False
  end.
Fixpoint bmapA (bl : list (N * (aptrA * Z))) (LBL : list ablk3) (b : N) : option ablk3 :=
  match bl, LBL with
  | (b', _) :: bl', blk :: LBL' => if (b' =? b)%N then Some blk else bmapA bl' LBL' b
  | _, _ => None
  end.

Lemma lbl_relA_nil_inv LBL : lbl_relA [] LBL -> LBL = [].
Proof. destruct LBL; cbn; [reflexivity| intros []]. Qed.
Lemma lbl_relA_length : forall bl LBL, lbl_relA bl LBL -> length LBL = length bl.
Proof.
  induction bl as [|[b [p n]] bl IH]; intros [|blk LBL] H; cbn in H |- *; try reflexivity; try contradiction.
  f_equal. apply IH. tauto.
Qed.
Lemma bmapA_In : forall bl LBL b blk, bmapA bl LBL b = Some blk -> In blk LBL.
Proof.
  induction bl as [|[b' pn] bl IH]; intros [|blk0 LBL] b blk H; cbn in H; try discriminate H.
  destruct (b' =? b)%N; [injection H as ->; left; reflexivity| right; eapply IH; exact H].
Qed.
Lemma lbl_relA_app : forall a A b B, lbl_relA a A -> lbl_relA b B -> lbl_relA (a ++ b) (A ++ B).
Proof.
  induction a as [|[i [p n]] a IH]; intros [|blk A] b B Ha Hb; cbn in Ha |- *; try contradiction; [exact Hb|].
  destruct Ha as (E1 & E2 & Ha). repeat split; auto.
Qed.

Lemma bmapA_app_new : forall nb NL bl LBL b, lbl_relA nb NL -> ~ In b (map fst nb) -> bmapA (nb ++ bl) (NL ++ LBL) b = bmapA bl LBL b.
Proof.
  induction nb as [|[i [p n]] nb IH]; intros [|blk NL] bl LBL b Hr Hn; cbn in Hr |- *; try contradiction; [reflexivity|].
  destruct (N.eqb_spec i b) as [->|NE]; [exfalso; apply Hn; left; reflexivity|].
  apply IH; [tauto| intros Hin; apply Hn; right; exact Hin].
Qed.

Fixpoint lremA (b : N) (bl : list (N * (aptrA * Z))) (LBL : list ablk3) : list ablk3 :=
  match bl, LBL with
  | (b', _) :: bl', blk :: LBL' => if (b' =? b)%N then LBL' else blk :: lremA b bl' LBL'
  | _, _ => LBL
  end.
Definition bremA (b : N) (bl : list (N * (aptrA * Z))) : list (N * (aptrA * Z)) :=
  match blk_lookup b bl with Some _ => blk_remove b bl | None => bl end.
Lemma blk_remove_notinA : forall b (bl : list (N * (aptrA * Z))), blk_lookup b bl = None -> blk_remove b bl = bl.
Proof.
  induction bl as [|[b' pq] bl IH]; cbn; intros H; [reflexivity|].
  destruct (b' =? b)%N; [discriminate H| rewrite IH; [reflexivity| exact H]].
Qed.
Lemma bremA_remove : forall b (bl : list (N * (aptrA * Z))), bremA b bl = blk_remove b bl.
Proof. intros b bl. unfold bremA. destruct (blk_lookup b bl) eqn:E; [reflexivity| symmetry; apply blk_remove_notinA; exact E]. Qed.
Lemma lbl_relA_rem : forall b (bl : list (N * (aptrA * Z))) LBL, lbl_relA bl LBL -> lbl_relA (blk_remove b bl) (lremA b bl LBL).
Proof.
  induction bl as [|[i [p n]] bl IH]; intros [|blk LBL] Hr; cbn in Hr |- *; try contradiction; [exact I|].
  destruct (i =? b)%N; [tauto| cbn; repeat split; try tauto]. apply IH. tauto.
Qed.
Lemma bmapA_rem : forall b (bl : list (N * (aptrA * Z))) LBL x, List.NoDup (map fst bl) -> x <> b -> lbl_relA bl LBL ->
  bmapA (blk_remove b bl) (lremA b bl LBL) x = bmapA bl LBL x.
Proof.
  induction bl as [|[i [p n]] bl IH]; intros [|blk LBL] x ND NE Hr; cbn in Hr |- *; try contradiction; [reflexivity|].
  inversion ND as [|i0 l0 NI ND']; subst.
  destruct (N.eqb_spec i b) as [->|NEb].
  - cbn. destruct (N.eqb_spec b x) as [->|_]; [exfalso; exact (NE eq_refl)| reflexivity].
  - cbn. destruct (i =? x)%N; [reflexivity|]. apply IH; [exact ND'| exact NE| tauto].
Qed.
Lemma lremA_perm : forall b bl LBL blk, lbl_relA bl LBL -> bmapA bl LBL b = Some blk -> Permutation (blk :: lremA b bl LBL) LBL.
Proof.
  induction bl as [|[i [p n]] bl IH]; intros [|blk0 LBL] blk Hr Hm; cbn in Hr, Hm |- *; try contradiction; try discriminate Hm.
  destruct (i =? b)%N; [injection Hm as ->; apply Permutation_refl|].
  etransitivity; [apply perm_swap|]. apply perm_skip. apply IH; [tauto| exact Hm].
Qed.
Lemma lremA_none : forall b bl LBL, lbl_relA bl LBL -> bmapA bl LBL b = None -> lremA b bl LBL = LBL.
Proof.
  induction bl as [|[i [p n]] bl IH]; intros [|blk0 LBL] Hr Hm; cbn in Hr, Hm |- *; try contradiction; try reflexivity.
  destruct (i =? b)%N; [discriminate Hm|]. f_equal. apply IH; [tauto| exact Hm].
Qed.

Fixpoint lremsA (F : list N) (bl : list (N * (aptrA * Z))) (LBL : list ablk3) : list ablk3 :=
  match F with [] => LBL | b :: F' => lremsA F' (bremA b bl) (lremA b bl LBL) end.
Fixpoint bremsA (F : list N) (bl : list (N * (aptrA * Z))) : list (N * (aptrA * Z)) :=
  match F with [] => bl | b :: F' => bremsA F' (bremA b bl) end.
Lemma lremA_bremA_rel : forall b bl LBL, lbl_relA bl LBL -> lbl_relA (bremA b bl) (lremA b bl LBL).
Proof. intros b bl LBL Hr. rewrite bremA_remove. apply lbl_relA_rem. exact Hr. Qed.
Lemma lbl_relA_rems : forall F bl LBL, lbl_relA bl LBL -> lbl_relA (bremsA F bl) (lremsA F bl LBL).
Proof. induction F as [|b F IH]; intros bl LBL Hr; cbn; [exact Hr|]. apply IH. apply lremA_bremA_rel. exact Hr. Qed.
Lemma NoDup_bremA : forall b (bl : list (N * (aptrA * Z))), List.NoDup (map fst bl) -> List.NoDup (map fst (bremA b bl)).
Proof.
  intros b bl ND. rewrite bremA_remove. revert ND. induction bl as [|[i pq] bl IH]; cbn; intros ND; [constructor|].
  inversion ND as [|i0 l0 NI ND']; subst. destruct (i =? b)%N; [exact ND'|]. cbn. constructor; [| apply IH; exact ND'].
  intros Hin. apply NI. clear -Hin. induction bl as [|[i' pq'] bl IH]; cbn in *; [exact Hin|].
  destruct (i' =? b)%N; [right; exact Hin| destruct Hin as [Hin|Hin]; [left; exact Hin| right; apply IH; exact Hin]].
Qed.
Lemma bmapA_rems : forall F bl LBL x, List.NoDup (map fst bl) -> ~ In x F -> lbl_relA bl LBL ->
  bmapA (bremsA F bl) (lremsA F bl LBL) x = bmapA bl LBL x.
Proof.
  induction F as [|b F IH]; intros bl LBL x ND NI Hr; cbn; [reflexivity|].
  rewrite IH; [| apply NoDup_bremA; exact ND| intros Hin; apply NI; right; exact Hin| apply lremA_bremA_rel; exact Hr].
  rewrite bremA_remove. apply bmapA_rem; [exact ND| intros ->; apply NI; left; reflexivity| exact Hr].
Qed.
