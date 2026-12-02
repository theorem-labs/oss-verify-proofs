(*                         (B2, route (a), step 1): soundness of S5's LP certificate checker Z/OverlayLP.lp_check
   (weak duality). If lp_check P ys D = true, every row of P holds at x, and x is nonnegative on P's variables,
   then the objective at x is at most lp_bound P. NEW; pure Gallina over Z; no axiom. *)
From Stdlib Require Import ZArith List Bool Lia PArith NArith Pnat.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import OverlayLP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section Sound.
Variable x : positive -> Z.

(** ** nsum: linearity and monotonicity *)
Lemma nsum_ext (f g : positive -> Z) n :
  (forall k, (k < n)%nat -> f (pos_of k) = g (pos_of k)) -> nsum f n = nsum g n.
Proof.
  induction n as [|n IH]; intros H; cbn; [reflexivity|].
  rewrite IH by (intros k Hk; apply H; lia). rewrite (H n) by lia. reflexivity.
Qed.

Lemma nsum_add (f g : positive -> Z) n : nsum (fun v => f v + g v) n = nsum f n + nsum g n.
Proof. induction n as [|n IH]; cbn; [reflexivity|]. rewrite IH. lia. Qed.

Lemma nsum_scale (c : Z) (f : positive -> Z) n : nsum (fun v => c * f v) n = c * nsum f n.
Proof. induction n as [|n IH]; cbn; [lia|]. rewrite IH. lia. Qed.

Lemma nsum_le (f g : positive -> Z) n :
  (forall k, (k < n)%nat -> f (pos_of k) <= g (pos_of k)) -> nsum f n <= nsum g n.
Proof.
  induction n as [|n IH]; intros H; cbn; [lia|].
  pose proof (IH (fun k Hk => H k ltac:(lia))). pose proof (H n ltac:(lia)). lia.
Qed.

Lemma nsum_zero n : nsum (fun _ => 0) n = 0.
Proof. induction n as [|n IH]; cbn; [reflexivity|]. rewrite IH. reflexivity. Qed.

(** pos_of k is the (k+1)-th positive *)
Lemma pos_of_to_nat k : Pos.to_nat (pos_of k) = S k.
Proof. unfold pos_of. apply SuccNat2Pos.id_succ. Qed.

(** an indicator summed over 1..n *)
Lemma nsum_ind (w : positive) (c : Z) n :
  nsum (fun v => if Pos.eqb w v then c else 0) n = if (Pos.to_nat w <=? n)%nat then c else 0.
Proof.
  induction n as [|n IH]; cbn.
  - pose proof (Pos2Nat.is_pos w). destruct (Pos.to_nat w) eqn:E; [lia|reflexivity].
  - rewrite IH. destruct (Pos.eqb_spec w (pos_of n)) as [->|Ne].
    + rewrite pos_of_to_nat.
      replace (S n <=? n)%nat with false by (symmetry; apply Nat.leb_gt; lia).
      replace (S n <=? S n)%nat with true by (symmetry; apply Nat.leb_le; lia). lia.
    + assert (Pos.to_nat w <> S n).
      { intros E. apply Ne. apply Pos2Nat.inj. rewrite pos_of_to_nat. exact E. }
      destruct (Nat.leb_spec (Pos.to_nat w) n); destruct (Nat.leb_spec (Pos.to_nat w) (S n)); lia.
Qed.

(** ** leval as a sum over the variables *)
Lemma vars_in_ok (l : lin) n : vars_in l (N.of_nat n) = true ->
  forall w a, In (w, a) l -> (Pos.to_nat w <= n)%nat.
Proof.
  induction l as [|[w0 a0] r IH]; cbn; intros H w a I; [contradiction|].
  apply andb_true_iff in H as [H1 H2]. destruct I as [E|I].
  - injection E as <- <-. apply N.leb_le in H1. lia.
  - exact (IH H2 w a I).
Qed.

Lemma leval_nsum (l : lin) n : vars_in l (N.of_nat n) = true ->
  leval x l = nsum (fun v => coef l v * x v) n.
Proof.
  induction l as [|[w a] r IH]; intros H; cbn.
  - rewrite nsum_zero. reflexivity.
  - cbn in H. apply andb_true_iff in H as [H1 H2]. apply N.leb_le in H1.
    rewrite (IH H2).
    rewrite (nsum_ext (fun v => ((if Pos.eqb w v then a else 0) + coef r v) * x v)
                      (fun v => (if Pos.eqb w v then a * x w else 0) + coef r v * x v)).
    2:{ intros k _. destruct (Pos.eqb_spec w (pos_of k)) as [->|_]; lia. }
    rewrite nsum_add, nsum_ind.
    replace (Pos.to_nat w <=? n)%nat with true by (symmetry; apply Nat.leb_le; lia). reflexivity.
Qed.

(** ** swapping the two sums *)
Lemma zipsum_rows (ys : list Z) (rs : list row) n : rows_vars_in rs (N.of_nat n) = true ->
  zipsum ys rs (fun y r => y * leval x (r_lhs r)) = nsum (fun v => colsum ys rs v * x v) n.
Proof.
  revert rs. induction ys as [|y ys IH]; intros rs H; cbn.
  - unfold colsum. cbn. rewrite nsum_zero. reflexivity.
  - destruct rs as [|r rs]; cbn.
    + unfold colsum. cbn. rewrite nsum_zero. reflexivity.
    + cbn in H. apply andb_true_iff in H as [H1 H2].
      rewrite (IH rs H2), (leval_nsum _ _ H1).
      unfold colsum. cbn [zipsum].
      rewrite <- nsum_scale, <- nsum_add. apply nsum_ext. intros k _. fold (colsum ys rs (pos_of k)). lia.
Qed.

(** ** the sign rows *)
Lemma zipsum_signs (ys : list Z) (rs : list row) : signs_ok ys rs = true -> Forall (holds x) rs ->
  zipsum ys rs (fun y r => y * leval x (r_lhs r)) <= zipsum ys rs (fun y r => y * r_rhs r).
Proof.
  revert rs. induction ys as [|y ys IH]; intros rs S F; destruct rs as [|r rs]; cbn in *; try lia; try discriminate.
  apply andb_true_iff in S as [S1 S2]. inversion F as [|r0 rs0 Hr Fr]; subst.
  pose proof (IH rs S2 Fr) as R. unfold holds in Hr.
  destruct (r_cmp r).
  - apply Z.leb_le in S1. nia.
  - apply Z.leb_le in S1. nia.
  - rewrite Hr. lia.
Qed.

Lemma cols_ok_le (ys : list Z) (rs : list row) (obj : lin) (D : Z) n : cols_ok ys rs obj D n = true ->
  forall k, (k < n)%nat -> D * coef obj (pos_of k) <= colsum ys rs (pos_of k).
Proof.
  induction n as [|n IH]; cbn; intros H k Hk; [lia|].
  apply andb_true_iff in H as [H1 H2]. apply Z.leb_le in H1.
  destruct (Nat.eq_dec k n) as [->|Ne]; [exact H1|]. apply IH; [exact H2|lia].
Qed.

(** ** weak duality *)
Theorem lp_check_sound (P : lp) (ys : list Z) (D : Z) :
  lp_check P ys D = true ->
  (forall k, (k < lp_nv P)%nat -> 0 <= x (pos_of k)) ->
  Forall (holds x) (lp_rows P) ->
  leval x (lp_obj P) <= lp_bound P.
Proof.
  intros C X F. unfold lp_check in C.
  apply andb_true_iff in C as [C C6]. apply andb_true_iff in C as [C C5].
  apply andb_true_iff in C as [C C4]. apply andb_true_iff in C as [C C3].
  apply andb_true_iff in C as [C1 C2]. apply Z.ltb_lt in C1. apply Z.leb_le in C6.
  set (n := lp_nv P) in *.
  assert (A : D * leval x (lp_obj P) <= nsum (fun v => colsum ys (lp_rows P) v * x v) n).
  { rewrite (leval_nsum _ _ C3), <- nsum_scale. apply nsum_le. intros k Hk.
    pose proof (cols_ok_le _ _ _ _ _ C5 k Hk). pose proof (X k Hk). nia. }
  rewrite <- (zipsum_rows ys _ _ C2) in A.
  pose proof (zipsum_signs ys _ C4 F) as B.
  assert (D * leval x (lp_obj P) <= D * lp_bound P) by lia. nia.
Qed.

End Sound.
