(*            (E24b, IfBk6): inflate_fast in inflateBack's mode, the model side.  InfBack.v's [cp1_bk] reads a
   window byte from the LIVE output buffer (the window is the output buffer); these are J6S/InffastModel's lemmas
   for the *_bk copy functions, plus a bridge: under an output source ([FOut]) the *_bk copies are the standard
   ones.  (That no *_bk function reads a window array is IfBkNowin.) *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InfBack ModelRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InffastModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(* n byte copies *)
Fixpoint cpn_bk (x : ffx) (n : nat) (f : ffs) : ffs :=
  match n with
  | O => f
  | S n' => cpn_bk x n' (cp1_bk x f)
  end.

Lemma cpn_bk_add : forall x a b f, cpn_bk x (a + b) f = cpn_bk x b (cpn_bk x a f).
Proof. intros x a. induction a as [|a IH]; intros b f; [reflexivity|]. cbn [cpn_bk Nat.add]. apply IH. Qed.

Lemma cp1_bk_keep : forall x f,
  f_in (cp1_bk x f) = f_in f /\ f_hold (cp1_bk x f) = f_hold f /\ f_bits (cp1_bk x f) = f_bits f
  /\ f_len (cp1_bk x f) = f_len f /\ f_dist (cp1_bk x f) = f_dist f /\ f_op (cp1_bk x f) = f_op f.
Proof. intros x f. unfold cp1_bk. destruct (f_from f); repeat split; reflexivity. Qed.

Lemma cpn_bk_keep : forall x n f,
  f_in (cpn_bk x n f) = f_in f /\ f_hold (cpn_bk x n f) = f_hold f /\ f_bits (cpn_bk x n f) = f_bits f
  /\ f_len (cpn_bk x n f) = f_len f /\ f_dist (cpn_bk x n f) = f_dist f /\ f_op (cpn_bk x n f) = f_op f.
Proof.
  intros x n. induction n as [|n IH]; intros f; [repeat split; reflexivity|].
  cbn [cpn_bk]. destruct (IH (cp1_bk x f)) as (A & B & C & D & E & F).
  destruct (cp1_bk_keep x f) as (A' & B' & C' & D' & E' & F').
  rewrite A, B, C, D, E, F, A', B', C', D', E', F'. repeat split; reflexivity.
Qed.

Lemma cp1_bk_out : forall x f, f_out (cp1_bk x f) = f_out f + 1.
Proof. intros x f. unfold cp1_bk. destruct (f_from f); reflexivity. Qed.
Lemma cpn_bk_out : forall x n f, f_out (cpn_bk x n f) = f_out f + Z.of_nat n.
Proof.
  intros x n. induction n as [|n IH]; intros f; [cbn; lia|].
  cbn [cpn_bk]. rewrite IH, cp1_bk_out. lia.
Qed.

Lemma cp1_bk_fset_len : forall x f v, cp1_bk x (fset_len f v) = fset_len (cp1_bk x f) v.
Proof. intros x f v. unfold cp1_bk. destruct f; cbn. destruct f_from; reflexivity. Qed.
Lemma cpn_bk_fset_len : forall x n f v, cpn_bk x n (fset_len f v) = fset_len (cpn_bk x n f) v.
Proof. intros x n. induction n as [|n IH]; intros f v; [reflexivity|]. cbn [cpn_bk]. rewrite cp1_bk_fset_len. apply IH. Qed.
Lemma cp1_bk_fset_op : forall x f v, cp1_bk x (fset_op f v) = fset_op (cp1_bk x f) v.
Proof. intros x f v. unfold cp1_bk. destruct f; cbn. destruct f_from; reflexivity. Qed.
Lemma cpn_bk_fset_op : forall x n f v, cpn_bk x n (fset_op f v) = fset_op (cpn_bk x n f) v.
Proof. intros x n. induction n as [|n IH]; intros f v; [reflexivity|]. cbn [cpn_bk]. rewrite cp1_bk_fset_op. apply IH. Qed.

(* the copy loops as n byte copies *)
Lemma copy_op_bk_cpn_gen : forall x n f,
  1 <= f_op f -> f_op f < 2 ^ 32 -> f_op f <= Z.of_nat n ->
  loopZ (Z.of_nat n)
    (fun f => let f := cp1_bk x f in let f := fset_op f (wrap32 (f_op f - 1)) in (negb (f_op f =? 0), f)) f
  = fset_op (cpn_bk x (Z.to_nat (f_op f)) f) 0.
Proof.
  intros x n. set (stp := fun f0 : ffs => _).
  assert (Hs : forall f0, stp f0 = (negb (wrap32 (f_op f0 - 1) =? 0), fset_op (cp1_bk x f0) (wrap32 (f_op f0 - 1)))).
  { intros f0. subst stp. cbv beta zeta. destruct (cp1_bk_keep x f0) as (_ & _ & _ & _ & _ & E). rewrite E. reflexivity. }
  induction n as [|n IH]; intros f H1 H2 Hn; [lia|].
  rewrite loopZ_step by lia. rewrite Hs. rewrite wrap32_id by lia.
  replace (Z.to_nat (f_op f)) with (S (Z.to_nat (f_op f - 1))) by lia. cbn [cpn_bk].
  destruct (Z.eqb_spec (f_op f - 1) 0) as [E|E]; cbn [negb].
  - replace (Z.to_nat (f_op f - 1)) with 0%nat by lia. cbn [cpn_bk]. rewrite E. reflexivity.
  - replace (Z.of_nat (S n) - 1) with (Z.of_nat n) by lia.
    rewrite (IH (fset_op (cp1_bk x f) (f_op f - 1))) by (cbn; lia).
    cbn [f_op fset_op]. rewrite cpn_bk_fset_op. destruct (cpn_bk x (Z.to_nat (f_op f - 1)) (cp1_bk x f)); reflexivity.
Qed.

Lemma copy_op_bk_cpn : forall x f,
  1 <= f_op f < 2 ^ 32 -> copy_op_bk x f = fset_op (cpn_bk x (Z.to_nat (f_op f)) f) 0.
Proof.
  intros x f H. unfold copy_op_bk.
  rewrite <- (Z2Nat.id (f_op f)) at 1 by lia. apply copy_op_bk_cpn_gen; lia.
Qed.

Lemma copy_while3_bk_gen : forall x n f,
  0 <= f_len f -> f_len f < 2 ^ 32 -> f_len f <= Z.of_nat n ->
  loopZ (Z.of_nat n)
    (fun f => if 2 <? f_len f then let f := cp1_bk x (cp1_bk x (cp1_bk x f)) in (true, fset_len f (wrap32 (f_len f - 3))) else (false, f)) f
  = fset_len (cpn_bk x (Z.to_nat (3 * (f_len f / 3))) f) (f_len f mod 3).
Proof.
  intros x n. set (stp := fun f0 : ffs => _).
  assert (Hs : forall f0, stp f0 = if 2 <? f_len f0 then (true, fset_len (cpn_bk x 3 f0) (wrap32 (f_len f0 - 3))) else (false, f0)).
  { intros f0. subst stp. cbv beta zeta. destruct (cpn_bk_keep x 3 f0) as (_ & _ & _ & E & _). cbn [cpn_bk] in E |- *. rewrite E. reflexivity. }
  induction n as [|n IH]; intros f H0 H32 Hn.
  - rewrite loopZ_le0 by lia. destruct f as [a1 a2 a3 a4 a5 a6 a7 a8 a9]. cbn in H0, Hn |- *.
    assert (a5 = 0) by lia. subst a5. reflexivity.
  - rewrite loopZ_step by lia. rewrite Hs. destruct (Z.ltb_spec 2 (f_len f)) as [C|C].
    + replace (Z.of_nat (S n) - 1) with (Z.of_nat n) by lia.
      rewrite wrap32_id by lia.
      rewrite IH by (cbn; lia). cbn [f_len fset_len].
      rewrite cpn_bk_fset_len.
      replace (Z.to_nat (3 * (f_len f / 3))) with (3 + Z.to_nat (3 * ((f_len f - 3) / 3)))%nat.
      2:{ replace (f_len f / 3) with ((f_len f - 3) / 3 + 1) by (rewrite <- (Z.div_add _ 1 3) by lia; f_equal; lia).
          pose proof (Z.div_pos (f_len f - 3) 3 ltac:(lia) ltac:(lia)). lia. }
      rewrite cpn_bk_add.
      replace (f_len f mod 3) with ((f_len f - 3) mod 3) by (rewrite <- (Z.mod_add _ 1 3) by lia; f_equal; lia).
      destruct (cpn_bk x _ _); reflexivity.
    + assert (Hq : f_len f / 3 = 0) by (apply Z.div_small; lia).
      rewrite Hq. cbn [Z.mul Z.to_nat cpn_bk]. rewrite Z.mod_small by lia. destruct f; reflexivity.
Qed.

Lemma copy_while3_bk_cpn : forall x f,
  0 <= f_len f < 2 ^ 32 -> copy_while3_bk x f = fset_len (cpn_bk x (Z.to_nat (3 * (f_len f / 3))) f) (f_len f mod 3).
Proof.
  intros x f H. unfold copy_while3_bk. rewrite <- (Z2Nat.id (f_len f)) at 1 by lia.
  apply copy_while3_bk_gen; lia.
Qed.

Lemma copy_do3_bk_gen : forall x n f,
  3 <= f_len f -> f_len f < 2 ^ 32 -> f_len f <= 3 * Z.of_nat n ->
  loopZ (Z.of_nat n)
    (fun f => let f := cp1_bk x (cp1_bk x (cp1_bk x f)) in let f := fset_len f (wrap32 (f_len f - 3)) in (2 <? f_len f, f)) f
  = fset_len (cpn_bk x (Z.to_nat (3 * (f_len f / 3))) f) (f_len f mod 3).
Proof.
  intros x n. set (stp := fun f0 : ffs => _).
  assert (Hs : forall f0, stp f0 = (2 <? wrap32 (f_len f0 - 3), fset_len (cpn_bk x 3 f0) (wrap32 (f_len f0 - 3)))).
  { intros f0. subst stp. cbv beta zeta. destruct (cpn_bk_keep x 3 f0) as (_ & _ & _ & E & _). cbn [cpn_bk] in E |- *. rewrite E. reflexivity. }
  induction n as [|n IH]; intros f H3 H32 Hn; [lia|].
  rewrite loopZ_step by lia. rewrite Hs. rewrite wrap32_id by lia.
  replace (Z.of_nat (S n) - 1) with (Z.of_nat n) by lia.
  replace (Z.to_nat (3 * (f_len f / 3))) with (3 + Z.to_nat (3 * ((f_len f - 3) / 3)))%nat.
  2:{ replace (f_len f / 3) with ((f_len f - 3) / 3 + 1) by (rewrite <- (Z.div_add _ 1 3) by lia; f_equal; lia).
      pose proof (Z.div_pos (f_len f - 3) 3 ltac:(lia) ltac:(lia)). lia. }
  rewrite cpn_bk_add.
  replace (f_len f mod 3) with ((f_len f - 3) mod 3) by (rewrite <- (Z.mod_add _ 1 3) by lia; f_equal; lia).
  destruct (Z.ltb_spec 2 (f_len f - 3)) as [C|C].
  - rewrite IH by (cbn; lia). cbn [f_len fset_len]. rewrite cpn_bk_fset_len. destruct (cpn_bk x _ _); reflexivity.
  - rewrite (Z.div_small (f_len f - 3) 3) by lia. rewrite (Z.mod_small (f_len f - 3) 3) by lia.
    cbn [Z.mul Z.to_nat cpn_bk]. reflexivity.
Qed.

Lemma copy_do3_bk_cpn : forall x f,
  3 <= f_len f < 2 ^ 32 -> copy_do3_bk x f = fset_len (cpn_bk x (Z.to_nat (3 * (f_len f / 3))) f) (f_len f mod 3).
Proof.
  intros x f H. unfold copy_do3_bk.
  replace (f_len f + 1) with (Z.of_nat (Z.to_nat (f_len f + 1))) by lia.
  apply copy_do3_bk_gen; lia.
Qed.

Lemma copy_tail_bk_cpn : forall x f,
  0 <= f_len f <= 2 -> copy_tail_bk x f = cpn_bk x (Z.to_nat (f_len f)) f.
Proof.
  intros x f H. unfold copy_tail_bk.
  destruct (cp1_bk_keep x f) as (_ & _ & _ & El & _).
  destruct (Z.eqb_spec (f_len f) 0) as [E|E]; cbn [negb].
  - rewrite E. reflexivity.
  - rewrite El. destruct (Z.ltb_spec 1 (f_len f)) as [C|C].
    + replace (Z.to_nat (f_len f)) with 2%nat by lia. reflexivity.
    + replace (Z.to_nat (f_len f)) with 1%nat by lia. reflexivity.
Qed.

Lemma cp1_bk_from : forall x f, f_from (cp1_bk x f) = from_succ (f_from f).
Proof. intros x [a1 a2 a3 a4 a5 a6 a7 fr ob]. unfold cp1_bk. cbn. destruct fr; reflexivity. Qed.

(* the output byte a copy reads: in back mode a window index is an output index *)
Definition fidx (fr : fromptr) : Z := match fr with FWin i => i | FOut i => i end.

Lemma fidx_succ : forall fr, fidx (from_succ fr) = fidx fr + 1.
Proof. intros [i|i]; reflexivity. Qed.
Lemma fidx_add : forall k fr, fidx (fr_add fr k) = fidx fr + Z.of_nat k.
Proof. induction k as [|k IH]; intros fr; cbn [fr_add]; [cbn; lia|]. rewrite IH, fidx_succ. lia. Qed.

(* n copies on the output array, each reading the live array *)
Fixpoint cblit_bk (fr : fromptr) (ob : arr) (i : Z) (n : nat) : arr :=
  match n with
  | O => ob
  | S n' => cblit_bk (from_succ fr) (arr_set ob i (arr_get ob (fidx fr))) (i + 1) n'
  end.

Lemma cblit_bk_add : forall a b fr ob i,
  cblit_bk fr ob i (a + b) = cblit_bk (fr_add fr a) (cblit_bk fr ob i a) (i + Z.of_nat a) b.
Proof.
  induction a as [|a IH]; intros b fr ob i.
  - cbn. rewrite Z.add_0_r. reflexivity.
  - cbn [cblit_bk Nat.add fr_add]. rewrite IH. f_equal. lia.
Qed.

Lemma cp1_bk_ob : forall x f, f_ob (cp1_bk x f) = arr_set (f_ob f) (f_out f) (arr_get (f_ob f) (fidx (f_from f))).
Proof. intros x [a1 a2 a3 a4 a5 a6 a7 fr ob]. cbn. destruct fr; reflexivity. Qed.

Lemma cpn_bk_cblit : forall x n f,
  f_ob (cpn_bk x n f) = cblit_bk (f_from f) (f_ob f) (f_out f) n
  /\ f_out (cpn_bk x n f) = f_out f + Z.of_nat n
  /\ f_from (cpn_bk x n f) = fr_add (f_from f) n.
Proof.
  intros x n. induction n as [|n IH]; intros f.
  - cbn. rewrite Z.add_0_r. repeat split; reflexivity.
  - cbn [cpn_bk cblit_bk fr_add]. destruct (IH (cp1_bk x f)) as (A & B & C). rewrite A, B, C.
    rewrite cp1_bk_from, cp1_bk_ob, cp1_bk_out. repeat split. lia.
Qed.

Lemma cpn_bk_in : forall x n f, f_in (cpn_bk x n f) = f_in f. Proof. intros. apply cpn_bk_keep. Qed.
Lemma cpn_bk_hold : forall x n f, f_hold (cpn_bk x n f) = f_hold f. Proof. intros. apply (cpn_bk_keep x n f). Qed.
Lemma cpn_bk_bits : forall x n f, f_bits (cpn_bk x n f) = f_bits f. Proof. intros. apply (cpn_bk_keep x n f). Qed.
Lemma cpn_bk_len : forall x n f, f_len (cpn_bk x n f) = f_len f. Proof. intros. apply (cpn_bk_keep x n f). Qed.
Lemma cpn_bk_dist : forall x n f, f_dist (cpn_bk x n f) = f_dist f. Proof. intros. apply (cpn_bk_keep x n f). Qed.
Lemma cpn_bk_ob : forall x n f, f_ob (cpn_bk x n f) = cblit_bk (f_from f) (f_ob f) (f_out f) n. Proof. intros. apply cpn_bk_cblit. Qed.
Lemma cpn_bk_from : forall x n f, f_from (cpn_bk x n f) = fr_add (f_from f) n. Proof. intros. apply (cpn_bk_cblit x n f). Qed.

(* ---------------------------------------------------------------------------------------------------------- *)
(* Bridge 1: from the output, the back-mode copies ARE the standard ones. *)
Lemma cp1_bk_FOut : forall x f i, f_from f = FOut i -> cp1_bk x f = cp1 x f.
Proof. intros x [a1 a2 a3 a4 a5 a6 a7 fr ob] i H. cbn in H. subst fr. reflexivity. Qed.

Lemma cpn_bk_FOut : forall x n f i, f_from f = FOut i -> cpn_bk x n f = cpn x n f.
Proof.
  intros x n. induction n as [|n IH]; intros f i H; [reflexivity|].
  cbn [cpn_bk cpn]. rewrite (cp1_bk_FOut x f i H). apply (IH _ (i + 1)).
  rewrite cp1_from, H. reflexivity.
Qed.

Lemma cpn_from_FOut : forall x n f i, f_from f = FOut i -> f_from (cpn x n f) = FOut (i + Z.of_nat n).
Proof. intros x n f i H. rewrite (proj2 (proj2 (cpn_cblit x n f))), H. apply fr_add_out. Qed.

Lemma copy_tail_bk_FOut : forall x f i, f_from f = FOut i -> 0 <= f_len f <= 2 -> copy_tail_bk x f = copy_tail x f.
Proof.
  intros x f i H Hl. rewrite copy_tail_bk_cpn, copy_tail_cpn by exact Hl. exact (cpn_bk_FOut x _ f i H).
Qed.

Lemma copy_do3_bk_FOut : forall x f i, f_from f = FOut i -> 3 <= f_len f < 2 ^ 32 ->
  copy_tail_bk x (copy_do3_bk x f) = copy_tail x (copy_do3 x f).
Proof.
  intros x f i H Hl. rewrite copy_do3_bk_cpn, copy_do3_cpn by exact Hl.
  rewrite (cpn_bk_FOut x _ f i H).
  pose proof (Z.mod_pos_bound (f_len f) 3 ltac:(lia)) as Hm.
  apply (copy_tail_bk_FOut x _ (i + Z.of_nat (Z.to_nat (3 * (f_len f / 3))))).
  - cbn [f_from fset_len]. exact (cpn_from_FOut x (Z.to_nat (3 * (f_len f / 3))) f i H).
  - cbn [f_len fset_len]. lia.
Qed.

