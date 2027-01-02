(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of             (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.S1Copy — the byte copies of both machines as one function [cpn] (            ,           ; S1 of Z1)

    [cpn win n (ob, put, from)] copies [n] bytes one at a time, each read from the window or from the output array
    as it is at that moment (so overlapping matches repeat).  The fast path's copy_op / copy_while3 / copy_do3 /
    copy_tail and the slow MATCH's match_copy are all [cpn] on their pieces. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateArmsU.
Local Open Scope Z_scope.

Definition cstep (win : arr) (st : arr * Z * fromptr) : arr * Z * fromptr :=
  let '(ob, put, from) := st in
  (arr_set ob put (match from with FWin i => arr_get win i | FOut i => arr_get ob i end), put + 1, from_succ from).

Fixpoint cpn (win : arr) (n : nat) (st : arr * Z * fromptr) : arr * Z * fromptr :=
  match n with O => st | S n' => cpn win n' (cstep win st) end.

Lemma cpn_add : forall win a b st, cpn win (a + b) st = cpn win b (cpn win a st).
Proof. intros win a; induction a as [|a IH]; intros b st; [reflexivity|]. cbn [Nat.add cpn]. apply IH. Qed.

Lemma cpn_put : forall win n st, snd (fst (cpn win n st)) = snd (fst st) + Z.of_nat n.
Proof.
  intros win n; induction n as [|n IH]; intros [[ob p] fr].
  - cbn [cpn fst snd]. lia.
  - cbn [cpn]. rewrite IH. cbn [cstep fst snd]. lia.
Qed.

(** ** The fast side *)

Definition trip (f : ffs) : arr * Z * fromptr := (f_ob f, f_out f, f_from f).

Definition CopiedFrom (win : arr) (n : nat) (f g : ffs) : Prop :=
  trip g = cpn win n (trip f) /\ f_in g = f_in f /\ f_hold g = f_hold f /\ f_bits g = f_bits f
  /\ f_dist g = f_dist f.

Lemma Copied_refl : forall win f, CopiedFrom win 0 f f.
Proof. intros win f. repeat split. Qed.

Lemma Copied_trans : forall win a b f g h, CopiedFrom win a f g -> CopiedFrom win b g h -> CopiedFrom win (a + b) f h.
Proof.
  intros win a b f g h (T1 & I1 & H1 & B1 & D1) (T2 & I2 & H2 & B2 & D2).
  unfold CopiedFrom. rewrite cpn_add, <- T1. split; [exact T2|]. repeat split; congruence.
Qed.

Lemma Copied_len : forall win n f g l, CopiedFrom win n f g -> CopiedFrom win n f (fset_len g l).
Proof. intros win n f g l H. exact H. Qed.

Lemma Copied_op : forall win n f g l, CopiedFrom win n f g -> CopiedFrom win n f (fset_op g l).
Proof. intros win n f g l H. exact H. Qed.

Lemma cp1_copied : forall x f, CopiedFrom (x_window x) 1 f (cp1 x f).
Proof. intros x f. repeat split. Qed.

Lemma cp3_copied : forall x f, CopiedFrom (x_window x) 3 f (cp1 x (cp1 x (cp1 x f))).
Proof.
  intros x f. change 3%nat with (1 + 1 + 1)%nat.
  apply (Copied_trans _ _ _ _ (cp1 x (cp1 x f))); [apply (Copied_trans _ _ _ _ (cp1 x f))|]; apply cp1_copied.
Qed.

(** copy_op *)
Definition op_body (x : ffx) (f : ffs) : bool * ffs :=
  let f := cp1 x f in let f := fset_op f (wrap32 (f_op f - 1)) in (negb (f_op f =? 0), f).

Lemma copy_op_unfold : forall x f, copy_op x f = loopZ (f_op f) (op_body x) f.
Proof. reflexivity. Qed.

Lemma op_body_eq : forall x f,
  op_body x f = (negb (wrap32 (f_op f - 1) =? 0), fset_op (cp1 x f) (wrap32 (f_op f - 1))).
Proof. reflexivity. Qed.

Lemma copy_op_gen : forall x n f fuel, f_op f = Z.of_nat (S n) -> Z.of_nat (S n) <= fuel -> Z.of_nat (S n) < 2 ^ 32 ->
  CopiedFrom (x_window x) (S n) f (loopZ fuel (op_body x) f)
  /\ f_len (loopZ fuel (op_body x) f) = f_len f.
Proof.
  intros x n. induction n as [|n IH]; intros f fuel Hop Hf H32.
  - rewrite loopZ_step by lia. rewrite op_body_eq, Hop. rewrite ?wrap32_id by lia.
    replace (Z.of_nat 1 - 1) with 0 by lia. cbv beta iota delta [negb Z.eqb].
    split; [apply Copied_op, cp1_copied | reflexivity].
  - rewrite loopZ_step by lia. rewrite op_body_eq, Hop. rewrite ?wrap32_id by lia.
    replace (Z.of_nat (S (S n)) - 1) with (Z.of_nat (S n)) by lia.
    replace (Z.of_nat (S n) =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv beta iota delta [negb].
    destruct (IH (fset_op (cp1 x f) (Z.of_nat (S n))) (fuel - 1) eq_refl ltac:(lia) ltac:(lia)) as [C L].
    split; [|exact L].
    change (S (S n)) with (1 + S n)%nat. exact (Copied_trans _ _ _ _ _ _ (Copied_op _ _ _ _ _ (cp1_copied x f)) C).
Qed.

Lemma copy_op_copied : forall x f, 1 <= f_op f < 2 ^ 32 ->
  CopiedFrom (x_window x) (Z.to_nat (f_op f)) f (copy_op x f) /\ f_len (copy_op x f) = f_len f.
Proof.
  intros x f H. rewrite copy_op_unfold.
  replace (Z.to_nat (f_op f)) with (S (Z.to_nat (f_op f - 1))) by lia.
  apply copy_op_gen; lia.
Qed.

(** copy_while3 and copy_tail *)
Definition w3_body (x : ffx) (f : ffs) : bool * ffs :=
  if 2 <? f_len f then let f := cp1 x (cp1 x (cp1 x f)) in (true, fset_len f (wrap32 (f_len f - 3))) else (false, f).

Lemma copy_while3_unfold : forall x f, copy_while3 x f = loopZ (f_len f) (w3_body x) f.
Proof. reflexivity. Qed.

(** Stated as the zeta-reduced body, so the proof is syntactic; [len_cp1] then rewrites the length. *)
Lemma w3_body_eq : forall x f,
  w3_body x f = if 2 <? f_len f then (true, fset_len (cp1 x (cp1 x (cp1 x f)))
                                         (wrap32 (f_len (cp1 x (cp1 x (cp1 x f))) - 3))) else (false, f).
Proof. intros x f. unfold w3_body. reflexivity. Qed.

Lemma len_cp1 : forall x f, f_len (cp1 x f) = f_len f.
Proof. intros x f. unfold cp1. cbn [fset_from fset_out fset_ob f_len]. reflexivity. Qed.

Lemma while3_gen : forall x k f fuel, fuel = Z.of_nat k -> 0 <= f_len f <= fuel -> f_len f < 2 ^ 32 ->
  CopiedFrom (x_window x) (Z.to_nat (f_len f - f_len (loopZ fuel (w3_body x) f))) f (loopZ fuel (w3_body x) f)
  /\ 0 <= f_len (loopZ fuel (w3_body x) f) <= 2 /\ f_len (loopZ fuel (w3_body x) f) <= f_len f.
Proof.
  intros x k. induction k as [|k IH]; intros f fuel Ef Hl H32.
  - subst fuel. cbn [Z.of_nat] in Hl. rewrite loopZ_le0 by lia.
    replace (f_len f - f_len f) with 0 by lia. split; [apply Copied_refl | lia].
  - rewrite loopZ_step by lia. rewrite w3_body_eq, !len_cp1.
    destruct (Z.ltb_spec 2 (f_len f)) as [Gt|Le].
    + cbv beta iota.
      assert (L1 : f_len (fset_len (cp1 x (cp1 x (cp1 x f))) (wrap32 (f_len f - 3))) = f_len f - 3)
        by (cbn [f_len fset_len]; try apply wrap32_id; lia).
      pose proof (Copied_len _ _ _ _ (wrap32 (f_len f - 3)) (cp3_copied x f)) as C3.
      destruct (IH (fset_len (cp1 x (cp1 x (cp1 x f))) (wrap32 (f_len f - 3))) (fuel - 1)
                  ltac:(lia) ltac:(lia) ltac:(lia)) as (C & R1 & R2).
      revert C R1 R2 C3 L1.
      generalize (loopZ (fuel - 1) (w3_body x) (fset_len (cp1 x (cp1 x (cp1 x f))) (wrap32 (f_len f - 3)))) as g1.
      generalize (fset_len (cp1 x (cp1 x (cp1 x f))) (wrap32 (f_len f - 3))) as f1.
      intros f1 g1 C R1 R2 C3 L1. rewrite L1 in C, R2.
      split; [|lia].
      replace (Z.to_nat (f_len f - f_len g1)) with (3 + Z.to_nat (f_len f - 3 - f_len g1))%nat by lia.
      exact (Copied_trans _ _ _ _ _ _ C3 C).
    + cbv beta iota. replace (f_len f - f_len f) with 0 by lia. split; [apply Copied_refl | lia].
Qed.

Lemma copy_tail_copied : forall x g, 0 <= f_len g <= 2 ->
  CopiedFrom (x_window x) (Z.to_nat (f_len g)) g (copy_tail x g).
Proof.
  intros x g H. unfold copy_tail. rewrite len_cp1.
  assert (Hc : f_len g = 0 \/ f_len g = 1 \/ f_len g = 2) by lia.
  destruct Hc as [E|[E|E]]; rewrite E; cbv beta iota delta [negb Z.eqb Z.ltb Z.compare Pos.compare Pos.compare_cont].
  - apply Copied_refl.
  - apply cp1_copied.
  - change (Z.to_nat 2) with (1 + 1)%nat.
    exact (Copied_trans _ _ _ _ _ _ (cp1_copied x g) (cp1_copied x (cp1 x g))).
Qed.

Lemma while3_tail_copied : forall x f, 0 <= f_len f < 2 ^ 32 ->
  CopiedFrom (x_window x) (Z.to_nat (f_len f)) f (copy_tail x (copy_while3 x f)).
Proof.
  intros x f H. rewrite copy_while3_unfold.
  destruct (while3_gen x (Z.to_nat (f_len f)) f (f_len f) ltac:(lia) ltac:(lia) ltac:(lia)) as (C & R1 & R2).
  pose proof (copy_tail_copied x _ R1) as T.
  revert C R1 R2 T. generalize (loopZ (f_len f) (w3_body x) f) as g. intros g C R1 R2 T.
  replace (Z.to_nat (f_len f)) with (Z.to_nat (f_len f - f_len g) + Z.to_nat (f_len g))%nat by lia.
  exact (Copied_trans _ _ _ _ _ _ C T).
Qed.

(** copy_do3 and copy_tail *)
Definition do3_body (x : ffx) (f : ffs) : bool * ffs :=
  let f := cp1 x (cp1 x (cp1 x f)) in let f := fset_len f (wrap32 (f_len f - 3)) in (2 <? f_len f, f).

Lemma copy_do3_unfold : forall x f, copy_do3 x f = loopZ (f_len f + 1) (do3_body x) f.
Proof. reflexivity. Qed.

Lemma do3_body_eq : forall x f,
  do3_body x f = (2 <? f_len (fset_len (cp1 x (cp1 x (cp1 x f))) (wrap32 (f_len (cp1 x (cp1 x (cp1 x f))) - 3))),
                  fset_len (cp1 x (cp1 x (cp1 x f))) (wrap32 (f_len (cp1 x (cp1 x (cp1 x f))) - 3))).
Proof. intros x f. unfold do3_body. reflexivity. Qed.

Lemma len_set_len : forall f v, f_len (fset_len f v) = v.
Proof. reflexivity. Qed.

Lemma do3_gen : forall x k f fuel, fuel = Z.of_nat k -> 3 <= f_len f -> f_len f + 1 <= fuel -> f_len f < 2 ^ 32 ->
  CopiedFrom (x_window x) (Z.to_nat (f_len f - f_len (loopZ fuel (do3_body x) f))) f (loopZ fuel (do3_body x) f)
  /\ 0 <= f_len (loopZ fuel (do3_body x) f) <= 2 /\ f_len (loopZ fuel (do3_body x) f) <= f_len f.
Proof.
  intros x k. induction k as [|k IH]; intros f fuel Ef H3 Hl H32.
  - subst fuel. cbn [Z.of_nat] in Hl. lia.
  - rewrite loopZ_step by lia. rewrite do3_body_eq, !len_cp1, len_set_len. rewrite ?wrap32_id by lia.
    assert (L1 : f_len (fset_len (cp1 x (cp1 x (cp1 x f))) (f_len f - 3)) = f_len f - 3) by reflexivity.
    pose proof (Copied_len _ _ _ _ (f_len f - 3) (cp3_copied x f)) as C3.
    destruct (Z.ltb_spec 2 (f_len f - 3)) as [Gt|Le]; cbv beta iota.
    + destruct (IH (fset_len (cp1 x (cp1 x (cp1 x f))) (f_len f - 3)) (fuel - 1)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (C & R1 & R2).
      revert C R1 R2 C3 L1.
      generalize (loopZ (fuel - 1) (do3_body x) (fset_len (cp1 x (cp1 x (cp1 x f))) (f_len f - 3))) as g1.
      generalize (fset_len (cp1 x (cp1 x (cp1 x f))) (f_len f - 3)) as f1.
      intros f1 g1 C R1 R2 C3 L1. rewrite L1 in C, R2.
      split; [|lia].
      replace (Z.to_nat (f_len f - f_len g1)) with (3 + Z.to_nat (f_len f - 3 - f_len g1))%nat by lia.
      exact (Copied_trans _ _ _ _ _ _ C3 C).
    + revert C3 L1. generalize (fset_len (cp1 x (cp1 x (cp1 x f))) (f_len f - 3)) as f1. intros f1 C3 L1.
      rewrite L1. replace (Z.to_nat (f_len f - (f_len f - 3))) with 3%nat by lia. split; [exact C3 | lia].
Qed.

Lemma do3_tail_copied : forall x f, 3 <= f_len f < 2 ^ 32 ->
  CopiedFrom (x_window x) (Z.to_nat (f_len f)) f (copy_tail x (copy_do3 x f)).
Proof.
  intros x f H. rewrite copy_do3_unfold.
  destruct (do3_gen x (Z.to_nat (f_len f + 1)) f (f_len f + 1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
    as (C & R1 & R2).
  pose proof (copy_tail_copied x _ R1) as T.
  revert C R1 R2 T. generalize (loopZ (f_len f + 1) (do3_body x) f) as g. intros g C R1 R2 T.
  replace (Z.to_nat (f_len f)) with (Z.to_nat (f_len f - f_len g) + Z.to_nat (f_len g))%nat by lia.
  exact (Copied_trans _ _ _ _ _ _ C T).
Qed.

(** ** The slow side *)

Definition mc_body (win : arr) (st : arr * Z * fromptr * Z) : bool * (arr * Z * fromptr * Z) :=
  let '(ob, put, from, copy) := st in
  let v := match from with FWin i => arr_get win i | FOut i => arr_get ob i end in
  let ob := arr_set ob put v in
  let copy := wrap32 (copy - 1) in
  (negb (copy =? 0), (ob, put + 1, from_succ from, copy)).

Lemma match_copy_unfold : forall win st, match_copy win st = loopZ (snd st) (mc_body win) st.
Proof. reflexivity. Qed.

Lemma mc_body_eq : forall win st c,
  mc_body win (st, c) = (negb (wrap32 (c - 1) =? 0), (cstep win st, wrap32 (c - 1))).
Proof. intros win [[ob put] from] c. reflexivity. Qed.

Lemma mc_gen : forall win n st fuel, Z.of_nat (S n) <= fuel -> Z.of_nat (S n) < 2 ^ 32 ->
  loopZ fuel (mc_body win) (st, Z.of_nat (S n)) = (cpn win (S n) st, 0).
Proof.
  intros win n. induction n as [|n IH]; intros st fuel H H32.
  - rewrite loopZ_step by lia. rewrite mc_body_eq. rewrite ?wrap32_id by lia.
    replace (Z.of_nat 1 - 1) with 0 by lia. reflexivity.
  - rewrite loopZ_step by lia. rewrite mc_body_eq. rewrite ?wrap32_id by lia.
    replace (Z.of_nat (S (S n)) - 1) with (Z.of_nat (S n)) by lia.
    replace (Z.of_nat (S n) =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv beta iota delta [negb].
    rewrite IH by lia. reflexivity.
Qed.

Lemma match_copy_eq : forall win ob put from copy, 1 <= copy < 2 ^ 32 ->
  match_copy win (ob, put, from, copy) = (cpn win (Z.to_nat copy) (ob, put, from), 0).
Proof.
  intros win ob put from copy H. rewrite match_copy_unfold. cbn [snd].
  replace (Z.to_nat copy) with (S (Z.to_nat (copy - 1))) by lia.
  replace copy with (Z.of_nat (S (Z.to_nat (copy - 1)))) at 1 2 by lia.
  apply mc_gen; lia.
Qed.
