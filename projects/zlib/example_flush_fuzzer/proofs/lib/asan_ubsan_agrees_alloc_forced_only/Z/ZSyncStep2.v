(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState Inflate InflateSync ZApiInst ZSyncInst ZSyncStep.

From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeD RefInflateSafeS2 RefInflateEqD RefInflateEqS RefInflateEqU RefInflateSafeTY ZSyncRel AdlerModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** the drain as a function of (hold, bits) *)
Fixpoint drain_hb (n : nat) (h b : Z) (acc : list Z) : Z * Z * list Z :=
  match n with
  | O => (h, b, acc)
  | S f => if Z.leb 8 b then drain_hb f (Z.shiftr h 8) (b - 8) (acc ++ [Z.land h 255]) else (h, b, acc)
  end.

Lemma sync_drain_form : forall n s acc,
  sync_drain n s acc = let '(h, b, acc') := drain_hb n (is_hold s) (is_bits s) acc in (iset_bits (iset_hold s h) b, acc').
Proof.
  induction n as [|n IH]; intros s acc; cbn [sync_drain drain_hb].
  - destruct s; reflexivity.
  - destruct (8 <=? is_bits s); [|destruct s; reflexivity].
    rewrite IH. cbn [is_hold is_bits iset_bits iset_hold].
    destruct (drain_hb n (Z.shiftr (is_hold s) 8) (is_bits s - 8) (acc ++ [Z.land (is_hold s) 255])) as [[h b] acc'].
    destruct s; reflexivity.
Qed.

(** the first-time step as a function of (hold, bits) *)
Definition enter_hb (h0 b0 : Z) : Z * Z * Z :=
  let k := Z.land b0 7 in
  let '(h, b, buf) := drain_hb (S (Z.to_nat (Z.shiftr (b0 - k) 3))) (Z.shiftr h0 k) (b0 - k) [] in
  (h, b, fst (syncsearch 0 buf)).

Lemma sync_enter_form : forall s, is_mode s <> SYNC ->
  sync_enter s = let '(h, b, g) := enter_hb (is_hold s) (is_bits s) in iset_have (iset_bits (iset_hold (iset_mode s SYNC) h) b) g.
Proof.
  intros s NS. unfold sync_enter, enter_hb.
  assert (E : (is_mode s =? SYNC) = false) by (apply Z.eqb_neq; exact NS). rewrite E. cbn [negb]. cbv zeta.
  rewrite sync_drain_form. cbn [is_hold is_bits iset_bits iset_hold iset_mode].
  destruct (drain_hb _ _ _ []) as [[h b] buf]. cbn [is_have iset_have iset_bits iset_hold iset_mode].
  destruct (syncsearch 0 buf) as [g nx]. cbn [fst]. destruct s; reflexivity.
Qed.

Lemma MF_canon : forall m s h b, MF m s h b -> m <> DICT -> m <> MEM -> is_flags s = 0 -> adler_canon (is_check s).
Proof.
  intros m s h b H ND NM F0. unfold MF, common in H.
  repeat match type of H with (if ?c then _ else _) => let E := fresh "E" in destruct c eqn:E end;
  repeat match goal with Hc : _ /\ _ |- _ => destruct Hc end; try tauto;
  match goal with
  | E : (m =? DICT) = true |- _ => apply Z.eqb_eq in E; contradiction
  | E : (m =? MEM) = true |- _ => apply Z.eqb_eq in E; contradiction
  end.
Qed.
