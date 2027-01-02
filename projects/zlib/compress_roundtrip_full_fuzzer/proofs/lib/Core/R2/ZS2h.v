(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * R2.ZS2h — output slices (pc-inflate,           ; Z1's S2, piece 4)

    A call's output is its buffer below put ([arr_slice _ 0 put]). These lemmas move a slice between buffers that
    agree on its range, and read the one call's buffer as x. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState.
Import ListNotations.
Local Open Scope Z_scope.

Lemma slice_nat_agree : forall (a b : arr) n p q, (forall k, (k < n)%nat -> arr_get a (p + Z.of_nat k) = arr_get b (q + Z.of_nat k)) ->
  arr_slice_nat a p n = arr_slice_nat b q n.
Proof.
  intros a b n. induction n as [|n IH]; intros p q H; [reflexivity|]. cbn [arr_slice_nat].
  f_equal.
  - specialize (H O ltac:(lia)). rewrite !Z.add_0_r in H. exact H.
  - apply IH. intros k Hk. specialize (H (S k) ltac:(lia)). rewrite Nat2Z.inj_succ in H.
    replace (p + Z.succ (Z.of_nat k)) with (p + 1 + Z.of_nat k) in H by lia.
    replace (q + Z.succ (Z.of_nat k)) with (q + 1 + Z.of_nat k) in H by lia. exact H.
Qed.

Lemma slice_agree : forall (a b : arr) n p q, 0 <= n -> (forall k, 0 <= k < n -> arr_get a (p + k) = arr_get b (q + k)) ->
  arr_slice a p n = arr_slice b q n.
Proof.
  intros a b n p q Hn H. unfold arr_slice. apply slice_nat_agree. intros k Hk. apply H. lia.
Qed.

Lemma slice_nat_list : forall (a : arr) (x : list Z) n p, 0 <= p ->
  (forall k, (k < n)%nat -> arr_get a (p + Z.of_nat k) = nth (Z.to_nat p + k) x 0) ->
  (Z.to_nat p + n <= length x)%nat ->
  arr_slice_nat a p n = firstn n (skipn (Z.to_nat p) x).
Proof.
  intros a x n. induction n as [|n IH]; intros p Hp H Hl; [reflexivity|]. cbn [arr_slice_nat].
  assert (E : skipn (Z.to_nat p) x = nth (Z.to_nat p) x 0 :: skipn (S (Z.to_nat p)) x).
  { clear -Hl. revert x Hl. induction (Z.to_nat p) as [|m IHm]; intros x Hl.
    - destruct x as [|v xs]; [cbn in Hl; lia | reflexivity].
    - destruct x as [|v xs]; [cbn in Hl; lia|]. cbn [skipn nth]. apply IHm. cbn in Hl. lia. }
  rewrite E. cbn [firstn]. f_equal.
  - specialize (H O ltac:(lia)). rewrite Z.add_0_r, Nat.add_0_r in H. exact H.
  - replace (S (Z.to_nat p)) with (Z.to_nat (p + 1)) by lia. apply IH; [lia | | lia].
    intros k Hk. specialize (H (S k) ltac:(lia)). rewrite Nat2Z.inj_succ in H.
    replace (p + Z.succ (Z.of_nat k)) with (p + 1 + Z.of_nat k) in H by lia.
    replace (Z.to_nat p + S k)%nat with (Z.to_nat (p + 1) + k)%nat in H by lia. exact H.
Qed.

Lemma slice_list : forall (a : arr) (x : list Z) n p, 0 <= p -> 0 <= n -> p + n <= zlength x ->
  (forall j, p <= j < p + n -> arr_get a j = nth (Z.to_nat j) x 0) ->
  arr_slice a p n = firstn (Z.to_nat n) (skipn (Z.to_nat p) x).
Proof.
  intros a x n p Hp Hn Hl H. unfold arr_slice. apply slice_nat_list; [exact Hp | | unfold zlength in Hl; lia].
  intros k Hk. rewrite H by lia. f_equal. lia.
Qed.
