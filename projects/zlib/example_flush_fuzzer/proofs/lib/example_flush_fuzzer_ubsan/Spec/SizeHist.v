(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2027-01: 10 lemmas that no proof uses are taken out. *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.example_flush_fuzzer_ubsan.Spec Require Import MI_Inv LB_Inv LB_Sum.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition itemsz (z : Z) : Prop := z = 24 \/ exists l, 0 <= l /\ z = 4 * (l + 1).
Definition YWs (L : list Z) : Prop := Forall itemsz L.
Definition bcs (z : Z) : Z := if z =? 24 then 1 else z / 4 - 1.
Definition BCs (L : list Z) : Z := zsum (map bcs L).
Definition N24s (L : list Z) : Z := zcount (fun z => z =? 24) L.
Definition N4s (L : list Z) : Z := zcount (fun z => z =? 4) L.

Definition HB : Z := 2^24 + 2.

Definition HISTOK (M : list Z) : Prop :=
  exists I Z, Permutation M (I ++ Z) /\ YWs I /\ BCs I <= HB /\ N4s I <= 2 * N24s I + 2 /\ (length Z <= 4)%nat.

Lemma BCs_cons z L : BCs (z :: L) = bcs z + BCs L. Proof. reflexivity. Qed.
Lemma N4s_cons z L : N4s (z :: L) = (if z =? 4 then 1 else 0) + N4s L. Proof. unfold N4s. rewrite zcount_cons. reflexivity. Qed.
Lemma N24s_nonneg L : 0 <= N24s L. Proof. unfold N24s. apply zcount_nonneg. Qed.

Lemma HISTOK_intro I Z M : Permutation M (I ++ Z) -> YWs I -> BCs I <= HB -> N4s I <= 2 * N24s I + 2 -> (length Z <= 4)%nat -> HISTOK M.
Proof. intros. exists I, Z. repeat split; assumption. Qed.

Lemma HISTOK_amb n I Z : YWs I -> BCs I <= HB -> N4s I <= 2 * N24s I + 2 -> (length Z <= 3)%nat -> HISTOK (n :: I ++ Z).
Proof.
  intros HW HB0 H42 HL. apply (HISTOK_intro I (n :: Z)); auto; [| cbn; lia].
  apply Permutation_middle.
Qed.
