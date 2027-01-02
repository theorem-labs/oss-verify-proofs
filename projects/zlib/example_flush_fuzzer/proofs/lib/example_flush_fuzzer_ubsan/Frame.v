(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)

(* Modified by Theorem Labs, 2026-12. Use spatial locality for word ranges. *)
(* Modified by Theorem Labs, 2027-01: the lemmas outside_app and frame_mod_trans, which no proof uses, are taken out.
   *)
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.Contracts.Framework Require WordFrame.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.example_flush_fuzzer_ubsan Require Import PropExec CatExec StoreOk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Definition in_rng (a base : word) (len : Z) : Prop :=
  (bv_unsigned base <= bv_unsigned a < bv_unsigned base + len)%Z.


Fixpoint outside (a : word) (rs : list (word * Z)) : Prop :=
  match rs with
  | [] => True
  | (b, n) :: rs' => ~ in_rng a b n /\ outside a rs'
  end.

Definition frame_mod (mem mem' : word -> option byte) (rs : list (word * Z)) : Prop :=
  (forall a, outside a rs -> mem' a = mem a) /\ mem_grows mem mem'.

Lemma frame_mod_refl : forall mem rs, frame_mod mem mem rs.
Proof. intros m rs. exact (WordFrame.same (fun x => outside x rs) m). Qed.

Lemma frame_mod_weaken : forall mem mem' rs rs',
  (forall a, outside a rs' -> outside a rs) -> frame_mod mem mem' rs -> frame_mod mem mem' rs'.
Proof. intros m n rs ss. exact (WordFrame.restrict (fun x => outside x rs) (fun x => outside x ss) m n). Qed.

Lemma frame_mod_trans_same : forall m1 m2 m3 rs,
  frame_mod m1 m2 rs -> frame_mod m2 m3 rs -> frame_mod m1 m3 rs.
Proof. intros m n p rs.
  exact (WordFrame.compose (fun x => outside x rs) (fun x => outside x rs)
    (fun x => outside x rs) m n p (fun x H => conj H H)). Qed.

Lemma wbytes_outside : forall bs m (base a : word),
  ~ in_rng a base (Z.of_nat (length bs)) ->
  (bv_unsigned base + Z.of_nat (length bs) <= 2 ^ 64)%Z ->
  wbytes m base bs a = m a.
Proof.
  intros bs m base a Hn Hb. unfold in_rng in Hn.
  destruct (Z.lt_ge_cases (bv_unsigned a) (bv_unsigned base)) as [Hlt|Hge].
  - apply wbytes_below; assumption.
  - apply wbytes_above. lia.
Qed.

Lemma frame_mod_wbytes : forall m base bs,
  (bv_unsigned base + Z.of_nat (length bs) <= 2 ^ 64)%Z ->
  frame_mod m (wbytes m base bs) [(base, Z.of_nat (length bs))].
Proof.
  intros m base bs Hb. split.
  - intros a [Ha _]. apply wbytes_outside; assumption.
  - apply wbytes_grows.
Qed.
