(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs.
Local Open Scope Z_scope.

Section Sz.
Context {ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).

Definition sz_ok (h : option G) : Prop :=
  forall g, h = Some g -> g_mode g = GZ_WRITE -> (g_size g = 0 \/ 8 <= g_size g) /\ 0 <= x_pos (g_x g).

(** A call's result [h] against its input [f]. *)
Definition sz_keep (f h : option G) : Prop := sz_ok f -> sz_ok h.

Lemma sz_ok_none : sz_ok None.
Proof. intros g E. discriminate E. Qed.

Lemma sz_keep_refl : forall f, sz_keep f f.
Proof. intros f H. exact H. Qed.

Lemma sz_keep_trans : forall f h k, sz_keep f h -> sz_keep h k -> sz_keep f k.
Proof. intros f h k H1 H2 H. exact (H2 (H1 H)). Qed.

(** A write call's result: the same mode, the size kept once set, 0 or at least 8 when it was 0, and the position
    not lowered. *)
Lemma sz_keep_of : forall g g' : G, g_mode g' = g_mode g ->
  (g_size g <> 0 -> g_size g' = g_size g) -> (g_size g = 0 -> g_size g' = 0 \/ 8 <= g_size g') ->
  x_pos (g_x g) <= x_pos (g_x g') ->
  sz_keep (Some g) (Some g').
Proof.
  intros g g' Em Hs Hz Hp H g1 E1 Hm. injection E1 as <-. rewrite Em in Hm.
  destruct (H g eq_refl Hm) as (HS & HP). split; [| lia].
  destruct (Z.eq_dec (g_size g) 0) as [E|N]; [exact (Hz E)|].
  rewrite (Hs N). exact HS.
Qed.

(** gz_write's copy path: a buffer of fewer than 8 bytes is shorter than a set size. *)

End Sz.
