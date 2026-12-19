(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Schedule Total.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateEnd Require Import Spec.
Import ListNotations.

Definition released s :=
  if Inflate.inflateStateCheck s then []
  else match is_window_blk s with
       | Some w => [w; is_self_blk s]
       | None => [is_self_blk s]
       end.

Definition status s :=
  if Inflate.inflateStateCheck s then Z_STREAM_ERROR else Z_OK.

Definition final s e := mkG (tick e) (mask e) (config e) (rev (map ZF (released s))).

Theorem release s z e :
  evaluates (model (s, z)) e (zret0 z (status s)) (final s e).
Proof.
  unfold evaluates, model, Inflate.inflateEnd_m, status, final, released.
  cbn [fst snd]. destruct (Inflate.inflateStateCheck s), (is_window_blk s); reflexivity.
Qed.

Theorem free_order s e : rev (zg_log (final s e)) = map ZF (released s).
Proof. apply rev_involutive. Qed.

Lemma inflate_end i : completes (InflateEnd.Spec.model i).
Proof.
  destruct i as [s z]. intros e.
  exact (ex_intro _ _ (ex_intro _ _ (conj (release s z e) (conj eq_refl eq_refl)))).
Qed.

Definition implementation := Total.implementation InflateEnd.Spec.model.
Definition common {I} (providers : I -> implementation) i :=
  Total.linked providers i (inflate_end i).
