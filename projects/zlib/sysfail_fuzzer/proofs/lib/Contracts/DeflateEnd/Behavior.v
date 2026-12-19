(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Schedule Total.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateEnd Require Import Spec.
Import ListNotations.

Definition optional (b : option N) : list N :=
  match b with Some id => [id] | None => [] end.

Definition released s :=
  if Deflate.deflateStateCheck s then []
  else optional (ds_pending_buf_blk s) ++ optional (ds_head_blk s) ++
       optional (ds_prev_blk s) ++ optional (ds_window_blk s) ++ [ds_self_blk s].

Definition status s :=
  if Deflate.deflateStateCheck s then Z_STREAM_ERROR
  else if Z.eqb (ds_status s) BUSY_STATE then Z_DATA_ERROR else Z_OK.

Definition final s e := mkG (tick e) (mask e) (config e) (rev (map ZF (released s))).

Theorem release s z e :
  evaluates (model (s, z)) e (zret0 z (status s)) (final s e).
Proof.
  unfold evaluates, model, Deflate.deflateEnd_m, status, final, released.
  cbn [fst snd]. destruct (Deflate.deflateStateCheck s); [reflexivity|].
  unfold Deflate.deflateEnd_core.
  destruct (ds_pending_buf_blk s), (ds_head_blk s), (ds_prev_blk s), (ds_window_blk s); reflexivity.
Qed.

Theorem free_order s e : rev (zg_log (final s e)) = map ZF (released s).
Proof. apply rev_involutive. Qed.

Lemma deflate_end i : completes (DeflateEnd.Spec.model i).
Proof.
  destruct i as [s z]. intros e.
  exact (ex_intro _ _ (ex_intro _ _ (conj (release s z e) (conj eq_refl eq_refl)))).
Qed.

Definition implementation := Total.implementation DeflateEnd.Spec.model.
Definition common {I} (providers : I -> implementation) i :=
  Total.linked providers i (deflate_end i).
