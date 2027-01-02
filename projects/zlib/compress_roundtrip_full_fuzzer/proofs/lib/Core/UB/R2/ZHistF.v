(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of             (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZHistF — layer 2: the dynamic-header loops (pc-inflate,           ; Z1's S2) *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZSem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZMore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZMono.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZHist.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZHistA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZHistB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZHistC.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma patch_lens : forall s T, is_lens (patch s T) = is_lens s.
Proof. reflexivity. Qed.
Lemma patch_have : forall s T, is_have (patch s T) = is_have s.
Proof. reflexivity. Qed.

(** [usok_tac] for updates that run a loop over the state's lens / have. *)
End RtBudS.
Ltac usok_loop :=
  repeat split; intros; rewrite ?patch_lens, ?patch_have;
  repeat match goal with |- context [match ?x with pair _ _ => _ end] => destruct x end;
  first [reflexivity | match goal with s : inflate_state |- _ => destruct s; reflexivity end].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma LockH_lens_repeat : forall copy len, LockH T3 (lens_repeat copy len).
Proof. intros copy len. unfold lens_repeat. apply LockH_us. usok_loop. Qed.

Lemma LockH_set_lens : forall i v, LockH T3 (set_lens i v).
Proof. intros i v. unfold set_lens. apply LockH_us. usok_tac. Qed.

Lemma LockH_lenlens_while1 : forall k, LockH T3 (lenlens_while1 k).
Proof.
  induction k as [|k IH]; cbn [lenlens_while1]; [apply LockH_ret|].
  lockh; first [apply LockH_set_lens | apply IH].
Qed.

Lemma LockH_lenlens_while2 : forall k, LockH T3 (lenlens_while2 k).
Proof.
  induction k as [|k IH]; cbn [lenlens_while2]; [apply LockH_ret|].
  lockh; first [apply LockH_set_lens | apply IH].
Qed.

Lemma LockH_codelens_body : LockH T3 codelens_body.
Proof. unfold codelens_body. lockh; first [apply LockH_set_lens | apply LockH_lens_repeat]. Qed.

Lemma LockH_codelens_while : forall k, LockH T3 (codelens_while k).
Proof.
  induction k as [|k IH]; cbn [codelens_while]; [apply LockH_ret|].
  lockh; first [apply LockH_codelens_body | apply IH].
Qed.

End RtBudS.
