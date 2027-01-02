(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of                (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.I4bFlush — where the zmodel's trip reads the flush (pc-inflate,           ;        I4b, step 1)

    spec/zmodel's arms read the flush in four places only, all behind [iv_flush_exits]: TYPE's leave at Z_BLOCK /
    Z_TREES, and Z_TREES's leaves after a fixed block's setup, at the end of the code-length tables, and at the end of
    a stored block's header.  So at every flush but those two the trip is the no-flush trip ([dispatch_fl_eq]); the
    leave's two FINISH rules (HarnessFacts.leave_need / leave_tail) are not part of a trip. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateArmsU.
Local Open Scope Z_scope.

Section F.
  Variables (iv : ivariant) (fl : Z).
  Hypothesis HB : (fl =? Z_BLOCK) = false.
  Hypothesis HT : (fl =? Z_TREES) = false.

  Lemma codelens_fl : arm_CODELENS iv fl = arm_CODELENS iv Z_NO_FLUSH.
  Proof. unfold arm_CODELENS. rewrite HT. reflexivity. Qed.

  Lemma lenlens_fl : arm_LENLENS iv fl = arm_LENLENS iv Z_NO_FLUSH.
  Proof. unfold arm_LENLENS. rewrite codelens_fl. reflexivity. Qed.

  Lemma table_fl : arm_TABLE iv fl = arm_TABLE iv Z_NO_FLUSH.
  Proof. unfold arm_TABLE. rewrite lenlens_fl. reflexivity. Qed.

  Lemma stored_fl : arm_STORED iv fl = arm_STORED iv Z_NO_FLUSH.
  Proof. unfold arm_STORED. rewrite HT. reflexivity. Qed.

  Lemma typedo_fl : arm_TYPEDO iv fl = arm_TYPEDO iv Z_NO_FLUSH.
  Proof. unfold arm_TYPEDO. rewrite HT. reflexivity. Qed.

  Lemma type_fl : arm_TYPE iv fl = arm_TYPE iv Z_NO_FLUSH.
  Proof. unfold arm_TYPE. rewrite HB, HT, typedo_fl. reflexivity. Qed.

  Lemma dict_fl : arm_DICT iv fl = arm_DICT iv Z_NO_FLUSH.
  Proof. unfold arm_DICT. rewrite type_fl. reflexivity. Qed.

  Lemma dictid_fl : arm_DICTID iv fl = arm_DICTID iv Z_NO_FLUSH.
  Proof. unfold arm_DICTID. rewrite dict_fl. reflexivity. Qed.

  (** At every flush but Z_BLOCK and Z_TREES (the harness's Z_NO_FLUSH, Z_SYNC_FLUSH and Z_FINISH), one trip is the
      no-flush trip. *)
  Theorem dispatch_fl_eq : forall w, dispatch iv fl w = dispatch iv Z_NO_FLUSH w.
  Proof.
    intros w. unfold dispatch.
    rewrite type_fl, typedo_fl, stored_fl, table_fl, lenlens_fl, codelens_fl, dict_fl, dictid_fl. reflexivity.
  Qed.
End F.

Corollary dispatch_sync : forall iv w, dispatch iv Z_SYNC_FLUSH w = dispatch iv Z_NO_FLUSH w.
Proof. intros iv w. apply dispatch_fl_eq; reflexivity. Qed.

Corollary dispatch_finish : forall iv w, dispatch iv Z_FINISH w = dispatch iv Z_NO_FLUSH w.
Proof. intros iv w. apply dispatch_fl_eq; reflexivity. Qed.
