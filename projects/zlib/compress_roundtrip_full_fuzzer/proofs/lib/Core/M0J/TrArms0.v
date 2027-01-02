(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                copy of               md5                                 , module paths moved (                      ) *)
(* unit-d           , M0 inflate / route (A) phase (b): the bit-buffer and small state primitives of the two models'
   inflate arms (Z/InflateArms against spec/zmodel/InflateArms) commute with the translation. *)

From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.Tr Core.M0J.TrAM Core.M0J.TrCk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.InflateArms
  ubsan_halts.ZlibSpec.zmodel.InflateArms.
Open Scope Z_scope.
(* the checksum helpers are compared through TrCk's lemmas, never by conversion (which would unfold both crc texts) *)
Local Opaque ubsan_halts.Z.InflateState.icrc32_upd ubsan_halts.ZlibSpec.zmodel.InflateState.icrc32_upd
  ubsan_halts.Z.ZChecksum.crc32_model ubsan_halts.ZlibSpec.zmodel.ZChecksum.crc32_model
  ubsan_halts.Z.ZChecksum.adler32_model ubsan_halts.ZlibSpec.zmodel.ZChecksum.adler32_model.

Local Notation idu := (fun x : unit => x).
Local Notation idz := (fun x : Z => x).

Ltac trw := unfold trW, trIS, trIC, trIR; cbn -[ubsan_halts.Z.ZIface.wrap32 ubsan_halts.Z.ZIface.wrap64
  ubsan_halts.ZlibSpec.zmodel.ZIface.wrap32 ubsan_halts.ZlibSpec.zmodel.ZIface.wrap64].
(* a leaf obligation: push the translation inside (setter lemmas), drop it at projections, move spec's checksum
   helpers to Z/'s; what is left differs only in convertible helper names *)
Ltac leaf := intros; cbv beta; autorewrite with tr trf; reflexivity.

Lemma tr_PULLBYTE : AMR idu ubsan_halts.Z.InflateArms.PULLBYTE ubsan_halts.ZlibSpec.zmodel.InflateArms.PULLBYTE.
Proof.
  intros [s c r]. unfold ubsan_halts.Z.InflateArms.PULLBYTE, ubsan_halts.ZlibSpec.zmodel.InflateArms.PULLBYTE. cbn
    [ubsan_halts.Z.InflateState.w_r ubsan_halts.Z.InflateState.w_c ubsan_halts.Z.InflateState.w_s].
  change (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r (trW (ubsan_halts.Z.InflateState.mkW s c r))) with (trIR r).
    change (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c (trW (ubsan_halts.Z.InflateState.mkW s c r))) with (trIC c).
  change (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_have (trIR r)) with (ubsan_halts.Z.InflateState.ir_have r).
  destruct (ubsan_halts.Z.InflateState.ir_have r =? 0); reflexivity.
Qed.

Lemma tr_NEEDBITS_k : forall k n, AMR idu (ubsan_halts.Z.InflateArms.NEEDBITS_k k n)
  (ubsan_halts.ZlibSpec.zmodel.InflateArms.NEEDBITS_k k n).
Proof.
  induction k as [|k IH]; intros n; cbn [ubsan_halts.Z.InflateArms.NEEDBITS_k
    ubsan_halts.ZlibSpec.zmodel.InflateArms.NEEDBITS_k].
  - apply AMR_ret. reflexivity.
  - apply (AMR_bind idz). { apply AMR_gr. reflexivity. }
    intros bits. apply AMR_if; [reflexivity| |].
    + apply (AMR_bind idu); [exact tr_PULLBYTE| intros []; apply IH].
    + apply AMR_ret. reflexivity.
Qed.

Lemma tr_NEEDBITS : forall n, AMR idu (ubsan_halts.Z.InflateArms.NEEDBITS n)
  (ubsan_halts.ZlibSpec.zmodel.InflateArms.NEEDBITS n).
Proof. intros n. apply tr_NEEDBITS_k. Qed.

Lemma tr_BITS : forall n, AMR idz (ubsan_halts.Z.InflateArms.BITS n) (ubsan_halts.ZlibSpec.zmodel.InflateArms.BITS n).
Proof. intros n. apply AMR_gr. reflexivity. Qed.

Lemma tr_HOLD : AMR idz ubsan_halts.Z.InflateArms.HOLD ubsan_halts.ZlibSpec.zmodel.InflateArms.HOLD.
Proof. apply AMR_gr. reflexivity. Qed.

Lemma tr_DROPBITS : forall n, AMR idu (ubsan_halts.Z.InflateArms.DROPBITS n)
  (ubsan_halts.ZlibSpec.zmodel.InflateArms.DROPBITS n).
Proof. intros n. apply AMR_ur. reflexivity. Qed.

Lemma tr_INITBITS : AMR idu ubsan_halts.Z.InflateArms.INITBITS ubsan_halts.ZlibSpec.zmodel.InflateArms.INITBITS.
Proof. apply AMR_ur. reflexivity. Qed.

Lemma tr_BYTEBITS : AMR idu ubsan_halts.Z.InflateArms.BYTEBITS ubsan_halts.ZlibSpec.zmodel.InflateArms.BYTEBITS.
Proof. apply AMR_ur. reflexivity. Qed.

Lemma tr_set_mode : forall m, AMR idu (ubsan_halts.Z.InflateArms.set_mode m)
  (ubsan_halts.ZlibSpec.zmodel.InflateArms.set_mode m).
Proof. intros m. apply AMR_us. reflexivity. Qed.

Lemma tr_set_msg : forall m, AMR idu (ubsan_halts.Z.InflateArms.set_msg m)
  (ubsan_halts.ZlibSpec.zmodel.InflateArms.set_msg (msgmap m)).
Proof. intros m. apply AMR_uc. reflexivity. Qed.

Lemma tr_go_bad : forall m, AMR idu (ubsan_halts.Z.InflateArms.go_bad m) (ubsan_halts.ZlibSpec.zmodel.InflateArms.go_bad
  (msgmap m)).
Proof. intros m. apply (AMR_bind idu); [apply tr_set_msg| intros []; apply tr_set_mode]. Qed.

Lemma tr_set_adler_check : forall v, AMR idu (ubsan_halts.Z.InflateArms.set_adler_check v)
  (ubsan_halts.ZlibSpec.zmodel.InflateArms.set_adler_check v).
Proof. intros v. apply (AMR_bind idu); [apply AMR_us; reflexivity| intros []; apply AMR_uc; reflexivity]. Qed.

Lemma tr_CRC2 : forall v, AMR idu (ubsan_halts.Z.InflateArms.CRC2 v) (ubsan_halts.ZlibSpec.zmodel.InflateArms.CRC2 v).
Proof. intros v. apply AMR_us. leaf. Qed.

Lemma tr_CRC4 : forall v, AMR idu (ubsan_halts.Z.InflateArms.CRC4 v) (ubsan_halts.ZlibSpec.zmodel.InflateArms.CRC4 v).
Proof. intros v. apply AMR_us. leaf. Qed.

Lemma tr_crc_input : forall n, AMR idu (ubsan_halts.Z.InflateArms.crc_input n)
  (ubsan_halts.ZlibSpec.zmodel.InflateArms.crc_input n).
Proof. intros n [s c r]. unfold ubsan_halts.Z.InflateArms.crc_input, ubsan_halts.ZlibSpec.zmodel.InflateArms.crc_input.
  cbn [trAR trW ubsan_halts.Z.InflateState.w_r ubsan_halts.Z.InflateState.w_c ubsan_halts.Z.InflateState.w_s
  ubsan_halts.ZlibSpec.zmodel.InflateState.w_r ubsan_halts.ZlibSpec.zmodel.InflateState.w_c
  ubsan_halts.ZlibSpec.zmodel.InflateState.w_s]. leaf. Qed.

Lemma tr_fixedtables : forall s, trIS (ubsan_halts.Z.InflateArms.fixedtables s) =
  ubsan_halts.ZlibSpec.zmodel.InflateArms.fixedtables (trIS s).
Proof. reflexivity. Qed.

Lemma tr_hcrc_on : forall s, ubsan_halts.Z.InflateArms.hcrc_on s = ubsan_halts.ZlibSpec.zmodel.InflateArms.hcrc_on (trIS
  s).
Proof. reflexivity. Qed.

Lemma tr_code_at : forall s p i, ubsan_halts.Z.InflateState.code_at s p i =
  ubsan_halts.ZlibSpec.zmodel.InflateState.code_at (trIS s) (trCP p) i.
Proof. intros s [o| |] i; reflexivity. Qed.

Lemma tr_DECODE_k : forall k p index need, AMR idz (ubsan_halts.Z.InflateArms.DECODE_k k p index need)
  (ubsan_halts.ZlibSpec.zmodel.InflateArms.DECODE_k k (trCP p) index need).
Proof.
  induction k as [|k IH]; intros p index need; cbn [ubsan_halts.Z.InflateArms.DECODE_k
    ubsan_halts.ZlibSpec.zmodel.InflateArms.DECODE_k].
  - apply (AMR_bind idz); [exact tr_HOLD| intros hold]. apply AMR_gs. intros s. apply tr_code_at.
  - apply (AMR_bind idz); [exact tr_HOLD| intros hold].
    apply (AMR_bind idz); [apply AMR_gr; reflexivity| intros bits].
    apply (AMR_bind idz); [apply AMR_gs; intros s; apply tr_code_at| intros here].
    apply AMR_if; [reflexivity| apply AMR_ret; reflexivity|].
    apply (AMR_bind idu); [exact tr_PULLBYTE| intros []; apply IH].
Qed.
