(*                copy of               md5                                 , module paths moved (                      ) *)
(* unit-d           , M0 inflate / route (A) phase (b): the bit-buffer and small state primitives of the two models'
   inflate arms (Z/InflateArms against spec/zmodel/InflateArms) commute with the translation. *)

From Stdlib Require Import ZArith List Bool.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.Tr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrAM OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrCk.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateArms OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.
Module ZA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateArms.
Module SA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.
Open Scope Z_scope.
(* the checksum helpers are compared through TrCk's lemmas, never by conversion (which would unfold both crc texts) *)
Local Opaque ZS.icrc32_upd SS.icrc32_upd ZC.crc32_model SC.crc32_model ZC.adler32_model SC.adler32_model.

Local Notation idu := (fun x : unit => x).
Local Notation idz := (fun x : Z => x).

Ltac trw := unfold trW, trIS, trIC, trIR; cbn -[ZI.wrap32 ZI.wrap64 SI.wrap32 SI.wrap64].
(* a leaf obligation: push the translation inside (setter lemmas), drop it at projections, move spec's checksum
   helpers to Z/'s; what is left differs only in convertible helper names *)
Ltac leaf := intros; cbv beta; autorewrite with tr trf; reflexivity.

Lemma tr_PULLBYTE : AMR idu ZA.PULLBYTE SA.PULLBYTE.
Proof.
  intros [s c r]. unfold ZA.PULLBYTE, SA.PULLBYTE. cbn [ZS.w_r ZS.w_c ZS.w_s].
  change (SS.w_r (trW (ZS.mkW s c r))) with (trIR r). change (SS.w_c (trW (ZS.mkW s c r))) with (trIC c).
  change (SS.ir_have (trIR r)) with (ZS.ir_have r).
  destruct (ZS.ir_have r =? 0); reflexivity.
Qed.

Lemma tr_NEEDBITS_k : forall k n, AMR idu (ZA.NEEDBITS_k k n) (SA.NEEDBITS_k k n).
Proof.
  induction k as [|k IH]; intros n; cbn [ZA.NEEDBITS_k SA.NEEDBITS_k].
  - apply AMR_ret. reflexivity.
  - apply (AMR_bind idz). { apply AMR_gr. reflexivity. }
    intros bits. apply AMR_if; [reflexivity| |].
    + apply (AMR_bind idu); [exact tr_PULLBYTE| intros []; apply IH].
    + apply AMR_ret. reflexivity.
Qed.

Lemma tr_NEEDBITS : forall n, AMR idu (ZA.NEEDBITS n) (SA.NEEDBITS n).
Proof. intros n. apply tr_NEEDBITS_k. Qed.

Lemma tr_BITS : forall n, AMR idz (ZA.BITS n) (SA.BITS n).
Proof. intros n. apply AMR_gr. reflexivity. Qed.

Lemma tr_HOLD : AMR idz ZA.HOLD SA.HOLD.
Proof. apply AMR_gr. reflexivity. Qed.

Lemma tr_DROPBITS : forall n, AMR idu (ZA.DROPBITS n) (SA.DROPBITS n).
Proof. intros n. apply AMR_ur. reflexivity. Qed.

Lemma tr_INITBITS : AMR idu ZA.INITBITS SA.INITBITS.
Proof. apply AMR_ur. reflexivity. Qed.

Lemma tr_BYTEBITS : AMR idu ZA.BYTEBITS SA.BYTEBITS.
Proof. apply AMR_ur. reflexivity. Qed.

Lemma tr_set_mode : forall m, AMR idu (ZA.set_mode m) (SA.set_mode m).
Proof. intros m. apply AMR_us. reflexivity. Qed.

Lemma tr_set_msg : forall m, AMR idu (ZA.set_msg m) (SA.set_msg (msgmap m)).
Proof. intros m. apply AMR_uc. reflexivity. Qed.

Lemma tr_go_bad : forall m, AMR idu (ZA.go_bad m) (SA.go_bad (msgmap m)).
Proof. intros m. apply (AMR_bind idu); [apply tr_set_msg| intros []; apply tr_set_mode]. Qed.

Lemma tr_set_adler_check : forall v, AMR idu (ZA.set_adler_check v) (SA.set_adler_check v).
Proof. intros v. apply (AMR_bind idu); [apply AMR_us; reflexivity| intros []; apply AMR_uc; reflexivity]. Qed.

Lemma tr_CRC2 : forall v, AMR idu (ZA.CRC2 v) (SA.CRC2 v).
Proof. intros v. apply AMR_us. leaf. Qed.

Lemma tr_CRC4 : forall v, AMR idu (ZA.CRC4 v) (SA.CRC4 v).
Proof. intros v. apply AMR_us. leaf. Qed.

Lemma tr_crc_input : forall n, AMR idu (ZA.crc_input n) (SA.crc_input n).
Proof. intros n [s c r]. unfold ZA.crc_input, SA.crc_input. cbn [trAR trW ZS.w_r ZS.w_c ZS.w_s SS.w_r SS.w_c SS.w_s]. leaf. Qed.

Lemma tr_fixedtables : forall s, trIS (ZA.fixedtables s) = SA.fixedtables (trIS s).
Proof. reflexivity. Qed.

Lemma tr_hcrc_on : forall s, ZA.hcrc_on s = SA.hcrc_on (trIS s).
Proof. reflexivity. Qed.

Lemma tr_code_at : forall s p i, ZS.code_at s p i = SS.code_at (trIS s) (trCP p) i.
Proof. intros s [o| |] i; reflexivity. Qed.

Lemma tr_DECODE_k : forall k p index need, AMR idz (ZA.DECODE_k k p index need) (SA.DECODE_k k (trCP p) index need).
Proof.
  induction k as [|k IH]; intros p index need; cbn [ZA.DECODE_k SA.DECODE_k].
  - apply (AMR_bind idz); [exact tr_HOLD| intros hold]. apply AMR_gs. intros s. apply tr_code_at.
  - apply (AMR_bind idz); [exact tr_HOLD| intros hold].
    apply (AMR_bind idz); [apply AMR_gr; reflexivity| intros bits].
    apply (AMR_bind idz); [apply AMR_gs; intros s; apply tr_code_at| intros here].
    apply AMR_if; [reflexivity| apply AMR_ret; reflexivity|].
    apply (AMR_bind idu); [exact tr_PULLBYTE| intros []; apply IH].
Qed.
