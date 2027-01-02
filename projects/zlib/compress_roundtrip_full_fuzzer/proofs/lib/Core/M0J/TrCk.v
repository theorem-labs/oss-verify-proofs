(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*             copy of            md5                                 , module paths moved (                      ) *)
(* unit-d           , M0 inflate / route (A): the checksum helpers of the two models are equal, by induction (so the
   arm proofs rewrite with them instead of asking conversion to compare the two crc / adler texts). The inflate-side
   adler update is NOT among them: spec/zmodel's iadler32_upd is byte-exact for any check, Z/'s reduces first; they
   agree on canonical checks only (difference 2, handled where the check is updated). *)

From Stdlib Require Import ZArith List Bool FunctionalExtensionality.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.ZChecksum
  ubsan_halts.ZlibSpec.zmodel.ZChecksum.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.Tr.
Open Scope Z_scope.

Lemma tr_xtn : forall n c, ubsan_halts.Z.ZChecksum.xtn n c = ubsan_halts.ZlibSpec.zmodel.ZChecksum.xtn n c.
Proof. induction n as [|n IH]; intros c; [reflexivity| cbn [ubsan_halts.ZlibSpec.zmodel.ZChecksum.xtn
  ubsan_halts.Z.ZChecksum.xtn]; rewrite IH; reflexivity]. Qed.

Lemma tr_crc_step : forall c b, ubsan_halts.Z.ZChecksum.crc_step c b = ubsan_halts.ZlibSpec.zmodel.ZChecksum.crc_step c
  b.
Proof. intros c b. unfold ubsan_halts.ZlibSpec.zmodel.ZChecksum.crc_step, ubsan_halts.Z.ZChecksum.crc_step. apply
  tr_xtn. Qed.

Lemma tr_crc_fold : forall bs c, ubsan_halts.Z.ZChecksum.crc_fold c bs = ubsan_halts.ZlibSpec.zmodel.ZChecksum.crc_fold
  c bs.
Proof.
  unfold ubsan_halts.Z.ZChecksum.crc_fold, ubsan_halts.ZlibSpec.zmodel.ZChecksum.crc_fold. generalize
    ubsan_halts.Z.ZChecksum.crc_step ubsan_halts.ZlibSpec.zmodel.ZChecksum.crc_step tr_crc_step. intros f g H.
  induction bs as [|b bs IH]; intros c; [reflexivity|]. cbn [fold_left]. rewrite H. apply IH.
Qed.

Lemma tr_crc32_model : forall i bs, ubsan_halts.Z.ZChecksum.crc32_model i bs =
  ubsan_halts.ZlibSpec.zmodel.ZChecksum.crc32_model i bs.
Proof. intros i bs. unfold ubsan_halts.ZlibSpec.zmodel.ZChecksum.crc32_model, ubsan_halts.Z.ZChecksum.crc32_model.
  rewrite tr_crc_fold. reflexivity. Qed.

Lemma tr_icrc32_upd : forall c bs, ubsan_halts.Z.InflateState.icrc32_upd c bs =
  ubsan_halts.ZlibSpec.zmodel.InflateState.icrc32_upd c bs.
Proof. intros c bs. unfold ubsan_halts.ZlibSpec.zmodel.InflateState.icrc32_upd, ubsan_halts.Z.InflateState.icrc32_upd.
  rewrite tr_crc32_model. reflexivity. Qed.

Lemma tr_adl : forall bs s1 s2, ubsan_halts.Z.ZChecksum.adl bs s1 s2 = ubsan_halts.ZlibSpec.zmodel.ZChecksum.adl bs s1
  s2.
Proof. induction bs as [|b bs IH]; intros s1 s2; [reflexivity| cbn [ubsan_halts.ZlibSpec.zmodel.ZChecksum.adl
  ubsan_halts.Z.ZChecksum.adl]; apply IH]. Qed.

Lemma tr_adler32_model : forall i bs, ubsan_halts.Z.ZChecksum.adler32_model i bs =
  ubsan_halts.ZlibSpec.zmodel.ZChecksum.adler32_model i bs.
Proof. intros i bs. unfold ubsan_halts.ZlibSpec.zmodel.ZChecksum.adler32_model, ubsan_halts.Z.ZChecksum.adler32_model.
  rewrite tr_adl. reflexivity. Qed.

(* the rewrite database holds FUNCTION equalities only: a closed left side matches its constant syntactically, while an
   applied left side lets rewrite's matching unify Z/'s helper with spec/zmodel's by unfolding both crc texts *)
Lemma tr_icrc32_upd_fun : ubsan_halts.Z.InflateState.icrc32_upd = ubsan_halts.ZlibSpec.zmodel.InflateState.icrc32_upd.
Proof. apply functional_extensionality. intros c. apply functional_extensionality. intros bs. apply tr_icrc32_upd. Qed.

Lemma tr_crc32_model_fun : ubsan_halts.Z.ZChecksum.crc32_model = ubsan_halts.ZlibSpec.zmodel.ZChecksum.crc32_model.
Proof. apply functional_extensionality. intros i. apply functional_extensionality. intros bs. apply tr_crc32_model. Qed.

Lemma tr_adler32_model_fun : ubsan_halts.Z.ZChecksum.adler32_model =
  ubsan_halts.ZlibSpec.zmodel.ZChecksum.adler32_model.
Proof. apply functional_extensionality. intros i. apply functional_extensionality. intros bs. apply tr_adler32_model. Qed.

#[global] Hint Rewrite tr_icrc32_upd_fun tr_crc32_model_fun tr_adler32_model_fun : trf.
