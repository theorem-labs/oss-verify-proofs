(*             copy of            md5                                 , module paths moved (                      ) *)
(* unit-d           , M0 inflate / route (A): the checksum helpers of the two models are equal, by induction (so the
   arm proofs rewrite with them instead of asking conversion to compare the two crc / adler texts). The inflate-side
   adler update is NOT among them: spec/zmodel's iadler32_upd is byte-exact for any check, Z/'s reduces first; they
   agree on canonical checks only (difference 2, handled where the check is updated). *)

From Stdlib Require Import ZArith List Bool FunctionalExtensionality.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZChecksum OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZChecksum.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.Tr.
Module ZC := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZChecksum.
Module SC := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZChecksum.
Open Scope Z_scope.

Lemma tr_xtn : forall n c, ZC.xtn n c = SC.xtn n c.
Proof. induction n as [|n IH]; intros c; [reflexivity| cbn [SC.xtn ZC.xtn]; rewrite IH; reflexivity]. Qed.

Lemma tr_crc_step : forall c b, ZC.crc_step c b = SC.crc_step c b.
Proof. intros c b. unfold SC.crc_step, ZC.crc_step. apply tr_xtn. Qed.

Lemma tr_crc_fold : forall bs c, ZC.crc_fold c bs = SC.crc_fold c bs.
Proof.
  induction bs as [|b bs IH]; intros c; [reflexivity|].
  unfold SC.crc_fold, ZC.crc_fold in *. cbn [fold_left]. rewrite tr_crc_step. apply IH.
Qed.

Lemma tr_crc32_model : forall i bs, ZC.crc32_model i bs = SC.crc32_model i bs.
Proof. intros i bs. unfold SC.crc32_model, ZC.crc32_model. rewrite tr_crc_fold. reflexivity. Qed.

Lemma tr_icrc32_upd : forall c bs, ZS.icrc32_upd c bs = SS.icrc32_upd c bs.
Proof. intros c bs. unfold SS.icrc32_upd, ZS.icrc32_upd. rewrite tr_crc32_model. reflexivity. Qed.

Lemma tr_adl : forall bs s1 s2, ZC.adl bs s1 s2 = SC.adl bs s1 s2.
Proof. induction bs as [|b bs IH]; intros s1 s2; [reflexivity| cbn [SC.adl ZC.adl]; apply IH]. Qed.

Lemma tr_adler32_model : forall i bs, ZC.adler32_model i bs = SC.adler32_model i bs.
Proof. intros i bs. unfold SC.adler32_model, ZC.adler32_model. rewrite tr_adl. reflexivity. Qed.

(* the rewrite database holds FUNCTION equalities only: a closed left side matches its constant syntactically, while an
   applied left side lets rewrite's matching unify Z/'s helper with spec/zmodel's by unfolding both crc texts *)
Lemma tr_icrc32_upd_fun : ZS.icrc32_upd = SS.icrc32_upd.
Proof. apply functional_extensionality. intros c. apply functional_extensionality. intros bs. apply tr_icrc32_upd. Qed.

Lemma tr_crc32_model_fun : ZC.crc32_model = SC.crc32_model.
Proof. apply functional_extensionality. intros i. apply functional_extensionality. intros bs. apply tr_crc32_model. Qed.

Lemma tr_adler32_model_fun : ZC.adler32_model = SC.adler32_model.
Proof. apply functional_extensionality. intros i. apply functional_extensionality. intros bs. apply tr_adler32_model. Qed.

#[global] Hint Rewrite tr_icrc32_upd_fun tr_crc32_model_fun tr_adler32_model_fun : trf.
