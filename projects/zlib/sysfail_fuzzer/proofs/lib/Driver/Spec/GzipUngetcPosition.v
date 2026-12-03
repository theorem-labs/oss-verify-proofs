(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzipBufferedUngetc GzipUngetcNoRoom.
Local Open Scope Z_scope.

Lemma cases ch g : GzipUngetcNoRoom.positioned g -> GzReadM.gz_rhinv g ->
  GzipBufferedUngetc.initialized g \/ GzipUngetcNoRoom.unchanged ch g \/
    (0<=ch /\ gz_have g=2*gz_size g /\ (gz_err g=0 \/ gz_err g=(-5))).
Proof.
  intros (mode & again & skip & size & bypass) (_ & _ & _ & count & extent & _).
  destruct (Z_lt_dec ch 0) as [negative|positive];[right;left;now left|].
  apply Z.nlt_ge in positive.
  destruct (Z.eq_dec (gz_have g) (2*gz_size g)) as [full|space].
  - right. destruct (Z.eq_dec (gz_err g) 0) as [zero|not_zero].
    + right;exact (conj positive (conj full (or_introl zero))).
    + destruct (Z.eq_dec (gz_err g) (-5)) as [buffer|serious].
      * right;exact (conj positive (conj full (or_intror buffer))).
      * left;right;exact (conj full (conj not_zero serious)).
  - left. assert (bounded:gz_have g<2*gz_size g).
    { destruct (Z_lt_dec 0 (gz_have g)) as [present|empty];[specialize (extent present)|];lia. }
    exact (conj mode (conj again (conj skip (conj size (conj (conj count bounded) bypass))))).
Qed.

Lemma decide g : GzipUngetcNoRoom.positioned g \/ ~GzipUngetcNoRoom.positioned g.
Proof.
  unfold GzipUngetcNoRoom.positioned.
  destruct (Z.eq_dec (gz_mode g) GZ_READ), (Z.eq_dec (gz_again g) 0), (Z.eq_dec (gz_skip g) 0),
    (Z_lt_dec 0 (gz_size g)), (Z.eq_dec (gz_how g) LOOK), (Z_lt_dec 0 (gz_have g));tauto.
Qed.
