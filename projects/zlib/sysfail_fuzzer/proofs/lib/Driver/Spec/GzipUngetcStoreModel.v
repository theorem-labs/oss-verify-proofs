(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzipUngetcTail.
Local Open Scope Z_scope.

Lemma decide g : {GzipUngetcTail.space g}+{~GzipUngetcTail.space g}.
Proof.
  unfold GzipUngetcTail.space.
  destruct (Z.eq_dec (gz_mode g) GZ_READ), (Z_lt_dec 0 (gz_size g)),
    (Z_le_dec 0 (gz_have g)), (Z_lt_dec (gz_have g) (2*gz_size g));first [left;tauto|right;tauto].
Qed.
Lemma position g : GzReadM.gz_rhinv g ->
  (0<gz_have g -> 0<gz_next g) \/ (0<gz_have g /\ gz_next g=0).
Proof.
  intros read. destruct (Z_lt_dec 0 (gz_have g)) as [used|empty];[|left;lia].
  destruct read as (_ & _ & _ & _ & extent & _). pose proof (proj1 (extent used)) as cursor.
  destruct (Z.eq_dec (gz_next g) 0);[right|left];lia.
Qed.
