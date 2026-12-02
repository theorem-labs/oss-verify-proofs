(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedUngetc GzipUngetcTail GzUngetcRunS GzErrorRun ZHooksS.
Local Open Scope Z_scope.
Definition direct g := GzipUngetcTail.space g /\ (0<gz_have g -> 0<gz_next g).
Lemma decide_direct g : {direct g}+{~direct g}.
Proof.
  unfold direct,GzipUngetcTail.space.
  destruct (Z.eq_dec (gz_mode g) GZ_READ) as [mode|no];[|right;tauto].
  destruct (Z_lt_dec 0 (gz_size g)) as [size|no];[|right;tauto].
  destruct (Z_le_dec 0 (gz_have g)) as [have|no];[|right;tauto].
  destruct (Z_lt_dec (gz_have g) (2*gz_size g)) as [room|no];[|right;tauto].
  destruct (Z_lt_dec 0 (gz_have g));[destruct (Z_lt_dec 0 (gz_next g))|];[left|right|left];tauto.
Qed.

Lemma after_clear sf f ch g (hk:ZHooksS.gzhooks ZHooksS.zgS) gh :
  gz_skip g=0 -> 0<=ch -> GzipUngetcTail.space g ->
  GzUngetcRunS.ug_after_ac sf f ch g hk gh=Prog.MRet (GzipBufferedUngetc.result ch g,gh).
Proof.
  intros zero positive room. unfold GzUngetcRunS.ug_after_ac,GzUngetcRunS.ug_skp.
  rewrite zero,Z.eqb_refl. apply GzipUngetcTail.outcome;assumption.
Qed.

Lemma cleared_blocks g : incl (gz_blks (gz_error_m g 0 None None)) (gz_blks g).
Proof.
  intros b member. apply (Permutation_in b (Permutation_sym (GzErrorRun.gz_blks_msg g))).
  apply in_or_app;right. exact (Permutation_in b (GzErrorRun.blks_errmsg 0 GzNoMsg g) member).
Qed.
