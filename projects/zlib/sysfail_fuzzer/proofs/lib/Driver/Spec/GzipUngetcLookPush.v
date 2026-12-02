(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedUngetc GzipUngetcTail GzipUngetcStoreModel GzipUngetcRetryModel GzUngetcRunS GzReadM GzBoundS GzGrowS_proof GzipUngetcStoredModel GzReadFuel StrError ZHooksS.
Local Open Scope Z_scope.

Definition ordinary ch h := 0<=ch /\ gz_again h=0 /\ gz_skip h=0 /\ GzipUngetcTail.space h.
Lemma decide ch h : {ordinary ch h}+{~ordinary ch h}.
Proof.
  unfold ordinary. destruct (Z_le_dec 0 ch),(Z.eq_dec (gz_again h) 0),(Z.eq_dec (gz_skip h) 0),
    (GzipUngetcStoreModel.decide h);first [left;tauto|right;tauto].
Qed.
Lemma outcome sf fuel ch h (hk:ZHooksS.gzhooks ZHooksS.zgS) gh :
  ordinary ch h -> GzUngetcRunS.ug_rest sf fuel ch h hk gh=Prog.MRet(GzipBufferedUngetc.result ch h,gh).
Proof.
  intros (positive & clear & zero & room). pose proof room as (_ & allocated & _).
  unfold GzUngetcRunS.ug_rest;rewrite clear,Z.eqb_refl,(proj2 (Z.eqb_neq (gz_size h) 0) ltac:(lia)),Bool.andb_false_r.
  unfold GzUngetcRunS.ug_ac;rewrite clear,Z.eqb_refl.
  change (GzUngetcRunS.ug_after_ac sf fuel ch h hk gh=Prog.MRet(GzipBufferedUngetc.result ch h,gh)).
  apply GzipUngetcRetryModel.after_clear;assumption.
Qed.

Lemma bounded n g h v (hk:ZHooksS.gzhooks ZHooksS.zgS) gh ghx :
  n<=65536 -> GzBoundS.gz_runU (n-1) g -> gz_have g=0 ->
  GzReadM.gz_rhinv g -> GzReadM.gz_rhinv h -> GzipUngetcTail.space h ->
  GzReadFuel.rd_look StrError.strerror_m hk g gh=Prog.MRet((v,h),ghx) -> GzBoundS.gz_bndU h.
Proof.
  intros steps run empty prior current (_ & _ & room) executed.
  destruct (GzGrowS_proof.look_FR _ hk g gh (v,h) ghx executed) as [pos skip];cbn [snd] in pos,skip.
  eapply (GzipUngetcStoredModel.bounded n g h);try eassumption;try lia.
  destruct (proj1 run) as [old_skip old_pos].
  unfold GzBoundS.gz_lowU in *;change (0<=gz_pos g+gz_have g) in old_pos.
  split;lia.
Qed.
