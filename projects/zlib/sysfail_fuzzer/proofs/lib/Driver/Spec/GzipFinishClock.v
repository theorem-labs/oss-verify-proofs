(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompModelL GzWrite_m GzErrorS StrError GzipFinishModel ZliftBremsS.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation hk := (hooksS ZHooksD.G0).

Local Lemma diagnostic g err txt gh h post :
  0 <= gs_tick gh < 2^31 ->
  GzErrorS.gz_error_h hk g err (Some txt) gh = MRet (h,post) ->
  gs_tick gh <= gs_tick post <= gs_tick gh+1.
Proof.
  intros range run. unfold GzErrorS.gz_error_h,GzErrorS.gz_msg_free_h,sbind in run.
  destruct (gz_msg_freed g) as [b|];
    cbn [sret mbind fst snd gh_free hooksS tramp_free] in run;
    destruct (err =? Z_MEM_ERROR);
    cbn [sret mbind fst snd gh_malloc hooksS tramp_alloc gs_with gs_tick] in run;
    try unfold tramp_alloc in run; cbn [gs_with gs_tick gs_sched32 gs_cfg] in run;
    repeat match type of run with context [if ?x then _ else _] => destruct x end;
    injection run as _ <-; cbn [gs_tick gs_with]; try rewrite ZliftBremsS.m32_small by lia; lia.
Qed.

Lemma inner g gh r h unused post :
  gz_size g<>0 -> gz_direct g=0 -> 0<=gs_tick gh<2^31 ->
  GzipFinishModel.inner g hk gh = MRet ((r,h,unused),post) ->
  gs_tick gh <= gs_tick post <= gs_tick gh+1.
Proof.
  intros size direct range run. unfold GzipFinishModel.inner in run.
  rewrite (GzCompModelL.comp_x_tail (GzipFinishModel.inner_handle g) [] GzWrite_m.ZW_FINISH gh size direct eq_refl) in run.
  unfold GzWrite_m.gz_comp_tail in run. change (GzWrite_m.ZW_FINISH =? GzWrite_m.ZW_NO_FLUSH) with false in run.
  rewrite andb_false_r in run. fold (GzCompModelL.comp_g0 (GzipFinishModel.inner_handle g)) in run.
  set (start := GzCompModelL.comp_g0 (GzipFinishModel.inner_handle g)) in *.
  destruct (GzCompModelL.dloop_mret (GzWrite_m.dfuel start) start [] GzWrite_m.ZW_FINISH 0 gh)
    as ([[co gf] ef] & gh1 & loop & _).
  pose proof (GzCompModelL.dloop_tick _ _ _ _ _ _ _ _ loop) as tick.
  unfold sbind at 1 in run. cbv beta in run. rewrite loop in run. cbn [mbind fst snd] in run.
  destruct co as [|ret|].
  - injection run as _ _ _ <-. lia.
  - change (sbind (GzErrorS.gz_error_h hk (GzCompModelL.comp_wrg GzWrite_m.ZW_FINISH ret (gs_errno gh1) gf)
        GzWrite_m.ZW_ERRNO (Some (StrError.strerror_m (gs_errno gh1))))
        (fun h' => sret (-1,h',ef)) gh1 = MRet ((r,h,unused),post)) in run.
    unfold sbind in run.
    destruct (GzErrorS.gz_error_h hk _ _ _ gh1) as [[handle final]| | |] eqn:effect; try discriminate.
    injection run as _ _ _ <-. rewrite <-tick. eapply diagnostic; [lia|exact effect].
  - unfold sbind in run.
    destruct (GzErrorS.gz_error_h hk _ _ _ gh1) as [[handle final]| | |] eqn:effect; try discriminate.
    injection run as _ _ _ <-. rewrite <-tick. eapply diagnostic; [lia|exact effect].
Qed.
