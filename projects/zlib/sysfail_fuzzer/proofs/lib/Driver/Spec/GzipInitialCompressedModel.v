(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia List Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS ZHooksS GzCompFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m GzErrorS GzCompRunNoWf GzWriteRun StrError.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation hk := (hooksS ZHooksD.G0).
Definition initialize g (hooks : gzhooks zgS) := GzWrite_m.gz_init_m hooks (GzErrorS.gz_error_h hooks) g.
Definition compress g flush (hooks : gzhooks zgS) :=
  GzWrite_m.gz_comp_x hooks (GzErrorS.gz_error_h hooks) StrError.strerror_m g [] flush.

Lemma fields g gh h post : gz_direct g = 0 -> initialize g hk gh = MRet ((0,h),post) ->
  gz_direct h = 0 /\ gz_size h = gz_want g /\ gz_avail_in h = gz_avail_in g /\
  gz_next_in h = GpAt 0 /\ gz_finish h = gz_finish g /\ gz_reset h = gz_reset g.
Proof.
  intros direct run. unfold initialize,GzWrite_m.gz_init_m in run. cbv zeta in run.
  sinv run i s1 ri. destruct i as [[bi fi]|]; cbv beta iota zeta in run.
  - rewrite direct in run. cbn [Z.eqb negb] in run.
    sinv run o s2 ro. destruct o as [[bo fo]|]; cbv beta iota zeta in run.
    + sinv run dd s3 rd. destruct dd as [od zr], od as [ds|]; cbv beta iota zeta in run.
      * destruct (zr_rc zr =? Z_OK).
        -- injection run as <- _. repeat split. exact direct.
        -- sinv run u s4 freeout. sinv run v s5 freein. sinv run err s6 report. discriminate.
      * sinv run u s4 freeout. sinv run v s5 freein. sinv run err s6 report. discriminate.
    + sinv run v s3 freein. sinv run err s4 report. discriminate.
  - sinv run err s2 report. discriminate.
Qed.

Lemma sequence g flush gh h post :
  gz_size g = 0 -> gz_size h <> 0 -> initialize g hk gh = MRet ((0,h),post) ->
  compress g flush hk gh = sbind (initialize g hk) (fun value => compress (snd value) flush hk) gh.
Proof.
  intros zero ready first. unfold compress. unfold GzWrite_m.gz_comp_x at 1. rewrite zero, Z.eqb_refl.
  unfold initialize in first |- *. unfold sbind. cbv beta. rewrite first.
  cbn [mbind fst snd]. unfold GzWrite_m.gz_comp_x. rewrite (proj2 (Z.eqb_neq _ _) ready). reflexivity.
Qed.

Lemma runs g flush gh h post :
  GzWriteRun.gz_wokw g -> gz_size g = 0 -> 0 <= flush <= 5 -> initialize g hk gh = MRet ((0,h),post) ->
  gz_size h <> 0 /\ gs_sched32 post = gs_sched32 gh /\ gs_cfg post = gs_cfg gh /\
  forall start, exists value final, compress h flush hk start = MRet (value,final) /\
    gs_sched32 final = gs_sched32 start /\ gs_cfg final = gs_cfg start.
Proof.
  intros well zero allowed first.
  destruct (GzCompRunNoWf.init_runL6_nowf g well zero gh) as
    ([r v] & s & events & actual & _ & sched & cfg & _ & _ & _ & _ & _ & (valid & _) & cases & _).
  unfold initialize in first. rewrite first in actual. injection actual as <- <- <-.
  destruct cases as [[bad _]|[_ ready]]; [discriminate|].
  split; [exact ready|]. split; [exact sched|]. split; [exact cfg|].
  intros start. destruct (GzCompRunNoWf.comp_x_nz_nowf h flush (gz_blks h) valid allowed ready
    (Permutation_refl _) start) as (value & final & log & run & _ & schedule & config & _).
  exists value,final. auto.
Qed.

Lemma ticks g gh h post : GzWriteRun.gz_wokw g -> gz_size g = 0 ->
  0 <= gs_tick gh -> gs_tick gh + 8 < 2^31 -> initialize g hk gh = MRet ((0,h),post) ->
  gs_tick gh <= gs_tick post <= gs_tick gh + 7.
Proof.
  intros well zero nonneg room first.
  destruct (GzCompRunNoWf.init_runL6_nowf g well zero gh) as
    (value & final & events & actual & _ & _ & _ & _ & clock & limit & _).
  unfold initialize in first. rewrite first in actual. injection actual as <- <-.
  rewrite clock. unfold GzRunFacts.gz_tick_end. rewrite ZLiftFacts.ticks_eq by lia. lia.
Qed.
