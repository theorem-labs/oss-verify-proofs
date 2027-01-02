(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompModelL GzCompRunPf GzErrorS
  GzRunFacts GzWrite_m GzWriteRun GzWriteRunPf StrError SysState.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation hk := (hooksS ZHooksD.G0).
#[local] Abbreviation comp hooks := (GzWrite_m.gz_comp_x hooks (GzErrorS.gz_error_h hooks) StrError.strerror_m).
#[local] Abbreviation tail hooks := (GzWrite_m.gz_comp_tail hooks (GzErrorS.gz_error_h hooks) StrError.strerror_m).

Definition inner_handle g := gz_set_avail_in 0 (gz_set_finish 0 g).
Definition inner g (hooks : gzhooks zgS) := comp hooks (inner_handle g) [] GzWrite_m.ZW_FINISH.
Definition restore g h := gz_set_avail_in (gz_avail_in g) h.
Definition resume g ext flush (result : Z * gzst * list Z) (hooks : gzhooks zgS) :=
  let '(r,h,_) := result in
  if r =? -1 then sret (-1,restore g h,ext) else tail hooks (restore g h) ext flush.

Lemma no_recursion g ext gh :
  gz_size g <> 0 -> gz_direct g = 0 -> gz_finish g <> 0 -> gz_avail_in g = 0 ->
  comp hk g ext GzWrite_m.ZW_FINISH gh = comp hk (gz_set_finish 0 g) ext GzWrite_m.ZW_FINISH gh.
Proof. apply GzCompModelL.comp_x_fin1S. Qed.

Lemma recursive g ext flush gh :
  gz_size g <> 0 -> gz_direct g = 0 -> gz_finish g <> 0 ->
  (gz_avail_in g <> 0 \/ flush <> GzWrite_m.ZW_FINISH) ->
  comp hk g ext flush gh = sbind (inner g hk) (fun result => resume g ext flush result hk) gh.
Proof.
  intros size direct finish recurse. unfold inner.
  unfold sbind. rewrite (GzCompModelL.comp_x_tail (inner_handle g) [] GzWrite_m.ZW_FINISH gh size direct eq_refl).
  apply GzCompModelL.comp_x_finN; try assumption.
  destruct recurse as [input|fl].
  - now rewrite (proj2 (Z.eqb_neq _ _) input).
  - now rewrite (proj2 (Z.eqb_neq _ _) fl), andb_false_r.
Qed.

Lemma inner_failure g ext flush gh h unused post :
  gz_size g <> 0 -> gz_direct g = 0 -> gz_finish g <> 0 ->
  (gz_avail_in g <> 0 \/ flush <> GzWrite_m.ZW_FINISH) ->
  inner g hk gh = MRet ((-1,h,unused),post) ->
  comp hk g ext flush gh = MRet ((-1,restore g h,ext),post).
Proof.
  intros size direct finish recurse run. rewrite (recursive _ _ _ _ size direct finish recurse).
  unfold sbind. rewrite run. reflexivity.
Qed.

Lemma inner_success g ext flush gh r h unused post :
  gz_size g <> 0 -> gz_direct g = 0 -> gz_finish g <> 0 ->
  (gz_avail_in g <> 0 \/ flush <> GzWrite_m.ZW_FINISH) ->
  inner g hk gh = MRet ((r,h,unused),post) -> r <> -1 ->
  comp hk g ext flush gh = tail hk (restore g h) ext flush post.
Proof.
  intros size direct finish recurse run success. rewrite (recursive _ _ _ _ size direct finish recurse).
  unfold sbind. rewrite run. cbn [mbind fst snd resume]. now rewrite (proj2 (Z.eqb_neq _ _) success).
Qed.

Lemma inner_relation g gh r h unused post :
  gz_size g <> 0 -> GzWriteRun.gz_wokwc (inner_handle g) -> SysState.sys_wf (gs_sys gh) ->
  inner g hk gh = MRet ((r,h,unused),post) -> GzCompRunPf.cr (inner_handle g) h.
Proof.
  intros size valid sys run.
  destruct (GzCompModelL.nest_run (inner_handle g) gh valid size eq_refl sys) as
    (r' & h' & unused' & post' & events & actual & _ & _ & _ & _ & _ & fields & _).
  unfold inner in run. rewrite run in actual. injection actual as _ <- _ _.
  exact fields.
Qed.



Lemma restored_input g gh r h unused post :
  gz_size g <> 0 -> GzWriteRun.gz_wokwc (inner_handle g) -> SysState.sys_wf (gs_sys gh) ->
  inner g hk gh = MRet ((r,h,unused),post) ->
  gz_avail_in (restore g h) = gz_avail_in g /\ gz_next_in (restore g h) = gz_next_in g.
Proof.
  intros size valid sys run.
  destruct (inner_relation _ _ _ _ _ _ size valid sys run) as (_ & _ & _ & _ & _ & _ & _ & pointer & _).
  split; [reflexivity | exact (pointer eq_refl)].
Qed.



Lemma inner_success_state g gh r h unused post :
  gz_size g <> 0 -> gz_direct g = 0 -> r <> -1 ->
  inner g hk gh = MRet ((r,h,unused),post) ->
  r = 0 /\ gz_finish h = 0 /\ gz_reset h = 1 /\ gs_tick post = gs_tick gh /\ gs_log post = gs_log gh.
Proof.
  intros size direct success run. unfold inner in run.
  rewrite (GzCompModelL.comp_x_tail (inner_handle g) [] GzWrite_m.ZW_FINISH gh size direct eq_refl) in run.
  unfold GzWrite_m.gz_comp_tail in run.
  change (GzWrite_m.ZW_FINISH =? GzWrite_m.ZW_NO_FLUSH) with false in run.
  rewrite andb_false_r in run. fold (GzCompModelL.comp_g0 (inner_handle g)) in run.
  set (start := GzCompModelL.comp_g0 (inner_handle g)) in *.
  destruct (GzCompModelL.dloop_mret (GzWrite_m.dfuel start) start [] GzWrite_m.ZW_FINISH 0 gh)
    as ([[co gf] ef] & gh1 & loop & log).
  unfold sbind at 1 in run. cbv beta in run. rewrite loop in run. cbn [mbind fst snd] in run.
  destruct co as [|ret|].
  - injection run as <- <- <- <-.
    pose proof (GzCompModelL.dloop_fin _ _ _ _ _ _ _ _ _ _ loop) as finish.
    unfold start in finish. rewrite GzCompModelL.comp_g0_fin in finish.
    repeat split; [exact finish | exact (GzCompModelL.dloop_tick _ _ _ _ _ _ _ _ loop) | exact log].
  - change (sbind (GzErrorS.gz_error_h hk (GzCompModelL.comp_wrg GzWrite_m.ZW_FINISH ret (gs_errno gh1) gf)
        GzWrite_m.ZW_ERRNO (Some (StrError.strerror_m (gs_errno gh1))))
        (fun h' => sret (-1,h',ef)) gh1 = MRet ((r,h,unused),post)) in run.
    exfalso. exact (success (GzCompModelL.err_ret_m1 _ _ _ _ _ _ _ _ _ run)).
  - exfalso. exact (success (GzCompModelL.err_ret_m1 _ _ _ _ _ _ _ _ _ run)).
Qed.

 
Lemma reentry g gh r h unused post ext flush next :
  gz_size g <> 0 -> gz_direct g = 0 -> r <> -1 ->
  GzWriteRun.gz_wokwc (inner_handle g) -> SysState.sys_wf (gs_sys gh) ->
  inner g hk gh = MRet ((r,h,unused),post) ->
  comp hk (restore g h) ext flush next = tail hk (restore g h) ext flush next.
Proof.
  intros size direct success valid sys run.
  destruct (inner_relation _ _ _ _ _ _ size valid sys run) as (_ & same_size & _ & _ & _ & same_direct & _).
  destruct (inner_success_state _ _ _ _ _ _ size direct success run) as (_ & finish & _).
  apply GzCompModelL.comp_x_tail; change (gz_size h <> 0) || change (gz_direct h = 0) || change (gz_finish h = 0).
  - rewrite same_size. exact size.
  - rewrite same_direct. exact direct.
  - exact finish.
Qed.



Lemma resume_log g ext flush result : GzRunFacts.gz_lfr ZHooksD.G0 (resume g ext flush result).
Proof.
  destruct result as [[r h] unused]. unfold resume. destruct (r =? -1).
  - apply GzRunFacts.gz_lfr_ret.
  - apply GzWriteRunPf.lfr_comp_tail.
Qed.

Lemma combined_run g ext flush gh result tick sched cfg sys errno events value post :
  gz_size g <> 0 -> gz_direct g = 0 -> gz_finish g <> 0 ->
  (gz_avail_in g <> 0 \/ flush <> GzWrite_m.ZW_FINISH) ->
  inner g hk gh = MRet (result,mkGS tick sched cfg sys errno events) ->
  resume g ext flush result hk (mkGS tick sched cfg sys errno []) = MRet (value,post) ->
  comp hk g ext flush gh = MRet (value,GzRunFacts.gs_app post events).
Proof.
  intros size direct finish recurse first second. rewrite (recursive _ _ _ _ size direct finish recurse).
  unfold sbind. rewrite first. exact (resume_log g ext flush result _ _ _ second events).
Qed.

Lemma tail_run g ext flush : GzCompModelL.run_ok (fun hooks => tail hooks g ext flush).
Proof.
  unfold GzWrite_m.gz_comp_tail.
  destruct (negb (gz_reset g =? 0) && (gz_avail_in g =? 0) && (flush =? GzWrite_m.ZW_NO_FLUSH)).
  - apply GzCompModelL.run_ok_ret.
  - apply GzCompModelL.run_ok_bind.
    + intros gh. destruct (GzCompModelL.dloop_mret (GzWrite_m.dfuel (GzCompModelL.comp_g0 g))
          (GzCompModelL.comp_g0 g) ext flush 0 gh) as (v & post & run & _).
      destruct (GzCompModelL.dloop_sc _ _ _ _ _ _ _ _ run) as (sched & cfg & _).
      exists v, post. auto.
    + intros [[co h] rest]. destruct co as [|ret|].
      * apply GzCompModelL.run_ok_ret.
      * apply GzCompModelL.run_ok_bind.
        -- intros gh. exists (gs_errno gh), gh. repeat split.
        -- intros errno. apply GzCompModelL.gz_error_ret_run.
      * apply GzCompModelL.gz_error_ret_run.
Qed.

Lemma inner_run g : gz_size g <> 0 -> gz_direct g = 0 -> GzCompModelL.run_ok (inner g).
Proof.
  intros size direct gh. unfold inner.
  rewrite (GzCompModelL.comp_x_tail (inner_handle g) [] GzWrite_m.ZW_FINISH gh size direct eq_refl).
  exact (tail_run _ _ _ gh).
Qed.

Lemma resume_run g ext flush result : GzCompModelL.run_ok (resume g ext flush result).
Proof.
  destruct result as [[r h] unused]. unfold resume. destruct (r =? -1).
  - apply GzCompModelL.run_ok_ret.
  - apply tail_run.
Qed.
