(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF NodesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzipFinishModel GzErrorS GzWrite_m StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftSKitA ZliftTblA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
Import ListNotations.
Local Open Scope Z_scope.

Section FinishLift.
  Context {rc : runConstT} {ptr : Type}.
  Variable dmalloc : Z -> Monad.M PStateA (option ptr).
  Variable dfree : ptr -> Monad.M PStateA unit.
  #[local] Abbreviation DS := (DState.dstate ptr DslZlibS.zt DslZlibS.zobj).
  #[local] Abbreviation result := (Z * gzst * list Z)%type.
  #[local] Abbreviation lift := (zliftS dmalloc dfree ZHooksD.G0).
  #[local] Abbreviation comp hk := (GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m).
  #[local] Abbreviation tail hk := (GzWrite_m.gz_comp_tail hk (GzErrorS.gz_error_h hk) StrError.strerror_m).

  Lemma no_recursion RNG (d : DS) g ext st Q ms :
    gz_size g <> 0 -> gz_direct g = 0 -> gz_finish g <> 0 -> gz_avail_in g = 0 ->
    implMDA RNG (lift (fun hk => comp hk (gz_set_finish 0 g) ext GzWrite_m.ZW_FINISH) d) st Q ms ->
    implMDA RNG (lift (fun hk => comp hk g ext GzWrite_m.ZW_FINISH) d) st Q ms.
  Proof.
    intros size direct finish empty native. eapply ZliftTblA.zliftS_eqrunA; [|exact native].
    symmetry. now apply GzipFinishModel.no_recursion.
  Qed.

  Lemma recursive RNG (d : DS) g ext flush st
      (Q1 Q : result * DS -> PStateA -> footprint -> machine_state -> Prop) ms :
    gz_size g <> 0 -> gz_direct g = 0 -> gz_finish g <> 0 ->
    (gz_avail_in g <> 0 \/ flush <> GzWrite_m.ZW_FINISH) ->
    implMDA RNG (lift (GzipFinishModel.inner g) d) st Q1 ms ->
    (forall r h unused post,
       GzipFinishModel.inner g (hooksS ZHooksD.G0) (gs0 d) = Prog.MRet ((r,h,unused),post) ->
       forall d' st' R next, Q1 ((r,h,unused),d') st' R next ->
       if r =? -1 then evtF psegsAUS R (Q ((-1,GzipFinishModel.restore g h,ext),d') st' R) next
       else implMDA R (lift (fun hk => tail hk (GzipFinishModel.restore g h) ext flush) d') st' Q next) ->
    implMDA RNG (lift (fun hk => comp hk g ext flush) d) st Q ms.
  Proof.
    intros size direct finish recurse native continue.
    eapply ZliftTblA.zliftS_eqrunA with
      (m1:=fun hk => ZIface.sbind (GzipFinishModel.inner g hk) (fun v => GzipFinishModel.resume g ext flush v hk)).
    { symmetry. now apply GzipFinishModel.recursive. }
    destruct (GzipFinishModel.inner_run g size direct (gs0 d)) as
      ([[r h] unused] & [tick sched cfg sys errno events] & first & schedule & config).
    cbn [gs_sched32 gs_cfg gs0] in schedule,config. subst sched cfg.
    destruct (GzipFinishModel.resume_run g ext flush (r,h,unused)
        (mkGS tick (DState.d_sched32 d) (DState.d_cfg d) sys errno [])) as
      (value & [tick' sched' cfg' sys' errno' events'] & second & schedule & config).
    cbn [gs_sched32 gs_cfg] in schedule,config. subst sched' cfg'.
    eapply (ZliftSKitA.zliftS_seqA dmalloc dfree RNG result result ZHooksD.G0
      (GzipFinishModel.inner g) (GzipFinishModel.resume g ext flush) d
      (r,h,unused) tick sys errno events value tick' sys' errno' events' st Q1).
    - exact first.
    - exact (GzipFinishModel.resume_log g ext flush (r,h,unused) _ _ _ second).
    - exact native.
    - intros d' st' R next arrived. specialize (continue r h unused _ first d' st' R next arrived).
      unfold GzipFinishModel.resume. destruct (r =? -1).
      + eapply ZliftSKitA.zliftS_idleA; [reflexivity|exact continue].
      + exact continue.
  Qed.

  Definition observed (d : DS) (st : PStateA) (R : footprint) (post : zgS) (d' : DS) st' R' :=
    gs0 d' = mkGS (gs_tick post) (DState.d_sched32 d) (DState.d_cfg d) (gs_sys post) (gs_errno post) [] /\
    (gs_log post = [] -> d' = ZliftSKitP.zexit post d /\ st' = st /\ R' = R).

  Lemma observe {A} R (d : DS) st (f : gzhooks zgS -> ZIface.SM zgS A) v post P ms :
    f (hooksS ZHooksD.G0) (gs0 d) = Prog.MRet (v,post) ->
    implMDA R (lift f d) st P ms ->
    implMDA R (lift f d) st (fun out s rng next => P out s rng next /\ observed d st R post (snd out) s rng) ms.
  Proof.
    intros run native.
    apply (proj1 (ZliftSKitA.zliftS_unfoldA dmalloc dfree R _ ZHooksD.G0 _ d _ _ st _ ms run)) in native.
    apply (proj2 (ZliftSKitA.zliftS_unfoldA dmalloc dfree R _ ZHooksD.G0 _ d _ _ st _ ms run)).
    destruct (gs_log post) as [|event events] eqn:log.
    - apply ZliftSKitF.implMF_modify_r in native. apply ZliftSKitF.implMF_modify_l.
      eapply evtF_cut; [exact native|]. intros next done. apply evtF_done.
      split; [exact done|]. split; [reflexivity|intros;auto].
    - eapply ZliftSKitF.implMF_bind_contP; [apply ZcLift.replayD_leaves|exact native|].
      intros u d' st' rng next (schedule & config & _) arrived.
      apply ZliftSKitF.implMF_modify_r in arrived. apply ZliftSKitF.implMF_modify_l.
      eapply evtF_cut; [exact arrived|]. intros last done. apply evtF_done.
      split; [exact done|]. split; [|intros impossible; congruence].
      change (mkGS (gs_tick post) (DState.d_sched32 d') (DState.d_cfg d') (gs_sys post) (gs_errno post) [] =
        mkGS (gs_tick post) (DState.d_sched32 d) (DState.d_cfg d) (gs_sys post) (gs_errno post) []).
      now rewrite schedule,config.
  Qed.

  Lemma recursive_state RNG (d : DS) g ext flush st
      (Q1 Q : result * DS -> PStateA -> footprint -> machine_state -> Prop) ms :
    gz_size g <> 0 -> gz_direct g = 0 -> gz_finish g <> 0 ->
    (gz_avail_in g <> 0 \/ flush <> GzWrite_m.ZW_FINISH) ->
    implMDA RNG (lift (GzipFinishModel.inner g) d) st Q1 ms ->
    (forall r h unused post,
       GzipFinishModel.inner g (hooksS ZHooksD.G0) (gs0 d) = Prog.MRet ((r,h,unused),post) ->
       forall d' st' R next, observed d st RNG post d' st' R -> Q1 ((r,h,unused),d') st' R next ->
       if r =? -1 then evtF psegsAUS R (Q ((-1,GzipFinishModel.restore g h,ext),d') st' R) next
       else implMDA R (lift (fun hk => tail hk (GzipFinishModel.restore g h) ext flush) d') st' Q next) ->
    implMDA RNG (lift (fun hk => comp hk g ext flush) d) st Q ms.
  Proof.
    intros size direct finish enters native resume.
    destruct (GzipFinishModel.inner_run g size direct (gs0 d)) as (v & post & run & _).
    eapply recursive; [exact size|exact direct|exact finish|exact enters|eapply observe; [exact run|exact native]|].
    intros r h unused actual actual_run d' s' R' next [reached observation].
    rewrite actual_run in run. injection run as <- <-.
    eapply resume; eassumption.
  Qed.
End FinishLift.
