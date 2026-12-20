(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF NodesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzipInitialCompressedModel GzWriteRun GzWriteRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftSKitA ZliftTblA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
Import ListNotations.
Local Open Scope Z_scope.

Section Lift.
  Context {rc : runConstT} {ptr : Type}.
  Variable dmalloc : Z -> Monad.M PStateA (option ptr).
  Variable dfree : ptr -> Monad.M PStateA unit.
  #[local] Abbreviation DS := (DState.dstate ptr DslZlibS.zt DslZlibS.zobj).
  #[local] Abbreviation lift := (zliftS dmalloc dfree ZHooksD.G0).
  #[local] Abbreviation hk := (hooksS ZHooksD.G0).

  Lemma enter R (d : DS) g h flush post st
      (init_post : (Z * gzst) * DS -> PStateA -> footprint -> machine_state -> Prop) Q ms :
    GzWriteRun.gz_wokw g -> gz_size g = 0 -> 0 <= flush <= 5 ->
    GzipInitialCompressedModel.initialize g hk (gs0 d) = Prog.MRet ((0,h),post) ->
    implMDA R (lift (GzipInitialCompressedModel.initialize g) d) st init_post ms ->
    (forall d' st' R' next,
      gs0 d' = mkGS (gs_tick post) (DState.d_sched32 d) (DState.d_cfg d) (gs_sys post) (gs_errno post) [] ->
      init_post ((0,h),d') st' R' next ->
      implMDA R' (lift (GzipInitialCompressedModel.compress h flush) d') st' Q next) ->
    implMDA R (lift (GzipInitialCompressedModel.compress g flush) d) st Q ms.
  Proof.
    intros well zero allowed first native continue.
    destruct (GzipInitialCompressedModel.runs _ _ _ _ _ well zero allowed first) as (ready & sched & cfg & run).
    destruct post as [tick sched' cfg' sys errno events]. cbn [gs_sched32 gs_cfg gs0] in sched,cfg. subst sched' cfg'.
    set (empty := mkGS tick (DState.d_sched32 d) (DState.d_cfg d) sys errno []).
    destruct (run empty) as (v & [tick' sched' cfg' sys' errno' events'] & second & sched & cfg).
    cbn [gs_sched32 gs_cfg] in sched,cfg. subst sched' cfg'.
    eapply ZliftTblA.zliftS_eqrunA with (m1:=fun hooks => ZIface.sbind (GzipInitialCompressedModel.initialize g hooks)
      (fun v => GzipInitialCompressedModel.compress (snd v) flush hooks)).
    { symmetry. now apply GzipInitialCompressedModel.sequence with (h:=h) (post:=mkGS tick (DState.d_sched32 d) (DState.d_cfg d) sys errno events). }
    set (observed := fun v st' R' next => init_post v st' R' next /\ gs0 (snd v) = empty).
    eapply (ZliftSKitA.zliftS_seqA dmalloc dfree R _ _ ZHooksD.G0 (GzipInitialCompressedModel.initialize g)
      (fun v => GzipInitialCompressedModel.compress (snd v) flush) d (0,h) tick sys errno events
      v tick' sys' errno' events' st observed).
    - exact first.
    - exact (GzWriteRunPf.lfr_comp_x ZHooksD.G0 h [] flush _ _ _ second).
    - apply (proj1 (ZliftSKitA.zliftS_unfoldA dmalloc dfree R _ ZHooksD.G0 _ d _ _ st _ ms first)) in native.
      apply (proj2 (ZliftSKitA.zliftS_unfoldA dmalloc dfree R _ ZHooksD.G0 _ d _ _ st _ ms first)).
      eapply ZliftSKitF.implMF_bind_contP; [apply ZcLift.replayD_leaves|exact native|].
      intros u d' st' rng next (schedule & config & _) arrived.
      apply ZliftSKitF.implMF_modify_r in arrived. apply ZliftSKitF.implMF_modify_l.
      eapply evtF_cut; [exact arrived|]. intros last done. apply evtF_done.
      split; [exact done|]. change (mkGS tick (DState.d_sched32 d') (DState.d_cfg d') sys errno [] = empty).
      now rewrite schedule,config.
    - intros d' st' rng next [arrived fields]. exact (continue _ _ _ _ fields arrived).
  Qed.
End Lift.
