(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPutArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A46_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU LibRepFullA ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU LibRepA LibLawsStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrErrno.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Export SAU_A44_write_defs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunS GzRunFacts GzWriteRun GzWriteRunPf GzWritePf GzPutcAddr GzWriteGrowth GzWriteGrowthPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSExitA ZliftSExitSoA ZliftSRefileA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmBudLemSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A45_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A44_write_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPutRunPf GzPutRun GzPut_m.
Definition ghchar g cv := fun hk : ZHooksS.gzhooks ZHooksS.zgS => GzPut_m.gzputc_m hk g GzPutArmsS.GZ_ADDR_ANY cv.

Section Lift.
  Context {rc : runConstT}.
  Lemma lift : forall RESV g cv (d:ds44) slot s RNG Q ms,
    (GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g) ->
    GzStateS.gz_u32 (GzStateS.gz_have g) -> GzBoundS.gz_runU (d_steps d - 1) g ->
    dinv d -> ZtInvU.ZT_ERRNO_RANGE d -> SysState.sys_wf (zt_sys (d_t d)) -> h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g) ->
    Permutation (map fst (d_blocks d)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (d_h d)) -> d_alloc_n d + 32 < 2^31 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (ZHooksS.zliftS (amallocD RESV) afreeD ZHooksD.G0 (ghchar g cv) d) s Q ms ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (ZHooksS.zliftS (amallocD RESV) afreeD ZHooksD.G0 (ghchar g cv) d) s
      (fun res s5 R5 ms5 => let '((r,g'),d5) := res in Q res s5 R5 ms5
        /\ ZliftSRefileA.gz_refile_facts d d5 slot g g' 16 /\ GzArmCallSAU.zlift_exitA d d5 /\ psa_so s5 = psa_so s
        /\ d_alloc_n d <= d_alloc_n d5 <= d_alloc_n d + 16 /\ (-2^31<=r<2^31) /\ GzStateS.gz_mode g' = GzStateS.gz_mode g
        /\ GzBoundS.gz_lowU g' /\ GzBoundS.gz_sum g' <= GzBoundS.gz_sum g + GzBoundS.GZ_STEP /\ (GzStateS.gz_mode g<>GzStateS.GZ_WRITE -> g'=g) /\ ZtInvU.ZT_ERRNO_RANGE d5) ms.
  Proof.
    intros RESV g cv d slot s RNG Q ms W HAVE GR DI ER SW HG PERM T ROOM.
    pose proof (di_wf _ DI) as WF. pose proof (vw_alloc_n _ WF) as AN. destruct (di_ids _ DI) as [IDS ND].
    pose proof (write_sum44 d g WF GR) as SUM.
    pose proof (GzPutRunPf.gzputc_run GzCompRunPf.gz_zero_run_fine_pb GzWritePf.gz_write_run_pb GzWriteRunPf.gz_write_lfr g GzPutArmsS.GZ_ADDR_ANY cv W) as RUN.
    pose proof (GzRunFacts.gz_runL_of_runS_lfr _ _ _ _ _ _ RUN (SU_A46_proof.lfr_putc46 _ _ _ _)) as RUNL.
    destruct (RUN (ZHooksS.gs0 d) eq_refl SW) as ([r g'] & gh' & E & _ & _ & _ & TK & NT & _ & _ & _ & RR).
    change (ghchar g cv (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d)=Prog.MRet((r,g'),gh')) in E.
    destruct RR as (_ & NON & RC & _). cbn [fst snd] in RC.
    destruct (GzWriteGrowthPf.gzputc_growth g GzPutArmsS.GZ_ADDR_ANY cv (ZHooksS.gs0 d) gh' r g' W HAVE (proj1 GR) ltac:(unfold GzBoundS.GZ_OFF_MAX;lia) SW E) as (LOW&GROW&MODE).
    change (ZHooksS.gs_tick gh' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.ticks (GzRunS.gz_ntick (ZHooksS.gs_log gh')) (d_alloc_n d)) in TK.
    rewrite write_ticks44 in TK by lia.
    pose proof (ArmBudLemSAU.implMDA_tall_and RNG _ s Q (fun p : ((Z*g44)*ds44)*PStateA => psa_so (snd p)=psa_so s) ms ROOM
      (ZliftSExitSoA.zliftS_keeps psa_so (amallocD RESV) afreeD (ZliftSExitSoA.amallocD_keeps_so RESV) ZliftSExitSoA.afreeD_keeps_so _ ZHooksD.G0 (ghchar g cv) d s)) as H1.
    pose proof (ZliftSExitA.zliftS_exit_errnoF psegsAUS _ _ (amallocD RESV) afreeD RNG _ ZHooksD.G0 (ghchar g cv) d (r,g') gh' s _ ms E H1) as H2.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    - eapply (ZliftSRefileA.zliftS_refile psegsAUS _ _ (amallocD RESV) afreeD RNG _ ZHooksD.G0 (ghchar g cv) snd _ 16 16 d slot g s _ ms RUNL).
      + intros a kept (RW & RN & _). destruct (Z.eq_dec (GzStateS.gz_mode g) GzStateS.GZ_WRITE) as [WM|WM].
        * exact (proj1 (proj2 (RW WM))).
        * destruct (RN WM) as [-> P]. exact P.
      + exact SW.
      + exact HG.
      + exact PERM.
      + exact ND.
      + exact IDS.
      + lia.
      + lia.
      + exact H2.
    - intros [[rv gv] dv] sx Rx msx (((H & SO) & EQ & EX & AL & ERR) & RF). cbn [fst snd] in EQ, EX, AL, RF. injection EQ as -> ->.
      split; [exact H|]. split; [exact RF|]. split; [exact EX|]. split; [exact SO|]. split; [lia|]. split; [destruct RC;lia|].
      split; [exact MODE|]. split; [exact LOW|]. split; [unfold GzBoundS.GZ_STEP;lia|].
      split;[intro NW;destruct (NON NW) as [EQ _];injection EQ;auto|].
      unfold ZtInvU.ZT_ERRNO_RANGE. cbn [snd] in ERR;rewrite ERR.
      exact (GzWrErrno.gzputc_m_errno ZHooksD.G0 g GzPutArmsS.GZ_ADDR_ANY cv (ZHooksS.gs0 d) (r,g') gh' ER E).
  Qed.
End Lift.
