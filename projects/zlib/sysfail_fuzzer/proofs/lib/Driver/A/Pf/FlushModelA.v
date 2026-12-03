(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A49_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzFlushM GzCompRunPf GzSetparamsBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Export SA_A44_write_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzRepsCA LibRepFullA ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA LibRepA LibLawsStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrErrno.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Export SA_A44_write_defs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunS GzRunFacts GzWriteRun GzWriteRunPf GzWritePf GzPutcAddr GzWriteGrowth GzWriteGrowthPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSExitA ZliftSExitSoA ZliftSRefileSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplAKit.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Definition ghflush g fl := fun hk : ZHooksS.gzhooks ZHooksS.zgS => GzFlushM.gzflush_m hk g fl.

Section Lift.
  Context {rc:runConstT}.
  Lemma flush_lift RESV g fl (d:ds44) slot s RNG Q ms :
    (GzStateS.gz_mode g=GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g) -> GzStateS.gz_u32 (GzStateS.gz_have g) ->
    GzBoundS.gz_runU (d_steps d-1) g -> dinv d -> ZtInvU.ZT_ERRNO_RANGE d -> SysState.sys_wf (zt_sys (d_t d)) ->
    h_p (nthN slot (d_h d) h_empty) = Some (DslZlibS.ZO_gz g) -> Permutation (map fst (d_blocks d)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (d_h d)) ->
    d_alloc_n d + 32 < 2^31 ->
    ImplA.implMDA RNG (ZHooksS.zliftS (amallocD RESV) afreeD ZHooksD.G0 (ghflush g fl) d) s Q ms ->
    ImplA.implMDA RNG (ZHooksS.zliftS (amallocD RESV) afreeD ZHooksD.G0 (ghflush g fl) d) s
      (fun res sx Rx mx => let '((r,g'),dx):=res in Q res sx Rx mx
        /\ ZliftSRefileA.gz_refile_facts d dx slot g g' 16 /\ GzArmCallSA.zlift_exitA d dx /\ psa_so sx = psa_so s
        /\ d_alloc_n d <= d_alloc_n dx <= d_alloc_n d+16 /\ GzStateS.gz_mode g'=GzStateS.gz_mode g
        /\ GzBoundS.gz_lowU g' /\ GzBoundS.gz_sum g' <= GzBoundS.gz_sum g+GzBoundS.GZ_STEP
        /\ (GzStateS.gz_mode g<>GzStateS.GZ_WRITE -> g'=g)
        /\ (r=GzWrite_m.ZW_STREAM_ERROR \/ r=GzStateS.gz_err g') /\ ZtInvU.ZT_ERRNO_RANGE dx) ms.
  Proof.
    intros W HAVE GR DI ER SW HG PERM BUD READY.
    pose proof (di_wf _ DI) as WF. pose proof (vw_alloc_n _ WF) as AN. destruct (di_ids _ DI) as [IDS ND].
    pose proof (write_sum44 d g WF GR) as SUM.
    assert (BOUND : GzBoundS.gz_bndU g).
    { split;[exact (proj1 GR)|unfold GzBoundS.GZ_BND;lia]. }
    pose proof (SU_A49_proof.run_flushLK49 GzCompRunPf.gz_comp_run_L_b GzCompRunPf.gz_zero_run_fine_b g fl W HAVE BOUND) as RUN.
    pose proof (GzRunFacts.gz_runS_of_runL _ _ _ _ _ _ RUN) as RUNS.
    destruct (RUNS (ZHooksS.gs0 d) eq_refl SW) as ([r g'] & gh' & E & ES & SYS & EC & TK & NT & REST).
    change (ghflush g fl (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = Prog.MRet ((r,g'),gh')) in E.
    destruct (SU_A49_proof.gzflush_bound49 GzCompRunPf.gz_comp_run_L_b GzCompRunPf.gz_zero_run_fine_b g fl (ZHooksS.gs0 d) gh' r g' HAVE W (proj1 GR) SUM SW E)
      as ((LOW & GROW & MODE) & NON & RC).
    change (ZHooksS.gs_tick gh' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.ticks (GzRunS.gz_ntick (ZHooksS.gs_log gh')) (d_alloc_n d)) in TK.
    rewrite write_ticks44 in TK by lia.
    eapply ImplAKit.implMDA_mono.
    - eapply (ZliftSExitSoA.zliftS_exit_soA RESV RNG _ ZHooksD.G0 (ghflush g fl) d (r,g') gh' s _ ms E).
      eapply (ZliftSExitA.zliftS_exit_errnoA (amallocD RESV) afreeD RNG _ ZHooksD.G0 (ghflush g fl) d (r,g') gh' s _ ms E).
      eapply (ZliftSRefileSA.zliftS_refileSA (amallocD RESV) afreeD RNG _ ZHooksD.G0 (ghflush g fl) snd _ 16 16 d slot g s Q ms RUN).
      + intros a kept H; exact H.
      + exact SW.
      + exact HG.
      + exact PERM.
      + exact ND.
      + exact IDS.
      + lia.
      + lia.
      + exact READY.
    - intros [[rv gv] dv] sx Rx msx (((H & RF) & EQ & EX & AL & ERR) & SO). cbn [fst snd] in EQ, EX, AL, RF. injection EQ as -> ->.
      split;[exact H|]. split;[exact RF|]. split;[exact EX|]. split;[exact SO|]. split;[lia|]. split;[exact MODE|]. split;[exact LOW|].
      split;[unfold GzBoundS.GZ_STEP;lia|]. split;[exact NON|]. split;[exact RC|]. unfold ZtInvU.ZT_ERRNO_RANGE. cbn [snd] in ERR;rewrite ERR.
      exact (GzWrErrno.gzflush_m_errno ZHooksD.G0 g fl (ZHooksS.gs0 d) (r,g') gh' ER E).
  Qed.
End Lift.
