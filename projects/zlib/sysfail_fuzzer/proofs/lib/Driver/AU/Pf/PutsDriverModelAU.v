(* SPDX-License-Identifier: MIT *)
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

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require PutsAddress.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A47_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A44_write_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPutRunPf GzPutRun GzPut_m.
Definition model g a bs := fun hk:ZHooksS.gzhooks ZHooksS.zgS => GzPut_m.gzputs_m hk g a bs.
Section Lift.
  Context {rc : runConstT}.
  Lemma facts_from : forall RESV (g : g44) actual a bs (d : ds44) slot s RNG Q ms,
    0 <= Z.of_nat (length bs) <= 32768 -> Forall (fun b => 0 <= b < 256) bs ->
    (GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g) ->
    GzStateS.gz_u32 (GzStateS.gz_have g) -> GzBoundS.gz_runU (d_steps d - 1) g ->
    dinv d -> ZtInvU.ZT_ERRNO_RANGE d -> SysState.sys_wf (zt_sys (d_t d)) -> h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g) ->
    Permutation (map fst (d_blocks d)) (LibInvD.slots_blks (d_h d)) -> d_alloc_n d + 32 < 2^31 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (ZHooksS.zliftS (amallocD RESV) afreeD ZHooksD.G0 (model g actual bs) d) s Q ms ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (ZHooksS.zliftS (amallocD RESV) afreeD ZHooksD.G0 (model g a bs) d) s
      (fun res s5 R5 ms5 => let '((r,g'),d5) := res in Q res s5 R5 ms5
        /\ ZliftSRefileA.gz_refile_facts d d5 slot g g' 8 /\ GzArmCallSAU.zlift_exitA d d5 /\ psa_so s5 = psa_so s
        /\ d_alloc_n d <= d_alloc_n d5 <= d_alloc_n d + 8 /\ GzStateS.gz_s32 r /\ GzStateS.gz_mode g' = GzStateS.gz_mode g
        /\ GzBoundS.gz_lowU g' /\ GzBoundS.gz_sum g' <= GzBoundS.gz_sum g + GzBoundS.GZ_STEP /\ ZtInvU.ZT_ERRNO_RANGE d5) ms.
  Proof.
    intros RESV g actual a bs d slot s RNG Q ms N B W HAVE GR DI ER SW HG PERM T ROOM.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA,model in ROOM.
    rewrite (PutsAddress.lift (amallocD RESV) afreeD ZHooksD.G0 g actual a bs d s) in ROOM.
    pose proof (di_wf _ DI) as WF. pose proof (vw_alloc_n _ WF) as AN. destruct (di_ids _ DI) as [IDS ND].
    pose proof (write_sum44 d g WF GR) as SUM.
    pose proof (GzPutRunPf.gzputs_run GzWritePf.gz_write_run_pb GzWriteRunPf.gz_write_lfr g a bs W B) as RUN.
    pose proof (GzRunFacts.gz_runL_of_runS_lfr _ _ _ _ _ _ RUN (S_A47_proof.lfr_puts47 _ _ _ _)) as RUNL.
    destruct (RUN (ZHooksS.gs0 d) eq_refl SW) as ([r g'] & gh' & E & _ & _ & _ & TK & NT & _ & _ & _ & RR).
    change (model g a bs (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d)=Prog.MRet((r,g'),gh')) in E.
    assert (RC:GzStateS.gz_s32 r).
    { destruct RR as (_ & _ & [RS|RS] & _); cbn in RS; unfold GzStateS.gz_s32,GzWrite_m.zlen in *;lia. }
    assert (INC : GzWriteGrowth.gzwrite_inc (GzWrite_m.zlen bs) <= 32768).
    { unfold GzWriteGrowth.gzwrite_inc,GzWrite_m.zlen.
      rewrite (proj2 (Z.ltb_lt _ _)) by lia. exact (proj2 N). }
    destruct (GzWriteGrowthPf.gzputs_growth g a bs (ZHooksS.gs0 d) gh' r g' W B HAVE (proj1 GR)
      ltac:(unfold GzBoundS.GZ_OFF_MAX;lia) SW E) as (LOW & GROW & MODE).
    change (ZHooksS.gs_tick gh' = ZLiftFacts.ticks (GzRunS.gz_ntick (ZHooksS.gs_log gh')) (d_alloc_n d)) in TK.
    rewrite write_ticks44 in TK by lia.
    pose proof (ArmBudLemSAU.implMDA_tall_and RNG _ s Q (fun p : ((Z*g44)*ds44)*PStateA => psa_so (snd p)=psa_so s) ms ROOM
      (ZliftSExitSoA.zliftS_keeps psa_so (amallocD RESV) afreeD (ZliftSExitSoA.amallocD_keeps_so RESV) ZliftSExitSoA.afreeD_keeps_so _ ZHooksD.G0 (model g a bs) d s)) as H1.
    pose proof (ZliftSExitA.zliftS_exit_errnoF psegsAUS _ _ (amallocD RESV) afreeD RNG _ ZHooksD.G0 (model g a bs) d (r,g') gh' s _ ms E H1) as H2.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    - eapply (ZliftSRefileA.zliftS_refile psegsAUS _ _ (amallocD RESV) afreeD RNG _ ZHooksD.G0 (model g a bs) snd _ 8 8 d slot g s _ ms RUNL).
      + intros result kept (RW & RN & _). destruct (Z.eq_dec (GzStateS.gz_mode g) GzStateS.GZ_WRITE) as [WM|WM].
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
      split; [exact H|]. split; [exact RF|]. split; [exact EX|]. split; [exact SO|]. split; [lia|]. split; [exact RC|].
      split; [exact MODE|]. split; [exact LOW|]. split; [unfold GzBoundS.GZ_STEP;lia|].
      unfold ZtInvU.ZT_ERRNO_RANGE. cbn [snd] in ERR;rewrite ERR.
      exact (GzWrErrno.gzputs_m_errno ZHooksD.G0 g a bs (ZHooksS.gs0 d) (r,g') gh' ER E).
  Qed.
  Definition facts RESV g a := facts_from RESV g a a.
End Lift.
