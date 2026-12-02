(* SPDX-License-Identifier: MIT *)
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

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A45_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A44_write_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPutRunPf GzPutRun GzPut_m.
Definition ghitem g bs sz ni := fun hk:ZHooksS.gzhooks ZHooksS.zgS => GzPut_m.gzfwrite_m hk g AddrAS.d_sc_io bs sz ni.
Section Lift.
  Context {rc : runConstT}.
  Lemma items : forall RESV (g : g44) bs sz ni (d : ds44) slot s RNG Q ms,
    0<=sz<2^64 -> 0<=ni<2^64 -> (2^64<=sz*ni \/ sz*ni<=Z.of_nat(length bs)) ->
    0 <= Z.of_nat (length bs) <= 32768 -> Forall (fun b => 0 <= b < 256) bs ->
    (GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g) ->
    GzStateS.gz_u32 (GzStateS.gz_have g) -> GzBoundS.gz_runU (d_steps d - 1) g ->
    dinv d -> ZtInvU.ZT_ERRNO_RANGE d -> SysState.sys_wf (zt_sys (d_t d)) -> h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g) ->
    Permutation (map fst (d_blocks d)) (LibInvD.slots_blks (d_h d)) -> d_alloc_n d + 32 < 2^31 ->
    ImplA.implMDA RNG (ZHooksS.zliftS (amallocD RESV) afreeD ZHooksD.G0 (ghitem g bs sz ni) d) s Q ms ->
    ImplA.implMDA RNG (ZHooksS.zliftS (amallocD RESV) afreeD ZHooksD.G0 (ghitem g bs sz ni) d) s
      (fun res s5 R5 ms5 => let '((r,g'),d5) := res in Q res s5 R5 ms5
        /\ ZliftSRefileA.gz_refile_facts d d5 slot g g' 8 /\ GzArmCallSA.zlift_exitA d d5 /\ psa_so s5 = psa_so s
        /\ d_alloc_n d <= d_alloc_n d5 <= d_alloc_n d + 8 /\ 0<=r<2^64 /\ GzStateS.gz_mode g' = GzStateS.gz_mode g
        /\ GzBoundS.gz_lowU g' /\ GzBoundS.gz_sum g' <= GzBoundS.gz_sum g + GzBoundS.GZ_STEP /\ ZtInvU.ZT_ERRNO_RANGE d5) ms.
  Proof.
    intros RESV g bs sz ni d slot s RNG Q ms SR NR PROD N B W HAVE GR DI ER SW HG PERM T ROOM.
    pose proof (di_wf _ DI) as WF. pose proof (vw_alloc_n _ WF) as AN. destruct (di_ids _ DI) as [IDS ND].
    pose proof (write_sum44 d g WF GR) as SUM.
    assert (SM:sz=0 \/ 2^64<=sz*ni \/ sz*ni<2^31) by (destruct PROD;tauto || lia).
    assert (BUF:0<sz*ni<2^31 -> sz*ni<=GzWrite_m.zlen bs /\ GzWrite_m.byte_list bs).
    { intros I;split;[unfold GzWrite_m.zlen;lia|exact B]. }
    pose proof (GzPutRunPf.gzfwrite_run GzWritePf.gz_write_run_pb GzWriteRunPf.gz_write_lfr g AddrAS.d_sc_io bs sz ni W SR NR SM BUF) as RUN.
    pose proof (GzRunFacts.gz_runL_of_runS_lfr _ _ _ _ _ _ RUN (S_A45_proof.lfr_fwrite45 _ _ _ _ _ _)) as RUNL.
    destruct (RUN (ZHooksS.gs0 d) eq_refl SW) as ([r g'] & gh' & E & _ & _ & _ & TK & NT & _ & _ & _ & RR).
    change (ghitem g bs sz ni (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d)=Prog.MRet((r,g'),gh')) in E.
    assert (RC:0<=r<2^64) by (destruct RR as (_&_&RC&_);cbn in RC;lia).
    assert (INC:GzPutRun.gzfwrite_inc sz ni<=32768).
    { unfold GzPutRun.gzfwrite_inc. destruct (Z.eqb_spec sz 0) as [->|NE];[cbn;lia|].
      destruct (Z.leb_spec GzPut_m.SIZE_T_MOD (sz*ni));cbn;unfold GzPut_m.SIZE_T_MOD in *;lia. }
    destruct (GzWriteGrowthPf.gzfwrite_growth g AddrAS.d_sc_io bs sz ni (ZHooksS.gs0 d) gh' r g' W SR NR SM BUF HAVE (proj1 GR) ltac:(unfold GzBoundS.GZ_OFF_MAX;lia) SW E) as (LOW&GROW&MODE).
    change (ZHooksS.gs_tick gh' = ZLiftFacts.ticks (GzRunS.gz_ntick (ZHooksS.gs_log gh')) (d_alloc_n d)) in TK.
    rewrite write_ticks44 in TK by lia.
    eapply ImplAKit.implMDA_mono.
    - eapply (ZliftSExitSoA.zliftS_exit_soA RESV RNG _ ZHooksD.G0 (ghitem g bs sz ni) d (r,g') gh' s _ ms E).
      eapply (ZliftSExitA.zliftS_exit_errnoA (amallocD RESV) afreeD RNG _ ZHooksD.G0 (ghitem g bs sz ni) d (r,g') gh' s _ ms E).
      eapply (ZliftSRefileSA.zliftS_refileSA (amallocD RESV) afreeD RNG _ ZHooksD.G0 (ghitem g bs sz ni) snd _ 8 8 d slot g s Q ms RUNL).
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
      + exact ROOM.
    - intros [[rv gv] dv] sx Rx msx (((H & RF) & EQ & EX & AL & ERR) & SO). cbn [fst snd] in EQ, EX, AL, RF. injection EQ as -> ->.
      split; [exact H|]. split; [exact RF|]. split; [exact EX|]. split; [exact SO|]. split; [lia|]. split; [exact RC|].
      split; [exact MODE|]. split; [exact LOW|]. split; [unfold GzBoundS.GZ_STEP;lia|].
      unfold ZtInvU.ZT_ERRNO_RANGE. cbn [snd] in ERR;rewrite ERR.
      exact (GzWrErrno.gzfwrite_m_errno ZHooksD.G0 g AddrAS.d_sc_io bs sz ni (ZHooksS.gs0 d) (r,g') gh' ER E).
  Qed.
End Lift.
