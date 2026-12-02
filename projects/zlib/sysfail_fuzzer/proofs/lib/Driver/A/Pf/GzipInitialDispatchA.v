(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipInitialTransportA GzipResetStartA GzipCompressedStartA GzipLoopRoundA GzipLoopSourceA GzipFlagStoreA GzipDeflateLandingA GzCompPf2A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzErrorCaseNullSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipInitialCompressedA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzKeepTransA GzPostFoldA GzFpKeepSA GzCallInstFkSA GzRclientInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftTblF.
From Stdlib Require Import Sorting.Permutation.
From stdpp Require base.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzZeroLiftF GzCompRunNoWf GzCompRunPf GzipInitialOwnership LibBlkMapKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzDeflCvSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipInitialCompressedLiftA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipInitialCompressedModel.
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA GzWDepthBindA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA GzCallInstSA GzRepsCA GzRepsCKeepA
  GzStateKeepA GzWriteSA PinnedWriteAtA TrampSysStmt2SA StrErrorStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GlobalShadowA GzVprintfTopLawsA GzipCompEntryA PinnedCompGuardA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Cells Step Mem ZBridge SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompModelL GzStateBlkA LibBlkMapA GzWrite_m ZHooksS GzErrorS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA ZliftSKitA LocPin0SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzCompPfA GzCompPf7A GzipDirectFrameA GzipDirectLiftA GzipPositiveGuardA GzipDirectStartA GzipDirectInputA GzipDirectMemoryA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzipWriteCallsA AciRowsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzipStrerrorCallA GzipErrorDeniedA GzipCompressionReturnA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipRuntimePinA GzipCompressErrorStateA GzipDirectFailureStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzOpenSA AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzipInitializeA GzipInitNativeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzErrNullA Gz_initKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzDpostSeqA GzDpostMonoA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompRunSPf GzipInitialResult.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState.
Module NativeHeap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
Module NativeFrame := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.
Import ListNotations.
Local Open Scope Z_scope.

Section InitialDispatch.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  #[local] Abbreviation base f := (f (GzCallInstSA.gzc_AHEAPA AI) (GzCallInstSA.gzc_apresA AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA
    GzCallInstSA.gzc_errno_preA GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
    GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA ArmStmtSA.atraces_okA
    (fun L => NativeHeap.aresv_ok L resv)).
  #[local] Abbreviation write_spec f := (base f AciLocaleSA.LOCP_SA resv GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).
  #[local] Abbreviation compression f :=
    (write_spec f (GzCallInstSA.gzc_aclientA AI)
      GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA GzStackDepthsSA.FREE_STACK_SA
      GzWDepthBindA.TSWRITE_DEPTH_BA GzStackDepthsSA.GZERROR_STACK_SA GzStackDepthsSA.MEMSET_STACK_SA
      GzWDepthBindA.STRERR_DEPTH_BA GzStackDepthsSA.ERRNO_STACK_SA).
  Local Ltac region := rewrite AInstanceFSA.AI_SA_aci; apply AciRowsSA.covb_ok; vm_compute; reflexivity.
  Local Ltac boundary :=
    first [exact AInstanceFSA.AI_SA_tp16 |exact GlobalShadowA.gs_frame_AI_SA |solve [region] |solve [split; region]
      |solve [lazymatch goal with |- _ <= _ => apply Z.leb_le | |- _ < _ => apply Z.ltb_lt
                                | |- _ = _ => idtac end; reflexivity]
      |exact GzVprintfTopLawsA.gzv_top_locpin_xsysA
      |solve [split; apply Z.leb_le; reflexivity]].

  #[local] Abbreviation depth := (GzWriteSA.GZCOMP_DEPTH_A GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA GzStackDepthsSA.FREE_STACK_SA GzWDepthBindA.TSWRITE_DEPTH_BA GzStackDepthsSA.GZERROR_STACK_SA GzStackDepthsSA.MEMSET_STACK_SA GzWDepthBindA.STRERR_DEPTH_BA GzStackDepthsSA.ERRNO_STACK_SA).
  #[local] Abbreviation entry f := (f (GzCallInstSA.gzc_AHEAPA AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA
    GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA ArmStmtSA.atraces_okA
    (fun L => NativeHeap.aresv_ok L resv) GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA
    GzCallInstSA.gzc_sys_pre_lawA (GzCallInstSA.gzc_aheap_below_lawA AI) (GzCallInstSA.gzc_aheap_fp_lawA AI)
    GzCallInstSA.gzc_rt_shbase_lawA (GzCallInstSA.gzc_aheap_above_imgA AI)).
  #[local] Abbreviation initial_post := (@GzipCompEntryA.gzcm_cpost_chgA rc (GzCallInstSA.gzc_AHEAPA AI) (GzCallInstSA.gzc_apresA AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA
    GzCallInstSA.gzc_sys_fpA GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA ArmStmtSA.atraces_okA
    (fun L => NativeHeap.aresv_ok L resv) ltac:(apply GzCallInstSA.gzc_pre_frameA; boundary)
    GzCallInstSA.gzc_sys_pre_lawA GzCallInstSA.gzc_errno_cell_lawA (GzCallInstSA.gzc_aheap_below_lawA AI) (GzCallInstSA.gzc_apres_stk_lawA AI)).

  #[local] Abbreviation init_depth := (GzWriteSA.GZINIT_DEPTH_A GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA
    GzStackDepthsSA.FREE_STACK_SA GzStackDepthsSA.GZERROR_STACK_SA GzStackDepthsSA.MEMSET_STACK_SA).
  #[local] Abbreviation cpre := (@GzDeflCvSA.cpreA rc (NativeHeap.AHEAP AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA
    GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA
    ArmStmtSA.atraces_okA (fun L => NativeHeap.aresv_ok L resv)).
  #[local] Abbreviation cpost := (@GzDeflCvSA.cpostA rc (NativeHeap.AHEAP AI) (GzCallInstSA.gzc_apresA AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA
    GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
    GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA).
  #[local] Abbreviation finished := (@GzWriteSA.gz_c_post_cA rc (NativeHeap.AHEAP AI) (GzCallInstSA.gzc_apresA AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA
    GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
    GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).

  #[local] Abbreviation handle := (GzWriteSA.gz_whandle_cA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).
  #[local] Abbreviation point := GzipLoopRoundA.checkpoint.
  #[local] Abbreviation source := GzipLoopSourceA.baseline.
  #[local] Abbreviation slots := GzipCompressedStartA.setup_frame.
  #[local] Abbreviation machine := GzipResetStartA.site.
  #[local] Abbreviation lift := (@GzWriteSA.gz_comp_zA rc resv).

  Definition at_flag (pending : bool) (D T : Z) := forall (caller sp gp tp x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      L R LB bs FK lo B p st d g m0 fc0 m fc flush ext ja jb extra
      (link t0 t1 t2 r8 r18 r19 r21 r26 r27 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F,
    gz_size g <> 0 -> gz_direct g = 0 -> (if pending then gz_finish g <> 0 else gz_finish g = 0) ->
    0 <= flush <= 5 -> cpre D T L R m0 st d LB bs FK caller sp tp fc0 lo B ->
    GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA m0 tp -> handle m0 d bs p g ->
    source L R m0 d LB bs FK sp tp p g g ext -> point D sp tp L R LB bs FK lo B m0 st d g p m d g fc ->
    rw_cells psegsAS m (bv_unsigned sp-288) (slots ja jb extra (wa flush) p caller x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA R (lift g ext flush d) st
      (finished D caller sp gp tp x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 L LB bs FK lo B p m0 R g d)
      (machine (if pending then GzCompPf2A.GZC_516 else GzCompPf2A.GZC_608) link (bv_unsigned sp) gp tp t0 t1 t2
        r8 p flush a0 a1 a2 a3 a4 a5 a6 a7 r18 r19 r21 r26 r27 t3 t4 t5 t6 F fc m).

  Definition clear_site := at_flag false.
  Definition pending_site := at_flag true.

  Theorem fresh : clear_site depth 1 -> pending_site depth 1 -> GzipInitialTransportA.local_writer resv.
  Proof.
    intros clear pending caller sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fl
      L R st LB bs FK m d g flush lo B p fc u0 u1 u2 u3 u4 u5 u6 z10 z11 v2 v3 v4 v5 v6 v7 F junk
      flags signed size direct empty cursor strict pre pin img extent saved.
    assert (fl = wa flush) by (rewrite <-signed; symmetry; apply GzErrorCaseNullSA.gea_wz_signedA). subst fl.
    pose proof (GzWriteSA.gz_whandle_whandle_cA _ _ _ _ _ _ _ strict) as original.
    pose proof original as (mode & rep & _ & (((_ & _ & _ & _ & _ & _ & _ & finish & _) & _) & _) & owned).
    destruct (entry (@GzipCompEntryA.gzcm_entryA rc) depth 1 288 L R m st d LB bs FK caller sp tp fc lo B p g ltac:(split; apply Z.leb_le; reflexivity) pre rep owned)
      as (valid & stack & (low & align & high & upper & _) & _ & apart & _ & fp & (pos & _) & floor & _).
    set (SP:=bv_unsigned sp) in *. fold SP in stack,low,high,upper,apart.
    destruct (GzipCompEntryA.gzcm_fieldsA _ _ _ _ _ _ rep) as (_ & _ & _ & _ & block).
    destruct (GzipFlagStoreA.fields _ _ _ _ _ _ rep mode) as [_ bit].
    assert (input : source L R m d LB bs FK sp tp p g g []) by (intros a eq active; lia).
    apply GzErrNullA.implMDA_prefixE.
    eapply (GzCompPf2A.gzc_p484A R _ p (gz_finish g) SP m F fc);
      [exact img|exact extent|exact valid|exact high|exact upper|exact pos|exact block|exact fp|exact apart|exact saved|
       exact bit|clear -finish; lia|].
    intros m1 ja jb moved mono valid1 block1 saved1 bit1.
    assert (stack1 : Frame.stk psegsAS m1 lo SP).
    { pose proof (proj1 (Frame.stk_split psegsAS m lo (SP-288) SP stack ltac:(lia))) as below.
      pose proof (Frame.stk_of_rw_cells psegsAS _ _ _ saved1) as top.
      change (Frame.stk psegsAS m1 (SP-288) (SP-288+288)) in top. replace (SP-288+288) with SP in top by ring.
      eapply Frame.stk_merge; [|exact top|lia].
      eapply Frame.stk_transport_disjoint; [exact below|exact moved|exact mono|]. cbn [Frame.disjoint_from fst snd]. intuition lia. }
    pose proof (GzipCompEntryA.gzcm_chg_of_munchA m m1 288 lo SP ltac:(lia) moved mono) as effect.
    assert (ready : point depth sp tp L R LB bs FK lo B m st d g p m1 d g fc).
    { split; [exact (initial_post depth 1 L R m m1 st d LB bs FK caller sp tp fc lo B _ pre effect valid1 stack1)|].
      split; [eapply GzipDeflateLandingA.stack_only with (sp:=SP) (n:=288);
          [exact (proj1 (proj1 pre))|exact original|lia|exact moved|exact mono]|].
      repeat split; reflexivity. }
    split; intros test b0 b1 b2; apply evtF_done.
    - apply (clear caller sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L R LB bs FK lo B p st d g m fc m1 fc
        flush [] ja jb (@nil byte) (wa GzCompPfA.GZC_112) u0 u1 u2 s0 s2 s3 (wa (-1)) s10 s11 b0 b1 b2 v3 v4 v5 v6 v7 u3 u4 u5 u6 F);
        assumption.
    - apply (pending caller sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L R LB bs FK lo B p st d g m fc m1 fc
        flush [] ja jb (@nil byte) (wa GzCompPfA.GZC_112) u0 u1 u2 s0 s2 s3 (wa (-1)) s10 s11 b0 b1 b2 v3 v4 v5 v6 v7 u3 u4 u5 u6 F);
        assumption.
  Qed.

  Theorem initialized D T L R LB bs FK lo B m st d g p flush ext
      caller sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc :
    clear_site D T -> pending_site D T -> 288 <= D -> gz_size g <> 0 -> gz_direct g = 0 ->
    0 <= flush <= 5 -> cpre D T L R m st d LB bs FK caller sp tp fc lo B ->
    GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA m tp -> handle m d bs p g ->
    source L R m d LB bs FK sp tp p g g ext ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA R (lift g ext flush d) st
      (finished D caller sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB bs FK lo B p m R g d)
      (MS (mkR caller sp gp tp t0 t1 t2 s0 s1 (wa p) (wa flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wa AddrAS.f_gz_comp) fc None m (seg_rom psegsAS)).
  Proof.
    intros clear pending room size direct flags pre pin original input. apply GzErrNullA.implMDA_prefixE.
    eapply evtF_cut; [eapply GzipCompressedStartA.start; eassumption|].
    intros ms (m1 & ja & jb & extra & b0 & b1 & b2 & post & state & saved & _ & _ & ->). apply evtF_done.
    assert (ready : point D sp tp L R LB bs FK lo B m st d g p m1 d g fc).
    { split; [exact post|]. split; [exact state|]. repeat split; reflexivity. }
    unfold GzipCompressedStartA.next_pc. destruct (gz_finish g =? 0) eqn:test.
    - apply Z.eqb_eq in test.
      apply (clear caller sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L R LB bs FK lo B p st d g m fc m1 fc
        flush ext ja jb extra caller t0 t1 t2 s0 s2 s3 s5 s10 s11 b0 b1 b2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F);
        assumption.
    - apply Z.eqb_neq in test.
      apply (pending caller sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L R LB bs FK lo B p st d g m fc m1 fc
        flush ext ja jb extra caller t0 t1 t2 s0 s2 s3 s5 s10 s11 b0 b1 b2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F);
        assumption.
  Qed.
End InitialDispatch.
