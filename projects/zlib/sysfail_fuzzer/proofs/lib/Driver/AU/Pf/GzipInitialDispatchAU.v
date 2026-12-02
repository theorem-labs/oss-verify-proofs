(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipInitialTransportAU GzipResetStartAU GzipCompressedStartAU GzipLoopRoundAU GzipLoopSourceAU GzipFlagStoreAU GzipDeflateLandingAU GzCompPf2AU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzErrorCaseNullSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipInitialCompressedAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzKeepTransAU GzPostFoldAU GzFpKeepSAU GzCallInstFkSAU GzRclientInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftTblF.
From Stdlib Require Import Sorting.Permutation.
From stdpp Require base.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzZeroLiftF GzCompRunNoWf GzCompRunPf GzipInitialOwnership LibBlkMapKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDeflCvSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipInitialCompressedLiftAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipInitialCompressedModel.
 
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU GzCallInstSAU GzRepsCAU GzRepsCKeepAU
  GzLeafKeepAU GzWriteSAU GzWriteAtSAU TrampSysStmt2SAU StrErrorStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AInstanceIshzSAU AMalloc_iface AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GlobalShadowAU GzLocpinXsysTopAU GzipCompEntryAU GzipCompGuardAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg ShadowA GzCallInstRtSAU F_tramp_sys_write.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipCombinedLoopAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GlobShzTopSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt SysCellsP.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Cells Step Mem ZBridge SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompModelL GzStateBlkA LibBlkMapA GzWrite_m ZHooksS GzErrorS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU ZliftSKitA LocPin0SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzCompPfAU GzCompPf5AU GzipDirectFrameAU GzipDirectLiftAU
  GzipPositiveGuardAU GzipDirectStartAU GzipDirectInputAU GzipDirectMemoryAU GzipCombinedWritesAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzipStrerrorCallAU GzipErrorDeniedAU GzipCompressionReturnAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipRuntimePinAU GzipCompressErrorStateAU GzipDirectFailureStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzOpenSAU AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzipDirectErrorCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzipInitializeAU GzipInitNativeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzErrNullAU Gz_initKitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDpostSeqAU GzDpostMonoAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompRunSPf GzipInitialResult.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState.
Module NativeHeap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module NativeFrame := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Import ListNotations.
Local Open Scope Z_scope.

Section InitialDispatch.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation base f := (f (GzCallInstSAU.gzc_AHEAPA AI) (GzCallInstSAU.gzc_apresA AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA
    GzCallInstSAU.gzc_errno_preA GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
    GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA ArmStmtSAU.atraces_okA
    (fun L => NativeHeap.aresv_ok L resv)).
  #[local] Abbreviation write_spec f := (base f AciLocaleSAU.LOCP_SAU resv GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
  #[local] Abbreviation bind_depth f := (f GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA GzStackDepthsSA.FREE_STACK_SA
      TrampSysStmt2SAU.WRITE_DEPTH_A GzStackDepthsSA.GZERROR_STACK_SA GzStackDepthsSA.MEMSET_STACK_SA
      StrErrorStmtSAU.STRERROR_DEPTH_AU GzStackDepthsSA.ERRNO_STACK_SA).
  #[local] Abbreviation compression f := (write_spec f (GzCallInstSAU.gzc_aclientA AI) (bind_depth GzWriteSAU.GZCOMP_DEPTH_AU)).
  Local Ltac region := rewrite AInstanceFSAU.AI_SA_aci; apply GlobalShadowAU.covb_ok; vm_compute; reflexivity.
  Local Ltac boundary :=
    first [exact AInstanceIshzSAU.AI_SA_free_ishz |exact GlobalShadowAU.gs_frame_AI_SA |solve [region] |solve [split; region]
      |solve [lazymatch goal with |- _ <= _ => apply Z.leb_le | |- _ < _ => apply Z.ltb_lt
                                | |- _ = _ => idtac end; reflexivity]
      |exact GzLocpinXsysTopAU.gzv_top_locpin_xsysAU
      |solve [split; apply Z.leb_le; reflexivity]].
  #[local] Abbreviation depth := (bind_depth GzWriteSAU.GZCOMP_DEPTH_AU).
  #[local] Abbreviation entry f := (f (GzCallInstSAU.gzc_AHEAPA AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA
    GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA ArmStmtSAU.atraces_okA
    (fun L => NativeHeap.aresv_ok L resv) GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA
    GzCallInstSAU.gzc_sys_pre_lawA (GzCallInstSAU.gzc_aheap_below_lawA AI) (GzCallInstSAU.gzc_aheap_fp_lawA AI)
    GzCallInstSAU.gzc_rt_shbase_lawA (GzCallInstSAU.gzc_aheap_above_imgA AI)).
  #[local] Abbreviation initial_post := (@GzipCompEntryAU.gzcm_cpost_chgAU rc (GzCallInstSAU.gzc_AHEAPA AI) (GzCallInstSAU.gzc_apresA AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA
    GzCallInstSAU.gzc_sys_fpA GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA ArmStmtSAU.atraces_okA
    (fun L => NativeHeap.aresv_ok L resv) ltac:(apply GzCallInstSAU.gzc_pre_frameA; boundary)
    GzCallInstSAU.gzc_sys_pre_lawA GzCallInstSAU.gzc_errno_cell_lawA (GzCallInstSAU.gzc_aheap_below_lawA AI) (GzCallInstSAU.gzc_apres_stk_lawA AI)).

  #[local] Abbreviation init_depth := (GzWriteSAU.GZINIT_DEPTH_AU GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA
    GzStackDepthsSA.FREE_STACK_SA GzStackDepthsSA.GZERROR_STACK_SA GzStackDepthsSA.MEMSET_STACK_SA).
  #[local] Abbreviation cpre := (@GzDeflCvSAU.cpreA rc (NativeHeap.AHEAP AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA
    GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA
    ArmStmtSAU.atraces_okA (fun L => NativeHeap.aresv_ok L resv)).
  #[local] Abbreviation cpost := (@GzDeflCvSAU.cpostA rc (NativeHeap.AHEAP AI) (GzCallInstSAU.gzc_apresA AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA
    GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
    GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA).
  #[local] Abbreviation finished := (@GzWriteSAU.gz_c_post_cAU rc (NativeHeap.AHEAP AI) (GzCallInstSAU.gzc_apresA AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA
    GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
    GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).

  #[local] Abbreviation handle := (GzWriteSAU.gz_whandle_cAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
  #[local] Abbreviation point := GzipLoopRoundAU.checkpoint.
  #[local] Abbreviation source := GzipLoopSourceAU.baseline.
  #[local] Abbreviation slots := GzipCompressedStartAU.setup_frame.
  #[local] Abbreviation machine := GzipResetStartAU.site.
  #[local] Abbreviation lift := (@GzWriteSAU.gz_comp_zAU rc resv).

  Definition at_flag (pending : bool) (D T : Z) := forall (caller sp gp tp x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      L R LB bs FK lo B p st d g m0 fc0 m fc flush ext ja jb extra
      (link t0 t1 t2 r8 r18 r19 r21 r26 r27 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F,
    gz_size g <> 0 -> gz_direct g = 0 -> (if pending then gz_finish g <> 0 else gz_finish g = 0) ->
    0 <= flush <= 5 -> cpre D T L R m0 st d LB bs FK caller sp tp fc0 lo B ->
    GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m0 tp -> handle m0 d bs p g ->
    source L R m0 d LB bs FK sp tp p g g ext -> point D sp tp L R LB bs FK lo B m0 st d g p m d g fc ->
    rw_cells psegsAUS m (bv_unsigned sp-272) (slots ja jb extra (wa flush) p caller x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (lift g ext flush d) st
      (finished D caller sp gp tp x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 L LB bs FK lo B p m0 R g d)
      (machine (if pending then GzCompPf2AU.GZC_592 else GzCompPf2AU.GZC_688) link (bv_unsigned sp) gp tp t0 t1 t2
        r8 p flush a0 a1 a2 a3 a4 a5 a6 a7 r18 r19 r21 r26 r27 t3 t4 t5 t6 F fc m).

  Definition clear_site := at_flag false.
  Definition pending_site := at_flag true.

  Theorem fresh : clear_site depth 1 -> pending_site depth 1 -> GzipInitialTransportAU.local_writer resv.
  Proof.
    intros clear pending caller sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fl
      L R st LB bs FK m d g flush lo B p fc u0 u1 u2 u3 u4 u5 u6 z10 z11 v2 v3 v4 v5 v6 v7 F j1 j2
      flags signed size direct empty cursor strict pre pin img extent saved.
    assert (fl = wa flush) by (rewrite <-signed; symmetry; apply GzErrorCaseNullSA.gea_wz_signedA). subst fl.
    pose proof (GzWriteSAU.gz_whandle_whandle_cAU _ _ _ _ _ _ _ strict) as original.
    pose proof original as (mode & rep & _ & (((_ & _ & _ & _ & _ & _ & _ & finish & _) & _) & _) & owned).
    destruct (entry (@GzipCompEntryAU.gzcm_entryAU rc) depth 1 272 L R m st d LB bs FK caller sp tp fc lo B p g ltac:(split; apply Z.leb_le; reflexivity) pre rep owned)
      as (valid & stack & (low & align & high & upper & _) & _ & apart & _ & fp & (pos & _) & floor & _).
    set (SP:=bv_unsigned sp) in *. fold SP in stack,low,high,upper,apart.
    destruct (GzipCompEntryAU.gzcm_fieldsAU _ _ _ _ _ _ rep) as (_ & _ & _ & _ & block).
    destruct (GzipFlagStoreAU.fields _ _ _ _ _ _ rep mode) as [_ bit].
    assert (input : source L R m d LB bs FK sp tp p g g []) by (intros a eq active; lia).
    apply GzErrNullAU.implMDA_prefixEAU.
    eapply (GzCompPf2AU.gzc_p560AU R _ p (gz_finish g) SP m F fc);
      [exact img|exact extent|exact valid|exact high|exact upper|exact pos|exact block|exact fp|exact apart|exact saved|
       exact bit|clear -finish; lia|].
    intros m1 ja jb moved mono valid1 block1 saved1 bit1.
    assert (stack1 : Frame.stk psegsAUS m1 lo SP).
    { pose proof (proj1 (Frame.stk_split psegsAUS m lo (SP-272) SP stack ltac:(lia))) as below.
      pose proof (Frame.stk_of_rw_cells psegsAUS _ _ _ saved1) as top.
      change (Frame.stk psegsAUS m1 (SP-272) (SP-272+272)) in top. replace (SP-272+272) with SP in top by ring.
      eapply Frame.stk_merge; [|exact top|lia].
      eapply Frame.stk_transport_disjoint; [exact below|exact moved|exact mono|]. cbn [Frame.disjoint_from fst snd]. intuition lia. }
    pose proof (GzipCompEntryAU.gzcm_chg_of_munchAU m m1 272 lo SP ltac:(lia) moved mono) as effect.
    assert (ready : point depth sp tp L R LB bs FK lo B m st d g p m1 d g fc).
    { split; [exact (initial_post depth 1 L R m m1 st d LB bs FK caller sp tp fc lo B _ pre effect valid1 stack1)|].
      split; [eapply GzipDeflateLandingAU.stack_only with (sp:=SP) (n:=272);
          [exact (proj1 (proj1 pre))|exact original|lia|exact moved|exact mono]|].
      repeat split; reflexivity. }
    split; intros test b0 b1 b2; apply evtF_done.
    - apply (clear caller sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L R LB bs FK lo B p st d g m fc m1 fc
        flush [] ja jb j2 (wa GzCompPfAU.GZC_124) u0 u1 u2 s0 s2 s3 (wa (-1)) s10 s11 b0 b1 b2 v3 v4 v5 v6 v7 u3 u4 u5 u6 F);
        assumption.
    - apply (pending caller sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L R LB bs FK lo B p st d g m fc m1 fc
        flush [] ja jb j2 (wa GzCompPfAU.GZC_124) u0 u1 u2 s0 s2 s3 (wa (-1)) s10 s11 b0 b1 b2 v3 v4 v5 v6 v7 u3 u4 u5 u6 F);
        assumption.
  Qed.

  Theorem initialized D T L R LB bs FK lo B m st d g p flush ext
      caller sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc :
    clear_site D T -> pending_site D T -> 272 <= D -> gz_size g <> 0 -> gz_direct g = 0 ->
    0 <= flush <= 5 -> cpre D T L R m st d LB bs FK caller sp tp fc lo B ->
    GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m tp -> handle m d bs p g ->
    source L R m d LB bs FK sp tp p g g ext ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (lift g ext flush d) st
      (finished D caller sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB bs FK lo B p m R g d)
      (MS (mkR caller sp gp tp t0 t1 t2 s0 s1 (wa p) (wa flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wa AddrAUS.f_gz_comp) fc None m (seg_rom psegsAUS)).
  Proof.
    intros clear pending room size direct flags pre pin original input. apply GzErrNullAU.implMDA_prefixEAU.
    eapply evtF_cut; [eapply GzipCompressedStartAU.start; eassumption|].
    intros ms (m1 & ja & jb & extra & b0 & b1 & b2 & post & state & saved & _ & _ & ->). apply evtF_done.
    assert (ready : point D sp tp L R LB bs FK lo B m st d g p m1 d g fc).
    { split; [exact post|]. split; [exact state|]. repeat split; reflexivity. }
    unfold GzipCompressedStartAU.next_pc. destruct (gz_finish g =? 0) eqn:test.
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
