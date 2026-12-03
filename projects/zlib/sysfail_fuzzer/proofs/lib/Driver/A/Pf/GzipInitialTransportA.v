(* SPDX-License-Identifier: MIT *)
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

Section InitialTransport.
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

  #[local] Abbreviation X d bs p g := (GzStateBlkA.gzfpA (LibBlkMapA.bmapA (DState.d_blocks d) bs) p g).
  #[local] Abbreviation strict := (GzWriteSA.gz_whandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).
  #[local] Abbreviation client := (GzCallInstSA.gzc_aclientA AI).
  #[local] Abbreviation owned := GzZeroLiftF.gz_oldkeepF.
  #[local] Abbreviation lift := (@GzWriteSA.gz_comp_zA rc resv).

  

  Definition local_writer := forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fl : word)
      AL R st LB bs FK m d h flush lo B p fc (u0 u1 u2 u3 u4 u5 u6 z10 z11 v2 v3 v4 v5 v6 v7 : word) F junk,
    0 <= flush <= 5 -> bv_signed fl = flush ->
    gz_size h <> 0 -> gz_direct h = 0 -> gz_avail_in h = 0 -> gz_next_in h = GpAt 0 ->
    strict m d bs p h -> cpre depth 1 AL R m st d LB bs FK ra sp tp fc lo B ->
    GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA m tp ->
    rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) -> rng R (bv_unsigned sp-288) 288 ->
    rw_cells psegsAS m (bv_unsigned sp-288) (GzCompPfA.gzc_frame junk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA R (lift h [] flush d) st
      (finished depth ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB bs FK lo B p m R h d)
      (GzCompPfA.gzc_ms1 (wa GzCompPfA.GZC_112) (bv_unsigned sp) gp tp u0 u1 u2 s0 (wa (p+136)) p fl
        z10 z11 v2 v3 v4 v5 v6 v7 s2 s3 (wa (-1)) s8 s11 u3 u4 u5 u6 F GzCompPfA.GZC_484 fc m).

  Lemma writer_blocks R d st h p bs LB FK L m ra sp tp fc lo B flush P ms :
    strict m d bs p h -> cpre depth 1 L R m st d LB bs FK ra sp tp fc lo B ->
    gz_size h <> 0 -> 0 <= flush <= 5 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA R (lift h [] flush d) st P ms ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA R (lift h [] flush d) st
      (fun v st' R' ms' => P v st' R' ms' /\ owned d (snd v)) ms.
  Proof.
    intros (_ & _ & _ & (well & _) & (distinct & listed & _)) pre nz allowed native.
    pose proof pre as [(_ & paired & nd & _) (_ & _ & _ & _ & _ & _ & _ & nonneg & budget & _ & (ids & _) & _)].
    assert (incl_ : incl (gz_blks h) (map fst (DState.d_blocks d))).
    { intros b member. destruct (listed b member) as (k & at_k & _).
      pose proof (LibBlkMapKeepA.bmapA_lookup (DState.d_blocks d) bs b k paired at_k) as lookup.
      destruct (ZHooksD.blk_lookup b (DState.d_blocks d)) as [e|] eqn:at_id; [|discriminate].
      exact (in_map fst _ _ (ZliftTblF.blk_lookup_In b _ e at_id)). }
    destruct (GzCompRunNoWf.comp_x_nz_nowf h flush (gz_blks h) well allowed nz
        (Permutation_refl _) (ZHooksS.gs0 d)) as (v & gh & es & run & log & _ & _ & valid & _ & limit & _).
    cbn [ZHooksS.gs0 ZHooksS.gs_log] in log. rewrite app_nil_r in log.
    rewrite ZliftSKitA.implMDA_is_implMF in native |- *.
    eapply GzZeroLiftF.zliftS_oldkeep_coreF with (n:=1) (own:=gz_blks h) (a:=v) (gh':=gh) (es:=es);
      [exact run|exact log|exact valid|pose proof (GzCompRunPf.ntk_le1 v); lia|
       exact (proj1 (stdpp.base.NoDup_ListNoDup _) distinct)|exact incl_|exact nd|exact ids|exact nonneg|lia|exact native].
  Qed.

  Lemma normalize : local_writer -> GzipInitialCompressedA.initialized_continuation resv.
  Proof.
    intros local ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fl L R0 R st st1 LB bs0 bs FK m0 d0 g flush lo B p fc0 m d h gh
      u0 u1 u2 u3 u4 u5 u6 z10 z11 v2 v3 v4 v5 v6 v7 F fc junk SP old
      allowed word zero direct pre0 pin0 handle0 run clock nz mode empty ptr fin reset handle1 state1 post1 pre1 pin1 bk1 lk1 img extent frame.
    pose proof pre0 as [(heap0 & paired0 & nd0 & _ & _ & sys0 & _) (_ & _ & _ & _ & _ & _ & _ & nonneg0 & budget0 & _ & ids0 & _)].
    pose proof pre1 as [(heap1 & paired1 & nd1 & _) _].
    pose proof post1 as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & kept1 & _) _].
    pose proof handle0 as (_ & _ & _ & ((relaxed & extra) & _) & _).
    pose proof (conj (GzCompRunSPf.wok_of_wokc0 _ relaxed zero) extra) as well.
    pose proof relaxed as (_ & _ & _ & _ & _ & _ & _ & _ & buffers & _).
    destruct (buffers zero) as (noin & noout & _ & _).
    destruct (GzipInitialOwnership.first g (ZHooksS.gs0 d0) h gh well zero nonneg0 budget0 run) as [self new].
    pose proof (GzipInitialCompressedModel.ticks g (ZHooksS.gs0 d0) h gh well zero nonneg0 budget0 run) as ticks.
    change (DState.d_alloc_n d0 <= ZHooksS.gs_tick gh <= DState.d_alloc_n d0+7) in ticks.
    pose proof (f_equal ZHooksS.gs_tick clock) as tick1. change (DState.d_alloc_n d = ZHooksS.gs_tick gh) in tick1.
    assert (floor : ATOP <= SP).
    { pose proof pre0 as [(_ & _ & _ & _ & _ & _ & _ & _ & floor0 & _) _].
      unfold SP. clear -floor0 sys0.
      pose proof (GzCallInstSA.gzc_sys_pre_lawA _ _ _ _ _ _ sys0) as (_ & _ & room).
      assert (positive : 0 < depth) by (apply Z.ltb_lt; reflexivity).
      unfold GzCallA.GZA_PAGE in floor0. lia. }
    assert (window : forall a, X d bs p h a -> old a \/ ~ client (GzCallA.gz_blocksA LB bs0 FK) SP a).
    { exact (GzPostFoldA.gz_win_premiseA (NativeHeap.AHEAP AI) client
        (GzFpKeepSA.fpk_a_of _ (GzCallInstSA.gzc_aheap_blk_eqA AI) (GzCallInstFkSA.gzc_aheap_ptr_nodupA AI))
        (GzRclientInstSA.gzc_aclient_freshA AI) (GzCallInstFkSA.gzc_aheap_fk_apartA AI) (GzCallInstSA.gzc_aheap_below_lawA AI)
        L L R0 R _ _ d0 d LB bs0 bs FK m0 m p g h old old SP heap0 heap1 paired0 nd0 paired1 nd1 kept1 bk1 ids0
        self new (fun a inside => inside) (fun a inside => inside) floor). }
    pose proof (local ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fl L R st1 LB bs FK m d h flush lo B p fc
        u0 u1 u2 u3 u4 u5 u6 z10 z11 v2 v3 v4 v5 v6 v7 F junk
        allowed word nz mode empty ptr handle1 pre1 pin1 img extent frame) as reached.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_mono;
      [exact (writer_blocks _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ handle1 pre1 nz allowed reached)|].
    intros [[[r g2] rest] d2] st2 R2 ms [done lookback].
    destruct done as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F2 & fc2 & m2 & bs2 &
      returned & post2 & bk2 & lk2 & handle2 & buf2 & strict2 & avail2 & ptr2 & bytes2).
    exists t0,t1,t2,a1,a2,a3,a4,a5,a6,a7,t3,t4,t5,t6,F2,fc2,m2,bs2. split; [exact returned|]. split.
    - eapply (GzPostFoldA.gz_call_post_foldA psegsAS (NativeHeap.AHEAP AI) (GzCallInstSA.gzc_apresA AI)
        GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_cellsA
        GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA client);
        [apply GzRclientInstSA.gzc_apres_nonclientA|apply GzCallInstSA.gzc_aclient_heapA| |exact window].
      eapply GzDpostSeqA.gz_call_post_transA; [apply GzCallInstSA.gzc_apres_transA|apply GzCallInstSA.gzc_apres_monoA|
        apply GzCallInstSA.gzc_apres_listA|exact post1|exact post2].
    - split.
      + eapply (GzPostFoldA.gz_bkeep_foldA client); [apply GzCallInstSA.gzc_aclient_heapA| |exact window].
        eapply GzKeepTransA.gz_bkeep_transA; [exact bk1|exact bk2|exact kept1|now left|now right].
      + split.
        * eapply (GzKeepTransA.gz_lkeep_transA (NativeHeap.AHEAP AI) (GzCallInstSA.gzc_aheap_id_eqA AI)
            d0 d d2 bs0 bs bs2 LB FK L R _ m); [exact lk1|exact lk2|exact paired0|exact paired1|exact heap1|].
          intros x e entry final. apply (lookback x e); [|exact final].
          destruct ids0 as [older _]. rewrite Forall_forall in older.
          pose proof (older _ (ZliftTblF.blk_lookup_In x _ e entry)) as age. cbn [fst] in age. lia.
        * split; [exact handle2|]. split; [split; intros b bytes found; congruence|]. split; [intros _; exact (strict2 handle1)|].
          split; [pose proof state1 as (_ & _ & _ & before & _); lia|]. split; [intros q cur have; contradiction|].
          intros b bytes k a found; congruence.
  Qed.
End InitialTransport.
