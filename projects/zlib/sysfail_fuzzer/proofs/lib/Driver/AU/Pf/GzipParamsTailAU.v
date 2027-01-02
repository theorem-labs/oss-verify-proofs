(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU AddrAUS GzSetparamsSAU
  GzCallInstSAU PinnedWriteAU GzRepsCAU GzEntryKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipParamsBodyAU GzipParamsFrameAU GzipParamsStoreAU GzipParamsApplyAU
  GzipParamsResumeAU GzipParamsComposeAU GzipParamsWriterAU GzipParamsDeflateSpecAU
  GzipRuntimePinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzSetparamsM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmt2SAU StrErrorStmtSAU.
#[local] Abbreviation write_depth := TrampSysStmt2SAU.WRITE_DEPTH_A.
#[local] Abbreviation errstr_depth := StrErrorStmtSAU.STRERROR_DEPTH_AU.
Import ListNotations.
Local Open Scope Z_scope.
Module S := GzSetparamsSAU.
Module G := GzCallInstSAU.
Module Rep := GzRepsCAU.
Module Body := GzipParamsBodyAU.
Module Frame := GzipParamsFrameAU.
#[local] Abbreviation segs := psegsAUS.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
Local Notation pc offset := (wz (addr! (AddrAUS.f_gzsetparams + offset + 8))).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverCloseDepthA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipParamsFlow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzSetparamsWalkP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWriteRun GzWrite_m GzErrorS GzCompRunCPf StrError ZHooksS SysState DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftDexitA ZliftSKitA GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require PinnedGzipCloseAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipParamsFailureAU GzipParamsGuardAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP.
Module W := PinnedWriteAU.
Module Writer := GzipParamsWriterAU.
Module Compose := GzipParamsComposeAU.
Module Failure := GzipParamsFailureAU.
Module Resume := GzipParamsResumeAU.
Module Laws := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.
Local Abbreviation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
#[local] Abbreviation depths f := (f GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA
  GzStackDepthsSA.FREE_STACK_SA write_depth GzStackDepthsSA.GZERROR_STACK_SA GzStackDepthsSA.MEMSET_STACK_SA
  errstr_depth GzStackDepthsSA.ERRNO_STACK_SA).
#[local] Abbreviation comp_depth := (depths GzWriteSAU.GZCOMP_DEPTH_AU).
Section Return.
  Context {rc:runConstT}.
  Variable resv:list (Z*Z).
  Local Abbreviation depth := DriverCloseDepthA.depth.
  Variable ticks:Z.
  Variable comp:PinnedGzipCloseAU.compress resv.
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation aheap := (G.gzc_AHEAPA AI).
  #[local] Abbreviation reserve := (fun L => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok L resv).
  #[local] Abbreviation pre := (S.cpreA aheap G.gzc_sched_repA G.gzc_rauxv_okA G.gzc_sys_preA G.gzc_errno_preA
    G.gzc_errno_addrA G.gzc_RATPA G.gzc_rt_cellsA G.gzc_glob_shzA ArmStmtSAU.atraces_okA reserve depth).
  #[local] Abbreviation shared f := (f aheap (G.gzc_apresA AI) G.gzc_sched_repA G.gzc_sched_fpA
    G.gzc_rauxv_okA G.gzc_sys_cellsA G.gzc_errno_addrA G.gzc_sys_fpA G.gzc_rt_cellsA G.gzc_glob_shzA).
  #[local] Abbreviation handle := (PinnedWriteAU.gz_whandleAU Rep.gz_defrepCA Rep.gz_infrepCA).
  #[local] Abbreviation geometry := (GzEntryKitAU.gz_entryA aheap G.gzc_sched_repA G.gzc_rauxv_okA
    G.gzc_sys_preA G.gzc_errno_preA G.gzc_sys_cellsA G.gzc_errno_addrA G.gzc_RATPA G.gzc_rt_cellsA G.gzc_glob_shzA
    ArmStmtSAU.atraces_okA reserve Rep.gz_defrepCA Rep.gz_infrepCA G.gzc_sys_pre_lawA
    (G.gzc_aheap_below_lawA AI) (G.gzc_aheap_fp_lawA AI) G.gzc_rt_shbase_lawA).
  #[local] Abbreviation finish_post := (shared S.gzsetparams_postA Rep.gz_defrepCA Rep.gz_infrepCA GzRhinvCAU.gz_rhinvCA depth).

  #[local] Abbreviation lift := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
  #[local] Abbreviation pin := (GzipRuntimePinAU.pin segs AciLocaleSAU.LOCP_SAU).
  #[local] Abbreviation tail_native := (forall ni,GzipParamsDeflateSpecAU.native AI ni).
  Local Abbreviation regs link sp gp tp t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 p lv sv :=
    (mkR link (wz (bv_unsigned sp-80)) gp tp t0 t1 t2 (wz (p+120)) (wz sv) a0 (wz p) a2 a3 a4 a5 a6 a7
      (wz lv) (wz (p+96)) (wz p) (wz SHB) (wz (shadow_of (p+120))) (wz (shadow_of (p+96))) s8 s9 s10 s11 t3 t4 t5 t6).
  Local Abbreviation post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L R LB bs FK p g lo m B d :=
    (fun rv sx Rx mx=>finish_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L R LB bs FK p g lo m B d rv sx Rx mx /\ GzipParamsFlow.progress d (snd rv)).
  Local Lemma compress_shape R d g st Q ms :
    GzWriteRun.gz_wokw g -> gz_size g<>0 -> gz_avail_in g<>0 ->
    SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
    impl R (W.gz_comp_zAU resv g [] 5 d) st Q ms ->
    impl R (W.gz_comp_zAU resv g [] 5 d) st
      (fun rv sx Rx mx=>Q rv sx Rx mx /\ let '((r,gx,_),_):=rv in
        (r=0 \/ r=(-1)) /\ gz_size gx=gz_size g /\ gz_direct gx=gz_direct g) ms.
  Proof.
    intros well size avail sys called.
    pose proof (proj1 well) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & initialized).
    destruct (initialized size) as (_ & _ & cursor & _).
    assert (buffered:forall a, gz_next_in g <> GpAt a).
    { intros a ptr. destruct cursor as [(zero & _)|(q & q_at & _)].
      - exact (avail zero).
      - rewrite ptr in q_at;discriminate. }
    destruct (GzCompRunCPf.gz_comp_run_bufs_c g [] 5 (GzWriteRun.gz_wokw_wokwc g well) ltac:(lia) size
      ltac:(intros a h;exfalso;exact (buffered a h))
      (fun _=>eq_refl) (ZHooksS.gs0 d) sys) as ([[r gx] unused] & ghost & events & model & facts).
    assert (equal:gz_size gx=gz_size g) by (cbn [fst snd] in facts;tauto).
    pose proof (GzSetparamsWalkP.gz_comp_x_r01 _ g [] 5 _ _ _ model) as sign.
    pose proof (GzSetparamsWalkP.gz_comp_x_dr _ _ _ (fun x e msg=>GzSetparamsWalkP.gz_error_h_dr _ x e msg)
      g [] 5 _ _ _ model) as direct.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftDexitA.zliftS_dexitA
      (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0
      (fun hk=>GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g [] 5)
      d ((r,gx),unused) ghost st Q ms model called) as with_result.
    eapply Laws.implMDA_mono;[exact with_result|].
    intros [v dx] sx Rx mx [ok [value _]]. cbn [fst] in value. subst v.
    exact (conj ok (conj sign (conj equal direct))).
  Qed.

  Theorem run L R m st d LB bs FK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc fr
    link t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 junk lo B p lv sv g :
    8<=ticks -> 0<p -> gz_s32 lv -> gz_s32 sv -> pre ticks L R m st d LB bs FK ra sp tp fc lo B ->
    handle m d bs p g -> pin m tp ->
    rw_cells segs m (bv_unsigned sp-80) (Frame.saved junk [s7;s6;s5;s4;s3;s2;s1;s0;ra]) ->
    gz_direct g=0 -> tail_native ->
    impl R (lift (fun hk=>GzSetparamsWalkP.gsp_tail hk lv sv g) d) st
      (post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L R LB bs FK p g lo m B d)
      (MS (regs link sp gp tp t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 p lv sv)
        fr (pc 0x148) fc None m (seg_rom segs)).
  Proof.
    intros budget positive lr sr entry live pinned saved compressed native.
    pose proof live as (_ & rep & _ & (well & _) & heap).
    pose proof (geometry depth ticks 80 L R m st d LB bs FK ra sp tp fc lo B p g ltac:(unfold DriverCloseDepthA.depth;lia)
      entry rep heap) as (inv & full & room & floor & _ & _ & imagefp & _ & foot & _ & [_ limit] & _).
    assert (short:stk segs m lo (bv_unsigned sp-80)).
    { destruct full as (low & high & bytes). split;[lia|]. split;[lia|]. intros a h;apply bytes;lia. }
    pose proof (@ATOP_hi rc) as atop. assert (bound:p+248<=2^47) by (unfold ATOP_MAX in atop;lia).
    destruct (GzipParamsGuardAU.handle_fields_after [] R m m _ _ _ _ _ rep foot (munch_refl [] m)
      (wmono_refl segs m) I (fun _ _=>I)) as (_ & _ & _ & _ & _ & _ & _ & (size_range & size_cell) & (avail_range & avail_cell)).
    destruct (Z.eq_dec (gz_size g) 0) as [zero|size].
    - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0
        _ (0,gz_set_strategy sv (gz_set_level lv g)) d st).
      + unfold GzSetparamsWalkP.gsp_tail. now rewrite zero.
      + eapply Body.buffer with (size:=gz_size g)(avail:=gz_avail_in g);first [eassumption|idtac].
        * intros _. eapply evtF_mono.
          -- exact (GzipParamsStoreAU.finish resv depth ticks L R m st d LB bs FK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                fc fr link t0 t1 t2 (wz 0) (wz 0) a3 a4 a5 a6 a7 t3 t4 t5 t6 (wz (p+120)) (wz (shadow_of (p+120))) junk
                lo B p lv sv g positive ltac:(apply Z.leb_le;reflexivity) lr sr entry live saved).
          -- intros final done. exact (conj done (GzipParamsFlow.same d)).
        * contradiction.
        * contradiction.
    - destruct (Z.eq_dec (gz_avail_in g) 0) as [empty|pending].
      + eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0
          _ (0,gz_set_strategy sv (gz_set_level lv (GzSetparamsM.params_step g lv sv))) d st).
        * unfold GzSetparamsWalkP.gsp_tail. rewrite (proj2 (Z.eqb_neq _ _) size),empty. reflexivity.
        * eapply Body.buffer with (size:=gz_size g)(avail:=gz_avail_in g);first [eassumption|idtac].
          -- contradiction.
          -- intros _ _. eapply evtF_mono.
             ++ exact (GzipParamsApplyAU.run resv depth ticks L R m st d LB bs FK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                   fc fr t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 (wz (p+120)) (wz (shadow_of (p+120))) junk lo B p lv sv g
                   eq_refl ltac:(apply Z.leb_le;reflexivity) positive lr sr entry live pinned saved size empty compressed native).
             ++ intros final done. exact (conj done (GzipParamsFlow.same d)).
          -- contradiction.
      + pose proof entry as [(_ & _ & nd & _ & _ & sys0 & _) (_ & _ & _ & _ & _ & _ & _ & nonnegative & clock_room & _)].
        pose proof (proj1 (G.gzc_sys_pre_lawA _ _ _ _ _ _ sys0)) as cells.
        pose proof (SysCellsP.sys_cells_wf _ _ _ _ cells) as sys.
        assert (tick_room:DState.d_alloc_n d+1<2^32) by lia.
        pose proof (Writer.compress_buffer resv depth ticks comp L R m st d LB bs FK ra link sp gp tp
          t0 t1 t2 (wz (p+120)) a0 a2 a3 a4 a5 a6 a7 (wz (shadow_of (p+120))) s8 s9 s10 s11 t3 t4 t5 t6 fr fc
          lo B p lv sv g entry ltac:(apply Z.leb_le;reflexivity) budget ltac:(lia) inv short pinned positive bound live size pending) as called.
        pose proof (Compose.compress_history resv g d R st _ _ well size sys nd nonnegative tick_room called) as history.
        pose proof (compress_shape R d g st _ _ well size pending sys history) as shaped.
        eapply (Writer.after_compress resv);[exact size|exact pending|exact well|exact sys|exact nonnegative|exact tick_room|exact shaped|].
        intros r gx unused dx sx Rx ms [[machine h] [sign [size' direct']]] drained sched cfg clock.
        destruct h as (monotone & same & old & ids).
        unfold W.gz_c_post_cAU,W.gz_w_postAU in machine. cbv beta iota in machine.
        destruct machine as (u0 & u1 & u2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & fr' & fc' & m' & bs' &
          -> & cp & bk & lk & _ & _ & strict & _).
        pose proof (strict live) as live'.
        assert (progress:GzipParamsFlow.progress d dx) by exact (conj monotone old).
        destruct sign as [result|result];subst r.
        * cbn [Z.eqb]. destruct (Resume.nested resv depth ticks eq_refl comp_depth 0 L R Rx m m' st sx d dx LB bs bs' FK
            ra sp tp fc fc' lo B p g _ entry pinned live cp ltac:(apply Z.ltb_lt;reflexivity) eq_refl
            ltac:(apply Z.leb_le;reflexivity) saved eq_refl sched cfg ltac:(lia)) as (outer & again & pin' & saved').
          pose proof again as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & img & _) & _) _].
          rewrite (ret_pc_even (addr! (AddrAUS.f_gzsetparams+0x18c+8)) ltac:(lia) eq_refl).
          eapply Body.drain_result with (r:=0);first [lia|exact img|contradiction|idtac].
          intros ok. eapply evtF_mono.
          -- exact (GzipParamsApplyAU.run resv depth 0 L Rx m' sx dx LB bs' FK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              fc' fr' u0 u1 u2 v3 v4 v5 v6 v7 u3 u4 u5 u6 (wz (p+120)) (wz (shadow_of (p+120))) junk lo B p lv sv gx
              eq_refl ltac:(apply Z.leb_le;reflexivity) positive lr sr again live' pin' saved'
              ltac:(rewrite size';exact size) (drained ok) ltac:(rewrite direct';exact compressed) native).
          -- intros final suffix. split;[|exact progress].
             exact (Compose.combine resv depth ticks ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L R Rx Rx
               LB bs bs' FK p g gx (gz_set_strategy sv (gz_set_level lv (GzSetparamsM.params_step gx lv sv)))
               d dx dx m m' st sx sx fc fc' lo B 0 final entry ltac:(apply Z.ltb_lt;reflexivity)
               (conj outer (conj bk (conj lk (conj monotone (conj same ids)))))
               (Z.le_refl _) (fun _ _ _ seen=>seen) suffix).
        * cbn [Z.eqb]. eapply evtF_mono.
          -- exact (Failure.finish resv depth ticks false comp_depth L R Rx m m' st sx d dx LB bs bs' FK
              ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc fc' fr' u0 u1 u2 v1 v2 v3 v4 v5 v6 v7 u3 u4 u5 u6 junk
              lo B p lv sv g gx positive ltac:(apply Z.ltb_lt;reflexivity) eq_refl ltac:(apply Z.leb_le;reflexivity)
              entry live saved cp bk lk live').
          -- intros final done. exact (conj done progress).
  Qed.
End Return.
