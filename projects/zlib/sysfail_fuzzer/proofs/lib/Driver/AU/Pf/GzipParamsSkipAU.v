(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU AddrAUS GzSetparamsSAU
  GzCallInstSAU PinnedWriteAU GzRepsCAU GzEntryKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipParamsBodyAU GzipParamsFrameAU
  GzipParamsResumeAU GzipParamsComposeAU GzipParamsWriterAU GzipParamsDeflateSpecAU
  GzipRuntimePinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWriteRun GzWrite_m GzErrorS GzCompRunPf StrError ZHooksS GzZeroLiftF SysState DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftDexitA ZliftTblA ZliftSKitA GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require PinnedGzipCloseAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipParamsFailureAU GzipParamsGuardAU FlushErrorHeadAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
#[local] Abbreviation depths f := (f GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA
  GzStackDepthsSA.FREE_STACK_SA write_depth GzStackDepthsSA.GZERROR_STACK_SA GzStackDepthsSA.MEMSET_STACK_SA
  errstr_depth GzStackDepthsSA.ERRNO_STACK_SA).
#[local] Abbreviation zero_depth := (depths GzWriteSAU.GZZERO_DEPTH_AU).
Module W := PinnedWriteAU.
Module Writer := GzipParamsWriterAU.
Module Compose := GzipParamsComposeAU.
Module Failure := GzipParamsFailureAU.
Module Resume := GzipParamsResumeAU.
Module Walk := FlushErrorHeadAU.
Module Laws := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.
Local Abbreviation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Section Return.
  Context {rc:runConstT}.
  Variable resv:list (Z*Z).
  Local Abbreviation depth := DriverCloseDepthA.depth.
  Local Abbreviation ticks := 16.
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
  

  Definition tail := forall budget L R m st d LB bs FK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc fr
    link t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 junk lo B p lv sv g,
    8<=budget -> 0<p -> gz_s32 lv -> gz_s32 sv -> pre budget L R m st d LB bs FK ra sp tp fc lo B ->
    handle m d bs p g -> pin m tp ->
    rw_cells segs m (bv_unsigned sp-80) (Frame.saved junk [s7;s6;s5;s4;s3;s2;s1;s0;ra]) ->
    gz_direct g=0 -> tail_native ->
    impl R (lift (fun hk=>GzSetparamsWalkP.gsp_tail hk lv sv g) d) st
      (post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L R LB bs FK p g lo m B d)
      (MS (regs link sp gp tp t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 p lv sv) fr (pc 0x148) fc None m (seg_rom segs)).
  Variables (comp:PinnedGzipCloseAU.compress resv) (init:PinnedGzipCloseAU.initialize resv).
   
  Local Lemma zero_direct R st d g Q ms :
    GzWriteRun.gz_wokw g -> 0<gz_skip g -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
    impl R (W.gz_zero_zAU resv g d) st Q ms ->
    impl R (W.gz_zero_zAU resv g d) st (fun rv sx Rx mx=>Q rv sx Rx mx /\ gz_direct (snd (fst rv))=gz_direct g) ms.
  Proof.
    intros ok pending sys called.
    destruct (GzCompRunPf.gz_zero_run_fine g ok pending (ZHooksS.gs0 d) sys) as ([r gx] & ghost & events & result & _).
    pose proof (GzSetparamsWalkP.gz_zero_m_dr (ZHooksS.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0)) StrError.strerror_m
      (GzSetparamsWalkP.gz_error_h_dr (ZHooksS.hooksS ZHooksD.G0)) g _ _ _ result) as dir.
    eapply Laws.implMDA_mono.
    - eapply (ZliftDexitA.zliftS_dexitA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0
        (fun hk=>GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g) d (r,gx) ghost st Q ms result called).
    - intros [v dx] sx Rx mf (done & eqv & _);cbn [fst snd] in *;subst v;exact (conj done dir).
  Qed.
  Theorem run L R m st d LB bs FK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc fr
    link t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 junk lo B p lv sv g :
    tail -> 0<p -> gz_s32 lv -> gz_s32 sv -> pre ticks L R m st d LB bs FK ra sp tp fc lo B ->
    handle m d bs p g -> pin m tp ->
    rw_cells segs m (bv_unsigned sp-80) (Frame.saved junk [s7;s6;s5;s4;s3;s2;s1;s0;ra]) ->
    gz_direct g=0 -> ((lv=?gz_level g) && (sv=?gz_strategy g))%bool=false -> tail_native ->
    impl R (lift (fun hk=>GzSetparamsWalkP.gsp_rest hk lv sv g) d) st
      (post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L R LB bs FK p g lo m B d)
      (MS (regs link sp gp tp t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 p lv sv) fr (pc 0x118) fc None m (seg_rom segs)).
  Proof.
    intros continue positive lv_range sv_range entry live pinned saved direct changed native.
    pose proof live as (_ & rep & _ & wh & heap).
    pose proof (proj1 wh) as writer. pose proof (proj1 writer) as (_ & _ & _ & _ & skip_bound & _).
    pose proof (geometry depth ticks 80 L R m st d LB bs FK ra sp tp fc lo B p g ltac:(unfold DriverCloseDepthA.depth;lia) entry rep heap)
      as (inv & full & fit & floor & _ & _ & image & _ & foot & _ & [_ limit] & _).
    assert (stack:stk segs m lo (bv_unsigned sp-80)).
    { destruct full as (low & top & bytes). split;[lia|]. split;[lia|]. intros a h;apply bytes;lia. }
    pose proof (@ATOP_hi rc) as ah. assert (bound:p+248<=2^47) by (unfold ATOP_MAX in ah;lia).
    pose proof entry as [(_ & _ & nd & _ & _ & system & _) (_ & _ & _ & _ & _ & _ & _ & count & budget & _)].
    assert (sys:SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d))).
    { destruct system as [cells _];repeat first [exact cells|destruct cells as [_ cells]]. }
    assert (inner:0<zero_depth /\ zero_depth mod 8=0 /\ 80+zero_depth<=depth)
      by (vm_compute;intuition congruence).
    destruct inner as (inner_pos & inner_align & room).
    destruct (Z.eq_dec (gz_skip g) 0) as [empty|pending].
    - eapply (ZliftTblA.zliftS_eqrunA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0
        (fun hk=>GzSetparamsWalkP.gsp_tail hk lv sv g)).
      + cbv beta;rewrite GzSetparamsWalkP.gsp_rest_tail0 by assumption;reflexivity.
      + apply Walk.implMDA_prefixF.
        destruct (GzipParamsGuardAU.handle_fields_after [] R m m _ _ _ _ _ rep foot (munch_refl [] m) (wmono_refl segs m) I (fun _ _=>I))
          as (_ & _ & _ & _ & _ & _ & (signed & data & shadow & clean & cell) & _).
        eapply Body.skip with (pending:=gz_skip g);first [exact positive|exact bound|exact signed|exact image|exact data|exact shadow|exact clean|exact cell|idtac].
        * intros _;apply evtF_done. eapply continue with (junk:=junk) (budget:=ticks);first [eassumption|lia].
        * contradiction.
    - assert (positive_skip:0<gz_skip g) by lia.
      eapply Writer.after_zero with (g:=g) (lv:=lv) (sv:=sv);first [exact changed|exact positive_skip|exact writer|exact sys|exact count|solve [lia]|idtac].
      + eapply zero_direct;[exact writer|exact positive_skip|exact sys|].
        eapply Compose.zero_history;[exact writer|exact positive_skip|exact sys|exact nd|exact count|lia|].
        eapply Writer.zero with (s0:=wz (p+120)) (s6:=wz (shadow_of (p+120))) (outer_ticks:=ticks) (entry_ra:=ra);
          first [exact comp|exact init|exact entry|exact room|exact inv|exact stack|exact pinned|exact positive|exact bound|exact live|exact pending|solve [apply Z.leb_le;reflexivity]|lia].
      + intros r g1 d1 sx Rx ms1 ((returned & (tick1 & self & old & ids)) & mode) ret sched cfg clock.
        destruct returned as (u & v & w & b1 & b2 & b3 & b4 & b5 & b6 & b7 & h & i & j & l & fr1 & fx & mx & bsx & -> & call & bk & lk & live1).
        change (gz_direct g1=gz_direct g) in mode.
        assert (progress:GzipParamsFlow.progress d d1) by exact (conj tick1 old).
        destruct ret as [-> | ->].
        * destruct (Resume.nested resv depth ticks ltac:(reflexivity) zero_depth 8 L R Rx m mx st sx d d1 LB bs bsx FK
             ra sp tp fc fx lo B p g _ entry pinned live call inner_pos inner_align room saved eq_refl sched cfg ltac:(lia))
            as (outer & ready & pin1 & saved1).
          pose proof ready as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & image1 & _) & _) _].
          apply Walk.implMDA_prefixF.
          rewrite ret_pc_even by (vm_compute;intuition congruence).
          eapply Body.zero_result;[lia|exact image1|intros bad;lia|intros _;apply evtF_done].
          eapply Laws.implMDA_mono.
          -- eapply continue with (junk:=junk) (budget:=8);first [exact positive|exact lv_range|exact sv_range|exact ready|exact live1|exact pin1|exact saved1|exact native|lia|congruence].
          -- intros [[rcode gx] dx] stx Rf msf [done [tick2 keep2]]. split.
             ++ eapply Compose.combine with (ticks:=ticks) (R1:=Rx) (bs1:=bsx) (g1:=g1) (d1:=d1) (m1:=mx) (st1:=sx) (fc:=fc) (fc1:=fx);
                  [exact entry|unfold DriverCloseDepthA.depth;lia|exact (conj outer (conj bk (conj lk (conj tick1 (conj self ids)))))|exact tick2|exact keep2|exact done].
             ++ eapply GzipParamsFlow.trans;[exact progress|exact (conj tick2 keep2)].
        * apply (proj2 (ZliftSKitA.zliftS_retA (ModelA.amallocD resv) ModelA.afreeD Rx _ ZHooksD.G0 (gz_err g1,g1) d1 sx _ _)).
          apply Laws.implMDA_ret. eapply evtF_cut.
          -- eapply Failure.finish with (from_zero:=true) (inner:=zero_depth) (next_blocks:=bsx) (junk:=junk) (ticks:=ticks) (fc:=fc);
               first [exact positive|exact inner_pos|exact inner_align|exact room|exact entry|exact live|exact saved|exact call|exact bk|exact lk|exact live1].
          -- intros msf done;apply evtF_done;exact (conj done progress).
  Qed.
End Return.
