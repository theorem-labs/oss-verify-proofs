(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA StrError GzWriteRun GzWrite_m GzErrorS
  GzCompRunBDr GzSetparamsM GzCompRunPf GzWriteRunPf GzFlushMFacts GzRunFacts GzRunS ZHooksS DslZlibS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzSetparamsWalkP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftTblA ZliftDexitA ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSetparamsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU GzCallAU GzDpostSeqAU
  GzSetparamsSAU GzCallInstSAU GzRepsCAU GzWriteSAU PinnedWriteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzSlotLeafSA PinnedGzipCloseAU GzipPositiveCloseAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipParamsBodyAU FlushBodyAU
  WriterBindingAU GzipRuntimePinAU FlushErrorHeadAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmt2SAU StrErrorStmtSAU.
#[local] Abbreviation write_depth := TrampSysStmt2SAU.WRITE_DEPTH_A.
#[local] Abbreviation errstr_depth := StrErrorStmtSAU.STRERROR_DEPTH_AU.
Import ListNotations.
Local Open Scope Z_scope.
Module G := GzCallInstSAU.
Module W := PinnedWriteAU.
Module S := GzSetparamsSAU.
Module Rep := GzRepsCAU.
#[local] Abbreviation segs := psegsAUS.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation locale := AciLocaleSAU.LOCP_SAU.
#[local] Abbreviation depths f := (f GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA
  GzStackDepthsSA.FREE_STACK_SA write_depth GzStackDepthsSA.GZERROR_STACK_SA GzStackDepthsSA.MEMSET_STACK_SA
  errstr_depth GzStackDepthsSA.ERRNO_STACK_SA).
#[local] Abbreviation zero_depth := (depths GzWriteSAU.GZZERO_DEPTH_AU).
#[local] Abbreviation comp_depth := (depths GzWriteSAU.GZCOMP_DEPTH_AU).
#[local] Abbreviation handle := (W.gz_whandleAU Rep.gz_defrepCA Rep.gz_infrepCA).
Section Writer.
Context {rc:runConstT}.
Variable resv:list (Z*Z).
Variables depth outer_ticks : Z.
Variable comp : PinnedGzipCloseAU.compress resv.
Variable init : PinnedGzipCloseAU.initialize resv.
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
#[local] Abbreviation pre := (S.cpreA (G.gzc_AHEAPA AI) G.gzc_sched_repA G.gzc_rauxv_okA G.gzc_sys_preA G.gzc_errno_preA
  G.gzc_errno_addrA G.gzc_RATPA G.gzc_rt_cellsA G.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun L => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok L resv)).
#[local] Abbreviation state_post f := (f (G.gzc_AHEAPA AI) (G.gzc_apresA AI) G.gzc_sched_repA G.gzc_sched_fpA
  G.gzc_rauxv_okA G.gzc_sys_cellsA G.gzc_errno_addrA G.gzc_sys_fpA G.gzc_rt_cellsA G.gzc_glob_shzA).
#[local] Abbreviation pin := (GzipRuntimePinAU.pin segs locale).
Local Notation pc ofs := (wz (addr! (AddrAUS.f_gzsetparams+ofs+8))).

Lemma callee_pre L R m st d LB blocks FK ra ret sp tp fc lo B inner ticks :
  pre depth outer_ticks L R m st d LB blocks FK ra sp tp fc lo B ->
  0<inner -> 80+inner<=depth -> ticks<=outer_ticks -> lo<=bv_unsigned sp-80 ->
  bv_unsigned ret mod 2=0 -> mem_inv segs m -> stk segs m lo (bv_unsigned sp-80) ->
  pre inner ticks L R m st d LB blocks FK ret (wz (bv_unsigned sp-80)) tp fc lo B.
Proof.
  intros current pos room tick fit even inv stack.
  eapply (GzDpostSeqAU.gz_call_pre_pushA segs AddrAUS.img_lo AddrAUS.img_hi (G.gzc_AHEAPA AI)
    G.gzc_sched_repA G.gzc_rauxv_okA G.gzc_sys_preA G.gzc_errno_preA G.gzc_sys_cellsA G.gzc_errno_addrA
    G.gzc_RATPA G.gzc_rt_cellsA G.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun L => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok L resv)
    (G.gzc_pre_frameA AI _ _) G.gzc_sys_pre_lawA G.gzc_sys_pushA G.gzc_errno_pushA
    depth outer_ticks inner ticks L R m m st d LB blocks FK ra ret sp tp fc (bv_unsigned sp-80) lo B current);
    first [eassumption|solve [split;[apply wmono_refl|reflexivity]]|solve [apply Z.leb_le;reflexivity]|
      solve [replace (bv_unsigned sp-(bv_unsigned sp-80)) with 80 by ring;reflexivity]|lia].
Qed.

Lemma live_footprint L R m st d LB blocks FK ra sp tp fc lo B p g :
  pre depth outer_ticks L R m st d LB blocks FK ra sp tp fc lo B ->
  handle m d blocks p g -> gz_fpA R p.
Proof.
  intros [(arena & _) _] (mode & rep & have & writer & heap).
  eapply GzSlotLeafSA.gz_fp_of_heapA;[exact arena| |exact rep|exact heap].
  intros k member. unfold GzCallAU.gz_blocksA. apply in_or_app;left;apply in_map,in_or_app;now right.
Qed.

Theorem zero L R m st d LB blocks FK entry_ra ra sp gp tp t0 t1 t2 s0 a0 a2 a3 a4 a5 a6 a7 s6 s8 s9 s10 s11 t3 t4 t5 t6 F fc lo B p lv sv g :
  pre depth outer_ticks L R m st d LB blocks FK entry_ra sp tp fc lo B ->
  80+zero_depth<=depth -> GzWriteSAU.GZZERO_TICKS_AU<=outer_ticks -> lo<=bv_unsigned sp-80 -> mem_inv segs m -> stk segs m lo (bv_unsigned sp-80) -> pin m tp ->
  0<p -> p+248<=2^47 -> handle m d blocks p g -> gz_skip g<>0 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (W.gz_zero_zAU resv g d) st
    (state_post W.gz_w_postAU zero_depth handle (pc 0x13c) (wz (bv_unsigned sp-80)) gp tp s0 (wz sv) (wz lv)
      (wz (p+96)) (wz p) (wz SHB) s6 (wz (shadow_of (p+96))) s8 s9 s10 s11 L LB blocks FK lo B p m R g d)
    (MS (mkR ra (wz (bv_unsigned sp-80)) gp tp t0 t1 t2 s0 (wz sv) a0 (wz p) a2 a3 a4 a5 a6 a7
      (wz lv) (wz (p+96)) (wz p) (wz SHB) s6 (wz (shadow_of (p+96))) s8 s9 s10 s11 t3 t4 t5 t6)
      F (pc 0x118) fc None m (seg_rom segs)).
Proof.
  intros current room budget fit inv stack pinned pos bound live pending.
  pose proof (live_footprint _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ current live) as foot.
  pose proof current as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & image_fp & _) & _) _].
  pose proof live as (mode & rep & have & writer & heap).
  destruct (GzipParamsGuardAU.handle_fields_after [] R m m _ _ _ _ _ rep foot (munch_refl [] m) (wmono_refl segs m)
    I (fun _ _ => I)) as (_ & _ & _ & _ & _ & _ & (signed & data & shadow & clean & cell) & _).
  apply FlushErrorHeadAU.implMDA_prefixF.
  eapply (GzipParamsBodyAU.skip R _ m) with (pending:=gz_skip g);first [eassumption|idtac].
  - contradiction.
  - intros _. apply evtF_done.
    eapply (WriterBindingAU.zero_from resv comp init);
      first [exact live|exact pinned|solve [apply unsigned_lit;lia]|idtac].
    + pose proof (proj1 (proj1 writer)) as (_ & _ & _ & _ & skip & _). lia.
    + pose proof (GzipCompEntryAU.gzcm_fieldsAU _ _ _ _ _ _ rep) as (_ & _ & _ & ranges & _).
      unfold gz_ranges,gz_posbound in ranges;tauto.
    + apply FlushBodyAU.gzf12_size0_areqA. exact (proj1 (proj1 writer)).
    + eapply callee_pre;first [eassumption|solve [apply Z.ltb_lt;reflexivity]|solve [apply Z.leb_le;reflexivity]|reflexivity].
Qed.
Theorem compress_buffer L R m st d LB blocks FK entry_ra ra sp gp tp t0 t1 t2 s0 a0 a2 a3 a4 a5 a6 a7 s6 s8 s9 s10 s11 t3 t4 t5 t6 F fc lo B p lv sv g :
  pre depth outer_ticks L R m st d LB blocks FK entry_ra sp tp fc lo B ->
  80+comp_depth<=depth -> GzWriteSAU.GZCOMP_TICKS_AU<=outer_ticks -> lo<=bv_unsigned sp-80 -> mem_inv segs m -> stk segs m lo (bv_unsigned sp-80) -> pin m tp ->
  0<p -> p+248<=2^47 -> handle m d blocks p g -> gz_size g<>0 -> gz_avail_in g<>0 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (W.gz_comp_zAU resv g [] 5 d) st
    (state_post W.gz_c_post_cAU Rep.gz_defrepCA Rep.gz_infrepCA comp_depth (pc 0x18c) (wz (bv_unsigned sp-80)) gp tp s0 (wz sv) (wz lv)
      (wz (p+96)) (wz p) (wz SHB) s6 (wz (shadow_of (p+96))) s8 s9 s10 s11 L LB blocks FK lo B p m R g d)
    (MS (mkR ra (wz (bv_unsigned sp-80)) gp tp t0 t1 t2 s0 (wz sv) a0 (wz p) a2 a3 a4 a5 a6 a7
      (wz lv) (wz (p+96)) (wz p) (wz SHB) s6 (wz (shadow_of (p+96))) s8 s9 s10 s11 t3 t4 t5 t6)
      F (pc 0x148) fc None m (seg_rom segs)).
Proof.
  intros current room budget fit inv stack pinned pos bound live sized pending.
  pose proof (live_footprint _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ current live) as foot.
  pose proof current as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & image_fp & _) & _) _].
  pose proof live as (mode & rep & have & writer & heap).
  destruct (GzipParamsGuardAU.handle_fields_after [] R m m _ _ _ _ _ rep foot (munch_refl [] m) (wmono_refl segs m)
    I (fun _ _ => I)) as (_ & _ & _ & _ & _ & _ & _ & (sizer & sizec) & (avrange & avcell)).
  apply FlushErrorHeadAU.implMDA_prefixF.
  eapply (GzipParamsBodyAU.buffer R _ m) with (size:=gz_size g)(avail:=gz_avail_in g);first [eassumption|idtac].
  - contradiction.
  - contradiction.
  - intros _ _. apply evtF_done.
    pose proof (GzipPositiveCloseAU.writer_compression resv comp) as compress.
    eapply compress with (ext:=[]);first [exact pinned|solve [apply unsigned_lit;lia]|reflexivity|idtac].
    + lia.
    + split;[exact mode|]. split;[exact rep|]. split;[exact have|]. split;[|exact heap].
      apply GzCallAU.gz_whinv_c_ofA. exact writer.
    + intros a addr av. exfalso. exact (FlushBodyAU.gzf12_wok_gpat0 _ a (proj1 (proj1 writer)) addr av).
    + apply FlushBodyAU.gzf12_size0_areqA. exact (proj1 (proj1 writer)).
    + intros a addr av. exfalso. exact (FlushBodyAU.gzf12_wok_gpat0 _ a (proj1 (proj1 writer)) addr av).
    + eapply callee_pre;first [eassumption|solve [apply Z.ltb_lt;reflexivity]|solve [apply Z.leb_le;reflexivity]|reflexivity].
Qed.
#[local] Abbreviation lift := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
#[local] Abbreviation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation zero_next lv sv r g hk := (if (r =? -1)%Z then ZIface.sret (gz_err g,g) else GzSetparamsWalkP.gsp_tail hk lv sv g).

Lemma after_zero R d g lv sv st (mid : _ -> _ -> _ -> _ -> Prop) Q ms :
  ((lv=?gz_level g) && (sv=?gz_strategy g))%bool=false -> 0<gz_skip g -> GzWriteRun.gz_wokw g ->
  SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  0<=DState.d_alloc_n d -> DState.d_alloc_n d+8<2^32 ->
  impl R (W.gz_zero_zAU resv g d) st mid ms ->
  (forall r g1 d1 st1 R1 ms1, mid ((r,g1),d1) st1 R1 ms1 -> (r=0 \/ r = -1) ->
    DState.d_sched32 d1=DState.d_sched32 d -> DState.d_cfg d1=DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n d1 <= DState.d_alloc_n d+8 ->
    impl R1 (lift (fun hk => zero_next lv sv r g1 hk) d1) st1 Q ms1) ->
  impl R (lift (fun hk => GzSetparamsWalkP.gsp_rest hk lv sv g) d) st Q ms.
Proof.
  intros different pending writer sys tick0 room called next.
  destruct (GzCompRunPf.gz_zero_run_fine g writer pending (ZHooksS.gs0 d) sys)
    as ([r g1] & ghost & events & E & _ & sch & cfg & _ & tick & count & _ & _ & sys1 & (write1 & _)).
  pose proof (GzFlushMFacts.zero_m_res g (ZHooksS.gs0 d) r g1 ghost E) as rcases.
  pose proof (GzFlushMFacts.n_zero_le (r,g1)) as limit.
  destruct ghost as [ti sc cf sy er log]. cbn in sch,cfg,sys1. subst sc cf.
  destruct (GzSetparamsWalkP.gsp_zk_run_sp GzCompRunPf.gz_comp_run_bufs lv sv r g1
    (ZHooksS.mkGS ti (DState.d_sched32 d) (DState.d_cfg d) sy er []) write1 sys1)
    as (res & [t2 sc2 cf2 sy2 er2 log2] & E2 & S2 & C2).
  cbn in S2,C2. subst sc2 cf2.
  eapply (ZliftTblA.zliftS_eqrunA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0
    (fun hk => ZIface.sbind (GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g)
       (fun rz => let '(r,g1):=rz in zero_next lv sv r g1 hk))).
  - cbv beta. rewrite GzSetparamsWalkP.gsp_rest_zero by auto with zarith. reflexivity.
  - eapply (ZliftSKitA.zliftS_seqA (ModelA.amallocD resv) ModelA.afreeD R _ _ ZHooksD.G0
      (fun hk => GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g)
      (fun rz hk => let '(r,g1):=rz in zero_next lv sv r g1 hk) d (r,g1) ti sy er log res t2 sy2 er2 log2 st _ Q ms);
      [exact E| | |].
    + intro l. exact (GzSetparamsWalkP.gsp_zk_lfr GzWriteRunPf.gz_write_lfr lv sv (r,g1) _ _ _ E2 l).
    + eapply (ZliftDexitA.zliftS_dexitA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0
        (fun hk => GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g) d _ _ st mid ms E).
      exact called.
    + intros dx sx Rx mx [returned (_ & schedule & config & clock)]. apply next;try assumption.
      assert (upper:Z.of_nat (GzRunS.gz_ntick events)<=8) by (cbv beta in count;lia).
      rewrite clock,tick. unfold GzRunFacts.gz_tick_end.
      change (DState.d_alloc_n d <= ZLiftFacts.ticks (GzRunS.gz_ntick events) (DState.d_alloc_n d) <= DState.d_alloc_n d+8).
      rewrite ZLiftFacts.ticks_eq by lia. lia.
Qed.
Local Notation result_after_comp lv sv r g :=
  (if (r =? -1)%Z then (gz_err g,g) else (0,gz_set_strategy sv (gz_set_level lv (GzSetparamsM.params_step g lv sv)))).
Lemma after_compress R d g lv sv st (mid : _ -> _ -> _ -> _ -> Prop) Q ms :
  gz_size g<>0 -> gz_avail_in g<>0 -> GzWriteRun.gz_wokw g -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  0<=DState.d_alloc_n d -> DState.d_alloc_n d+1<2^32 ->
  impl R (W.gz_comp_zAU resv g [] 5 d) st mid ms ->
  (forall r g1 unused (dx : DState.dstate _ _ _) sx Rx mx,
    mid ((r,g1,unused),dx) sx Rx mx -> (r<> -1 -> gz_avail_in g1=0) ->
    DState.d_sched32 dx=DState.d_sched32 d -> DState.d_cfg dx=DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n dx <= DState.d_alloc_n d+1 ->
    evtF segs Rx (Q (result_after_comp lv sv r g1,dx) sx Rx) mx) ->
  impl R (lift (fun hk => GzSetparamsWalkP.gsp_tail hk lv sv g) d) st Q ms.
Proof.
  intros size avail writer sys tick0 room called next.
  destruct (GzCompRunBDr.gz_comp_blk_drain g writer size (ZHooksS.gs0 d) sys)
    as ([r g1] & ghost & events & model & _ & sch & cfg & _ & tick & count & _ & _ & _ & (_ & drained)).
  destruct ghost as [ti sc cf sy er log]. cbn in sch,cfg. subst sc cf.
  set (rx := GzWrite_m.gz_comp_x (ZHooksS.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0))
    StrError.strerror_m g [] ZIface.Z_BLOCK (ZHooksS.gs0 d)).
  assert (run : exists unused, rx = Prog.MRet ((r,g1,unused),ZHooksS.mkGS ti (DState.d_sched32 d) (DState.d_cfg d) sy er log)).
  { cbv [GzWrite_m.gz_comp_m ZIface.sbind] in model. fold rx in model.
    destruct rx as [[[[rr gg] unused] gs]| | |] eqn:result;try discriminate.
    inversion model;subst. now exists unused. }
  destruct run as (unused & run). unfold rx in run.
  eapply (ZliftTblA.zliftS_eqrunA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0
    (fun hk => ZIface.sbind (GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g [] ZIface.Z_BLOCK)
      (fun v => let '(r,g1,_) := v in ZIface.sret (result_after_comp lv sv r g1)))).
  - cbv beta. rewrite (GzSetparamsWalkP.gsp_tail_comp _ _ _ _ _ _ _ size avail model).
    cbv [GzWrite_m.gz_comp_m ZIface.sbind]. rewrite run. cbn [Prog.mbind ZIface.sret fst snd]. destruct (r=?-1);reflexivity.
  - eapply (ZliftSKitA.zliftS_seqA (ModelA.amallocD resv) ModelA.afreeD R _ _ ZHooksD.G0
      (fun hk => GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g [] ZIface.Z_BLOCK)
      (fun v hk => let '(r,g1,_) := v in ZIface.sret (result_after_comp lv sv r g1))
      d (r,g1,unused) ti sy er log (result_after_comp lv sv r g1) ti sy er [] st _ Q ms);
      [exact run| | |].
    + intro l;reflexivity.
    + eapply (ZliftDexitA.zliftS_dexitA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0
        (fun hk => GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g [] ZIface.Z_BLOCK) d _ _ st mid ms run).
      exact called.
    + intros dx sx Rx mx [returned (_ & schedule & config & clock)].
      apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD Rx _ ZHooksD.G0 _ (result_after_comp lv sv r g1) dx sx);
        [reflexivity|]. eapply next;first [exact returned|exact drained|exact schedule|exact config|idtac].
      rewrite clock,tick. unfold GzRunFacts.gz_tick_end.
      change (DState.d_alloc_n d <= ZLiftFacts.ticks (GzRunS.gz_ntick events) (DState.d_alloc_n d) <= DState.d_alloc_n d+1).
      rewrite ZLiftFacts.ticks_eq by lia. lia.
Qed.
End Writer.
