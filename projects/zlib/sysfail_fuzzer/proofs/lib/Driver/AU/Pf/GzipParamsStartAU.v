(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorS GzErrorRun GzCompRunPf GzWriteRunPf GzRunFacts GzRunS DslZlibS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzSetparamsWalkP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzVprintfStallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftTblA ZliftDexitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPathS GzWriteRun GzSetparamsM StrError ZHooksS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSetparamsS SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU GzStateAU GzCallAU
  GzSetparamsSAU GzOpenSAU GzCallInstSAU GzRepsCAU GzRepsCKeepAU GzStateKeepAU
  GzDpostMonoAU GzDpostSeqAU GzEntryKitAU ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU GzipMemErrorAU GzipErrorDeniedAU GzSlotLeafSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipParamsFrameAU GzipParamsEntryAU FlushErrorHeadAU Gz_initKitSAU GzipParamsUpdateAU GzipParamsBodyAU FlushBodyAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require FwPf1U FwPf8U GlobalShadowAU GzLocpinXsysTopAU.
Module WriteHandle := FwPf8U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLeafStateAU GzLeafKeepAU.
Module Flush := FwPf1U.
Module Rebuild := GzLeafStateAU.
Module Keep := GzLeafKeepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverCloseDepthA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipParamsFlow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipParamsComposeAU GzipParamsResumeAU
  GzipParamsRejectedAU GzipRuntimePinAU.
Import ListNotations.
Local Open Scope Z_scope.
Module S := GzSetparamsSAU.
Module G := GzCallInstSAU.
Module Entry := GzEntryKitAU.
Module MemRep := GzRepsCAU.
#[local] Abbreviation segs := psegsAUS.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Section Contract.
Context {rc:runConstT}.
Variable resv:list (Z*Z).
Local Abbreviation depth := DriverCloseDepthA.depth.
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
#[local] Abbreviation aheap := (G.gzc_AHEAPA AI).
#[local] Abbreviation reserve := (fun L => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok L resv).
#[local] Abbreviation pre := (S.cpreA aheap G.gzc_sched_repA G.gzc_rauxv_okA G.gzc_sys_preA G.gzc_errno_preA
  G.gzc_errno_addrA G.gzc_RATPA G.gzc_rt_cellsA G.gzc_glob_shzA ArmStmtSAU.atraces_okA reserve depth GzSetparamsS.GZSETPARAMS_TICKS).
#[local] Abbreviation handle := (S.gzsp_handleA MemRep.gz_defrepCA MemRep.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
#[local] Abbreviation post := (S.gzsetparams_postA aheap (G.gzc_apresA AI) G.gzc_sched_repA G.gzc_sched_fpA
  G.gzc_rauxv_okA G.gzc_sys_cellsA G.gzc_errno_addrA G.gzc_sys_fpA G.gzc_rt_cellsA G.gzc_glob_shzA
  MemRep.gz_defrepCA MemRep.gz_infrepCA GzRhinvCAU.gz_rhinvCA depth).

#[local] Abbreviation geometry := (Entry.gz_entryA aheap G.gzc_sched_repA G.gzc_rauxv_okA G.gzc_sys_preA G.gzc_errno_preA G.gzc_sys_cellsA
    G.gzc_errno_addrA G.gzc_RATPA G.gzc_rt_cellsA G.gzc_glob_shzA ArmStmtSAU.atraces_okA reserve
    MemRep.gz_defrepCA MemRep.gz_infrepCA G.gzc_sys_pre_lawA (G.gzc_aheap_below_lawA AI) (G.gzc_aheap_fp_lawA AI)
    G.gzc_rt_shbase_lawA).
#[local] Abbreviation err_depth := GzStackDepthsSA.GZERROR_STACK_SA.
#[local] Abbreviation strict := (GzWriteSAU.gz_whandleAU MemRep.gz_defrepCA MemRep.gz_infrepCA).
#[local] Abbreviation pinned := (GzipRuntimePinAU.pin segs AciLocaleSAU.LOCP_SAU).
#[local] Abbreviation lift := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
  Local Abbreviation regs link sp gp tp t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 p lv sv :=
    (mkR link (wz (bv_unsigned sp-80)) gp tp t0 t1 t2 (wz (p+120)) (wz sv) a0 (wz p) a2 a3 a4 a5 a6 a7
      (wz lv) (wz (p+96)) (wz p) (wz SHB) (wz (shadow_of (p+120))) (wz (shadow_of (p+96))) s8 s9 s10 s11 t3 t4 t5 t6).
Definition changed : Prop := forall L R m st d LB bs FK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc fr
    link t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 junk lo B p lv sv g,
    0<p -> gz_s32 lv -> gz_s32 sv -> pre L R m st d LB bs FK ra sp tp fc lo B -> strict m d bs p g -> pinned m tp ->
    rw_cells segs m (bv_unsigned sp-80) (GzipParamsFrameAU.saved junk [s7;s6;s5;s4;s3;s2;s1;s0;ra]) ->
    gz_direct g=0 -> ((lv=?gz_level g) && (sv=?gz_strategy g))%bool=false ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (lift (fun hk=>GzSetparamsWalkP.gsp_rest hk lv sv g) d) st
      (fun rv sx Rx ms=>post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L R LB bs FK p g lo m B d rv sx Rx ms /\
        GzipParamsFlow.progress d (snd rv))
      (MS (regs link sp gp tp t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 p lv sv) fr
        (wz (addr! (AddrAUS.f_gzsetparams+0x118+8))) fc None m (seg_rom segs)).
Theorem run (advance:changed) L R ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    fr fc m st d LB LBL FK p g lv sv lo B :
  bv_unsigned a0=p -> 0<p -> bv_signed a1=lv -> gz_s32 lv -> bv_signed a2=sv -> gz_s32 sv ->
  handle m d LBL p g -> pinned m tp -> pre L R m st d LB LBL FK ra sp tp fc lo B ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (S.gzsetparams_zA resv StrError.strerror_m g lv sv d) st
    (post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L R LB LBL FK p g lo m B d)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (wz AddrAUS.f_gzsetparams) fc None m (seg_rom segs)).
Proof.
  intros ap pos la lr sa sr live pin before.
  assert (room:80+err_depth<=depth) by (apply Z.leb_le;reflexivity).
  pose proof (proj1 pin) as weakpin.
  destruct (Z.eq_dec (gz_mode g) GZ_WRITE) as [mode|badmode];[|eapply GzipParamsRejectedAU.rejected;first [eassumption|lia|now left]].
  destruct (Z.eq_dec (gz_direct g) 0) as [dr|bad];[|eapply GzipParamsRejectedAU.rejected;first [eassumption|lia|auto]].
  assert (ok:(gz_err g=0 \/ gz_again g<>0) \/ (gz_err g<>0 /\ gz_again g=0)) by
    (destruct (Z.eq_dec (gz_err g) 0),(Z.eq_dec (gz_again g) 0);tauto).
  destruct ok as [ok|bad];[|eapply GzipParamsRejectedAU.rejected;first [eassumption|lia|auto]].
  pose proof live as ((rep & read & write) & heap).
  pose proof before as [(arena & rel & _ & _ & spB & syspre & _ & _ & _ & _ & _ & _ & _ & _ & fp0 & _)
    (thread & align & _ & _ & Btop & _ & _ & _ & _ & _ & _ & top & _)].
  assert (edpos:0<err_depth) by (apply Z.ltb_lt;reflexivity).
  pose proof (geometry depth _ 80 L R m st d LB LBL FK ra sp tp fc lo B p g ltac:(lia) before rep heap)
    as (_ & _ & avail & floor & _ & _ & _ & _ & _ & _ & [p0 ptop] & _).
  pose proof (FlushBodyAU.gzf10_word_of_signed a1 lv la) as lword.
  pose proof (FlushBodyAU.gzf10_word_of_signed a2 sv sa) as sword.
  pose proof (proj1 (G.gzc_sys_pre_lawA _ _ _ _ _ _ syspre)) as syscells.
  eapply GzipParamsRejectedAU.after_clear;[exact mode|exact ok|exact dr|exact (SysCellsP.sys_cells_wf _ _ _ _ syscells)|exact (proj1 (proj2 (write mode)))| |].
  - eapply GzipParamsRejectedAU.clear;eassumption.
  - intros dx sx Rx ms (mx & bytes & mu & mono & current & livex & saved & returned) schedule config clock.
    set (ge:=gz_error_m g 0 None None) in *.
    destruct returned as (fx & fcx & fkeep & u0 & u1 & u2 & v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 &
      me & blocks & machine & inner & bkeep & lkeep & repe & heape & lookup).
    assert (direct:gz_direct ge=0).
    { unfold ge. destruct (GzErrorRun.gz_error_m_errmsg g 0 None None) as (e & msg & -> & _). exact dr. }
    apply FlushErrorHeadAU.implMDA_prefixF.
    subst ms. rewrite (ret_pc_even (addr! (AddrAUS.f_gzsetparams+0xd0+8)) ltac:(lia) eq_refl).
    rewrite lword,sword.
    pose proof (GzipParamsRejectedAU.restore resv depth R Rx L st d sx dx m mx me LB LBL blocks FK ra sp tp fc fcx lo B p g
      (GzipParamsFrameAU.saved bytes [s7;s6;s5;s4;s3;s2;s1;s0;ra]) room eq_refl before current live mu mono saved inner) as (kept & outer & wide).
    pose proof inner as [(fpk & inv & stack & _ & he & relx & changed & _) _].
    pose proof livex as [[repx [_ wpx]] heapx]. destruct (wpx mode) as [have wx].
    pose proof current as [(hx & _) _].
    destruct (WriteHandle.gzf8_whandle_errA aheap (G.gzc_apresA AI) G.gzc_sched_fpA G.gzc_errno_addrA G.gzc_sys_fpA G.gzc_RATPA
      (G.gzc_aclientA AI) MemRep.gz_defrepCA MemRep.gz_infrepCA (G.gzc_apres_clientA AI) (G.gzc_aclient_heapA AI)
      (G.gzc_aheap_off_xsysA AI) (G.gzc_aheap_id_eqA AI) L R Rx _ _ mx me d dx LB LBL blocks
      FK _ tp p g thread p0 ptop hx rel mode have repx heapx wx he relx changed lkeep lookup repe heape)
      as (mode1 & _ & have1 & writer1 & _).
    assert (handle1:handle me dx blocks p ge).
    { split;[split;[exact repe|split;[rewrite mode1;discriminate|auto]]|exact heape]. }
    assert (footprint1:gz_fpA Rx p).
    { eapply GzSlotLeafSA.gz_fp_of_heapA;[exact he| |exact repe|exact heape].
      intros k member. unfold GzCallAU.gz_blocksA. apply in_or_app;left;apply in_map,in_or_app;now right. }
    pose proof (GzipParamsGuardAU.handle_fields_after [] Rx me me _ _ _ _ _ repe footprint1 (munch_refl [] me) (wmono_refl segs me)
      I (fun _ _ => I)) as (_ & _ & _ & _ & level & strategy & [skiprange skipcell] & [sizerange sizecell] & [avrange avcell]).
    pose proof (GzDpostSeqAU.gz_fp0A_fpkA AddrAUS.img_lo AddrAUS.img_hi L R Rx lo
      ltac:(apply Z.leb_le;reflexivity) ltac:(apply Z.leb_le;reflexivity) floor fpk fp0) as (stack_fp & _ & image_fp & _).
    assert (qval:bv_unsigned (wz (bv_unsigned sp-80))=bv_unsigned sp-80)
      by (apply unsigned_lit;pose proof (@ATOP_lo rc);unfold ATOP_MIN in *;lia).
    rewrite qval in stack.
    assert (strict0:strict m d LBL p g) by (destruct (write mode) as (hv & wh);exact (conj mode (conj rep (conj hv (conj wh heap))))).
    assert (strict1:strict me dx blocks p ge) by exact (conj mode1 (conj repe (conj have1 (conj writer1 heape)))).
    destruct (GzipParamsResumeAU.current resv depth GzSetparamsS.GZSETPARAMS_TICKS eq_refl GzSetparamsS.GZSETPARAMS_TICKS
      L R Rx m me st sx d dx LB LBL blocks FK ra sp tp fc fcx lo B p g before pin strict0 outer schedule config ltac:(lia) ltac:(apply Z.ltb_lt;reflexivity))
      as (ready & pinx).
    assert (bk:GzCallAU.gz_bkeepA d dx LBL (GzStateBlkA.gzfpA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g)).
    { intros key item found. destruct (bkeep key item found) as [same|within];[now left|]. right;intros;apply wide;eapply within;eassumption. }
    pose proof (GzipParamsComposeAU.clear_prefix depth sp tp L R Rx LB LBL FK p g d dx lo m sx me blocks fcx B heap outer bk lkeep clock) as prefix.
    eapply (GzipParamsBodyAU.settings Rx _ me) with (level:=gz_level ge)(strategy:=gz_strategy ge);
      [exact pos|pose proof (@ATOP_hi rc);lia|exact lr|exact sr|exact level|exact strategy|exact image_fp| |].
    + intros le se. apply evtF_done.
      apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD Rx _ ZHooksD.G0 _ (0,ge) dx sx).
      { unfold GzSetparamsWalkP.gsp_rest. now rewrite le,se,!Z.eqb_refl. }
      eapply GzipParamsFrameAU.leave with (lo:=lo);first [eassumption|lia|idtac].
      * eapply rng_sub;[exact stack_fp|lia|lia].
      * intro full. apply evtF_done. exists u0,u1,u2,(wz p),(wz sv),(wz 0),v4,v5,v6,v7,u3,u4,u5,u6,fx,fcx,me,blocks.
        split;[now rewrite Z_to_bv_bv_unsigned|]. exact (conj outer (conj bk (conj lkeep handle1))).
    + intros different u v w.
      assert (diff:((lv=?gz_level ge) && (sv=?gz_strategy ge))%bool=false).
      { apply Bool.andb_false_iff. destruct different as [h|h];[left|right];now apply Z.eqb_neq. }
      apply evtF_done. eapply FlushErrorHeadAU.implMDA_monoF.
      * eapply advance;first [exact pos|exact lr|exact sr|exact ready|exact strict1|exact pinx|exact kept|exact direct|exact diff].
      * intros [[r gx] d2] final_st R2 ms2 [finished [tick old]].
        eapply GzipParamsComposeAU.combine;[exact before|apply Z.ltb_lt;reflexivity|exact prefix|exact tick|exact old|exact finished].
Qed.
End Contract.
