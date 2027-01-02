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
Variable depth:Z.
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
#[local] Abbreviation aheap := (G.gzc_AHEAPA AI).
#[local] Abbreviation reserve := (fun L => AMalloc_iface.aresv_ok L resv).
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
Theorem rejected L R ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    fr fc m st d LB LBL FK p g lv sv lo B :
  bv_unsigned a0=p -> 0<p -> 80<=depth -> handle m d LBL p g -> pre L R m st d LB LBL FK ra sp tp fc lo B ->
  (gz_mode g<>GZ_WRITE \/ (gz_err g<>0 /\ gz_again g=0) \/ gz_direct g<>0) ->
  ImplA.implMDA R (S.gzsetparams_zA resv StrError.strerror_m g lv sv d) st
    (post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L R LB LBL FK p g lo m B d)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (wz AddrAUS.f_gzsetparams) fc None m (seg_rom segs)).
Proof.
  intros ap pos room ((rep & read & write) & heap) before refused.
  apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0 _ (-2,g) d st).
  { unfold GzSetparamsM.gzsetparams_m. match goal with |- (if ?bad then _ else _) _ = _ =>
      assert (taken:bad=true) by (rewrite !Bool.orb_true_iff,Bool.andb_true_iff,!Bool.negb_true_iff,!Z.eqb_neq,!Z.eqb_eq;
        change (gz_mode g<>GZ_WRITE \/ gz_err g<>0 /\ gz_again g=0 \/ gz_direct g<>0) in refused;tauto);
      now rewrite taken end. }
  pose proof (geometry depth _ 80 L R m st d LB LBL FK ra sp tp fc lo B p g ltac:(lia) before rep heap)
    as (inv & stack & avail & floor & fits & stk_rng & img & base & fp & sep & [p0 ptop] & listed).
  pose proof before as [[_ [_ [_ [_ [spB _]]]]] [_ [al [_ [_ [Btop _]]]]]].
  assert (arg:a0=wz p) by (rewrite <-ap; symmetry;apply Z_to_bv_bv_unsigned).
  rewrite arg. replace sp with (wz (bv_unsigned sp)) at 2 by apply Z_to_bv_bv_unsigned.
  eapply (GzipParamsEntryAU.run R _ (bv_unsigned sp) lo p m);first [eassumption|idtac].
  - lia.
  - pose proof (@ATOP_lo rc). unfold HIGHMEM_LO;lia.
  - lia.
  - eapply rng_sub;[exact stk_rng|lia|lia].
  - intros _ mx u v mu mono inv1 stack1. apply evtF_done.
    pose proof (Entry.gz_chg_of_munchA m mx lo (bv_unsigned sp) 80 ltac:(lia) ltac:(lia) mu mono) as chg.
    exists t0,t1,t2,a1,a2,u,v,a5,a6,a7,t3,t4,t5,t6,fr,fc,mx,LBL.
    split;[now rewrite Z_to_bv_bv_unsigned|].
    split;[eapply GzDpostSeqAU.gz_call_post_frameA;first [eassumption|apply G.gzc_pre_frameA|apply G.gzc_sys_pre_lawA|
      apply G.gzc_errno_cell_lawA|apply G.gzc_aheap_below_lawA|apply G.gzc_apres_stk_lawA]|].
    split;[intros x e hx;now left|]. split;[intros x e k hx outside hk;exact (LibBlkMapA.bmapA_In _ _ _ _ hk)|].
    split;[|exact heap]. split.
    + destruct chg as [wm eqm]. eapply Rebuild.gzrepA_stk_chg with (LB:=LB++LBL)(lo:=lo)(sp:=bv_unsigned sp);
        first [eassumption|apply Keep.gz_defrep_frame_of_keepA;exact GzRepsCKeepAU.gz_defrepCA_keepA|
          apply Keep.gz_infrep_frame_of_keepA;exact GzRepsCKeepAU.gz_infrepCA_keepA|now apply Entry.gz_in_heap_appA].
    + split;[exact read|]. intros mode. destruct (write mode) as [empty valid]. split;[exact empty|].
      eapply Flush.gzf_whinv_chgA;eassumption.
  - intros good clean closed. destruct refused as [bad|[[bad stopped]|bad]];intuition congruence.
Qed.

#[local] Abbreviation err_depth := GzStackDepthsSA.GZERROR_STACK_SA.
#[local] Abbreviation locale := AciLocaleSAU.LOCP_SAU.
#[local] Abbreviation err_post := (GzOpenSAU.gz_error_postDA aheap (G.gzc_apresA AI) G.gzc_sched_repA G.gzc_sched_fpA
  G.gzc_rauxv_okA G.gzc_sys_cellsA G.gzc_errno_addrA G.gzc_sys_fpA G.gzc_rt_cellsA G.gzc_glob_shzA
  MemRep.gz_defrepCA MemRep.gz_infrepCA err_depth).
Local Notation cleared_pc := (wz (addr! (AddrAUS.f_gzsetparams+0xd0+8))).

Theorem clear L R ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    fr fc m st d LB LBL FK p g lo B :
  bv_unsigned a0=p -> 0<p -> 80+err_depth<=depth -> handle m d LBL p g ->
  GzCallAU.gz_locale_pinA segs locale m tp -> pre L R m st d LB LBL FK ra sp tp fc lo B ->
  gz_mode g=GZ_WRITE -> (gz_err g=0 \/ gz_again g<>0) -> gz_direct g=0 ->
  ImplA.implMDA R (GzOpenSAU.gz_error_zA resv g 0 None d) st
    (fun result sx Rx ms => exists mx bytes,
      munch [(bv_unsigned sp-80,bv_unsigned sp)] m mx /\ wmono segs m mx /\
      pre L R mx st d LB LBL FK ra sp tp fc lo B /\ handle mx d LBL p g /\
      rw_cells segs mx (bv_unsigned sp-80) (GzipParamsFrameAU.saved bytes [s7;s6;s5;s4;s3;s2;s1;s0;ra]) /\
      err_post cleared_pc (wz (bv_unsigned sp-80)) gp tp (wz (p+120)) a2 a1 s3 (wz p) (wz SHB)
        (wz (shadow_of (p+120))) s7 s8 s9 s10 s11 fr fc L R LB LBL FK lo B p g
        (LibBlkMapA.bmapA (DState.d_blocks d) LBL) mx d result sx Rx ms)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (wz AddrAUS.f_gzsetparams) fc None m (seg_rom segs)).
Proof.
  intros ap pos room ((rep & read & write) & heap) pin before write_mode usable compressed.
  assert (edpos:0<err_depth) by (apply Z.ltb_lt;reflexivity).
  pose proof (geometry depth _ 80 L R m st d LB LBL FK ra sp tp fc lo B p g ltac:(lia) before rep heap)
    as (inv & stack & avail & floor & fits & stk_rng & img & base & fp & sep & [p0 ptop] & listed).
  pose proof before as [[_ [_ [_ [_ [spB _]]]]] [thread [al [_ [_ [Btop _]]]]]].
  assert (arg:a0=wz p) by (rewrite <-ap; symmetry;apply Z_to_bv_bv_unsigned).
  apply FlushErrorHeadAU.implMDA_prefixF. rewrite arg. replace sp with (wz (bv_unsigned sp)) at 1 by apply Z_to_bv_bv_unsigned.
  eapply (GzipParamsEntryAU.run R _ (bv_unsigned sp) lo p m);first [eassumption|idtac].
  - lia.
  - pose proof (@ATOP_lo rc). unfold HIGHMEM_LO;lia.
  - lia.
  - eapply rng_sub;[exact stk_rng|lia|lia].
  - intros bad. destruct bad as [mismatch|[[failed stopped]|direct]];intuition congruence.
  - intros _ _ _ mx bytes mu mono inv1 stack1 saved. apply evtF_done. cbv beta.
    pose proof (Entry.gz_chg_of_munchA m mx lo (bv_unsigned sp) 80 ltac:(lia) ltac:(lia) mu mono) as chg.
    pose proof (Entry.gz_chg_of_munchA m mx (bv_unsigned sp-80) (bv_unsigned sp) 80 ltac:(lia) ltac:(lia) mu mono) as change.
    assert (valid : GzStateAU.gzrepA MemRep.gz_defrepCA MemRep.gz_infrepCA mx (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g).
    { destruct chg as [wm eqm]. eapply Rebuild.gzrepA_stk_chg with (LB:=LB++LBL)(lo:=lo)(sp:=bv_unsigned sp);
        first [eassumption|apply Keep.gz_defrep_frame_of_keepA;exact GzRepsCKeepAU.gz_defrepCA_keepA|
          apply Keep.gz_infrep_frame_of_keepA;exact GzRepsCKeepAU.gz_infrepCA_keepA|now apply Entry.gz_in_heap_appA]. }
    assert (path:GzPathS.gz_path_ok g) by (destruct (write write_mode) as (_ & (_ & wx) & _);unfold GzWriteRun.gz_wokx in wx;tauto).
    eapply FlushErrorHeadAU.implMDA_monoF.
    + eapply (GzipMemErrorAU.no_message resv cleared_pc (wz (bv_unsigned sp-80)) gp tp t0 t1 t2
        (wz (p+120)) a2 (wz p) (wz 0) (wz 0) (wz 0) (wz 0) a5 a6 a7 a1 s3 (wz p) (wz SHB)
        (wz (shadow_of (p+120))) s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc L R mx st d LB LBL FK p g 0 None lo B);
        first [reflexivity|apply unsigned_lit;lia|eassumption|unfold gz_s32;lia|idtac].
      * rewrite thread in pin |- *. eapply G.gzc_locpin_frameA;first [eassumption|split;apply Z.leb_le;reflexivity].
      * eapply (GzDpostSeqAU.gz_call_pre_pushA segs AddrAUS.img_lo AddrAUS.img_hi aheap
          G.gzc_sched_repA G.gzc_rauxv_okA G.gzc_sys_preA G.gzc_errno_preA G.gzc_sys_cellsA G.gzc_errno_addrA
          G.gzc_RATPA G.gzc_rt_cellsA G.gzc_glob_shzA ArmStmtSAU.atraces_okA reserve (G.gzc_pre_frameA AI _ _)
          G.gzc_sys_pre_lawA G.gzc_sys_pushA G.gzc_errno_pushA depth GzSetparamsS.GZSETPARAMS_TICKS err_depth GzOpenS.GZERROR_TICKS
          L R m mx st d LB LBL FK ra _ sp tp fc (bv_unsigned sp-80) lo B before);
          first [eassumption|lia|reflexivity|apply Z.leb_le;reflexivity|replace (bv_unsigned sp-(bv_unsigned sp-80)) with 80 by lia;reflexivity].
    + intros result sx Rx ms post_err. exists mx,bytes. split;[exact mu|]. split;[exact mono|].
      split;[eapply (G.gzc_pre_frameA AI _ _);eassumption|]. split;[|auto].
      split;[|exact heap]. split;[exact valid|]. split;[exact read|]. intros mode.
      destruct (write mode) as [empty writer]. split;[exact empty|]. eapply Flush.gzf_whinv_chgA;eassumption.
Qed.
#[local] Abbreviation callpost := (S.cpostA aheap (G.gzc_apresA AI) G.gzc_sched_repA G.gzc_sched_fpA
  G.gzc_rauxv_okA G.gzc_sys_cellsA G.gzc_errno_addrA G.gzc_sys_fpA G.gzc_rt_cellsA G.gzc_glob_shzA).
#[local] Abbreviation bmap d blocks := (LibBlkMapA.bmapA (DState.d_blocks d) blocks).
#[local] Abbreviation window d blocks p g := (GzStateBlkA.gzfpA (bmap d blocks) p g).
#[local] Abbreviation errwin d blocks p g := (GzOpenSAU.gz_error_xA (bmap d blocks) p g).

Lemma restore R Rx L st d sx dx m mx me LB LBL LX FK ra sp tp fc fx lo B p g cells :
  80+err_depth<=depth -> Z.of_nat (cells_size cells)=80 ->
  pre L R m st d LB LBL FK ra sp tp fc lo B -> pre L R mx st d LB LBL FK ra sp tp fc lo B ->
  handle m d LBL p g -> munch [(bv_unsigned sp-80,bv_unsigned sp)] m mx -> wmono segs m mx ->
  rw_cells segs mx (bv_unsigned sp-80) cells ->
  callpost err_depth (wz (bv_unsigned sp-80)) tp L R LB LBL FK (errwin d LBL p g) lo mx sx dx me LX fx B Rx ->
  rw_cells segs me (bv_unsigned sp-80) cells /\
  callpost depth sp tp L R LB LBL FK (window d LBL p g) lo m sx dx me LX fx B Rx /\
  (forall a,errwin d LBL p g a -> window d LBL p g a).
Proof.
  intros room size entry current [[rep _] heap] mu mono saved inner.
  pose proof rep as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & self & _).
  assert (edpos:0<err_depth) by (apply Z.ltb_lt;reflexivity).
  pose proof entry as [(arena & _) _].
  assert (regions := Gz_initKitSAU.gziA_errx_blk (bmap d LBL) LBL p g).
  assert (owned:forall a,errwin d LBL p g a -> exists k,In k (LB++LBL) /\
    LibBlkMapA.ab3_addr k<=a<LibBlkMapA.ab3_addr k+LibBlkMapA.ab3_size k).
  { intros a h. destruct (regions a heap self h) as (k & member & bounds & _).
    exists k. split;[now apply in_or_app;right|exact bounds]. }
  assert (wide:forall a,errwin d LBL p g a -> window d LBL p g a).
  { intros a h. eapply GzVprintfStallA.gzv_errx_fpA;[exact self| |exact h].
    destruct rep as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & facts).
    tauto. }
  destruct (GzipErrorDeniedAU.caller_return resv depth GzSetparamsS.GZSETPARAMS_TICKS 80 err_depth
    L R Rx mx me st sx d dx LB LBL LX FK ra sp tp fc fx lo B _ cells
    ltac:(apply Z.ltb_lt;reflexivity) eq_refl ltac:(lia) eq_refl room current inner owned saved size) as [outer kept].
  split;[exact kept|]. split;[|exact wide].
  destruct outer as [(fpk & inv & stack & aux & heapx & rel & changed & sys & errno & sched & keep & runtime & glob & z0 & zw) rest].
  split;[|exact rest].
  refine (conj fpk (conj inv (conj stack (conj aux (conj heapx (conj rel (conj _ (conj sys (conj errno (conj sched
    (conj _ (conj runtime (conj glob (conj z0 zw)))))))))))))).
  - eapply (G.gzc_apres_transA AI) with (m2:=mx).
    + eapply G.gzc_apres_stk_lawA with (lo:=bv_unsigned sp-80).
      * pose proof (geometry depth _ 80 L R m st d LB LBL FK ra sp tp fc lo B p g ltac:(lia) entry rep heap)
          as (_ & _ & avail & floor & _). lia.
      * intros k listed. exact (proj2 (proj2 (G.gzc_aheap_below_lawA AI L R _ _ m k arena listed))).
      * eapply Entry.gz_chg_of_munchA with (K:=80);eauto;lia.
    + eapply (G.gzc_apres_monoA AI);[exact changed|lia|]. intros a [h|h];[left;now apply wide|now right].
  - intros k member. destruct (keep k member) as [kept'|changed'];[now left|]. right;intros;apply wide,changed';assumption.
Qed.

#[local] Abbreviation lift := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).

Lemma after_clear R d g lv sv st (mid : _ -> _ -> _ -> _ -> Prop) Q ms :
  gz_mode g=GZ_WRITE -> (gz_err g=0 \/ gz_again g<>0) -> gz_direct g=0 ->
  SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) -> GzWriteRun.gz_wokw g ->
  ImplA.implMDA R (GzOpenSAU.gz_error_zA resv g 0 None d) st mid ms ->
  (forall d1 st1 R1 ms1, mid (gz_error_m g 0 None None,d1) st1 R1 ms1 ->
     DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
     DState.d_alloc_n d1 = DState.d_alloc_n d ->
     ImplA.implMDA R1 (lift (fun hk => GzSetparamsWalkP.gsp_rest hk lv sv (gz_error_m g 0 None None)) d1) st1 Q ms1) ->
  ImplA.implMDA R (S.gzsetparams_zA resv StrError.strerror_m g lv sv d) st Q ms.
Proof.
  intros mode usable direct sys write head next. pose proof write as (_ & path & _).
  assert (guard : negb (gz_mode g =? GZ_WRITE) || (negb (gz_err g =? 0) && (gz_again g =? 0)) || negb (gz_direct g =? 0) = false).
  { rewrite mode,direct,!Z.eqb_refl. destruct usable as [ok|again].
    - now rewrite ok,Z.eqb_refl.
    - rewrite (proj2 (Z.eqb_neq _ _) again). destruct (gz_err g =? 0); reflexivity. }
  pose proof (GzErrorRun.gz_error_m_wokw g 0 None None write) as write1.
  destruct (GzErrorRun.gz_error_none_runL ZHooksD.G0 g 0 (gz_blks g) path (Permutation_refl _) (ZHooksS.gs0 d) sys)
    as (g1 & [ti sc cf sy er lg] & es & E1 & _ & S1 & C1 & _ & tick & count & _ & _ & sys1 & (_ & value)).
  subst g1. cbn in S1,C1,sys1. subst sc cf.
  destruct (GzSetparamsWalkP.gsp_rest_runL GzCompRunPf.gz_zero_run_fine GzCompRunPf.gz_comp_run_bufs
    _ lv sv write1 (ZHooksS.mkGS ti (DState.d_sched32 d) (DState.d_cfg d) sy er []) sys1)
    as (r & [ti2 sc2 cf2 sy2 er2 lg2] & log2 & E2 & _ & S2 & C2 & _).
  cbn in S2,C2. subst sc2 cf2.
  eapply (ZliftTblA.zliftS_eqrunA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0
    (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g 0 None) (GzSetparamsWalkP.gsp_rest hk lv sv))).
  - cbv beta. now rewrite GzSetparamsWalkP.gsp_split.
  - eapply (ZliftSKitA.zliftS_seqA (ModelA.amallocD resv) ModelA.afreeD R _ _ ZHooksD.G0
      (fun hk => GzErrorS.gz_error_h hk g 0 None) (fun a hk => GzSetparamsWalkP.gsp_rest hk lv sv a));
      [exact E1| | |].
    + intro l. apply (GzSetparamsWalkP.gsp_rest_lfr GzWriteRunPf.gz_write_lfr lv sv _ _ _ _ E2 l).
    + eapply (ZliftDexitA.zliftS_dexitA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0
        (fun hk => GzErrorS.gz_error_h hk g 0 None) d _ _ st mid ms E1);exact head.
    + intros dx sx Rx mx [returned (_ & schedule & config & clock)]. apply next;[exact returned|exact schedule|exact config|].
      assert (none:GzRunS.gz_ntick es=0%nat) by lia. rewrite clock,tick. unfold GzRunFacts.gz_tick_end. now rewrite none.
Qed.
End Contract.
