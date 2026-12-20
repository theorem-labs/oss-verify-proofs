(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require CharContinuation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require G_putc_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzPut_m GzErrorS GzErrorRun GzWriteRunNoWf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftDexitA GzLiftSeqA.

From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Walk MState AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzOpenSAU GzCallInstSAU GzCallAU GzRepsCAU AsanW.AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverCloseDepthA ShadowKitA GzipMemErrorAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A44_write_pre.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Spec Require CharCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CharNativeStartAU CharNativeEntryAU CharCalleePreAU CharCalleePinAU CharNestedRulesAU CharNativeMemoryAU GzipRuntimePinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface ABase.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz z:=(Z_to_bv 64 z).
Local Notation top:=CharNativeStartAU.aligned.
Local Notation fb:=CharNativeStartAU.local_base.
Local Notation q:=CharNativeStartAU.local_sp.
Local Notation fk:=CharCalleePreAU.nested_fake.
Local Notation loc:=AciLocaleSAU.LOCP_SAU.
Section Call.
  Context {rc:runConstT}.
  Local Notation AI:=(@AInstanceFSAU.AI_SA rc).
  Local Notation depth:=GzStackDepthsSA.GZERROR_STACK_SA.
  Local Notation ret:=(wz (addr! (AddrAUS.f_gzputc+0x174))).
  Local Notation post:=(@GzOpenSAU.gz_error_postDA rc (GzCallInstSAU.gzc_AHEAPA AI) (GzCallInstSAU.gzc_apresA AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_cellsA
    GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA
    GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA depth).
  Variables (R:footprint) (m:word->option BvBase.byte).
  Variables x1 x8 x9 x18 x19 x20 x21 x22 x23:word.
  Local Notation frame:=(CharNativeStartAU.frame R m x1 x8 x9 x18 x19 x20 x21 x22 x23).
  Lemma callee_context resv st d L LB LBL FK lo B sp tp fc p g fake mm D ticks ra :
    0<=sp<2^64 ->
    GzipRuntimePinAU.pin psegsAUS loc m tp ->
    write_prekit44 AI resv DriverCloseDepthA.depth CharCallAU.GZPUTC_TICKS_A L R m st d LB LBL FK x1 (wz sp) tp fc lo B ->
    frame L st d LB LBL FK lo sp p g fake mm ->
    0<D<=DriverCloseDepthA.depth-191 -> ticks<=CharCallAU.GZPUTC_TICKS_A -> bv_unsigned ra mod 2=0 ->
    GzipRuntimePinAU.pin psegsAUS loc mm tp /\
    write_prekit44 AI resv D ticks L R mm st d LB LBL (fk fake FK) ra (wz (q (top sp) fake)) tp fc lo B.
  Proof.
    intros SP PIN PRE FR DEP TICKS RA.
    pose proof (CharNativeEntryAU.entry_facts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ PRE) as EF.
    assert (U:bv_unsigned (wz sp)=sp) by (rewrite Z_to_bv_unsigned;change (sp mod (2^64)=sp);now apply Z.mod_small).
    cbv zeta in EF. rewrite U in EF.
    destruct EF as (HE & _ & _ & _ & TP & LOW & ROOM & S47 & _). subst tp.
    destruct FR as [HE' H MI WM MU _ _ _ _ _ _ _].
    pose proof (@RunDraw.atop_range rc).
    assert (ALIGN:sp-127<=top sp<=sp-96 /\ top sp mod 32=0).
    { unfold top. change (2^64-32) with 18446744073709551584. rewrite ShadowKitA.land_m32 by lia. Z.div_mod_to_equations;lia. }
    assert (CAP:q (top sp) fake=(if fake=?0 then top sp-64 else top sp)) by (unfold q,fb;destruct (fake=?0);reflexivity).
    assert (AREA:CharNestedRulesAU.gz_fk_okA (top sp) fake L lo sp (CharNativeMemoryAU.entered (ABase.al_fake L) lo sp (top sp) fake)).
    { repeat split;try reflexivity;Z.div_mod_to_equations;lia. }
    split.
    - eapply CharCalleePinAU.preserve; eassumption.
    - eapply (CharCalleePreAU.push _ _ _ _ _ L R m mm st d LB LBL FK x1 ra (wz sp) _ fc lo B (top sp) fake);
        rewrite ?U,?CAP;try solve [eassumption|apply Z.le_refl|Z.div_mod_to_equations;lia].
      all: destruct (fake=?0);Z.div_mod_to_equations;lia.
  Qed.

  Lemma clear resv st d L LB LBL FK lo B sp p g c fake mm F fc
        x3 x4 x24 x25 x26 x27 t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 :
    0<=sp<2^64 -> 0<p -> gz_mode g=GZ_WRITE ->
    GzipRuntimePinAU.pin psegsAUS loc m x4 ->
    write_prekit44 AI resv DriverCloseDepthA.depth CharCallAU.GZPUTC_TICKS_A L R m st d LB LBL FK x1 (wz sp) x4 fc lo B ->
    frame L st d LB LBL FK lo sp p g fake mm ->
    let ls:=q (top sp) fake in let base:=fb (top sp) fake in let sh:=shadow_of base in
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (GzOpenSAU.gz_error_zA resv g 0 None d) st
      (post ret (wz ls) x3 x4 (wz sp) (wz (top sp)) (wz fake) (wz c) (wz p) (wz base) (wz sh) (wz SHB)
        x24 x25 x26 x27 F fc L R LB LBL (fk fake FK) lo B p g (LibBlkMapA.bmapA (DState.d_blocks d) LBL) mm d)
      (MS (mkR ret (wz ls) x3 x4 t0 t1 t2 (wz sp) (wz (top sp)) (wz p) (wz 0) (wz 0) (wz (-13)) a4 a5 a6 a7
        (wz fake) (wz c) (wz p) (wz base) (wz sh) (wz SHB) x24 x25 x26 x27 t3 t4 t5 t6) F (wz AddrAUS.f_gz_error) fc None mm (seg_rom psegsAUS)).
  Proof.
    intros SP POS MODE PIN PRE FR ls base sh.
    destruct (callee_context resv st d L LB LBL FK lo B sp x4 fc p g fake mm depth GzOpenS.GZERROR_TICKS ret
      SP PIN PRE FR ltac:(split;[apply Z.ltb_lt|apply Z.leb_le];reflexivity) ltac:(apply Z.leb_le;reflexivity) eq_refl) as (PIN' & PRE').
    destruct FR as [HE [[REP [_ WR]] IH] _ _ _ _ _ _ _ _ _ _].
    pose proof (WR MODE) as (_ & (_ & (_ & _ & PATH)) & _).
    assert (RANGE:0<=p<2^64).
    { pose proof REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao &
        q1 & q2 & q3 & q4 & (k & LOOK & ADDR & SIZE) & _).
      assert (MEM:In k LBL) by (eapply GzLeafStateAU.gz_in_heapA_blk;[exact IH|left;reflexivity|exact LOOK]).
      assert (IN:In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL (fk fake FK))).
      { unfold GzCallAU.gz_blocksA. apply in_or_app;left. apply in_map. apply in_or_app;right;exact MEM. }
      pose proof (CharCalleePreAU.reorder L R _ LB LBL FK mm fake HE) as AH.
      destruct (GzCallInstSAU.gzc_aheap_below_lawA AI _ _ _ _ _ (GzCallAU.to_ablockS k) AH IN) as (_ & _ & HI).
      change (LibBlkMapA.ab3_addr k+LibBlkMapA.ab3_size k<=ATOP) in HI.
      pose proof (@RunDraw.atop_range rc);lia. }
    eapply (GzipMemErrorAU.no_message resv);try solve [eassumption|exact (proj1 PIN')|reflexivity|unfold gz_s32;lia].
    apply wa_unsigned;exact RANGE.
  Qed.
  Lemma continue resv st d L LB LBL FK lo B sp p g c ab fake mm F fc Q
        x3 x4 x24 x25 x26 x27 t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 :
    0<=sp<2^64 -> 0<p -> gz_mode g=GZ_WRITE -> (gz_err g=0 \/ gz_again g<>0) ->
    GzipRuntimePinAU.pin psegsAUS loc m x4 ->
    write_prekit44 AI resv DriverCloseDepthA.depth CharCallAU.GZPUTC_TICKS_A L R m st d LB LBL FK x1 (wz sp) x4 fc lo B ->
    frame L st d LB LBL FK lo sp p g fake mm ->
    let ls:=q (top sp) fake in let base:=fb (top sp) fake in let sh:=shadow_of base in
    (forall d1 st1 R1 ms1,
      (post ret (wz ls) x3 x4 (wz sp) (wz (top sp)) (wz fake) (wz c) (wz p) (wz base) (wz sh) (wz SHB)
        x24 x25 x26 x27 F fc L R LB LBL (fk fake FK) lo B p g (LibBlkMapA.bmapA (DState.d_blocks d) LBL) mm d) (gz_error_m g 0 None None,d1) st1 R1 ms1 ->
      DState.d_sched32 d1=DState.d_sched32 d -> DState.d_cfg d1=DState.d_cfg d ->
      DState.d_alloc_n d1=DState.d_alloc_n d ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R1 (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0
        (G_putc_model.putc_cont ab c (gz_error_m g 0 None None)) d1) st1 Q ms1) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (CharCallAU.gzputc_zA resv g ab c d) st Q
      (MS (mkR ret (wz ls) x3 x4 t0 t1 t2 (wz sp) (wz (top sp)) (wz p) (wz 0) (wz 0) (wz (-13)) a4 a5 a6 a7
        (wz fake) (wz c) (wz p) (wz base) (wz sh) (wz SHB) x24 x25 x26 x27 t3 t4 t5 t6) F (wz AddrAUS.f_gz_error) fc None mm (seg_rom psegsAUS)).
  Proof.
    intros SP P MODE ERR PIN PRE FR ls base sh K.
    pose proof (clear resv st d L LB LBL FK lo B sp p g c fake mm F fc
      x3 x4 x24 x25 x26 x27 t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 SP P MODE PIN PRE FR) as CALL.
    pose proof FR as [_ [[_ [_ WR]] _] _ _ _ _ _ _ _ _ _ _].
    pose proof (proj1 (proj2 (WR MODE))) as W. pose proof W as (_ & MEM & _).
    assert (GUARD:GzPut_m.gz_guard_w g=true).
    { unfold GzPut_m.gz_guard_w. rewrite MODE,Z.eqb_refl. change GzStateS.Z_OK with 0.
      destruct ERR as [E|E];[rewrite E,Z.eqb_refl|rewrite (proj2 (Z.eqb_neq _ _) E),Bool.orb_true_r];reflexivity. }
    pose proof (GzWriteRunNoWf.gz_error_none_runL_nowf ZHooksD.G0 g 0 (gz_blks g) MEM (Permutation_refl _)) as RUN.
    destruct (RUN (ZHooksS.gs0 d)) as (r & gh & es & TRACE & _).
    assert (EQ:r=gz_error_m g 0 None None /\ ZHooksS.gs_tick gh=DState.d_alloc_n d).
    { unfold GzErrorS.gz_error_h,ZIface.sbind,GzErrorS.gz_msg_free_h in TRACE.
      destruct (gz_msg_freed g);cbn in TRACE;injection TRACE as <- <-;split;reflexivity. }
    destruct EQ as [-> T].
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftDexitA.zliftS_dexitA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0
      (fun hk=>GzErrorS.gz_error_h hk g 0 None) d _ gh st _ _ TRACE CALL) as RETURNS.
    unfold CharCallAU.gzputc_zA. rewrite (G_putc_model.putc_z_split g ab c GUARD).
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzLiftSeqA.gzl_seq_nowfA (ModelA.amallocD resv) ModelA.afreeD R _ _ ZHooksD.G0
      (fun hk=>GzErrorS.gz_error_h hk g 0 None) (G_putc_model.putc_cont ab c) d 0 0 16 16
      (gz_blks g) _ gz_blks (fun _ _ _=>True)).
    - exact RUN.
    - intros x kept [_ ->]. apply CharContinuation.rest_run. now apply GzErrorRun.gz_error_m_wokw.
    - apply CharContinuation.rest_logs.
    - exact RETURNS.
    - intros x d1 st1 R1 ms1 (POST & E & DS1 & DC1 & DT1).
      cbn [fst snd] in *. subst x. eapply K;eassumption || congruence.
  Qed.
End Call.
