(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzReadM GzErrorS GzReadLfrS GzReadRun SysState DslZlibS GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzLookAllocU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ArmStmtSA GzOpenSA GzCallInstSA GzCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AInstanceFSA AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzLookWalkPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzipMemErrorA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require LookCleanupA LookAllocationA GzipOpenAllocateA Gz_initKitSA GzipErrorResultA GzErrLitPfA GzErrMsgRo2A GzErrorCaseStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require RoLitSA GzDpostSeqA ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
Import ListNotations.
Module Pure := GzLookAllocU.
Open Scope Z_scope.
Module C := GzCallInstSA.
Module Walk := GzLookWalkPfA.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
Module Engine := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.
Module EK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.
#[local] Abbreviation wz := (Z_to_bv 64).

Section MemoryError.

  Context {rc : runConstT} (resv : list (Z * Z)).
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  #[local] Abbreviation pre := (@GzOpenSA.cpreA rc (H.AHEAP AI)
    C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA
    C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSA.atraces_okA (fun L => H.aresv_ok L resv)).
  #[local] Abbreviation pin := (GzCallA.gz_locale_pinA psegsAS AciLocaleSA.LOCP_SA).

  #[local] Abbreviation lift f := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0 f).

  #[local] Abbreviation depth := GzStackDepthsSA.GZERROR_STACK_SA.
  #[local] Abbreviation site := (AddrAS.f_gz_look+708).
  #[local] Abbreviation literal := AddrAS.d_gzread____str__5.

  Lemma run D T L R st d lb lbL fk caller sp gp tp fc lo B p g m cells
      s2 s3 s4 s5 s7 s8 s9 s10 s11 t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F Q :
    let q := bv_unsigned sp-96 in
    96+depth<=D -> GzOpenS.GZERROR_TICKS<=T ->
    pre D T L R m st d lb lbL fk caller sp tp fc lo B -> pin m tp ->
    Walk.glk_st_preA p m R (bv_unsigned sp) lo cells ->
    GzOpenSA.repA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA m (LibBlkMapA.bmapA (DState.d_blocks d) lbL) p g ->
    GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (DState.d_blocks d) lbL) g lbL ->
    GzPathS.gz_path_ok g -> GzReadRun.gz_msgok g -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
    (forall r st' R' ms',
      GzipErrorResultA.result (wz site) (wz q) gp tp (wz p) (wz (p+136)) s2 s3 s4 s5 (wz SHB) s7 s8 s9 s10 s11 F fc
        L R m d lb lbL fk p g (-4) GzReadM.msg_oom lo B r st' R' ms' ->
      evtF psegsAS R' (Q ((false,fst r),snd r) st' R') ms') ->
    Engine.implMDA R (lift (LookCleanupA.report g) d) st Q
      (Walk.glk_msA AddrAS.f_gz_error p s2 s3 s4 s5 s7 s8 s9 s10 s11 (wz site) gp tp t0 t1 t2
        (wz p) (wz (-4)) (wz literal) a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m (bv_unsigned sp)).
  Proof.
    intros q room ticks entry locale raw handle owned path msg wf continuation.
    pose proof raw as (_ & (_ & stack & inv & _) & _).
    change (stk psegsAS m lo q) in stack.
    pose proof entry as [(heap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (table & _) & _ & _ & (_ & _ & img & sh) & _) _].
    pose proof (GzipOpenAllocateA.entry_frame resv 96 D T L R st d lb lbL fk lo B caller sp tp fc m
      ltac:(unfold depth,GzStackDepthsSA.GZERROR_STACK_SA in room;lia) entry) as (_ & _ & bottom & upper & low & _).
    assert (inner : pre depth GzOpenS.GZERROR_TICKS L R m st d lb lbL fk (wz site) (wz q) tp fc lo B).
    { eapply (GzDpostSeqA.gz_call_pre_pushA psegsAS AddrAS.img_lo AddrAS.img_hi (H.AHEAP AI)
        C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA
        C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSA.atraces_okA (fun L => H.aresv_ok L resv)
        (C.gzc_pre_frameA AI _ _) C.gzc_sys_pre_lawA C.gzc_sys_pushA C.gzc_errno_pushA D T).
      - exact entry.
      - apply Z.ltb_lt;reflexivity.
      - unfold q;lia.
      - unfold q;lia.
      - unfold q;lia.
      - replace (bv_unsigned sp-q) with 96 by (unfold q;ring). reflexivity.
      - exact ticks.
      - vm_compute;reflexivity.
      - split;[intros a h;exact h|reflexivity].
      - exact inv.
      - exact stack. }
    pose proof handle as (pa & ma & ia & oa & nx & zs & jk & hw & ef & rs & fn & ni & no & ao & pd1 & pd2 & zr1 & zr2 & self & _).
    pose proof self as (block & at_self & base & cap).
    pose proof (Gz_initKitSA.gziA_lblk AI L R _ lb lbL fk m block heap (LibBlkMapA.bmapA_In _ _ _ _ at_self)) as (_ & pmin & pmax & _).
    assert (arg : bv_unsigned (wz p)=p).
    { apply unsigned_lit. pose proof (@ATOP_hi rc);lia. }
    assert (away : forall x, GzOpenSA.gz_error_xA (LibBlkMapA.bmapA (DState.d_blocks d) lbL) p g x -> AddrAS.img_hi<=x).
    { intros x changed. destruct (Gz_initKitSA.gziA_errx_blk _ lbL p g x owned self changed) as (k & listed & inside & _).
      pose proof (Gz_initKitSA.gziA_lblk AI L R _ lb lbL fk m k heap listed) as (_ & min & _);lia. }
    assert (message : GzErrorCaseStmtSA.gzerr_msg_okA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA
      (C.gzc_aclientA AI) (fun _ _=>True) R m lb lbL fk (wz q) tp d p g (wz literal) (Some GzReadM.msg_oom)).
    {
      assert (row : In (AddrAS.d_gzread____str__5,GzReadM.msg_oom) RoLitSA.gz_ro_lits).
      { unfold RoLitSA.gz_ro_lits. repeat first [left; reflexivity|right]. }
      destruct (GzErrLitPfA.gz_err_lit_branchA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_errno_addrA
        GzCallInstSA.gzc_sys_fpA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.GlobShzA.glob_shz_tabA (fun _ _ => True) GzErrLitPfA.gz_str_out_ro_trueA
        RoLitSA.gz_ro_lits_shA R m (GzCallInstSA.gzc_aclientA AI) (GzCallA.gz_blocksA lb lbL fk)
        (wz q) tp AddrAS.d_gzread____str__5 GzReadM.msg_oom (LibBlkMapA.bmapA (DState.d_blocks d) lbL) p g
        row inv table img sh away) as (string & positive & length & slack & pad & kept & shadow & avoids & bound).
      destruct (GzErrMsgRo2A.gem_ro_lits_msgA m _ _ table row) as [location window].
      assert (top : AddrAS.d_gzread____str__5 <= ATOP).
      { pose proof (@ATOP_lo rc). assert (AddrAS.d_gzread____str__5 <= SHB) by (apply Z.leb_le; reflexivity).
        unfold SHB in *; lia. }
      unfold GzErrorCaseStmtSA.gzerr_msg_okA. rewrite unsigned_lit by (split; [apply Z.leb_le|apply Z.ltb_lt];reflexivity).
      refine (conj string (conj positive (conj top (conj length _)))).
      exists slack. exact (conj pad (conj kept (conj shadow (conj location (conj window (conj avoids bound)))))).
    }
    unfold LookCleanupA.report.
    eapply (LookAllocationA.sequence resv (fun hk=>GzErrorS.gz_error_h hk g ZIface.Z_MEM_ERROR (Some GzReadM.msg_oom))
      (fun g' _=>ZIface.sret (false,g')));[apply Pure.tot_error_mem;exact msg|intros;apply Pure.tot_ret|intros;apply GzReadLfrS.lf_ret|exact wf|].
    unfold Walk.glk_msA. change (bv_unsigned sp + -96) with q.
    eapply EK.implMDA_mono.
    - exact (GzipMemErrorA.error resv (wz site) (wz q) gp tp t0 t1 t2 (wz p) (wz (p+136))
        (wz p) (wz (-4)) (wz literal) a3 a4 a5 a6 a7 s2 s3 s4 s5 (wz SHB) s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
        L R m st d lb lbL fk p g ZIface.Z_MEM_ERROR (Some GzReadM.msg_oom) lo B eq_refl arg
        ltac:(lia) eq_refl ltac:(unfold gz_s32,ZIface.Z_MEM_ERROR;lia)
        message path handle owned locale inner).
    - intros r st' R' ms' outcome. eapply ZliftSKitA.zliftS_idleA;[reflexivity|apply continuation;exact outcome].
  Qed.
End MemoryError.
