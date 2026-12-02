(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Mem Cells Step Frame PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPrintf_m GzWrite_m GzErrorS GzErrorRun GzReadRun LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzVprintfPfHeadU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallA GzCallInstSA GzOpenSA GzStackDepthsSA GzRepsCA ArmStmtSA
  GzVprintfSA ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AciLocaleSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzipMemErrorA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipPrintfHeadEntryA GzipPrintfHeadFrameA GzipPrintfHeadClearStateA
  GzipPrintfErrorStepA GzipPrintfPinA GzipRuntimePinA GzVprintfKitA GzVprintfMidA GzVprintfStallA PublicWriteFrameA.
Import ListNotations.
Local Open Scope Z_scope.
Module I := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.
Module C := GzCallInstSA.
Module E := GzipPrintfHeadFrameA.
Module U := GzVprintfPfHeadU.
Local Notation wz := (Z_to_bv 64).
Local Notation lo_pc := (wz (AddrAS.f_gzvprintf+0xc4)).
Local Notation table d bs := (LibBlkMapA.bmapA (DState.d_blocks d) bs).
Local Notation ticks := GzVprintfSA.GZVPRINTF_TICKS_A.
Local Notation clear g := (gz_error_m g 0 None None).
Section Call.
Context {rc : runConstT}.
Local Notation AI := (@AInstanceFSA.AI_SA rc).
Local Notation heap := (AMalloc_iface.AHEAP AI).
Local Notation reserve resv := (fun L => AMalloc_iface.aresv_ok L resv).
Local Notation error_depth := GzStackDepthsSA.GZERROR_STACK_SA.
Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation pin m tp := (GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA m tp).
Local Notation segment resv := (GzipPrintfErrorStepA.gzv_error_segA heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
  C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA
  C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSA.atraces_okA (reserve resv) AciLocaleSA.LOCP_SA resv
  GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA (C.gzc_aclientA AI) error_depth (fun _ _=>True)
  (C.gzc_apres_clientA AI) (C.gzc_aclient_aboveA AI)).
Local Notation resumed sp gp tp t0 t1 t2 p handle a0 a1 a2 a3 a4 a5 a6 a7 va fmt s4 s5 s6 s7 s10 s11 t3 t4 t5 t6 F fc mx :=
  (MS (mkR lo_pc (wz (bv_unsigned sp-128)) gp tp t0 t1 t2 (wz (p+120)) handle a0 a1 a2 a3 a4 a5 a6 a7
    va fmt s4 s5 s6 s7 (wz (shadow_of (p+120))) (wz SHB) s10 s11 t3 t4 t5 t6) F lo_pc fc None mx (seg_rom psegsAS)).
Theorem run resv FOK ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m L R st d LB bs FK p g lo B A VA fmt slots args ps r canary :
  E.pre resv FOK ra sp tp a0 a1 a2 fc m L R st d LB bs FK p g lo B A VA fmt slots args ps r canary ->
  pin m tp -> GzWrite_m.byte_list (concat ps) ->
  let post := GzipPrintfHeadEntryA.post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB bs FK lo B p m R g d in
  (forall d1 st1 R1 m1 bs1 F1 fc1 u0 u1 u2 c0 c1 c2 c3 c4 c5 c6 c7 u3 u4 u5 u6,
    E.state resv (fun _=>True) ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L R m d LB bs FK p g lo B A VA
      fmt slots args r (ticks-1) m1 st1 d1 bs1 (clear g) fc1 R1 ->
    I.implMDA R1 (lift resv (U.hd_ek (concat ps) r (clear g)) d1) st1 post
      (resumed sp gp tp u0 u1 u2 p a0 c0 c1 c2 c3 c4 c5 c6 c7 a2 a1 s4 s5 s6 s7 s10 s11 u3 u4 u5 u6 F1 fc1 m1)) ->
  I.implMDA R (lift resv (fun hk=>GzPrintf_m.gzvprintf_x hk g (concat ps) r) d) st post
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      F (wz AddrAS.f_gzvprintf) fc None m (seg_rom psegsAS)).
Proof.
  intros input original bytes post next. apply GzVprintfKitA.gzv_implMDA_prefixA.
  eapply (GzipPrintfHeadEntryA.route resv FOK); [exact input| |].
  - intros ms bad returned. apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0 _ (-2,g) d st).
    + unfold GzPrintf_m.gzvprintf_x. match goal with |- (if ?test then _ else _) _ = _ =>
        assert (taken:test=true) by (rewrite Bool.orb_true_iff,Bool.andb_true_iff,!Bool.negb_true_iff,!Z.eqb_neq,Z.eqb_eq;
            exact bad); now rewrite taken end.
    + apply evtF_done. exact returned.
  - intros mx write valid state callee. apply evtF_done.
    assert (passing:(negb (gz_mode g=?GZ_WRITE) || (negb (gz_err g=?0) && (gz_again g=?0)))%bool=false).
    { rewrite Bool.orb_false_iff,Bool.andb_false_iff,!Bool.negb_false_iff,!Z.eqb_eq,Z.eqb_neq. tauto. }
    unfold GzPrintf_m.gzvprintf_x. change Z_OK with 0. rewrite passing.
    pose proof input as (_ & pointer & positive & _ & _ & ((old_rep & _) & old_owned) & _ & _ & old_pre & _).
    pose proof old_pre as [(old_heap & _) _].
    pose proof state as ((j & frame) & _ & (mode & rep & have & working & owned) & _ & outer & _ & _ & _ & _ & before & locale & _).
    pose proof outer as [(_ & _ & _ & _ & _ & _ & agree & sys & _) _].
    pose proof before as [(allocated & _ & _ & _ & sp_bound & sys_pre & _ & _ & floor & _) (thread & _ & _ & _ & top & _)].
    assert (pin_now:pin mx tp).
    { eapply GzipPrintfPinA.after_phase; [exact thread|exact old_heap|exact old_rep|exact old_owned|exact allocated|exact rep
      |exact owned|exact agree|exact original]. }
    pose proof working as [(wok & message & _ & path) _].
    pose proof rep as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & self & _).
    assert (stand : bv_unsigned sp-128 >= ATOP).
    { destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys_pre) as (_ & _ & room).
      fold E.depth in room. assert (128<=E.depth) by (apply Z.leb_le;reflexivity). unfold GzCallA.GZA_PAGE in floor. lia. }
    assert (sp_value:bv_unsigned (wz (bv_unsigned sp-128))=bv_unsigned sp-128).
    { apply wa_unsigned. pose proof (@ATOP_lo rc). unfold HIGHMEM_LO in *. lia. }
    assert (apart:forall a,bv_unsigned sp-128<=a<bv_unsigned sp ->
        ~GzOpenSA.gz_error_xA (table d bs) p g a /\ ~GzCallA.gz_xsysA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA tp a).
    { intros addr above. split.
      - intro touch. destruct (GzVprintfStallA.gzv_errx_blkA _ p g bs addr self owned touch) as (k & member & inside).
        assert (in_heap:In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA LB bs FK)) by (apply in_or_app;left;apply in_map;apply in_or_app;right;exact member).
        pose proof (C.gzc_aheap_below_lawA AI _ _ _ _ _ _ allocated in_heap) as (_ & _ & high).
        change (LibBlkMapA.ab3_addr k+LibBlkMapA.ab3_size k<=ATOP) in high. lia.
      - intro effect. rewrite thread in effect. pose proof (C.gzc_xsys_belowA addr effect). lia. }
    eapply (segment resv (U.hd_ek (concat ps) r) 0 None 11 11 gz_blks (fun _ _ _=>True) 128 L R mx st d LB bs FK
      lo_pc (wz (bv_unsigned sp-128)) gp tp t0 t1 t2 (wz (p+120)) a0 a0 (wz 0) (wz 0) a3 a4 a5 a6 a7 a2 a1 s4 s5 s6 s7
      (wz (shadow_of (p+120))) (wz SHB) s10 s11 t3 t4 t5 t6 F fc lo B (bv_unsigned sp) p g _ post).
    + eapply (GzipMemErrorA.no_message resv); first [eassumption|exact (proj1 pin_now)|reflexivity|unfold gz_s32;lia].
    + exact callee.
    + exact locale.
    + exact sp_value.
    + lia.
    + exact frame.
    + reflexivity.
    + exact apart.
    + exact pointer.
    + exact positive.
    + reflexivity.
    + unfold gz_s32. lia.
    + reflexivity.
    + exact path.
    + exact rep.
    + exact owned.
    + exact message.
    + exact (SysCellsP.sys_cells_wf _ _ _ _ sys).
    + intros g1 kept (_ & allocation & ->). eapply U.hd_ek_runL; [apply GzErrorRun.gz_error_m_wokw;exact (proj1 working)
      |unfold gz_s32; change (-(2^31)<=0<2^31);lia|exact bytes].
    + exact (U.hd_ek_lfr (concat ps) r).
    + intros g1 d1 st1 R1 m1 bs1 F1 fc1 u0 u1 u2 c0 c1 c2 c3 c4 c5 c6 c7 u3 u4 u5 u6
        (grant & ->) _ returned kept listed lookup restored owns _ sched cfg count _ history _.
      replace (ret_pc lo_pc) with lo_pc by (apply bv_eq;reflexivity).
      eapply next. eapply GzipPrintfHeadClearStateA.restored; eassumption.
Qed.
End Call.
