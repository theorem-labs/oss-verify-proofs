(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec MState Mem Frame Cells Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun GzReadFuel GzRdSFuel GzErrorS StrError ZHooksS GzBoundS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzOpenSAU ZliftDexitA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzipMemErrorAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPathS GzWriteRunNoWf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From Stdlib Require Import Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzReadSAU GzReadSAUW2 GzCallAU GzCallInstSAU GzWriteSAU GzRepsCAU GzStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcNestedAU GzipGetcScratchAU GzipGetcHeadAU GzipRuntimePinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Err := GzipMemErrorAU.
Module IK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation image := psegsAUS.
Local Notation loc := AciLocaleSAU.LOCP_SAU.
Local Notation wz := (Z_to_bv 64).
Local Notation fake f := (B.mkABlock (B.ABFake 0) f 64).
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation table d lib := (LibBlkMapA.bmapA (DState.d_blocks d) lib).
Local Notation fp d lib p g := (GzStateBlkA.gzfpA (table d lib) p g).
Local Notation pc off := (wz (AddrAUS.f_gzgetc+off)).
Local Notation thread := (wz C.gzc_RATPA).
Local Notation pin := (GzipRuntimePinAU.pin image loc).
Local Notation blocks := GzCallAU.gz_blocksA.
Section Refill.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation heap := (H.AHEAP AI).
Local Notation pre := (@GzCallAU.gz_call_preA rc image AddrAUS.img_lo AddrAUS.img_hi heap C.gzc_sched_repA C.gzc_rauxv_okA
    C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA (fun l=>H.aresv_ok l resv)).
Local Notation post := (@GzCallAU.gz_call_postA rc image heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
    C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).

Local Notation error_depth := GzStackDepthsSA.GZERROR_STACK_SA.
Local Notation error_post := (@GzOpenSAU.gz_error_postDA rc heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
  C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA gd gi error_depth).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcInvokeAU GzipGetcRetryAU GzipGetcSubcallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLiftSeqA ZliftTblA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdOpsM GzRunFacts GzErrorRun SysState DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadRunW2PfS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzGetcAgainP.
Local Notation tail := GzGetcAgainP.kA.
Local Notation lift := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Open Scope Z_scope.
Lemma sequence R d m lib p g fuel skip_fuel s ms E Q :
  handle m d lib p g -> gz_mode g=GZ_READ -> gz_again g<>0 -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  impl R (GzOpenSAU.gz_error_zA resv g 0 None d) s E ms ->
  (forall g1 d1 s1 R1 ms1,E (g1,d1) s1 R1 ms1 -> impl R1 (lift (tail fuel skip_fuel g1) d1) s1 Q ms1) ->
  impl R (lift (fun hk=>GzRdOpsM.gzgetc_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
      (@GzReadFuel.rd_decomp StrError.strerror_m fuel) hk fuel skip_fuel fuel g) d) s Q ms.
Proof.
  intros hand mode retry wf error follows.
  destruct ((proj1 (proj2 (proj1 hand))) mode) as (rh & wq & ui & wb & _).
  pose proof (proj1 (proj1 hand)) as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & z1 & z2 & z3 & z4 & _ & _ & _ & _ & _ & _ & ranges & _).
  assert (bytes:gz_bytes_ok g) by (unfold gz_ranges in ranges;tauto).
  eapply ZliftTblA.zliftS_eqrunA with (m1:=fun hk=>ZIface.sbind (GzErrorS.gz_error_h hk g 0 None) (fun g1=>tail fuel skip_fuel g1 hk)).
  - cbv beta. unfold GzRdOpsM.gzgetc_m,GzRdOpsM.gz_again_clear. rewrite mode,Z.eqb_refl,(proj2 (Z.eqb_neq _ _) retry).
    destruct (GzReadM.gz_serious g);reflexivity.
  - eapply (GzLiftSeqA.gzl_seqA (ModelA.amallocD resv) ModelA.afreeD R _ _ ZHooksD.G0
       (fun hk=>GzErrorS.gz_error_h hk g 0 None) (tail fuel skip_fuel) d 0 0 8 8 (gz_blks g) _ gz_blks (fun _ _ _=>True) s E Q ms).
    + exact wf.
    + exact (GzErrorRun.gz_error_none_runL ZHooksD.G0 g 0 (gz_blks g) (GzipGetcInvokeAU.msgok m d lib p g hand) (Permutation_refl _)).
    + intros g1 kept [_ ->]. exact (GzGetcAgainP.ag_kA_runL fuel skip_fuel g None GzReadRunW2PfS.gz_read_runW2C rh (conj wb (conj wq ui)) bytes).
    + apply GzGetcAgainP.ag_kA_lfr.
    + exact error.
    + exact follows.
Qed.
Theorem public_retry outer_depth ticks L R m st d lb lib fk lo bound p g fuel skip_fuel
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
    fr fc Q :
  let top:=bv_unsigned sp in let q:=32*((top-96)/32) in let ret:=pc 0x1ac in let cleared:=gz_error_m g 0 None None in
  4224<=outer_depth -> error_depth<=outer_depth-112 -> GzOpenS.GZERROR_TICKS<=ticks ->
  pre outer_depth ticks L R m st d lb lib fk ra sp tp fc lo bound -> FrameOccA.sm_free L (blocks lb lib fk) 0 ->
  pin m tp -> handle m d lib p g -> bv_unsigned a0=p -> 0<p<2^64 ->
  gz_mode g=GZ_READ -> gz_again g<>0 -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  (forall first fb (v4:word) d' st' R' ms',
    GzipGetcHeadAU.ready L R m first (ModelA.psa_m st) (blocks lb lib fk) top lo fb ra s0 s1 s2 s3 s4 s5 s6 s7 s8 ->
    error_post ret (wz q) gp tp (wz top) (wz q) (wz fb) (wz p) v4 (wz fb) (wz ShadowA.SHB)
      (wz (ShadowA.shadow_of fb)) (wz (Z.shiftr p 3)) s9 s10 s11 fr fc L R lb lib (fake fb::fk) lo bound p g (table d lib) first d
      (cleared,d') st' R' ms' ->
    DState.d_sched32 d'=DState.d_sched32 d -> DState.d_cfg d'=DState.d_cfg d -> DState.d_alloc_n d'=DState.d_alloc_n d ->
    DslZlibS.zt_sys (DState.d_t d')=DslZlibS.zt_sys (DState.d_t d) ->
    DslZlibS.zt_errno (DState.d_t d')=DslZlibS.zt_errno (DState.d_t d) ->
    impl R' (lift (tail fuel skip_fuel cleared) d') st' Q ms') ->
  impl R (lift (fun hk=>GzRdOpsM.gzgetc_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
    (@GzReadFuel.rd_decomp StrError.strerror_m fuel) hk fuel skip_fuel fuel g) d) st Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (pc 0) fc None m (seg_rom image)).
Proof.
  intros top q ret cleared deep fits budget entry free pinned hand arg pos mode retry wf next.
  apply A_zallocA.implMDA_prefix. eapply (GzipGetcSubcallAU.subcall resv outer_depth ticks L R m st d lb lib fk lo bound p g);
    [exact deep|unfold GzOpenS.GZERROR_TICKS in budget;lia|exact entry|exact free|exact arg|exact hand|exact mode|now left| |].
  - intros first fb i0 i1 i2 x4 x5 x6 x7 i3 i4 i5 i6 v4 frame _. apply evtF_done.
    eapply (sequence R d m lib p g fuel skip_fuel st _ (fun r sx Rx mx=>impl Rx (lift (tail fuel skip_fuel (fst r)) (snd r)) sx Q mx));
      try eassumption.
    + eapply (GzipGetcRetryAU.clear resv outer_depth ticks L R m first st d lb lib fk lo bound fb ra sp tp fc s0 s1 s2 s3 s4 s5 s6 s7 s8 p g);
        try eassumption. intros d' st' R' mx after sched cfg tick sys errno. eapply (next first fb v4);eassumption.
    + intros g1 d1 sx R1 mx done;exact done.
  - intros first fb i0 i1 i2 x4 x5 x6 x7 i3 i4 i5 i6 frame again;contradiction.
Qed.
End Refill.
