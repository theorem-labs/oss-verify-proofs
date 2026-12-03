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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcReadTraceAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzOpenSAU ZliftDexitA.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcInvokeAU.
Theorem clear_at L R m st d lb lib fk lo bound ret sp tp fc p g
    gp t0 t1 t2 a3 a4 a5 a6 a7 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 fr Q :
  pre error_depth GzOpenS.GZERROR_TICKS L R m st d lb lib fk ret sp tp fc lo bound ->
  pin m tp -> handle m d lib p g -> 0<p<2^64 -> gz_mode g=GZ_READ ->
  (forall d' st' R' ms,
    error_post ret sp gp tp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 fr fc L R lb lib fk
      lo bound p g (table d lib) m d (gz_error_m g 0 None None,d') st' R' ms ->
    DState.d_sched32 d'=DState.d_sched32 d -> DState.d_cfg d'=DState.d_cfg d ->
    DState.d_alloc_n d'=DState.d_alloc_n d ->
    DslZlibS.zt_sys (DState.d_t d')=DslZlibS.zt_sys (DState.d_t d) ->
    DslZlibS.zt_errno (DState.d_t d')=DslZlibS.zt_errno (DState.d_t d) ->
    Q (gz_error_m g 0 None None,d') st' R' ms) ->
  impl R (GzOpenSAU.gz_error_zA resv g 0 None d) st Q
    (MS (mkR ret sp gp tp t0 t1 t2 x0 x1 (wz p) (wz 0) (wz 0) a3 a4 a5 a6 a7
      x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6) fr (wz AddrAUS.f_gz_error) fc None m (seg_rom image)).
Proof.
  intros entered pinned present pos mode next.
  pose proof (proj1 ((proj1 (proj2 (proj1 present))) mode)) as rh.
  assert (path:GzPathS.gz_path_ok g) by (unfold GzReadM.gz_rhinv in rh;tauto).
  pose proof (GzipGetcInvokeAU.msgok m d lib p g present) as msg_ok.
  pose proof (GzWriteRunNoWf.gz_error_none_runL_nowf ZHooksD.G0 g 0 (gz_blks g) msg_ok (Permutation_refl _)) as run.
  destruct (run (ZHooksS.gs0 d)) as (result & gh & es & trace & _).
  assert (same:result=gz_error_m g 0 None None /\ ZHooksS.gs_tick gh=DState.d_alloc_n d /\
    ZHooksS.gs_sys gh=DslZlibS.zt_sys (DState.d_t d) /\ ZHooksS.gs_errno gh=DslZlibS.zt_errno (DState.d_t d)).
  { unfold GzErrorS.gz_error_h,ZIface.sbind,GzErrorS.gz_msg_free_h in trace.
    destruct (gz_msg_freed g);cbn in trace;injection trace as <- <-;repeat split;reflexivity. }
  destruct same as (-> & same_tick & same_sys & same_errno).
  eapply IK.implMDA_mono.
  - eapply (GzipGetcReadTraceAU.observe R (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0
      (fun hk=>GzErrorS.gz_error_h hk g 0 None)) d st _ _ _).
    + exact (GzLiftSeqP.gzl_lift_leaves (ModelA.amallocD resv) ModelA.afreeD _ ZHooksD.G0
        (fun hk=>GzErrorS.gz_error_h hk g 0 None) d _ gh trace).
    + eapply (Err.no_message resv);try solve [eassumption|exact (proj1 pinned)|exact (proj1 (proj1 present))|exact (proj2 present)|
        apply wa_unsigned;lia|reflexivity|unfold gz_s32;lia].
  - intros [actual d'] st' R' ms (returned & result & schedule & config & tick & sys & errno).
    cbn [fst snd] in *. subst actual. apply next;congruence.
Qed.

Theorem clear outer_depth ticks L R m mm st d lb lib fk lo bound fb ra sp tp fc s0 s1 s2 s3 s4 s5 s6 s7 s8 p g
    gp t0 t1 t2 a3 a4 a5 a6 a7 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 fr Q :
  let q:=32*((bv_unsigned sp-96)/32) in let ret:=pc 0x1ac in
  4224<=outer_depth -> error_depth<=outer_depth-112 -> GzOpenS.GZERROR_TICKS<=ticks ->
  pre outer_depth ticks L R m st d lb lib fk ra sp tp fc lo bound -> pin m tp -> handle m d lib p g ->
  GzipGetcHeadAU.ready L R m mm (ModelA.psa_m st) (blocks lb lib fk) (bv_unsigned sp) lo fb ra s0 s1 s2 s3 s4 s5 s6 s7 s8 ->
  0<p<2^64 -> gz_mode g=GZ_READ ->
  (forall d' st' R' ms,
    error_post ret (wz q) gp tp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 fr fc L R lb lib (fake fb::fk)
      lo bound p g (table d lib) mm d (gz_error_m g 0 None None,d') st' R' ms ->
    DState.d_sched32 d'=DState.d_sched32 d -> DState.d_cfg d'=DState.d_cfg d ->
    DState.d_alloc_n d'=DState.d_alloc_n d ->
    DslZlibS.zt_sys (DState.d_t d')=DslZlibS.zt_sys (DState.d_t d) ->
    DslZlibS.zt_errno (DState.d_t d')=DslZlibS.zt_errno (DState.d_t d) ->
    Q (gz_error_m g 0 None None,d') st' R' ms) ->
  impl R (GzOpenSAU.gz_error_zA resv g 0 None d) st Q
    (MS (mkR ret (wz q) gp tp t0 t1 t2 x0 x1 (wz p) (wz 0) (wz 0) a3 a4 a5 a6 a7
      x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6) fr (wz AddrAUS.f_gz_error) fc None mm (seg_rom image)).
Proof.
  intros q ret deep fits budget entry pinned hand ready pos mode next.
  destruct (GzipGetcNestedAU.push resv outer_depth ticks L R m mm st d lb lib fk lo bound fb ra sp tp fc
    s0 s1 s2 s3 s4 s5 s6 s7 s8 p g error_depth GzOpenS.GZERROR_TICKS ret deep
    (conj (proj1 (Z.ltb_lt 0 error_depth) eq_refl) fits) budget eq_refl entry pinned hand ready)
    as (entered & pin' & present & safe & limit & unsigned). fold q in entered,safe,unsigned.
  eapply clear_at; eassumption.
Qed.
End Refill.
