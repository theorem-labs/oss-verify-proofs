(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec MState Mem Frame Cells Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun GzReadFuel GzRdSFuel GzErrorS StrError ZHooksS GzBoundS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2 GzReadP.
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
Module Contracts := GzReadSAUW2.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CharPrivateFrameAU WriterHandleAU GzipPrintfNestedAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallInstFkSAU ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface FsKit ALayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import SysStep.
Module Private := CharPrivateFrameAU.
Local Notation sh := ShadowA.shadow_of.
Local Notation marker z := (C1 (Z_to_bv 8 z)).
Local Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcReadTraceAU GzipGetcReadResultAU
  GzipGetcRefillModelAU GzipGetcAfterReadAU GzipGetcInvokeAU GzipGetcSubcallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require D_DISPATCH_proofSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdOpsM.
Section Frame.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation heap := (H.AHEAP AI).
Local Notation pre := (@GzCallAU.gz_call_preA rc image AddrAUS.img_lo AddrAUS.img_hi heap C.gzc_sched_repA C.gzc_rauxv_okA
    C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA (fun l=>H.aresv_ok l resv)).
Local Notation post := (@GzCallAU.gz_call_postA rc image heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
    C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).

Theorem public_from eligible outer_depth child_depth ticks L R m st d lb lib fk lo bound p g fuel skip_fuel
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
    (fr:bvmap 5 word) (fc:bv 32) (Q:_ -> _ -> _ -> _ -> Prop) :
  GzipGetcInvokeAU.service resv child_depth eligible -> 4224<=outer_depth -> 0<child_depth<=outer_depth-112 ->
  GzReadPW2.GZREAD_TICKS_W<=ticks -> pre outer_depth ticks L R m st d lb lib fk ra sp tp fc lo bound ->
  FrameOccA.sm_free L (blocks lb lib fk) 0 -> pin m tp -> handle m d lib p g -> bv_unsigned a0=p -> 0<p<2^64 ->
  gz_mode g=GZ_READ -> gz_again g=0 -> gz_have g=0 -> GzReadM.gz_serious g=false ->
  eligible g -> GzBoundS.gz_bndU g -> Contracts.rd_f2sA g d ->
  (GzReadM.GZ_RD_FUEL<=fuel)%nat -> (GzRdSFuel.GZ_RD_SFUEL g<=skip_fuel)%nat ->
  (forall v g' d' st' R' i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 fr' fc' mf lib',
    post outer_depth sp tp L R lb lib fk (fp d lib p g) lo m st' d' mf lib' fc' bound R' ->
    handle mf d' lib' p g' -> gz_mode g'=GZ_READ -> -1<=v<256 ->
    GzCallAU.gz_lkeepA d d' lib lib' -> GzCallAU.gz_bkeepA d d' lib (fp d lib p g) ->
    Q ((v,g'),d') st' R' (MS (mkR ra sp gp tp i0 i1 i2 s0 s1 (wz v) y1 y2 y3 y4 y5 y6 y7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 i3 i4 i5 i6) fr' (ret_pc ra) fc' None mf (seg_rom image))) ->
  impl R (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0 (fun hk=>GzRdOpsM.gzgetc_m
    StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m fuel)
    hk fuel skip_fuel fuel g) d) st Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (pc 0) fc None m (seg_rom image)).
Proof.
  intros read deep fits budget orig free pinned hand arg pos mode again empty normal fresh bounded dpre fuel_ok skip_ok next.
  apply (GzipGetcRefillModelAU.empty resv);try assumption.
  apply A_zallocA.implMDA_prefix. eapply (GzipGetcSubcallAU.subcall resv outer_depth ticks L R m st d lb lib fk lo bound p g);
    [exact deep|unfold GzReadPW2.GZREAD_TICKS_W in budget;lia|exact orig|exact free|exact arg|exact hand|exact mode|right;auto| |].
  - intros first fb i0 i1 i2 y4 y5 y6 y7 i3 i4 i5 i6 v4 frame different;contradiction.
  - intros first fb i0 i1 i2 y4 y5 y6 y7 i3 i4 i5 i6 frame _ _ _. apply evtF_done.
    apply D_DISPATCH_proofSAU.implMDA_evtF_postSAU.
    eapply (GzipGetcReadTraceAU.trace resv R m d lib p g fuel skip_fuel st _ _
      (fun z s' rr current=>Forall (fun b=>0<=b<256) (fst (fst z)) -> GzReadRun.gz_rdWB (snd (fst z)) ->
        evtF image rr (Q (GzipGetcRefillModelAU.result (fst z),snd z) s' rr) current) hand mode dpre).
    + eapply (GzipGetcInvokeAU.read_from resv eligible child_depth outer_depth ticks L R m first st d lb lib fk lo bound fb ra sp tp fc
          s0 s1 s2 s3 s4 s5 s6 s7 s8 p g fuel skip_fuel);try eassumption.
      intros bytes g' d' st' R' r0 r1 r2 b1 b2 b3 b4 b5 b6 b7 r3 r4 r5 r6 fr' fc' now lib' after lkeep owned bkeep rep data map junk count values wb.
      eapply (GzipGetcAfterReadAU.run resv outer_depth child_depth ticks L R R' m first now st st' d d' lb lib lib' fk lo bound fb p g g' bytes);
        try eassumption.
      intros mf returned updated. apply (next (hd (-1) bytes) g' d' st' R' r0 r1 r2 _ b2 b3 b4 b5 b6 b7 r3 r4 r5 r6 fr' fc' mf lib');
        try assumption.
      * exact (proj1 (proj2 (proj1 rep))).
      * destruct bytes as [|b rest];[cbn;lia|inversion values;cbn;lia].
    + intros bytes g' gh es d' st' rr ms run relation values events cost schedule config tick done.
      apply done;[exact values|exact (proj1 (proj2 relation))].
Qed.
Theorem public_read outer_depth child_depth ticks L R m st d lb lib fk lo bound p g fuel skip_fuel
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
    (fr:bvmap 5 word) (fc:bv 32) (Q:_ -> _ -> _ -> _ -> Prop) :
  GzipGetcInvokeAU.specification resv child_depth -> 4224<=outer_depth -> 0<child_depth<=outer_depth-112 ->
  GzReadPW2.GZREAD_TICKS_W<=ticks -> pre outer_depth ticks L R m st d lb lib fk ra sp tp fc lo bound ->
  FrameOccA.sm_free L (blocks lb lib fk) 0 -> pin m tp -> handle m d lib p g -> bv_unsigned a0=p -> 0<p<2^64 ->
  gz_mode g=GZ_READ -> gz_again g=0 -> gz_have g=0 -> GzReadM.gz_serious g=false ->
  (gz_size g=0 -> gz_how g=LOOK) -> GzBoundS.gz_bndU g -> Contracts.rd_f2sA g d ->
  (GzReadM.GZ_RD_FUEL<=fuel)%nat -> (GzRdSFuel.GZ_RD_SFUEL g<=skip_fuel)%nat ->
  (forall v g' d' st' R' i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 fr' fc' mf lib',
    post outer_depth sp tp L R lb lib fk (fp d lib p g) lo m st' d' mf lib' fc' bound R' ->
    handle mf d' lib' p g' -> gz_mode g'=GZ_READ -> -1<=v<256 ->
    GzCallAU.gz_lkeepA d d' lib lib' -> GzCallAU.gz_bkeepA d d' lib (fp d lib p g) ->
    Q ((v,g'),d') st' R' (MS (mkR ra sp gp tp i0 i1 i2 s0 s1 (wz v) y1 y2 y3 y4 y5 y6 y7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 i3 i4 i5 i6) fr' (ret_pc ra) fc' None mf (seg_rom image))) ->
  impl R (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0 (fun hk=>GzRdOpsM.gzgetc_m
    StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m fuel)
    hk fuel skip_fuel fuel g) d) st Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (pc 0) fc None m (seg_rom image)).
Proof.
  intros native deep fits budget entry free pinned hand arg pos mode again empty normal fresh bounded env fuel_ok skip_ok next.
  apply (public_from GzipGetcInvokeAU.conditions outer_depth child_depth ticks L R m st d lb lib fk lo bound p g fuel skip_fuel
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc Q);
    first [apply GzipGetcInvokeAU.from_contract;exact native|assumption|apply GzipGetcInvokeAU.no_retry;assumption|apply GzipGetcInvokeAU.clear;exact conditions].
Qed.
End Frame.
