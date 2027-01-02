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

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcRetryModelAU GzipGetcRetryStateAU
  GzipGetcBufferedReturnAU GzipGetcRepresentationAU GzipGetcCallFrameAU GzipGetcFramePostAU GzipGetcUnwindAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDpostMonoAU ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzGetcAgainP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS.
Local Notation error_depth := GzStackDepthsSA.GZERROR_STACK_SA.
Local Notation error_ticks := GzOpenS.GZERROR_TICKS.
Local Notation value g := (GzRdOpsM.gz_out_at g (gz_next g)).
Local Open Scope Z_scope.
Theorem public_read outer_depth ticks L R m st d lb lib fk lo bound p g fuel skip_fuel
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
    (fr:bvmap 5 word) (fc:bv 32) (Q:_ -> _ -> _ -> _ -> Prop) :
  4224<=outer_depth -> error_depth<=outer_depth-112 ->
  error_ticks<=ticks -> pre outer_depth ticks L R m st d lb lib fk ra sp tp fc lo bound ->
  FrameOccA.sm_free L (blocks lb lib fk) 0 -> pin m tp -> handle m d lib p g -> bv_unsigned a0=p -> 0<p<2^64 ->
  gz_mode g=GZ_READ -> gz_again g<>0 -> 0<gz_have g -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  (forall v g' d' st' R' i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 fr' fc' mf lib',
    post outer_depth sp tp L R lb lib fk (fp d lib p g) lo m st' d' mf lib' fc' bound R' ->
    handle mf d' lib' p g' -> gz_mode g'=GZ_READ -> -1<=v<256 ->
    GzCallAU.gz_lkeepA d d' lib lib' ->
    Q ((v,g'),d') st' R' (MS (mkR ra sp gp tp i0 i1 i2 s0 s1 (wz v) y1 y2 y3 y4 y5 y6 y7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 i3 i4 i5 i6) fr' (ret_pc ra) fc' None mf (seg_rom image))) ->
  impl R (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0 (fun hk=>GzRdOpsM.gzgetc_m
    StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m fuel)
    hk fuel skip_fuel fuel g) d) st Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (pc 0) fc None m (seg_rom image)).
Proof.
  intros deep fits budget orig free pinned hand arg pos mode again pending wf next.
  eapply (GzipGetcRetryModelAU.public_retry resv outer_depth ticks L R m st d lb lib fk lo bound p g fuel skip_fuel);try eassumption.
  intros first fb v4 d' st' R' mx frame err schedule cfg ticks_same sys errno.
  set (top:=bv_unsigned sp) in *. set (q:=32*((top-96)/32)) in *.
  set (ret:=pc 0x1ac) in *. set (cleared:=gz_error_m g 0 None None) in *.
  destruct err as (fr' & fc' & freg & u0 & u1 & u2 & y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & u3 & u4 & u5 & u6 &
    now & lib' & -> & after & bkeep & lkeep & rep & own & lookup).
  replace (ret_pc ret) with ret by (apply bv_eq;reflexivity).
  assert (fits':0<error_depth<=outer_depth-112) by (unfold error_depth in *;lia).
  destruct (GzipGetcNestedAU.push resv outer_depth ticks L R m first st d lb lib fk lo bound fb ra sp tp fc
    s0 s1 s2 s3 s4 s5 s6 s7 s8 p g error_depth error_ticks ret deep fits' budget eq_refl orig pinned hand frame)
    as (entered & child_pin & present & safe & high & unsigned). fold top q in entered,safe,unsigned.
  assert (align:(bv_unsigned (wz q)-error_depth) mod 8=0)
    by (rewrite unsigned;unfold q,error_depth;Z.div_mod_to_equations;lia).
  destruct (GzipGetcRetryStateAU.reenter resv error_depth error_ticks error_depth L R R' first st d lb lib (fake fb::fk) ret (wz q) tp fc lo bound
    p g st' d' now lib' fc' ltac:(lia) align entered child_pin mode present schedule cfg ticks_same after rep own)
    as (resume & pin' & updated & whole). fold cleared in updated.
  assert (read:gz_mode cleared=GZ_READ) by exact mode. assert (have:0<gz_have cleared) by exact pending.
  pose proof (proj1 (proj1 resume)) as hp. pose proof whole as [(pk & inv & _) _].
  pose proof (GzipGetcRepresentationAU.pending L R' (ModelA.psa_m st') lb lib' (fake fb::fk) now d' p cleared hp updated read have)
    as (_ & _ & byte_ok & _).
  apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD R' _ ZHooksD.G0 _ (value cleared,GzRdOpsM.gz_take1 cleared) d' st').
  { intros. unfold GzGetcAgainP.kA. rewrite (proj2 (Z.eqb_neq (gz_have cleared) 0) ltac:(lia)). reflexivity. }
  eapply GzipGetcBufferedReturnAU.read_byte with (L:=L) (st:=ModelA.psa_m st') (d:=d') (g:=cleared)
    (lb:=lb) (lib:=lib') (fk:=fake fb::fk);try solve [eassumption|lia].
  intros mm addr j1 j2 j3 valid wm writes current count ptr position.
  pose proof (GzipGetcRetryStateAU.buffered_stores resv error_depth error_ticks L R R' first now mm st st' d d' lb lib lib' (fake fb::fk)
    ret (wz q) tp fc fc' lo bound p g cleared entered child_pin present whole updated schedule cfg ticks_same ltac:(lia) writes wm valid) as stored.
  assert (done:post error_depth (wz q) tp L R lb lib (fake fb::fk) (fun a=>fp d lib p g a \/ GzReadP.in_buf (fb+32) 1 a)
    lo first st' d' mm lib' fc' bound R').
  { eapply GzDpostMonoAU.gz_call_post_monoA;[apply C.gzc_apres_monoA|exact stored|auto]. }
  pose proof (GzipGetcCallFrameAU.keep resv error_depth error_ticks L R R' first mm st d lb lib (fake fb::fk)
    ret (wz q) tp fc lo bound p g (fb+32) st' d' lib' fc' entered (proj1 fits') present done) as unchanged.
  rewrite unsigned in unchanged. pose proof done as [(_ & _ & _ & _ & active & _) _].
  eapply (GzipGetcUnwindAU.retire resv outer_depth ticks L R R' m first mm st st' d d' lb lib lib' fk lo bound _ fb p (GzRdOpsM.gz_take1 cleared));
    try eassumption.
  intros mf valid' kept released_writes outside released final. apply evtF_done.
  eapply next;try solve [exact final|exact read|lia|exact lkeep].
  eapply (GzipGetcFramePostAU.finish resv outer_depth error_depth ticks L R R' m first mm mf st st' d d' lb lib lib' fk lo bound fb);
    eassumption.
Qed.
End Frame.
