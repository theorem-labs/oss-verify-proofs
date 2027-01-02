(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Walk Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA DslZlibS GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallInstSA GzOpenSA GzRepsCA GzWriteSA GzDpostSeqA GzDpostMonoA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface AciLocaleSA AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzGetcAgainP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetsNativeFetchA GzipGetcCallerA GzipGetcRetryA GzipRuntimePinA GzipGetcIdleA PublicWriteFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetsRetryCallA GzipGetsRetryTraceA
  GzipUngetcClearHistoryA GzipGetsFetchFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzReadSAW2 RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS GzReadSzPf.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation heap := (H.AHEAP AI).
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
Local Notation image := psegsAS.
Local Notation loc := AciLocaleSA.LOCP_SA.
Local Notation wz := (Z_to_bv 64).
Local Notation gd := GzRepsCA.gz_defrepCA.
Local Notation gi := GzRepsCA.gz_infrepCA.
Local Notation handle := (GzWriteSA.gz_ahandleA gd gi GzRhinvCA.gz_rhinvCA).
Local Notation table d lib := (LibBlkMapA.bmapA (DState.d_blocks d) lib).
Local Notation pin := (GzipRuntimePinA.pin image loc).
Local Notation depth := GzStackDepthsSA.GZERROR_STACK_SA.
Local Notation charge := GzOpenS.GZERROR_TICKS.
Local Notation frame := GzipGetsNativeFetchA.frame_size.
Local Notation pre := GzipGetcCallerA.pre.
Local Notation returned := (@GzOpenSA.gz_error_postDA _ heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
  C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA gd gi depth).

Module F := GzipGetsFetchFrameA.
Module W := GzReadSAW2.
Local Notation post := GzipGetcIdleA.native_post.
Local Notation thread := (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.RTlsA.RATP_A).
Local Notation cleared h := (gz_error_m h 0 None None).
Local Notation err d lib p g := (GzOpenSA.gz_error_xA (table d lib) p g).
Section Caller.
Context {rc:runConstT} (resv:list (Z*Z)).
Theorem run size D T0 T Tnext L R0 m0 st0 d0 lb lib0 fk ra sp fc0 lo B p g0 R m st d lib g fc cells link gp
    t0 t1 t2 x0 x1 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 fr Q :
  let q:=wz (bv_unsigned sp-size) in
  0<size -> size mod 16=0 -> depth<=D-size -> charge<=T -> bv_unsigned link mod 2=0 ->
  bv_unsigned ra mod 2=0 -> Z.of_nat (cells_size cells)=size ->
  pre resv D T0 L R0 m0 st0 d0 lb lib0 fk ra sp thread fc0 lo B ->
  F.tracked D L lb fk lo B p 0 sp thread R0 m0 d0 lib0 g0 R m st d lib g ->
  pre resv D T L R m st d lb lib fk ra sp thread fc lo B -> pin m thread -> handle m d lib p g -> gz_mode g=GZ_READ ->
  0<p<2^64 -> mem_inv image m -> stk image m lo (bv_unsigned sp-size) -> rw_cells image m (bv_unsigned sp-size) cells ->
  GzBoundS.gz_lowU g -> GzReadSzPf.SZ0 g -> W.rd_f2sA g d -> 0<=DState.d_alloc_n d<2^31 -> DState.d_alloc_n d+Tnext<2^31 ->
  (forall dx sx Rx frx fcx u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 mx libx,
    post depth q thread L R lb lib fk (err d lib p g) lo m sx dx mx libx fcx B Rx ->
    rw_cells image mx (bv_unsigned sp-size) cells ->
    F.tracked D L lb fk lo B p 0 sp thread R0 m0 d0 lib0 g0 Rx mx sx dx libx (cleared g) ->
    pre resv D Tnext L Rx mx sx dx lb libx fk ra sp thread fcx lo B -> pin mx thread ->
    handle mx dx libx p (cleared g) -> W.rd_f2sA (cleared g) dx -> DState.d_alloc_n dx=DState.d_alloc_n d ->
    Q (cleared g,dx) sx Rx (MS (mkR link q gp thread u0 u1 u2 x0 x1 b0 b1 b2 b3 b4 b5 b6 b7
      x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 u3 u4 u5 u6) frx (ret_pc link) fcx None mx (seg_rom image))) ->
  impl R (GzOpenSA.gz_error_zA resv g 0 None d) st Q
    (MS (mkR link q gp thread t0 t1 t2 x0 x1 (wz p) (wz 0) (wz 0) a3 a4 a5 a6 a7
      x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6) fr (wz AddrAS.f_gz_error) fc None m (seg_rom image)).
Proof.
  intros q size_pos align fit charge_ok link_even even width initial history before pinned active mode ptr valid lower saved low zero files count budget finish.
  set (raw:=fun '(h,dx) sx Rx last=>h=cleared g /\
    returned link q gp thread x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 fr fc L R lb lib fk lo B p g (table d lib) m d (h,dx) sx Rx last /\
    DState.d_sched32 dx=DState.d_sched32 d /\ DState.d_cfg dx=DState.d_cfg d /\ DState.d_alloc_n dx=DState.d_alloc_n d /\
    DslZlibS.zt_sys (DState.d_t dx)=DslZlibS.zt_sys (DState.d_t d) /\ DslZlibS.zt_errno (DState.d_t dx)=DslZlibS.zt_errno (DState.d_t d)).
  destruct (proj2 before) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & [old unique] & _).
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_mono.
  - eapply (GzipGetsRetryTraceA.observe resv R m d lib p g st _ raw low zero (proj1 (proj2 files)) count old unique active).
    eapply (GzipGetsRetryCallA.run_from resv size ltac:(lia) align D T L R m st d lb lib fk ra link sp gp thread fc lo B p g
      t0 t1 t2 x0 x1 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 fr raw);
      try eassumption. intros dx sx Rx last exit schedule config spent sys errno. exact (conj eq_refl (conj exit (conj schedule (conj config (conj spent (conj sys errno)))))).
  - intros [h dx] sx Rx last (trace & -> & exit & schedule & config & spent & sys & errno).
    destruct exit as (frx & fcx & floating & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & mx & libx &
      -> & child & kept & listed & represented & owned & lookup).
    destruct (GzipUngetcClearHistoryA.state resv size D T0 T Tnext L R0 m0 st0 d0 lb lib0 fk ra sp fc0 lo B p g0 R m st d lib g fc Rx mx sx dx libx fcx cells
      size_pos align fit even width initial history before pinned active mode saved child kept listed represented owned trace
      schedule config spent ltac:(lia) files sys errno) as (slots & current & entry & pinx & hand & result).
    eapply finish; eassumption.
Qed.
End Caller.
