(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Walk Cells Frame ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU SAUSpFrame GzHandleSAU ShadowA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzWriteSAU GzRepsCAU LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA GzRhinvCAU LibRepA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrGetsContextAU DriverAstrRepAU GzipGetsOneInputsAU GzipGetsPublicEntryAU GzipRuntimePinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzOpenSAU GzCallInstSAU stage_siteSA_io_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsRetryEntryAU GzipGetsRetryCallAU GzipGetsNativeFetchAU
  GzipGetcIdleAU GzipGetcCallerAU BufferContractAU.
Import ListNotations.
Local Open Scope Z_scope.

Module Op := SA_A43_proof.
Module I := GzipGetsOneInputsAU.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAUS.d_sc_io.
Local Notation ret := (wz DriverAstrGetsContextAU.SA43_RET_GETS).
Local Notation back := (wz (AddrAUS.f_gzgets+268)).
Local Notation thread := (wz RATP_A).
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsRetryTraceAU GzipGetsSkipTraceAU GzipFetchCallerFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS GzReadSzPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU.
Module Saved := GzipFetchCallerFrameAU.
Module Trace := GzipGetsSkipTraceAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsRetryActionAU GzipGetsRetryFrameAU GzipGetsFetchFrameAU GzipReadBufferLoopEndAU GzipReadFieldsAU.
Module Action := GzipGetsRetryActionAU.
Module Frame := GzipGetsFetchFrameAU.
Module Entry := GzipGetsRetryEntryAU.
Module Call := GzipGetsRetryCallAU.
Module Fetch := GzipGetsNativeFetchAU.
Module C := GzCallInstSAU.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation table d lib := (LibBlkMapA.bmapA (d_blocks d) lib).
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation pre := GzipGetcCallerAU.pre.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsRetryPreparedAU GzipGetsRetryNextAU GzipGetsLineResumeAU GzipGetsSeekFrameAU GzipReadBufferLoopFrameAU.
Module Prepared := GzipGetsRetryPreparedAU.
Module Line := GzipGetsLineResumeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsSeekHeadAU.
Definition site (F:actxA) (FB p n:Z) (s9 s10:word) (last:machine_state) :=
  let top:=ac_s1 F in let mf:=ms_mem last in let fcx:=ms_fcsr last in exists t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr,
  last=MS (GzipGetsSeekHeadAU.skip_args (wz(top-144)) (wz(ac_gp F)) thread t0 t1 t2 (wz n) (wz 0) p
    a2 a3 a4 a5 a6 a7 (wz(shadow_of FB)) (wz FB) (wz io) (wz p) (wz(FB+208)) s9 (wz SHB) (wz(V_A F)) t3 t4 t5 t6)
    fr (wz AddrAUS.f_gz_skip) fcx None mf (seg_rom psegsAUS).

Theorem enter {rc:runConstT} resv D T F FB R d s m c p g n fc h dx sx Rx ms :
  4368<=D -> 1<=n<=32768 -> 0<gz_skip h<2^63 ->
  Prepared.ready resv D T F FB R d s m c p g n fc h dx sx Rx ms ->
  evtF psegsAUS Rx (fun last=>Line.with_frame resv D 1 T F FB R d s m c p g n fc h dx sx Rx last (site F FB p n)) ms.
Proof.
  intros depth width amount (la & lib & libx & junk & s9 & old & opened & hand0 & before & tracked & parent & pin &
    updated & saves & data & topw & skip & model & sys & errno & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & machine).
  set (top:=ac_s1 F) in *. set (sp:=wz top) in *. set (L:=ac_L F) in *. set (lb:=ac_lb F++la) in *.
  set (fk:=ac_fk (arm_ctxA F FB)) in *. set (lo:=ac_lo F) in *. set (B:=ac_ab F) in *.
  set (mf:=ms_mem ms) in *. set (fcx:=ms_fcsr ms) in *.
  pose proof saves as (block & (cells & stack & valid & geo & area) & apart & hfp).
  rewrite machine. eapply evtF_mono.
  - eapply GzipGetsSeekHeadAU.from_clear;first [exact block|exact hfp|exact skip|exact amount].
  - intros last ->. exists la,lib,libx,old,junk,s9.
    refine (conj opened (conj hand0 (conj before (conj tracked (conj parent (conj pin (conj updated (conj saves (conj data (conj topw _)))))))))).
    exists t0,t1,t2,a2,a3,a4,a5,a6,a7,t3,t4,t5,t6,fr;reflexivity.
Qed.
