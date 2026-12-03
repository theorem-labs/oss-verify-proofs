(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Walk Cells Frame ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA SASpFrame GzHandleSA ShadowA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzWriteSA GzRepsCA LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA GzRhinvCA LibRepA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_walk GzipGetsOneInputsA GzipGetsPublicEntryA GzipRuntimePinA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzOpenSA GzCallInstSA stage_siteSA_io_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetsRetryEntryA GzipGetsRetryCallA GzipGetsNativeFetchA
  GzipGetcIdleA GzipGetcCallerA SA_A43_proof.
Import ListNotations.
Local Open Scope Z_scope.

Module Op := SA_A43_proof.
Module I := GzipGetsOneInputsA.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation ret := (wz SA_A43_walk.SA43_RET_GETS).
Local Notation back := (wz (AddrAS.f_gzgets+264)).
Local Notation thread := (wz RATP_A).
Local Notation lr := LibRepFullA.librepFullA.
Local Notation hp := LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetsRetryTraceA GzipGetsSkipTraceA GzipFetchCallerFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS GzReadSzPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA.
Module Saved := GzipFetchCallerFrameA.
Module Trace := GzipGetsSkipTraceA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetsRetryActionA GzipGetsRetryFrameA GzipGetsFetchFrameA GzipUngetcCallA GzipReadCallFrameA.
Module Action := GzipGetsRetryActionA.
Module Frame := GzipGetsFetchFrameA.
Module Entry := GzipGetsRetryEntryA.
Module Call := GzipGetsRetryCallA.
Module Fetch := GzipGetsNativeFetchA.
Module C := GzCallInstSA.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation table d lib := (LibBlkMapA.bmapA (d_blocks d) lib).
Local Notation gd := GzRepsCA.gz_defrepCA.
Local Notation gi := GzRepsCA.gz_infrepCA.
Local Notation pre := GzipGetcCallerA.pre.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetsRetryPreparedA GzipGetsRetryNextA GzipGetsLineResumeA GzipGetsSeekFrameA GzipGetsSeekEntryA GzipReadBufferLoopFrameA.
Module Prepared := GzipGetsRetryPreparedA.
Module Line := GzipGetsLineResumeA.
Lemma without_skip {rc:runConstT} resv D T F FB R d s m c p g n fc h dx sx Rx ms :
  4368<=D -> 1<=n<=32768 -> gz_skip h=0 ->
  Prepared.ready resv D T F FB R d s m c p g n fc h dx sx Rx ms ->
  evtF psegsAS Rx (Line.ready resv D 1 T F FB R d s m c p g n fc h dx sx Rx) ms.
Proof.
  intros depth width zero (la & lib & libx & junk & scratch & s9 & s10 & old & opened & hand0 & before & tracked & parent & pin &
    updated & saves & data & topw & skip & model & sys & errno & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & machine).
  set (top:=ac_s1 F) in *. set (sp:=wz top) in *. set (L:=ac_L F) in *. set (lb:=ac_lb F++la) in *.
  set (fk:=ac_fk (arm_ctxA F FB)) in *. set (lo:=ac_lo F) in *. set (B:=ac_ab F) in *.
  set (mf:=ms_mem ms) in *. set (fcx:=ms_fcsr ms) in *.
  rewrite zero in skip. pose proof saves as (block & (cells & stack & valid & geo & area) & apart & hfp).
  rewrite machine. eapply evtF_mono.
  - pose proof (GzipReadBufferLoopFrameA.bounds resv D T L Rx mf sx dx lb libx fk ret sp thread fcx lo B p h depth parent updated)
      as (above & cap & floor & enough & _). rewrite topw in enough.
    eapply (GzipGetsRetryNextA.after_clear Rx mf p top lo 0 n junk scratch);first [exact block|exact hfp|exact geo|exact area|
      exact valid|exact stack|exact skip|exact cells|lia].
  - intros last (mid & short & physical & slots & writes & mono & good & short_stack).
    set (words:=GzipGetsSeekEntryA.outer F FB p n short s9 s10).
    pose proof (GzipGetsSeekFrameA.header resv D 1 T R m s d lb lib fk L ret sp thread fc lo B p n g Rx mf sx dx libx h fcx mid old words
      depth ltac:(lia) before tracked parent pin updated block hfp ltac:(now rewrite topw) ltac:(now rewrite topw) data eq_refl
      ltac:(now rewrite topw) mono good ltac:(now rewrite topw) ltac:(now rewrite topw)) as (keep & next & pinx & hand & saved & array).
    rewrite topw in saved. rewrite physical;cbn [GzipGetsBufferedEntryA.setup_state ms_mem ms_fcsr].
    exists la,lib,libx,old,short,s9,s10. refine (conj opened (conj hand0 (conj before (conj keep (conj next (conj pinx (conj hand (conj saved (conj array (conj topw _)))))))))).
    exists back,t0,t1,t2,(wz SHB),(wz(p+120)),(wz 0),a1,a2,a3,a4,a5,a6,a7,(wz 2),(wz (FB+208)),(wz n),s9,s10,(wz (shadow_of p+14)),t3,t4,t5,t6,fr.
    reflexivity.
Qed.
