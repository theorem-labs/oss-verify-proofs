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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetsSeekWalkA.
Definition site (F:actxA) (FB p n:Z) (s9 s10:word) (last:machine_state) :=
  let top:=ac_s1 F in let mf:=ms_mem last in let fcx:=ms_fcsr last in exists link t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr,
  last=MS (GzipGetsSeekWalkA.seek_regs p top link (wz(ac_gp F)) thread t0 t1 t2 (wz 3) (wz 3) (wz SHB)
    a3 a4 a5 a6 a7 t3 t4 t5 t6) fr (wz(AddrAS.f_gzgets+408)) fcx None mf (seg_rom psegsAS).

Theorem enter {rc:runConstT} resv D T F FB R d s m c p g n fc h dx sx Rx ms :
  4368<=D -> 1<=n<=32768 -> 0<gz_skip h<2^63 ->
  Prepared.ready resv D T F FB R d s m c p g n fc h dx sx Rx ms ->
  evtF psegsAS Rx (fun last=>Line.with_frame resv D 1 T F FB R d s m c p g n fc h dx sx Rx last (site F FB p n)) ms.
Proof.
  intros depth width amount (la & lib & libx & junk & scratch & s9 & s10 & old & opened & hand0 & before & tracked & parent & pin &
    updated & saves & data & topw & skip & model & sys & errno & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & machine).
  set (top:=ac_s1 F) in *. set (sp:=wz top) in *. set (L:=ac_L F) in *. set (lb:=ac_lb F++la) in *.
  set (fk:=ac_fk (arm_ctxA F FB)) in *. set (lo:=ac_lo F) in *. set (B:=ac_ab F) in *.
  set (mf:=ms_mem ms) in *. set (fcx:=ms_fcsr ms) in *.
  pose proof saves as (block & (cells & stack & valid & geo & area) & apart & hfp).
  pose proof (GzipReadBufferLoopFrameA.bounds resv D T L Rx mf sx dx lb libx fk ret sp thread fcx lo B p h depth parent updated)
    as (above & cap & floor & enough & _). rewrite topw in enough.
  rewrite machine. eapply evtF_cut.
  - eapply (GzipGetsRetryNextA.after_clear Rx mf p top lo (gz_skip h) n junk scratch);first [exact block|exact hfp|exact geo|exact area|
      exact valid|exact stack|exact skip|exact cells|lia].
  - intros head (mid & short & physical & slots & changes & mono & good & short_stack).
    rewrite (proj2 (Z.eqb_neq (gz_skip h) 0) ltac:(lia)) in physical. rewrite physical.
    assert (block_mid:gz_blkA mid p).
    { eapply gz_blkA_munch;[| |exact block|exact changes].
      - assert (0<=AddrAS.img_hi) by (apply Z.leb_le;reflexivity);lia.
      - intros a hit. pose proof geo as (_ & _ & _ & limit & _). change (LayoutA.HIGHMEM_LO<=top-176) in limit.
        change (~(top-176<=a<top) /\ True). split;[|exact Logic.I]. intros [inside _].
        exact (Z.lt_irrefl _ (Z.lt_le_trans _ _ _ (proj2 hit) (Z.le_trans _ _ _ limit inside))). }
    eapply evtF_mono.
    + eapply GzipGetsSeekWalkA.start_at;first [exact block_mid|exact hfp|exact geo|exact area|exact good|exact short_stack|exact slots|lia].
    + intros last (final & last_junk & here & newslots & more & wm & validx & free).
      set (words:=GzipGetsSeekEntryA.outer F FB p n last_junk s9 s10).
      assert (all_writes:munch [(top-176,top)] mf final) by (eapply munch_trans;[exact changes|exact more]).
      assert (all_mono:wmono psegsAS mf final) by (eapply wmono_trans;[exact mono|exact wm]).
      pose proof (GzipGetsSeekFrameA.header resv D 1 T R m s d lb lib fk L ret sp thread fc lo B p n g Rx mf sx dx libx h fcx final old words
        depth ltac:(lia) before tracked parent pin updated block hfp ltac:(now rewrite topw) ltac:(now rewrite topw) data eq_refl
        ltac:(now rewrite topw) all_mono validx ltac:(now rewrite topw) ltac:(now rewrite topw)) as (keep & next & pinx & hand & saved & array).
      rewrite topw in saved. rewrite here.
      exists la,lib,libx,old,last_junk,s9,s10. refine (conj opened (conj hand0 (conj before (conj keep (conj next
        (conj pinx (conj hand (conj saved (conj array (conj topw _)))))))))).
      exists back,t0,t1,t2,a3,a4,a5,a6,a7,t3,t4,t5,t6,fr;reflexivity.
Qed.
