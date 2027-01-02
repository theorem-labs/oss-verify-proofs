(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompStaticOutputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU GzCallInstSAU GzCallAU
  GzWriteSAU GzRepsCAU GzDpostSeqAU GzStateKeepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzRdOpsNrPfAU WriterHandleAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzReadSAUW2 GzOpenSAU GzKeepTransAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KillKeepSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GlobalShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcRetryComposeAU PublicWriteFrameAU.
Local Notation tab d lib := (LibBlkMapA.bmapA (DState.d_blocks d) lib).
Local Notation fp d lib p g := (GzStateBlkA.gzfpA (tab d lib) p g).
Local Notation cleared g := (gz_error_m g 0 None None).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDpostMonoAU LocPin0InstSAU PinnedSequenceAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzipErrorDeniedAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzWriteIdlePfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadRetryErrorAU GzipReadRetryInputAU GzipReadRetryFrameAU GzipReadRetryFactsAU
 GzipReadRetryTraceAU GzipRuntimePinAU GzipPrintShadowAU GzLocpinXsysTopAU CharErrorStateAU GzipReadRetrySequenceAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadFacts GzReadRunPf GzReadM StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Cells Mem Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
Local Notation X d lib p g dest n := (fun a=>fp d lib p g a \/ GzReadP.in_buf dest n a).
Local Notation io := AddrAUS.d_sc_io.
Local Notation thread := (wz GzCallInstSAU.gzc_RATPA).
Local Notation loc := AciLocaleSAU.LOCP_SAU.
Local Notation pin m := (GzipRuntimePinAU.pin psegsAUS loc m thread).
Local Notation pc z := (wz (AddrAUS.f_gzread+z)).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2.
Local Notation tc := GzReadPW2.GZREAD_TICKS_W.
Local Notation dp := GzStackDepthsSA.GZERROR_STACK_SA.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2 GzOpenS.
Local Ltac num := first [apply Z.leb_le;reflexivity|apply Z.ltb_lt;reflexivity|reflexivity].
Section Nested.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation pre := (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi (AMalloc_iface.AHEAP AI) GzCallInstSAU.gzc_sched_repA
  GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA
  ArmStmtSAU.atraces_okA (fun l=>AMalloc_iface.aresv_ok l resv)).
Local Notation post := (@GzCallAU.gz_call_postA rc psegsAUS (AMalloc_iface.AHEAP AI) (GzCallInstSAU.gzc_apresA AI)
  GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
  GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA).
Lemma next_budget D T Tnew L R Rx m now st sx d dx lb lib libx fk ra sp fc fcx lo B p g dest n site :
  bv_unsigned site mod 2=0 ->
  0<D -> GzipDecompStaticOutputAU.inside dest n -> pre D T L R m st d lb lib fk ra sp thread fc lo B -> pin m -> handle m d lib p g ->
  post D sp thread L R lb lib fk (X d lib p g dest n) lo m sx dx now libx fcx B Rx ->
  DState.d_sched32 dx=DState.d_sched32 d -> DState.d_cfg dx=DState.d_cfg d -> DState.d_alloc_n d<=DState.d_alloc_n dx -> DState.d_alloc_n dx+Tnew<2^31 ->
  pre D Tnew L Rx now sx dx lb libx fk site sp thread fcx lo B /\ pin now.
Proof.
  intros even deep width entry pinned hand after sch cfg count budget. destruct width as [lower upper].
  assert (off:forall a,GzipRuntimePinAU.region loc thread a -> ~ X d lib p g dest n a).
  { intros x fixed [use|buf].
    - eapply (GzipErrorDeniedAU.heap_off_pin resv D T L R m st d lb lib fk ra sp thread fc lo B (fp d lib p g) entry);[|exact fixed|exact use].
      intros a hit. destruct (WriterHandleAU.hnd_fp_blkA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA _ p g lib m a (proj1 (proj1 hand)) (proj2 hand) hit)
        as (k & member & range);exists k;split;[apply in_or_app;now right|exact range].
    - destruct fixed as [[tls|locale]|[prefix|pointer]];unfold GzReadP.in_buf in buf.
      + assert (io+32769<=bv_unsigned thread-48) by num;lia.
      + assert (loc+48<=io \/ io+32769<=loc+40) by (first [left;num|right;num]);lia.
      + pose proof (GzipPrintShadowAU.prefix_bounds x prefix) as (_ & above & _). assert (io+32769<=ABase.AIMG_HI) by num;lia.
      + unfold GzipInterceptorPointerAU.byte_at in pointer.
        assert (io+32769<=AddrAUS.d__ZN14__interception13real_strerrorE \/ AddrAUS.d__ZN14__interception13real_strerrorE+8<=io) by (first [left;num|right;num]);lia. }
  assert (carry:GzipRuntimePinAU.call_law psegsAUS (GzCallInstSAU.gzc_apresA AI) GzCallInstSAU.gzc_RATPA loc).
  { apply GzipRuntimePinAU.across_call;[|exact GzipRuntimePinAU.native_client].
    eapply LocPin0InstSAU.gzc_locpin0_apresA;first
      [solve [split;apply Z.leb_le;reflexivity]|solve [rewrite AInstanceFSAU.AI_SA_aci;apply GlobalShadowAU.covb_ok;vm_compute;reflexivity]|
       solve [split;rewrite AInstanceFSAU.AI_SA_aci;apply GlobalShadowAU.covb_ok;vm_compute;reflexivity]]. }
  exact (PinnedSequenceAU.gz_call_pre_nextA psegsAUS AddrAUS.img_lo AddrAUS.img_hi (AMalloc_iface.AHEAP AI) (GzCallInstSAU.gzc_apresA AI)
      GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA
      GzCallInstSAU.gzc_sys_fpA GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun l=>AMalloc_iface.aresv_ok l resv) loc
      GzCallInstSAU.gzc_sys_pre_lawA GzCallInstSAU.gzc_sys_nextA GzCallInstSAU.gzc_errno_nextA carry (GzipRuntimePinAU.outside_controls loc GzLocpinXsysTopAU.gzv_top_locpin_xsysAU)
      GzCallInstSAU.gzc_errno_zapartA ltac:(num) ltac:(num) D T D Tnew L R Rx m st d lb lib fk ra site sp thread fc lo B
      (X d lib p g dest n) sx dx now libx fcx entry pinned after off ltac:(lia) even sch cfg count budget).
Qed.
End Nested.
