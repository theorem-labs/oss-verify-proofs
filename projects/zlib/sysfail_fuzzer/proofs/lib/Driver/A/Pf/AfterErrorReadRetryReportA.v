(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadAfterErrorBudgetA.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ArmStmtSA GzCallInstSA GzCallA
  GzWriteSA GzRepsCA GzDpostSeqA GzStateKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzRdOpsNrPfA WriterHandleA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module Heap := AMalloc_iface.
Local Notation wz := (Z_to_bv 64).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzReadSAW2 GzOpenSA GzKeepTransA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require KillKeepSA AciRowsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetcRetryComposeA PublicWriteFrameA.
Local Notation tab d lib := (LibBlkMapA.bmapA (DState.d_blocks d) lib).
Local Notation fp d lib p g := (GzStateBlkA.gzfpA (tab d lib) p g).
Local Notation cleared g := (gz_error_m g 0 None None).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzDpostMonoA LocPin0InstSA PinnedSequenceA GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzipErrorDeniedA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzWriteIdlePfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadRetryErrorA GzipReadRetryInputA GzipReadRetryFrameA GzipReadRetryFactsA
 GzipReadRetryTraceA GzipRuntimePinA GzipPrintShadowA GzVprintfTopLawsA CharErrorStateA GzipReadRetrySequenceA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadFacts GzReadRunPf GzReadM StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplAKit ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Cells Mem Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
Local Notation X d lib p g n := (fun a=>fp d lib p g a \/ GzReadP.in_buf AddrAS.d_sc_io n a).
Local Notation io := AddrAS.d_sc_io.
Local Notation thread := (wz C.gzc_RATPA).
Local Notation loc := AciLocaleSA.LOCP_SA.
Local Notation pin m := (GzipRuntimePinA.pin psegsAS loc m thread).
Local Notation pc z := (wz (AddrAS.f_gzread+z)).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2.
Local Notation tc := GzipReadAfterErrorBudgetA.remaining.
Local Notation dp := GzStackDepthsSA.GZERROR_STACK_SA.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2 GzOpenS.
Local Ltac num := first [apply Z.leb_le;reflexivity|apply Z.ltb_lt;reflexivity|reflexivity].
Section Nested.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation pre := (@GzCallA.gz_call_preA rc psegsAS AddrAS.img_lo AddrAS.img_hi (Heap.AHEAP AI) C.gzc_sched_repA
  C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
  ArmStmtSA.atraces_okA (fun l=>Heap.aresv_ok l resv)).
Local Notation post := (@GzCallA.gz_call_postA rc psegsAS (Heap.AHEAP AI) (C.gzc_apresA AI)
  C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA
  C.gzc_rt_cellsA C.gzc_glob_shzA).
Lemma next_budget D T Tnew L R Rx m now st sx d dx lb lib libx fk ra sp fc fcx lo B p g n site :
  bv_unsigned site mod 2=0 ->
  0<D -> 0<=n<=32768 -> pre D T L R m st d lb lib fk ra sp thread fc lo B -> pin m -> handle m d lib p g ->
  post D sp thread L R lb lib fk (X d lib p g n) lo m sx dx now libx fcx B Rx ->
  DState.d_sched32 dx=DState.d_sched32 d -> DState.d_cfg dx=DState.d_cfg d -> DState.d_alloc_n d<=DState.d_alloc_n dx -> DState.d_alloc_n dx+Tnew<2^31 ->
  pre D Tnew L Rx now sx dx lb libx fk site sp thread fcx lo B /\ pin now.
Proof.
  intros even deep width entry pinned hand after sch cfg count budget.
  assert (off:forall a,GzipRuntimePinA.region loc thread a -> ~ X d lib p g n a).
  { intros x fixed [use|buf].
    - eapply (GzipErrorDeniedA.heap_off_pin resv D T L R m st d lb lib fk ra sp thread fc lo B (fp d lib p g) entry);[|exact fixed|exact use].
      intros a hit. destruct (WriterHandleA.hnd_fp_blkA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA _ p g lib m a (proj1 (proj1 hand)) (proj2 hand) hit)
        as (k & member & range);exists k;split;[apply in_or_app;now right|exact range].
    - destruct fixed as [[tls|locale]|prefix];unfold GzReadP.in_buf in buf.
      + assert (io+32768<=bv_unsigned thread-48) by num;lia.
      + assert (loc+48<=io \/ io+32768<=loc+40) by (first [left;num|right;num]);lia.
      + pose proof (GzipPrintShadowA.prefix_bounds x prefix) as (_ & above & _). assert (io+32768<=ABase.AIMG_HI) by num;lia. }
  assert (carry:GzipRuntimePinA.call_law psegsAS (C.gzc_apresA AI) C.gzc_RATPA loc).
  { apply GzipRuntimePinA.across_call;[|exact GzipPrintShadowA.prefix_client].
    eapply LocPin0InstSA.gzc_locpin0_apresA;first
      [solve [split;apply Z.leb_le;reflexivity]|solve [rewrite AInstanceFSA.AI_SA_aci;apply AciRowsSA.covb_ok;vm_compute;reflexivity]|
       solve [split;rewrite AInstanceFSA.AI_SA_aci;apply AciRowsSA.covb_ok;vm_compute;reflexivity]]. }
  exact (PinnedSequenceA.gz_call_pre_nextA psegsAS AddrAS.img_lo AddrAS.img_hi (Heap.AHEAP AI) (C.gzc_apresA AI)
      C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA
      C.gzc_sys_fpA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSA.atraces_okA (fun l=>Heap.aresv_ok l resv) loc
      C.gzc_sys_pre_lawA C.gzc_sys_nextA C.gzc_errno_nextA carry (GzipRuntimePinA.outside_controls loc GzVprintfTopLawsA.gzv_top_locpin_xsysA)
      C.gzc_errno_zapartA ltac:(num) ltac:(num) D T D Tnew L R Rx m st d lb lib fk ra site sp thread fc lo B
      (X d lib p g n) sx dx now libx fcx entry pinned after off ltac:(lia) even sch cfg count budget).
Qed.
Lemma next_at D L R Rx m now st sx d dx lb lib libx fk ra sp fc fcx lo B p g n site :
  bv_unsigned site mod 2=0 ->
  0<D -> 0<=n<=32768 -> pre D tc L R m st d lb lib fk ra sp thread fc lo B -> pin m -> handle m d lib p g ->
  post D sp thread L R lb lib fk (X d lib p g n) lo m sx dx now libx fcx B Rx ->
  DState.d_sched32 dx=DState.d_sched32 d -> DState.d_cfg dx=DState.d_cfg d -> DState.d_alloc_n d<=DState.d_alloc_n dx<=DState.d_alloc_n d+8 ->
  pre D GzOpenS.GZERROR_TICKS L Rx now sx dx lb libx fk site sp thread fcx lo B /\ pin now.
Proof.
  intros even deep width entry pinned hand after sch cfg count.
  pose proof entry as [_ (_ & _ & _ & _ & _ & _ & _ & _ & ticks & _)].
  eapply (next_budget D tc GzOpenS.GZERROR_TICKS L R Rx m now st sx d dx lb lib libx fk ra sp fc fcx lo B p g n site);
    first [eassumption|unfold tc,GzOpenS.GZERROR_TICKS in *;lia].
Qed.
End Nested.
