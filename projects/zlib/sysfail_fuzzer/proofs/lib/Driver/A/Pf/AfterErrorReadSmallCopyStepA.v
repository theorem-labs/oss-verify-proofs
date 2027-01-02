(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadAfterErrorBudgetA.
 
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzReadM GzipReadSmallCopyModel GzipReadSmallCopyError
  GzipReadFileErrorModel GzipReadFileRetryModel GzipBufferedRead StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallA GzCallInstSA GzOpenSA GzDpostMonoA GzDpostSeqA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require AfterErrorReadFileLoopRunA GzipReadFileHandleA GzipReadFileFrameA AfterErrorReadFileReportedReturnA.
Import ListNotations. Local Open Scope Z_scope.
Module Small := GzipReadSmallCopyModel.
Module Run := AfterErrorReadFileLoopRunA.
Module C := GzCallInstSA.
Local Notation count bs := (Z.of_nat (length bs)).
Local Notation sy d := (DslZlibS.zt_sys (DState.d_t d)).
Local Notation state := GzipReadFileFrameA.state.
Local Notation ablk := (AsanCtrl.aptr*Z*Z)%type.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation X d lib p g n := (fun a=>gzfpA (bmapA (DState.d_blocks d) lib) p g a \/ GzReadP.in_buf AddrAS.d_sc_io n a).

Definition amount (len:Z) (bytes:list Z) := Z.min len (count bytes).
Definition joined len (prior bytes:list Z) := prior++firstn (Z.to_nat (amount len bytes)) bytes.
Definition moved len g bo oo r bytes := let k:=amount len bytes in let h:=Small.fetched g bo oo r bytes in
  if k=?0 then h else GzipBufferedRead.consumed h k.
Definition load g (d:DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) := GzLoadKitP.load_run (S (Z.to_nat (2*gz_size g))) (gz_fd g) (2*gz_size g) [] (sy d) 0.

Section Caller.
Context {rc:runConstT} (resv:list (Z*Z)) (D n:Z) (L:ABase.alayout) (R:footprint) (st:ModelA.PStateA)
  (lb lib:list ablk) (fk:list ABase.ablock) (lo B p:Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11:word).
Local Notation hdr := (Run.header resv D L R st lb lib fk lo B p n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
Local Notation ret m d g := (Run.result D L R m d lb lib fk p g n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
Local Notation post := (@GzCallA.gz_call_postA rc psegsAS (AMalloc_iface.AHEAP AI) (C.gzc_apresA AI)
  C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).

Definition ready_for (allowed:gzst->Prop) m d g prior ms :=
  let len:=n-count prior in
  0<len<2*gz_size g /\ allowed g /\ GzipReadFileHandleA.room g (len+131072) /\ hdr m d g prior ms.

Definition normal g := GzReadM.gz_serious g=false.
Definition eligible g := (GzReadM.gz_serious g && (gz_again g=?0))%bool=false.
Definition ready := ready_for normal.

Lemma fetch_status g : eligible g -> gz_err g=0 \/ gz_err g= -5 \/ gz_again g<>0.
Proof.
  intros gate. unfold eligible in gate. apply Bool.andb_false_iff in gate as [status|retry].
  - unfold GzReadM.gz_serious in status;apply Bool.negb_false_iff,Bool.orb_true_iff in status as [ok|buf];
      [left|right;left];now apply Z.eqb_eq.
  - right;right;now apply Z.eqb_neq.
Qed.

Definition outcome m d g dx out h (stop:bool) ms :=
  if stop then ret m d g (GzipReadFileRetryModel.returned n out h,dx) st R ms else
  exists final fc, hdr final dx h out ms /\ post D sp tp L R lb lib fk (X d lib p g n) lo m st dx final lib fc B R.

 
Lemma prefix m mid d di g gi dx out h stop ms fc :
  DState.d_blocks di=DState.d_blocks d -> gz_blks gi=gz_blks g -> gz_self gi=gz_self g ->
  post D sp tp L R lb lib fk (X d lib p g n) lo m st di mid lib fc B R ->
  outcome mid di gi dx out h stop ms -> outcome m d g dx out h stop ms.
Proof.
  intros table blocks self earlier last. destruct stop.
  - eapply AfterErrorReadFileReportedReturnA.prefix with (di:=di)(gi:=gi)(first:=mid)(fc:=fc)(st:=st);
      [exact table|exact blocks|exact self|exact earlier|exact last].
  - destruct last as (final & fcx & head & after). exists final,fcx;split;[exact head|].
    unfold gzfpA in after;rewrite table,blocks,self in after.
    eapply GzDpostMonoA.gz_call_post_monoA;[apply C.gzc_apres_monoA| |].
    + eapply GzDpostSeqA.gz_call_post_transA;[apply C.gzc_apres_transA|apply C.gzc_apres_monoA|apply C.gzc_apres_listA|exact earlier|exact after].
    + intros a [hit|hit];exact hit.
Qed.

Definition ordinary_for (allowed:gzst->Prop) : Prop :=
  forall m d g prior ms bo oo r bytes next err,
    let len:=n-count prior in ready_for allowed m d g prior ms -> gz_out g=Some (bo,oo) ->
    load g d=(r,bytes,next,err) -> Small.ordinary r err bytes ->
    evtF psegsAS R (outcome m d g (state d next err) (joined len prior bytes) (moved len g bo oo r bytes)
      (Small.stops len g r bytes)) ms.

Definition ordinary := ordinary_for normal.

 
Definition copied : Prop :=
  forall m d g prior ms bo oo r bytes err,
    let len:=n-count prior in let h:=Small.fetched g bo oo r bytes in
    0<=count prior<n -> n<=32768 -> len<2*gz_size g -> gz_mode g=GZ_READ -> gz_how g=COPY ->
    gz_skip g=0 -> gz_have g=0 -> gz_eof g=0 -> gz_avail_in g=0 -> gz_out g=Some (bo,oo) ->
    count oo=2*gz_size g -> count bytes<=count oo -> Small.ordinary r err bytes -> (0<r -> count bytes=count oo) ->
    GzipReadFileHandleA.room h len ->
    Run.frame resv D L R st lb lib fk lo B p n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d h prior ms ->
    evtF psegsAS R (outcome m d h d (joined len prior bytes) (moved len g bo oo r bytes) (Small.stops len g r bytes)) ms.

Definition reported_for (allowed:gzst->Prop) : Prop :=
  forall m d g prior ms bo oo r bytes next err,
    let len:=n-count prior in ready_for allowed m d g prior ms -> gz_out g=Some (bo,oo) ->
    load g d=(r,bytes,next,err) -> r<0 -> GzipReadFileErrorModel.report err bytes ->
    ImplA.implMDA R (GzOpenSA.gz_error_zA resv (Small.stored bo oo bytes (GzipReadSmallCopyError.flagged g err)) (-1) (Some (StrError.strerror_m err))
      (state d next err)) st
      (fun v sx Rx mx=>ret m d g (GzipReadSmallCopyError.drain len prior bytes (fst v),snd v) sx Rx mx /\ gz_eof (fst v)=0) ms.
Definition reported := reported_for normal.
End Caller.
