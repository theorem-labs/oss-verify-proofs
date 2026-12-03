(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Frame Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzStateBlkA LibBlkMapA GzipDecompGrowth.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailFrameAU GzipLookAvailEntryAU
  GzipLookAvailInvokeAU GzipLookAvailReturnAU GzLookWalkPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS StrError GzReadRun GzReadFuel DslZlibS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA ZliftSKitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU GzWriteSAU GzReadSAUW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require LookExistingAU 
  GzipRuntimePinAU GzipGetsNativeFetchAU.
Module W:=GzReadSAUW2.
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation handle:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation pin:=(GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU).
Import ListNotations. Local Open Scope Z_scope.
Local Notation image:=psegsAUS.
Local Notation wz:=(Z_to_bv 64).
Local Notation table d lib:=(LibBlkMapA.bmapA (DState.d_blocks d) lib).
Local Notation frame_size:=GzipLookAvailInvokeAU.frame_size.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookInitGrantedAU GzipLookResetAfterReadAU
  GzipLookInitRefillAU GzipLookInitFoldAU GzipLookInitScheduleAU
  GzipReadModeAU GzipLookInitCellsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftSKitA GzDpostSeqAU GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipLookResetModel GzipLookResetInput GzBoundS GzReadRunPf GzReadF2Keep GzRdErrno.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
Module C:=GzCallInstSAU. 
Local Notation window d lib p g := (fun a=>GzStateBlkA.gzfpA (table d lib) p g a \/ GzReadP.no_buf a).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU.
Module H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Local Notation AI:=AInstanceFSAU.AI_SA.
Local Notation heap:=(H.AHEAP AI).
Local Notation gd:=GzRepsCAU.gz_defrepCA. Local Notation gi:=GzRepsCAU.gz_infrepCA.
Section Caller.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation pre:=(GzipAvailFrameAU.pre resv).
Local Notation post:=GzipAvailFrameAU.post.
Local Notation lift:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).


Definition member h sys:=GzipLookAvailModel.input_call h /\ GzipLookResetInput.accepted h sys.
Theorem reset {A:Type} (resource:(word->option byte)->A->Prop) (ghost:A) :
  GzipLookInitGrantedAU.service resv resource ghost member.
Proof.
  intros D L R R1 m m1 st st1 d d1 lb lib lib1 fk ra sp gp tp fc fc1 lo B p g h pad
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c4 c7 c8 c9 c10 c11 t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr
    top saved start local deep original own allocation growth include_ mapped entry pinned retained current [file [wf erange]] msg read span mode size nc empty kept11 frame width
    [route accepted].
  pose proof ((proj1 (proj2 (proj1 current))) mode) as [rh _].
  set (refill:=fun hk=>GzipLookAvailModel.refill hk h). set (look:=fun hk=>GzReadFuel.rd_look StrError.strerror_m hk h).
  destruct (GzReadRunPf.gz_avail_runW h (conj rh msg) read size (ZHooksS.gs0 d1) wf)
    as ([code hx] & gs & es & ran & log & schedule & cfg & events & tick & cost & req & peak & wf' & [[[newrh msg'] _] [wb' _]]).
  destruct (GzipLookResetInput.outcome ZHooksD.G0 h (DState.d_alloc_n d1) (DState.d_sched32 d1) (DState.d_cfg d1) _ _ [] code hx gs rh size accepted ran)
    as (-> & suited & sizeeq & stream_eq & self & names & tick_eq & silent).
  destruct (GzReadM.gz_rhinv_bufs h rh ltac:(lia)) as [_ [_ (z & ist & stream0)]].
  assert (stream:gz_strm hx=GzInf z ist) by (rewrite stream_eq;exact stream0).
  set (target:=GzipLookResetModel.commit (GzipLookResetInput.flag h hx) hx (GzipLookResetModel.value ist z)).
  pose proof (GzipLookResetInput.look ZHooksD.G0 h hx z ist (ZHooksS.gs0 d1) gs size route suited ran stream (proj1 (proj1 (proj2 read) _ _ stream0))) as looked.
  pose proof (GzReadF2Keep.avail_f2 ZHooksD.G0 h (ZHooksS.gs0 d1) (0,hx) gs file ran) as f2'.
  pose proof (GzRdErrno.gz_avail_errno ZHooksD.G0 h (ZHooksS.gs0 d1) (0,hx) gs erange ran) as erange'.
  set (stage:=fun r=>GzipLookInitRefillAU.resumed resource ghost D L R1 m1 d1 lb lib1 fk sp gp tp lo B p h saved c9 c10 c11 (fst r) (snd r)).
  assert (called:impl R1 (lift refill d1) st1 stage start).
  { assert (input:gz_junk h=0 \/ gz_direct h<> -1).
    { destruct (Z.eq_dec (gz_junk h) 0) as [zero|junk];[now left|right;exact (proj2 route junk)]. }
    eapply GzipLookInitRefillAU.call;[exact local|exact deep|exact entry|exact pinned|exact retained|exact current|exact span|exact mode|exact size|
      exact nc|exact empty|exact input|exact frame|exact width]. }
  set (dx:=ZliftSKitP.zexit gs d1).
  pose proof (proj1 (ZliftSKitA.zliftS_unfoldA (ModelA.amallocD resv) ModelA.afreeD R1 _ ZHooksD.G0 refill d1 (0,hx) gs st1 stage start ran) called) as read_run.
  rewrite silent in read_run. change (evtF image R1 (stage ((0,hx),dx) st1 R1) start) in read_run.
  apply (proj2 (ZliftSKitA.zliftS_unfoldA (ModelA.amallocD resv) ModelA.afreeD R1 _ ZHooksD.G0 look d1 (0,target) gs st1 _ start looked)).
  rewrite silent. eapply evtF_cut;[exact read_run|]. intros after resumed.
  change (frame_size+208+32768<=D) in deep.
  assert (depth:frame_size+A_irwStmt.IR_STACK_A<=D) by
    (assert (A_irwStmt.IR_STACK_A<=32768) by (apply Z.leb_le;reflexivity);lia).
  eapply evtF_mono.
  - eapply (GzipLookResetAfterReadAU.restore resv resource local ghost D GzReadP.GZAVAIL_TICKS_S L R1 m1 st1 d1 lb lib1 fk ra sp gp tp fc1 lo B p h
       s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 hx z ist dx st1 R1 after pad c9 c10 c11);
     first [exact depth|exact kept11|exact entry|exact pinned|exact (proj1 (proj1 current))|exact suited|exact stream|exact self|exact names|exact wb'|
       exact tick_eq|exact resumed|reflexivity|apply Z.le_refl|lia].
  - intros last [inner wb2].
    destruct inner as (x0 & x1 & x2 & x1' & x2' & x3' & x4' & x5' & x6' & x7' & x3 & x4 & x5 & x6 & ff & fcf & mf & libf &
      -> & finish & keptf & livef & repf & mapf & heldf).
    destruct (GzipLookInitFoldAU.joined resv D GzReadP.GZLOOK_TICKS_S L R R1 R1 m m1 mf st st1 st1 d d1 dx lb lib lib1 libf fk lo B ra sp tp fc fc1 fcf p g h target
      ltac:(unfold frame_size in deep;lia) original own allocation growth include_ mapped finish keptf mapf) as (parent & keeps & keys).
    split.
    + do 18 eexists;split;[reflexivity|exact (conj parent (conj keeps (conj livef (conj repf (conj keys heldf)))))].
    + unfold target;destruct (GzipLookResetModel.value ist z) as [[ist' z'] status];exact (conj (conj f2' (conj wf' erange')) (conj msg' wb2)).
Qed.
End Caller.
