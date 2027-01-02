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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookInitGrantedAU GzipLookCopyServiceAU GzipLookCopyFinishAU
  GzipLookInitBytesAU GzipLookInitRefillAU GzipLookInitFoldAU GzipLookInitScheduleAU
  GzipReadModeAU GzipLookInitCellsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftSKitA GzDpostSeqAU GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipLookCopyModel GzipLookRawModel GzBoundS GzReadRunPf GzReadF2Keep GzRdErrno.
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

Local Notation rd:=(W.rdo_contractBKDHA heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
  C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA
  C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun L=>H.aresv_ok L resv) (C.gzc_aclientA AI)
  resv GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).


Definition selected h sys:=gz_junk h<>0 /\ gz_direct h<> -1 /\ gz_have h=0 /\
  GzBoundS.gz_sum h<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP /\ GzipLookRawModel.raw h sys.

Lemma copy {A:Type} (resource:(word->option byte)->A->Prop) (ghost:A) :
  GzipLookInitGrantedAU.service resv resource ghost selected.
Proof.
  intros D L R R1 m m1 st st1 d d1 lb lib lib1 fk ra sp gp tp fc fc1 lo B p g h pad
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c4 c7 c8 c9 c10 c11 t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr
    top saved start local deep original own allocation growth include_ mapped entry pinned retained current [file [wf erange]] msg read span mode size no_copy empty kept11 frame width
    [junk [direct [oldhave [bounded raw]]]].
  pose proof ((proj1 (proj2 (proj1 current))) mode) as [rh _].
  set (refill:=fun hk=>GzipLookAvailModel.refill hk h). set (look:=fun hk=>GzReadFuel.rd_look StrError.strerror_m hk h).
  destruct (GzReadRunPf.gz_avail_runW h (conj rh msg) read size (ZHooksS.gs0 d1) wf)
    as ([code hx] & gs & es & ran & log & schedule & cfg & events & tick & cost & req & peak & wf' & [[[newrh msg'] _] [wb' _]]).
  destruct (GzipLookRawModel.outcome ZHooksD.G0 h (DState.d_alloc_n d1) (DState.d_sched32 d1) (DState.d_cfg d1) _ _ [] code hx gs rh size raw ran)
    as (-> & (positive & sniff & header) & have & output & names & position & skip & silent).
  pose proof (GzipLookCopyModel.look ZHooksD.G0 h (ZHooksS.gs0 d1) hx gs ltac:(lia) junk direct positive sniff header ran) as looked.
  pose proof (GzReadF2Keep.avail_f2 ZHooksD.G0 h (ZHooksS.gs0 d1) (0,hx) gs file ran) as f2'.
  pose proof (GzRdErrno.gz_avail_errno ZHooksD.G0 h (ZHooksS.gs0 d1) (0,hx) gs erange ran) as erange'.
  set (stage:=fun r=>GzipLookInitRefillAU.resumed resource ghost D L R1 m1 d1 lb lib1 fk sp gp tp lo B p h saved c9 c10 c11 (fst r) (snd r)).
  assert (called:impl R1 (lift refill d1) st1 stage start).
  { eapply GzipLookInitRefillAU.call;[exact local|exact deep|exact entry|exact pinned|exact retained|exact current|exact span|exact mode|exact size|
       exact no_copy|exact empty|now right|exact frame|exact width]. }
  set (dx:=ZliftSKitP.zexit gs d1).
  pose proof (proj1 (ZliftSKitA.zliftS_unfoldA (ModelA.amallocD resv) ModelA.afreeD R1 _ ZHooksD.G0 refill d1 (0,hx) gs st1 stage start ran) called) as read_run.
  rewrite silent in read_run. change (evtF image R1 (stage ((0,hx),dx) st1 R1) start) in read_run.
  apply (proj2 (ZliftSKitA.zliftS_unfoldA (ModelA.amallocD resv) ModelA.afreeD R1 _ ZHooksD.G0 look d1 (0,GzipLookCopyModel.state hx) gs st1 _ start looked)).
  rewrite silent. eapply evtF_cut;[exact read_run|]. intros after
    (v4 & v7 & v8 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fr' & fcx & mx & libx &
      -> & primary & shadow & saved' & prior & kept & live & repr & map & held).
  assert (depth:frame_size+4096<=D) by (change (frame_size+208+32768<=D) in deep;lia).
  assert (none:gz_have hx=0) by (rewrite have;exact oldhave).
  eapply evtF_mono.
  - eapply (GzipLookCopyServiceAU.run resv resource ghost D GzReadP.GZAVAIL_TICKS_S L R1 m1 st1 d1 lb lib1 fk ra sp gp tp fc1 lo B p h
      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 hx dx st1 R1 pad v4 v7 v8 c9 c10 c11 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 fr' fcx mx libx);
      assumption.
  - intros last copied.
    assert (bound:gz_pos hx+gz_skip hx+gz_avail_in hx<=GZ_OFF_MAX).
    { pose proof newrh as (_ & _ & _ & _ & _ & cover & _). pose proof (GzReadM.gz_rhinv_want hx newrh) as [_ max].
      change (0<=gz_avail_in hx<=gz_size hx) in cover. rewrite position,skip.
      change (gz_pos h+gz_skip h+gz_have h<=2^62+2^21) in bounded;change (gz_pos h+gz_skip h+gz_avail_in hx<=2^63-1);lia. }
    destruct (GzipLookCopyFinishAU.finish_budget resv resource local ghost D GzReadP.GZAVAIL_TICKS_S L R1 m1 st1 d1 lb lib1 fk ra sp gp tp fc1 lo B p h
      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 hx dx st1 R1 last depth entry none names bound msg' wb' copied) as (inner & msg2 & wb2).
    destruct inner as (x0 & x1 & x2 & x1' & x2' & x3' & x4' & x5' & x6' & x7' & x3 & x4 & x5 & x6 & ff & fcf & mf & libf &
      -> & finish & keptf & livef & repf & mapf & heldf).
    destruct (GzipLookInitFoldAU.joined resv D GzReadP.GZLOOK_TICKS_S L R R1 R1 m m1 mf st st1 st1 d d1 dx lb lib lib1 libf fk lo B ra sp tp fc fc1 fcf p g h (GzipLookCopyModel.state hx)
      ltac:(unfold frame_size in depth;lia) original own allocation growth include_ mapped finish keptf mapf) as (parent & keeps & keys).
    split.
    + do 18 eexists;split;[reflexivity|exact (conj parent (conj keeps (conj livef (conj repf (conj keys heldf)))))].
    + split;[|exact (conj msg2 wb2)].
      assert (fd:gz_fd (GzipLookCopyModel.state hx)=gz_fd hx) by (unfold GzipLookCopyModel.state;destruct (gz_out hx) as [[bo oo]|];reflexivity).
      unfold W.rd_f2sA,W.rd_f2A;cbn [fst snd];rewrite fd;exact (conj f2' (conj wf' erange')).
Qed.

Theorem call {Context:Type} (resource:(word->option byte)->Context->Prop)
   (local:LazyCallRegion.local_to image GzipGetsNativeFetchAU.destination resource) (ghost:Context) D p g a1 a2 :
  frame_size+208+GzStackDepthsSA.GZERROR_STACK_SA<=D -> gz_size g=0 -> (gz_junk g<>0 /\ gz_direct g<> -1) ->
  rd D GzReadP.GZLOOK_TICKS_S AddrAUS.f_gz_look (fun hk=>GzReadFuel.rd_look StrError.strerror_m hk g) fst p g
    (fun a0 b c _=>bv_unsigned a0=p /\ b=a1 /\ c=a2)
    (fun h=>GzReadM.gz_rinv h /\ GzReadRun.gz_wq h /\ GzReadRun.gz_ui h /\ GzReadRun.gz_msgok h /\ GzReadRun.gz_rdWB h /\ gz_how h<>COPY /\ GzBoundS.gz_sum h<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP)
    (fun d=>W.rd_f2sA g d /\ GzipLookInitScheduleAU.permits d /\ GzipLookInitBytesAU.first false g (DslZlibS.zt_sys (DState.d_t d))) (fun m _ tp=>pin m tp /\ resource m ghost) GzReadP.no_buf snd
    (fun r dx=>W.rd_f2sA (snd r) dx)
    (fun r _ table0 mx table1=>W.rd_hpostW2A gd gi snd p r mx table1 /\ W.blk_mkeepA g (snd r) table0 table1 /\
       GzReadRun.gz_msgok (snd r) /\ GzReadRun.gz_rdWB (snd r) /\ resource mx ghost).
Proof.
  intros deep zero [junk direct] L R d st lb lib fk m ra sp gp tp t0 t1 t2 s0 s1 a0 b c a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 fr fc lo B args entry physical owned [[rh have] [wq [ui [msg [wb [nc bound]]]]]] selection scratch apart clients.
  pose proof (GzipLookInitGrantedAU.call resv resource local ghost D p g a1 a2 selected (GzipLookInitBytesAU.first false g) deep zero
    ltac:(intros bi fi bo fo z ist sys observed;exact (conj junk (conj direct (conj have (conj bound (GzipLookInitBytesAU.selects false g sys bi fi bo fo (GzInf z ist) observed)))))) (copy resource ghost)) as execute.
  exact (execute L R d st lb lib fk m ra sp gp tp t0 t1 t2 s0 s1 a0 b c a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 fr fc lo B args entry physical owned (conj rh (conj wq (conj ui (conj msg (conj wb nc))))) selection scratch apart clients).
Qed.
Definition with_read_buffer:=call GzipGetsNativeFetchAU.read_buffer GzipGetsNativeFetchAU.read_buffer_local.
End Caller.
