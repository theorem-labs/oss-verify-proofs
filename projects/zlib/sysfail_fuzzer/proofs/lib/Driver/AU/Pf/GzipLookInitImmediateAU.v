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
  GzipLookAvailInvokeAU GzipLookAvailReturnAU GzipLookInitRefillAU GzLookWalkPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS StrError GzReadRun GzReadFuel GzReadRunPf GzReadF2Keep
  GzRdErrno DslZlibS GzipLookAvailModel GzipLookAvailImmediateModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA ZliftSKitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU GzWriteSAU GzReadSAUW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require LookExistingAU GzipLookInitTerminalAU GzipGetcReadTraceAU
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
Section Caller.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation pre:=(GzipAvailFrameAU.pre resv).
Local Notation post:=GzipAvailFrameAU.post.
Local Notation lift:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).

Theorem call {Context:Type} (resource:(word->option byte)->Context->Prop) (ghost:Context)
    D L R R1 m m1 st st1 d d1 lb lib lib1 fk ra sp gp tp fc fc1 lo B p g h pad
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 current4 current7 current8 current9 current10 current11
    t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr :
  let top:=bv_unsigned sp in let saved:=GzipLookAvailEntryAU.restore pad s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  let start:=LookExistingAU.dispatch h p gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 current4 current7 current8 current9 current10 current11 t3 t4 t5 t6 fr fc1 m1 top in
  LazyCallRegion.local_to image GzipGetsNativeFetchAU.destination resource -> frame_size+208+GzStackDepthsSA.GZERROR_STACK_SA<=D ->
  pre D GzReadP.GZLOOK_TICKS_S L R m st d lb lib fk ra sp tp fc lo B ->
  GzStateBlkA.gz_in_heapA (table d lib) g (lb++lib) ->
  post D sp tp L R lb lib fk (fun a=>p<=a<p+248) lo m st1 d1 m1 lib1 fc1 B R1 ->
  GzipDecompGrowth.grew d d1 g h -> incl (gz_blks g) (gz_blks h) ->
  (forall id obj,table d lib id=Some obj -> table d1 lib1 id=Some obj) ->
  pre D GzReadP.GZAVAIL_TICKS_S L R1 m1 st1 d1 lb lib1 fk ra sp tp fc1 lo B -> pin m1 tp -> resource m1 ghost ->
  handle m1 d1 lib1 p h -> W.rd_f2sA h d1 -> GzReadRun.gz_msgok h -> GzReadRun.gz_rdW h ->
  0<=p<2^64 -> gz_mode h=GZ_READ -> 0<gz_size h -> gz_how h<>COPY -> gz_avail_in h=0 -> (gz_junk h=0 \/ gz_direct h<> -1) ->
  (frame_size=96 -> current11=s11) -> GzLookWalkPfAU.glk_st_preAU p m1 R1 top lo saved -> Z.of_nat (cells_size saved)=frame_size ->
  GzipLookAvailImmediateModel.immediate h (DslZlibS.zt_sys (DState.d_t d1)) ->
  impl R1 (lift (fun hk=>GzReadFuel.rd_look StrError.strerror_m hk h) d1) st1
    (fun r sx Rx ms=>let '(code,h'):=fst r in let dx:=snd r in
       GzipLookAvailReturnAU.returned resource ghost D L R m d lb lib fk ra sp gp tp lo B p g s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 code h' dx sx Rx ms /\
       W.rd_f2sA h' dx /\ GzReadRun.gz_msgok h' /\ GzReadRun.gz_rdWB h') start.
Proof.
  intros top saved start local depth original owned init grew includes mapped entry locale held current [file [wf erange]] msg ws ptr mode size how empty path kept11 frame width immediate.
  pose proof ((proj1 (proj2 (proj1 current))) mode) as (rh & _).
  set (refill:=fun hk=>GzipLookAvailModel.refill hk h). set (look:=fun hk=>GzReadFuel.rd_look StrError.strerror_m hk h).
  destruct (GzReadRunPf.gz_avail_runW h (conj rh msg) ws size (ZHooksS.gs0 d1) wf)
    as ([code h'] & gs & es & ran & log & schedule & cfg & events & tick & cost & req & peak & wf' & [[[_ msg'] _] [wb' _]]).
  pose proof (GzipLookAvailImmediateModel.terminal ZHooksD.G0 h (DState.d_alloc_n d1) (DState.d_sched32 d1) (DState.d_cfg d1) _ _ [] code h' gs rh size immediate ran) as done.
  assert (route:GzipLookAvailModel.input_call h) by (unfold GzipLookAvailModel.input_call;tauto).
  pose proof (GzipLookAvailModel.look_run ZHooksD.G0 h (ZHooksS.gs0 d1) code h' gs ltac:(lia) route done ran) as look_run.
  pose proof (GzReadF2Keep.avail_f2 ZHooksD.G0 h (ZHooksS.gs0 d1) (code,h') gs file ran) as file'.
  pose proof (GzRdErrno.gz_avail_errno ZHooksD.G0 h (ZHooksS.gs0 d1) (code,h') gs erange ran) as erange'.
  set (stage:=fun z=>GzipLookInitRefillAU.resumed resource ghost D L R1 m1 d1 lb lib1 fk sp gp tp lo B p h saved current9 current10 current11 (fst z) (snd z)).
  assert (called:impl R1 (lift refill d1) st1 stage start).
  { eapply GzipLookInitRefillAU.call;[exact local|exact depth|exact entry|exact locale|exact held|exact current|exact ptr|exact mode|exact size|exact how|exact empty|exact path|exact frame|exact width]. }
  set (values:=fun x (dx:DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj)=>x=(code,h') /\ DState.d_sched32 dx=DState.d_sched32 d1 /\ DState.d_cfg dx=DState.d_cfg d1 /\
        DState.d_alloc_n dx=ZHooksS.gs_tick gs /\ DslZlibS.zt_sys (DState.d_t dx)=ZHooksS.gs_sys gs /\ DslZlibS.zt_errno (DState.d_t dx)=ZHooksS.gs_errno gs).
  pose proof (GzipGetcReadTraceAU.observe R1 (lift refill) d1 st1 start stage values
    (GzLiftSeqP.gzl_lift_leaves (ModelA.amallocD resv) ModelA.afreeD _ ZHooksD.G0 refill d1 (code,h') gs ran) called) as joined.
  assert (follow:impl R1 (lift look d1) st1 (fun r sx Rx ms=>stage r sx Rx ms /\ values (fst r) (snd r)) start).
  { unfold ZHooksS.zliftS in joined |- *. apply ZliftSKitF.implMF_get_l. apply ZliftSKitF.implMF_get_r in joined.
    cbv beta in joined |- *. unfold look;rewrite look_run. unfold refill,GzipLookAvailModel.refill in joined. rewrite ran in joined;exact joined. }
  unfold impl in follow |- *. eapply SysStepF.implF_epost_evtF;[exact follow|].
  intros [[[r h2] dx] sx] Rx ms (resumed & value & _ & _ & _ & sys & err). cbn [fst snd] in value. injection value as -> ->.
  eapply evtF_mono.
  - eapply (GzipLookInitTerminalAU.return_to_caller resv resource ghost D L R R1 m m1 st st1 d d1 lb lib lib1 fk ra sp gp tp fc fc1 lo B p g h pad
      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 current9 current10 current11 code h' dx sx Rx ms);
      [change (frame_size+208+32768<=D) in depth;lia|exact original|exact owned|exact init|exact grew|exact includes|exact mapped|exact kept11|exact done|exact resumed].
  - intros last returned. split;[exact returned|]. split;[|exact (conj msg' wb')].
    unfold W.rd_f2sA,W.rd_f2A;cbn [fst snd] in *. rewrite sys,err. exact (conj file' (conj wf' erange')).
Qed.
End Caller.
