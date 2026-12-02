(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec MState Mem Frame Cells Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipLookAvailImmediateModel GzReadFuel DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun GzErrorS StrError ZHooksS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallInstSAU GzReadSAUW2 GzRepsCAU GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AciLocaleSAU AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcReadTraceAU GzipLookAvailReturnAU GzipLookAvailEntryAU GzipLookAvailInvokeAU.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module W := GzReadSAUW2.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation heap := (H.AHEAP AI).
Local Notation image := psegsAUS.
Local Notation loc := AciLocaleSAU.LOCP_SAU.
Local Notation wz := (Z_to_bv 64).
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation table d lib := (LibBlkMapA.bmapA (DState.d_blocks d) lib).
Local Notation pin := (GzipRuntimePinAU.pin image loc).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA ZliftSKitF.

Local Notation frame_size:=GzipLookAvailInvokeAU.frame_size.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookInitSequenceAU GzipLookInitScheduledAU GzipLookInitOracleAU
  GzipLookInitScheduleAU GzipLookInitLiftAU GzipLookInitDispatchAU GzipLookInitGrowthAU GzipLookInitCellsAU
  GzipLookInitBudgetAU LookAllocationAU LookCleanupAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_i2ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require UncompressInitStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadLfrS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzLookAllocU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateCarDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookInitCasesAU.
Module Cases:=GzipLookInitCasesAU.
Module Sequence:=GzipLookInitSequenceAU. Module Cells:=GzipLookInitCellsAU.
Module Oracle:=GzipLookInitOracleAU. Module EK:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState GzipDecompGrowth.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailFrameAU LookExistingAU GzLookWalkPfAU.

Section Caller.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation rd:=(W.rdo_contractBKDHA heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
  C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA
  C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun L=>H.aresv_ok L resv) (C.gzc_aclientA AI)
  resv GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).

Local Notation pre:=(GzipAvailFrameAU.pre resv).
Local Notation post:=GzipAvailFrameAU.post.
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation lift:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Definition service {Context:Type} (resource:(word->option byte)->Context->Prop) (ghost:Context)
    (choice:gzst->SysState.sysS->Prop) :=
  forall D L R R1 m m1 st st1 d d1 lb lib lib1 fk ra sp gp tp fc fc1 lo B p g h pad
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 current4 current7 current8 current9 current10 current11
    t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr,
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
  0<=p<2^64 -> gz_mode h=GZ_READ -> 0<gz_size h -> gz_how h<>COPY -> gz_avail_in h=0 ->
  (frame_size=96 -> current11=s11) -> GzLookWalkPfAU.glk_st_preAU p m1 R1 top lo saved -> Z.of_nat (cells_size saved)=frame_size ->
  choice h (DslZlibS.zt_sys (DState.d_t d1)) ->
  impl R1 (lift (fun hk=>GzReadFuel.rd_look StrError.strerror_m hk h) d1) st1
    (fun r sx Rx ms=>let '(code,h'):=fst r in let dx:=snd r in
       GzipLookAvailReturnAU.returned resource ghost D L R m d lb lib fk ra sp gp tp lo B p g s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 code h' dx sx Rx ms /\
       W.rd_f2sA h' dx /\ GzReadRun.gz_msgok h' /\ GzReadRun.gz_rdWB h') start.
Local Opaque ZHooksS.zliftS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Theorem call {Context:Type} (resource:(word->option byte)->Context->Prop)
   (local:LazyCallRegion.local_to image GzipGetsNativeFetchAU.destination resource) (ghost:Context) D p g a1 a2
   (choice:gzst->SysState.sysS->Prop) (initial_choice:SysState.sysS->Prop) :
  frame_size+208+GzStackDepthsSA.GZERROR_STACK_SA<=D -> gz_size g=0 ->
  (forall bi fi bo fo z ist sys,initial_choice sys -> choice (Cells.state g bi fi bo fo (GzInf z ist)) sys) ->
  service resource ghost choice ->
  rd D GzReadP.GZLOOK_TICKS_S AddrAUS.f_gz_look (fun hk=>GzReadFuel.rd_look StrError.strerror_m hk g) fst p g
    (fun a0 b c _=>bv_unsigned a0=p /\ b=a1 /\ c=a2)
    (fun h=>GzReadM.gz_rhinv h /\ GzReadRun.gz_wq h /\ GzReadRun.gz_ui h /\ GzReadRun.gz_msgok h /\ GzReadRun.gz_rdWB h /\ gz_how h<>COPY)
    (fun d=>W.rd_f2sA g d /\ GzipLookInitScheduleAU.permits d /\ initial_choice (DslZlibS.zt_sys (DState.d_t d))) (fun m _ tp=>pin m tp /\ resource m ghost) GzReadP.no_buf snd
    (fun r dx=>W.rd_f2sA (snd r) dx)
    (fun r _ table0 mx table1=>W.rd_hpostW2A gd gi snd p r mx table1 /\ W.blk_mkeepA g (snd r) table0 table1 /\
       GzReadRun.gz_msgok (snd r) /\ GzReadRun.gz_rdWB (snd r) /\ resource mx ghost).
Proof.
  intros deep zero chosen resume L R d st lb lib fk m ra sp gp tp t0 t1 t2 s0 s1 a0 b c a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 fr fc lo B (addr & _ & _) pre0 rep0 owned (rh & wq & ui & msg & wb & nc) (file & permits & immediate) (pin0 & held) _ _.
  set (initial:=MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 b c a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (wz AddrAUS.f_gz_look) fc None m (seg_rom image)).
  assert (native_handle:handle m d lib p g).
  { apply (GzipGetcReadTraceAU.returned_handle d lib m p [] g).
    - split;[exact (conj rep0 rh)|]. split;[exact wq|]. split;[exact ui|contradiction].
    - destruct owned as (ids & members & distinct). split;[exact ids|]. split;[|exact distinct]. intros id present.
      destruct (members id present) as (k & hit & member). exists k;split;[exact hit|eapply LibBlkMapA.bmapA_In;exact hit].
    - exact wb. }
  eapply (Sequence.run resv R d st initial _ g);[exact rh|exact msg|exact (proj1 (proj2 file))|].
  assert (malloc_depth:frame_size+OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK<=D).
  { assert (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK<=208+GzStackDepthsSA.GZERROR_STACK_SA) by (apply Z.leb_le;reflexivity);lia. }
  assert (init_depth:frame_size+UncompressInitStmtA.IIZ_LO_A<=D).
  { assert (UncompressInitStmtA.IIZ_LO_A<=208+GzStackDepthsSA.GZERROR_STACK_SA) by (apply Z.leb_le;reflexivity);lia. }
  eapply GzipLookInitScheduledAU.run;[exact malloc_depth|exact addr|exact zero|exact pre0|exact (proj1 pin0)|exact (proj1 (proj1 native_handle))|exact owned|exact rh|exact msg|exact (proj1 (proj2 file))|].
  intros pad ri i d1 lib1 st1 R1 m1 mx ro o d2 lib2 st2 R2 m2 m3 before input_answer output_answer mi mo cp1 store mono cp2 parent ready locale frame pi dst.
  pose proof pre0 as [_ (_ & _ & _ & _ & _ & _ & _ & nonnegative & budget & _)]. change (DState.d_alloc_n d+4<2^31) in budget.
  destruct (GzipLookInitScheduleAU.grants d d1 d2 lib lib1 lib2 m1 m2 _ _ ri ro i o nonnegative ltac:(lia) permits input_answer output_answer mi mo)
      as (bi & fi & bo & fo & -> & -> & third & system2).
  set (saved:=GzipLookAvailEntryAU.restore pad s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra).
  assert (width:Z.of_nat (cells_size saved)=frame_size) by reflexivity.
  pose ((wz 0)) as kept.
  assert (init:=GzipLookInitDispatchAU.call resv D GzReadP.GZLOOK_TICKS_S L R R1 R2 st st1 st2 d d1 d2 lb lib lib1 lib2 fk lo B
    ra sp tp gp kept fr fc _ fc m m1 mx m2 m3 before p g i o bi fi bo fo saved init_depth ltac:(unfold GzReadP.GZLOOK_TICKS_S;lia) pre0
    (proj1 (proj1 native_handle)) owned rh zero file mi cp1 store mono mo cp2 parent ready frame width pi dst).
  pose proof (Oracle.inflater resv R2 d2 st2 before _ ltac:(rewrite system2;exact (proj1 (proj2 file))) init) as selected.
  rewrite Cases.split_grants.
  eapply (LookAllocationAU.sequence resv Oracle.init (Cases.after g bi fi bo fo) d2 R2 st2 _ before).
  - exact (GzLookAllocU.tot_init2 (ZIface.mkZCall [] 0 ZIface.zstrm0) 31).
  - intros [os zr];destruct os;[apply GzLookAllocU.tot_ret|].
    apply GzLookAllocU.tot_bind;[apply GzLookAllocU.tot_free_opt|intros []].
    apply GzLookAllocU.tot_bind;[apply GzLookAllocU.tot_free_opt|intros []].
    apply GzLookAllocU.tot_bind;[apply GzLookAllocU.tot_error_mem;exact msg|intros;apply GzLookAllocU.tot_ret].
  - intros [os zr];destruct os;[apply GzReadLfrS.lf_ret|].
    apply GzReadLfrS.lf_bind;[apply GzReadLfrS.free_opt_lf|intros []].
    apply GzReadLfrS.lf_bind;[apply GzReadLfrS.free_opt_lf|intros []].
    apply GzReadLfrS.lf_bind;[apply GzReadLfrS.error_h_lf|intros;apply GzReadLfrS.lf_ret].
  - rewrite system2;exact (proj1 (proj2 file)).
  - eapply EK.implMDA_mono;[exact selected|].
    intros [[os zr] df] sf Rf last [native oracle].
    assert (success:exists ist,fst (A_i2ModelA.i2k_res 31 (Oracle.answer d2))=Some ist).
    { unfold Oracle.answer;rewrite third;eexists;reflexivity. }
    destruct success as [ist expr]. cbn [fst] in oracle;rewrite <-oracle in expr;cbn [fst] in expr;subst os.
    destruct native as (mf & fresh & ff & fc' & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 &
      frame' & total & ticks & schedule & cfg & sys & -> & represented & ri' & rd' & file' & mapped & grew).
    set (h:=Cells.state g bi fi bo fo (GzInf (ZIface.zr_strm zr) ist)) in *.
    eapply ZliftSKitA.zliftS_idleA;[reflexivity|]. apply evtF_done;cbn [fst snd Sequence.next].
    pose (MS (ms_regs initial) ff (ms_pc initial) fc' None mf (seg_rom image)) as current.
    destruct (GzipLookInitBudgetAU.next resource ghost resv D L R Rf st sf d d1 d2 df lb lib lib1 lib2 (fresh++lib2) fk lo B
      ra sp tp fc fc' initial current p g i o m1 m2 bi fi bo fo local ltac:(change (frame_size+208+32768<=D) in deep;unfold frame_size in deep;lia) pre0 pin0 native_handle held mi mo total ticks schedule cfg)
      as (pre1 & pinned & retained).
    assert (span:0<=p<2^64) by (rewrite <-addr;apply bv_unsigned_in_range).
    pose proof (GzReadM.gz_rhinv_want g rh) as (want & _).
    pose proof (GzipLookInitGrowthAU.included g bi fi bo fo (ZIface.zr_strm zr) ist rh zero) as includes.
    pose proof (resume D L R Rf m mf st sf d df lb lib (fresh++lib2) fk ra sp gp tp fc fc' lo B p g h pad
       s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz (p+56)) kept (wz (shadow_of p+5)) (wz (shadow_of p+6)) (wz (shadow_of p+7)) (wz (shadow_of p+5)) u0 u1 u2 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 ff
       local deep pre0 owned total grew includes mapped pre1 pinned retained represented file' msg rd' span (proj1 (proj1 ri'))
       ltac:(change (0<gz_want g);lia) nc eq_refl ltac:(unfold kept,frame_size;intros;congruence) frame' width
       ltac:(eapply chosen;rewrite sys,system2;exact immediate)) as complete.
    eapply EK.implMDA_mono;[exact complete|].
    intros [[code h'] dx] sx Rx last' (returned & file'' & msg' & wb').
    destruct returned as (x0 & x1 & x2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & x3 & x4 & x5 & x6 & fr' & fc'' & me & libx &
      -> & effect & keep & own & rep & keys & resource').
    exists x0,x1,x2,c1,c2,c3,c4,c5,c6,c7,x3,x4,x5,x6,fr',fc'',me,libx;split;[reflexivity|].
    exact (conj effect (conj keep (conj own (conj file'' (conj rep (conj keys (conj msg' (conj wb' resource')))))))).
Qed.
End Caller.
