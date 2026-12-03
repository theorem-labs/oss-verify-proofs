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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookInitGrantedAU GzipLookInitRawAU GzipLookInitForcedAU GzipLookInitMemberAU GzipLookInitImmediateAU
  GzipLookInitBytesAU GzipLookInitRefillAU GzipLookInitFoldAU GzipLookInitScheduleAU
  GzipReadModeAU GzipLookInitCellsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftSKitA GzDpostSeqAU GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipLookAllocatedModel GzipLookAvailImmediateModel GzBoundS GzReadRunPf GzReadF2Keep GzRdErrno.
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


Definition ready h (_:SysState.sysS):=gz_have h=0 /\ GzBoundS.gz_sum h<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP.
Lemma dispatch {A:Type} (resource:(word->option byte)->A->Prop) (ghost:A) :
  GzipLookInitGrantedAU.service resv resource ghost ready.
Proof.
  intros D L R R1 m m1 st st1 d d1 lb lib lib1 fk ra sp gp tp fc fc1 lo B p g h pad
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c4 c7 c8 c9 c10 c11 t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr
    top saved start local deep original own allocation growth include_ mapped entry pinned retained current file msg read span mode size nc empty kept11 frame width
    [have bound].
  destruct (GzipLookAllocatedModel.entry h) as [[chosen live]|path].
  - assert (condition:GzipLookInitForcedAU.forced h (DslZlibS.zt_sys (DState.d_t d1))) by
      (unfold GzipLookInitForcedAU.forced;destruct live as [junk|nonempty];[tauto|contradiction]).
    exact (GzipLookInitForcedAU.reset resv resource ghost D L R R1 m m1 st st1 d d1 lb lib lib1 fk ra sp gp tp fc fc1 lo B p g h pad
       s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c4 c7 c8 c9 c10 c11 t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr
       local deep original own allocation growth include_ mapped entry pinned retained current file msg read span mode size nc empty kept11 frame width condition).
  - pose proof ((proj1 (proj2 (proj1 current))) mode) as [rh _].
    destruct (GzipLookAllocatedModel.refill h (DslZlibS.zt_sys (DState.d_t d1)) rh size) as [early|[[junk raw]|accepted]].
    + assert (route:gz_junk h=0 \/ gz_direct h<> -1) by
        (destruct (Z.eq_dec (gz_junk h) 0) as [zero|junk];[now left|right;exact (proj2 path junk)]).
      eapply (GzipLookInitImmediateAU.call resv resource ghost D L R R1 m m1 st st1 d d1 lb lib lib1 fk ra sp gp tp fc fc1 lo B p g h pad
        s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c4 c7 c8 c9 c10 c11 t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr);assumption.
    + exact (GzipLookInitRawAU.copy resv resource ghost D L R R1 m m1 st st1 d d1 lb lib lib1 fk ra sp gp tp fc fc1 lo B p g h pad
       s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c4 c7 c8 c9 c10 c11 t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr
       local deep original own allocation growth include_ mapped entry pinned retained current file msg read span mode size nc empty kept11 frame width (conj junk (conj (proj2 path junk) (conj have (conj bound raw))))).
    + exact (GzipLookInitMemberAU.reset resv resource ghost D L R R1 m m1 st st1 d d1 lb lib lib1 fk ra sp gp tp fc fc1 lo B p g h pad
       s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c4 c7 c8 c9 c10 c11 t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr
       local deep original own allocation growth include_ mapped entry pinned retained current file msg read span mode size nc empty kept11 frame width (conj path accepted)).
Qed.

Theorem call {Context:Type} (resource:(word->option byte)->Context->Prop)
   (local:LazyCallRegion.local_to image GzipGetsNativeFetchAU.destination resource) (ghost:Context) D p g a1 a2 :
  frame_size+208+GzStackDepthsSA.GZERROR_STACK_SA<=D -> gz_size g=0 ->
  rd D GzReadP.GZLOOK_TICKS_S AddrAUS.f_gz_look (fun hk=>GzReadFuel.rd_look StrError.strerror_m hk g) fst p g
    (fun a0 b c _=>bv_unsigned a0=p /\ b=a1 /\ c=a2)
    (fun h=>GzReadM.gz_rinv h /\ GzReadRun.gz_wq h /\ GzReadRun.gz_ui h /\ GzReadRun.gz_msgok h /\ GzReadRun.gz_rdWB h /\ gz_how h<>COPY /\ GzBoundS.gz_sum h<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP)
    (fun d=>W.rd_f2sA g d /\ GzipLookInitScheduleAU.permits d) (fun m _ tp=>pin m tp /\ resource m ghost) GzReadP.no_buf snd
    (fun r dx=>W.rd_f2sA (snd r) dx)
    (fun r _ table0 mx table1=>W.rd_hpostW2A gd gi snd p r mx table1 /\ W.blk_mkeepA g (snd r) table0 table1 /\
       GzReadRun.gz_msgok (snd r) /\ GzReadRun.gz_rdWB (snd r) /\ resource mx ghost).
Proof.
  intros deep zero L R d st lb lib fk m ra sp gp tp t0 t1 t2 s0 s1 a0 b c a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 fr fc lo B args entry physical owned [[rh have] [wq [ui [msg [wb [nc bound]]]]]] [file permitted] scratch apart clients.
  pose proof (GzipLookInitGrantedAU.call resv resource local ghost D p g a1 a2 ready (fun _=>True) deep zero
    (fun bi fi bo fo z ist sys _=>conj have bound) (dispatch resource ghost)) as execute.
  exact (execute L R d st lb lib fk m ra sp gp tp t0 t1 t2 s0 s1 a0 b c a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 fr fc lo B args entry physical owned (conj rh (conj wq (conj ui (conj msg (conj wb nc))))) (conj file (conj permitted I)) scratch apart clients).
Qed.
Definition with_read_buffer:=call GzipGetsNativeFetchAU.read_buffer GzipGetsNativeFetchAU.read_buffer_local.
End Caller.
