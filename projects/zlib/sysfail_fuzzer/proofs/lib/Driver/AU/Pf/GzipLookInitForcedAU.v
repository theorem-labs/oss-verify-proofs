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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookInitGrantedAU GzipLookForcedAU GzipLookResetPublicAU
  GzipLookResetServiceAU GzipLookResetExitAU GzipLookInitFoldAU GzipLookInitScheduleAU
  GzipReadModeAU GzipLookInitCellsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftSKitA GzDpostSeqAU GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipLookResetModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
Module C:=GzCallInstSAU. Module Reset:=GzipLookResetModel.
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

Definition forced (g:gzst) (_:SysState.sysS):=gz_junk g<>0 /\ gz_direct g= -1.
Lemma reset {A:Type} (resource:(word->option byte)->A->Prop) (ghost:A) :
  GzipLookInitGrantedAU.service resv resource ghost forced.
Proof.
  intros D L R R1 m m1 st st1 d d1 lb lib lib1 fk ra sp gp tp fc fc1 lo B p g h pad
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c4 c7 c8 c9 c10 c11 t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr
    top saved start local deep original own allocation growth include_ mapped entry pinned retained current file msg read span mode size no_copy empty kept11 frame width [junk direct].
  pose proof ((proj1 (proj2 (proj1 current))) mode) as [rh _].
  pose proof (proj1 (proj1 current)) as native.
  assert (owned:GzStateBlkA.gz_in_heapA (table d1 lib1) h (lb++lib1)).
  { destruct (proj2 current) as [unique [owned distinct]]. split;[exact unique|]. split;[|exact distinct].
    intros id inside;destruct (owned id inside) as (block & hit & live);exists block;split;[exact hit|apply in_or_app;now right]. }
  destruct (GzReadM.gz_rhinv_bufs h rh ltac:(lia)) as [_ [_ (z & ist & stream)]].
  set (target:=Reset.commit (Reset.pending h) h (Reset.value ist z)).
  eapply (ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD R1 _ ZHooksD.G0 _ (0,target) d1 st1).
  { exact (Reset.forced ZHooksD.G0 h z ist (ZHooksS.gs0 d1) size (or_introl direct) (or_introl junk) stream
      (proj1 (proj1 (proj2 read) _ _ stream))). }
  destruct (GzipLookForcedAU.dispatch h p gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 c4 c7 c8 c9 c10 c11 t3 t4 t5 t6 fr fc1 m1 top
    (or_introl direct) (or_introl junk)) as (v4 & v8 & selected);unfold start;rewrite selected.
  set (q:=top-frame_size). set (link:=wz (AddrAUS.f_gz_look+GzipLookResetExitAU.site false)).
  assert (depth:frame_size+A_irwStmt.IR_STACK_A<=D).
  { assert (A_irwStmt.IR_STACK_A<=208+GzStackDepthsSA.GZERROR_STACK_SA) by (apply Z.leb_le;reflexivity);lia. }
  pose proof frame as (_ & (slot & stack & valid & geo & foot) & _).
  change (frame_size+208+32768<=D) in deep.
  assert (even:bv_unsigned link mod 2=0) by (vm_compute;reflexivity).
  pose proof (GzipLookResetPublicAU.push resv D GzReadP.GZAVAIL_TICKS_S L R1 m1 st1 d1 lb lib1 fk ra link sp tp fc1 lo B depth
    ltac:(apply Z.leb_le;reflexivity) even entry valid stack) as inner.
  pose proof entry as [(_ & _ & _ & _ & _ & sys & _) _].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & entire & floor).
  assert (still:post D sp tp L R1 lb lib1 fk (window d1 lib1 p h) lo m1 st1 d1 m1 lib1 fc1 B R1).
  { eapply GzDpostSeqAU.gz_call_post_frameA;try first [eassumption|GzipReadModeAU.frame_law].
    split;[apply wmono_refl|intros;reflexivity]. }
  eapply evtF_mono.
  - eapply (GzipLookResetServiceAU.call_frame resv (D-frame_size) 1 L R1 m1 st1 d1 lb lib1 fk p h z ist false top lo B v4 (wz (shadow_of p+8)) v8
     ra gp tp t0 t1 t2 s0 s1 (wz (-1)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc1 pad c9 c10 c11);
     first [exact kept11|reflexivity|exact inner|exact native|exact owned|exact rh|exact (proj1 (proj2 read))|exact size|exact stream|exact frame|lia].
  - intros last (u0 & u1 & u2 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fr' & fc' & mf & -> & fmt & valid' & stack' & represented & writes & mono).
    assert (ids:forall id,In id (gz_inf_blks ist) -> In id (gz_blks h)).
    { intros id owned';right;apply GzStateP.in_owned_strm;rewrite stream;exact owned'. }
    destruct (GzipLookResetPublicAU.finish resv resource local ghost D _ L R1 m1 st1 d1 lb lib1 fk ra sp tp fc1 lo B p h st1 d1 m1 lib1 R1 fc1 mf fc' h z ist (Reset.pending h) q
      entry still owned native rh read stream eq_refl (fun _ _ _=>eq_refl) ids ltac:(unfold q,top,frame_size;unfold frame_size in deep;lia)
      represented writes mono fmt valid' stack' retained) as (after & live & rep & keys & wb' & held').
    assert (labels:GzCallAU.gz_lkeepA d1 d1 lib1 lib1) by (intros id obj k _ _ hit;eapply LibBlkMapA.bmapA_In;exact hit).
    destruct (GzipLookInitFoldAU.joined resv D GzReadP.GZLOOK_TICKS_S L R R1 R1 m m1 mf st st1 st1 d d1 d1 lb lib lib1 lib1 fk lo B ra sp tp fc fc1 fc' p g h target
      ltac:(unfold frame_size in deep;lia) original own allocation growth include_ mapped after labels keys) as (parent & kept & map).
    cbn [fst snd]. split.
    + unfold top;rewrite Z_to_bv_bv_unsigned;do 18 eexists;split;[reflexivity|exact (conj parent (conj kept (conj live (conj rep (conj map held')))))].
    + unfold target;destruct (Reset.value ist z) as [[ist' z'] code];exact (conj file (conj msg wb')).
Qed.
Theorem call {Context:Type} (resource:(word->option byte)->Context->Prop)
   (local:LazyCallRegion.local_to image GzipGetsNativeFetchAU.destination resource) (ghost:Context) D p g a1 a2 :
  frame_size+208+GzStackDepthsSA.GZERROR_STACK_SA<=D -> gz_size g=0 -> (gz_junk g<>0 /\ gz_direct g= -1) ->
  rd D GzReadP.GZLOOK_TICKS_S AddrAUS.f_gz_look (fun hk=>GzReadFuel.rd_look StrError.strerror_m hk g) fst p g
    (fun a0 b c _=>bv_unsigned a0=p /\ b=a1 /\ c=a2)
    (fun h=>GzReadM.gz_rhinv h /\ GzReadRun.gz_wq h /\ GzReadRun.gz_ui h /\ GzReadRun.gz_msgok h /\ GzReadRun.gz_rdWB h /\ gz_how h<>COPY)
    (fun d=>W.rd_f2sA g d /\ GzipLookInitScheduleAU.permits d) (fun m _ tp=>pin m tp /\ resource m ghost) GzReadP.no_buf snd
    (fun r dx=>W.rd_f2sA (snd r) dx)
    (fun r _ table0 mx table1=>W.rd_hpostW2A gd gi snd p r mx table1 /\ W.blk_mkeepA g (snd r) table0 table1 /\
       GzReadRun.gz_msgok (snd r) /\ GzReadRun.gz_rdWB (snd r) /\ resource mx ghost).
Proof.
  intros deep zero selected.
  pose proof (GzipLookInitGrantedAU.call resv resource local ghost D p g a1 a2 forced (fun _=>True) deep zero
      (fun bi fi bo fo z ist sys _=>selected) (reset resource ghost)) as execute.
  intros L R d st lb lib fk m ra sp gp tp t0 t1 t2 s0 s1 a0 b c a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 fr fc lo B args entry physical owned read [file permitted] scratch apart clients.
  exact (execute L R d st lb lib fk m ra sp gp tp t0 t1 t2 s0 s1 a0 b c a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 fr fc lo B args entry physical owned read (conj file (conj permitted I)) scratch apart clients).
Qed.
Definition with_read_buffer:=call GzipGetsNativeFetchAU.read_buffer GzipGetsNativeFetchAU.read_buffer_local.
End Caller.
