(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec MState Mem Frame Cells Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipLookAvailModel GzipLookAvailImmediateModel GzReadRunPf GzReadF2Keep GzReadFuel GzRdErrno DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun GzErrorS StrError ZHooksS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDpostMonoAU GzCallAU GzCallInstSAU GzDpostSeqAU GzReadSAUW2 GzRepsCAU GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AciLocaleSAU AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookAvailTerminalAU GzipGetcReadTraceAU GzipLookAvailReturnAU GzipLookAvailEntryAU GzipAvailStartAU GzipLookAvailInvokeAU LookExistingAU GzipReadModeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LocPin0InstSAU ShadowA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module W := GzReadSAUW2.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation heap := (H.AHEAP AI).
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation image := psegsAUS.
Local Notation loc := AciLocaleSAU.LOCP_SAU.
Local Notation wz := (Z_to_bv 64).
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation table d lib := (LibBlkMapA.bmapA (DState.d_blocks d) lib).
Local Notation pin := (GzipRuntimePinAU.pin image loc).
Local Notation ticks := GzReadP.GZAVAIL_TICKS_S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA ZliftSKitF.

Local Notation frame_size:=GzipLookAvailInvokeAU.frame_size.
Local Notation window d lib p g := (fun a=>GzStateBlkA.gzfpA (table d lib) p g a \/ GzReadP.no_buf a).
Section Caller.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation pre := (@GzCallAU.gz_call_preA rc image AddrAUS.img_lo AddrAUS.img_hi heap C.gzc_sched_repA C.gzc_rauxv_okA
  C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA (fun l=>H.aresv_ok l resv)).
Local Notation post := (@GzCallAU.gz_call_postA rc image heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
  C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).
Local Notation lift := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation rd:=(W.rdo_contractBKDHA heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
  C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA
  C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun L=>H.aresv_ok L resv) (C.gzc_aclientA AI)
  resv GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Theorem call {Context:Type} (resource:(word->option byte)->Context->Prop)
   (local:LazyCallRegion.local_to image GzipGetsNativeFetchAU.destination resource) (ghost:Context) D p g a1 a2 :
  frame_size+208+GzStackDepthsSA.GZERROR_STACK_SA<=D -> 0<gz_size g -> GzipLookAvailModel.input_call g ->
  rd D GzReadP.GZLOOK_TICKS_S AddrAUS.f_gz_look (fun hk=>GzReadFuel.rd_look StrError.strerror_m hk g) fst p g
    (fun a0 b c _=>bv_unsigned a0=p /\ b=a1 /\ c=a2)
    (fun h=>GzReadM.gz_rhinv h /\ GzReadRun.gz_wq h /\ GzReadRun.gz_ui h /\ GzReadRun.gz_msgok h /\ GzReadRun.gz_rdWB h /\ gz_how h<>COPY)
    (fun d=>W.rd_f2sA g d /\ GzipLookAvailImmediateModel.immediate g (DslZlibS.zt_sys (DState.d_t d))) (fun m _ tp=>pin m tp /\ resource m ghost) GzReadP.no_buf snd
    (fun r dx=>W.rd_f2sA (snd r) dx)
    (fun r _ table0 mx table1=>W.rd_hpostW2A gd gi snd p r mx table1 /\ W.blk_mkeepA g (snd r) table0 table1 /\
       GzReadRun.gz_msgok (snd r) /\ GzReadRun.gz_rdWB (snd r) /\ resource mx ghost).
Proof.
  intros deep size route L R d st lb lib fk m ra sp gp tp t0 t1 t2 s0 s1 a0 b c a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 fr fc lo B (addr & _ & _) pre0 rep0 owned (rh & wq & ui & msg & wb & nc) ([file [wf erange]] & immediate) (pin0 & held) _ _.
  set (initial:=MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 b c a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (wz AddrAUS.f_gz_look) fc None m (seg_rom image)).
  set (refill:=fun hk=>GzipLookAvailModel.refill hk g). set (look:=fun hk=>GzReadFuel.rd_look StrError.strerror_m hk g).
  assert (native_handle:handle m d lib p g).
  { apply (GzipGetcReadTraceAU.returned_handle d lib m p [] g).
    - split;[exact (conj rep0 rh)|]. split;[exact wq|]. split;[exact ui|contradiction].
    - destruct owned as (ids & members & distinct). split;[exact ids|]. split;[|exact distinct]. intros id present.
      destruct (members id present) as (k & hit & member). exists k;split;[exact hit|eapply LibBlkMapA.bmapA_In;exact hit].
    - exact wb. }
  destruct (GzReadRunPf.gz_avail_runW g (conj rh msg) (conj wb (conj wq ui)) size (ZHooksS.gs0 d) wf)
    as ([code h] & gs & es & ran & log & schedule & cfg & events & tick & cost & req & peak & wf' & [[[_ msg'] _] [wb' _]]).
  pose proof (GzipLookAvailImmediateModel.terminal ZHooksD.G0 g (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) _ _ []
       code h gs rh size immediate ran) as done.
  pose proof (GzipLookAvailModel.look_run ZHooksD.G0 g (ZHooksS.gs0 d) code h gs ltac:(lia) route done ran) as look_run.
  assert (read_f2:GzReadF2Keep.rd_f2 h gs) by (exact (GzReadF2Keep.avail_f2 ZHooksD.G0 g (ZHooksS.gs0 d) (code,h) gs file ran)).
  pose proof (GzRdErrno.gz_avail_errno ZHooksD.G0 g (ZHooksS.gs0 d) (code,h) gs erange ran) as erange'.
  set (stage:=fun z=>GzipLookAvailEntryAU.resumed resource ghost D L R m d lb lib fk ra sp gp tp lo B p g s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (fst z) (snd z)).
  assert (called:impl R (lift refill d) st stage initial).
  { exact (GzipLookAvailEntryAU.call resv resource local D L R m st d lb lib fk ra sp gp tp fc lo B p g ghost t0 t1 t2 s0 s1 a0 b c
      a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr deep addr pre0 pin0 native_handle (proj1 rh) size nc route held). }
  set (values:=fun x (dx:DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj)=>x=(code,h) /\ DState.d_sched32 dx=DState.d_sched32 d /\ DState.d_cfg dx=DState.d_cfg d /\
        DState.d_alloc_n dx=ZHooksS.gs_tick gs /\ DslZlibS.zt_sys (DState.d_t dx)=ZHooksS.gs_sys gs /\ DslZlibS.zt_errno (DState.d_t dx)=ZHooksS.gs_errno gs).
  pose proof (GzipGetcReadTraceAU.observe R (lift refill) d st initial stage values
    (GzLiftSeqP.gzl_lift_leaves (ModelA.amallocD resv) ModelA.afreeD _ ZHooksD.G0 refill d (code,h) gs ran) called) as joined.
  assert (follow:impl R (lift look d) st (fun r sx Rx ms=>stage r sx Rx ms /\ values (fst r) (snd r)) initial).
  { unfold ZHooksS.zliftS in joined |- *. apply ZliftSKitF.implMF_get_l. apply ZliftSKitF.implMF_get_r in joined.
    cbv beta in joined |- *. unfold look;rewrite look_run. unfold refill,GzipLookAvailModel.refill in joined. rewrite ran in joined;exact joined. }
  unfold impl in follow |- *. eapply SysStepF.implF_epost_evtF;[exact follow|].
  intros [[[r h'] dx] sx] Rx ms (resumed & value & _ & _ & _ & syseq & e). cbn [fst snd] in value. injection value as -> ->.
  eapply evtF_mono with (P:=GzipLookAvailReturnAU.returned resource ghost D L R m d lb lib fk ra sp gp tp lo B p g s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 code h dx sx Rx).
  { destruct done as [->|[-> stop]].
    - eapply GzipLookAvailReturnAU.failure;[change (frame_size+208+32768<=D) in deep;lia|exact pre0|exact resumed].
    - eapply GzipLookAvailTerminalAU.clean;[change (frame_size+208+32768<=D) in deep;lia|exact pre0|exact stop|exact resumed]. }
  intros last (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fr' & fc' & mx & libx &
     -> & after & kept & live & repr & map & retained).
  exists u0,u1,u2,b1,b2,b3,b4,b5,b6,b7,u3,u4,u5,u6,fr',fc',mx,libx. split;[reflexivity|]. split;[exact after|]. split;[exact kept|].
  split;[exact live|]. split;[|exact (conj repr (conj map (conj msg' (conj wb' retained))))].
  unfold W.rd_f2sA,W.rd_f2A;cbn [snd]. rewrite syseq,e. exact (conj read_f2 (conj wf' erange')).
Qed.
Definition with_read_buffer := call GzipGetsNativeFetchAU.read_buffer GzipGetsNativeFetchAU.read_buffer_local.
End Caller.
