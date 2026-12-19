(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipStage Require Spec Asan.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA ShadowA ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzDpostMonoA GzCallA GzCallInstSA GzDpostSeqA GzReadSAW2 GzRepsCA GzWriteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface AciLocaleSA AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetcReadTraceA GzipLookAvailReturnA GzipLookAvailEntryA GzipAvailStartA GzipLookAvailInvokeA LookExistingA GzipReadModeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LocPin0InstSA ShadowA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
Module W := GzReadSAW2.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation heap := (H.AHEAP AI).
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
Local Notation image := psegsAS.
Local Notation loc := AciLocaleSA.LOCP_SA.
Local Notation wz := (Z_to_bv 64).
Local Notation gd := GzRepsCA.gz_defrepCA.
Local Notation gi := GzRepsCA.gz_infrepCA.
Local Notation handle := (GzWriteSA.gz_ahandleA gd gi GzRhinvCA.gz_rhinvCA).
Local Notation table d lib := (LibBlkMapA.bmapA (DState.d_blocks d) lib).
Local Notation pin := (GzipRuntimePinA.pin image loc).
Local Notation ticks := GzReadP.GZAVAIL_TICKS_S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA ZliftSKitF.

Local Notation frame_size:=GzipLookAvailInvokeA.frame_size.
Local Notation window d lib p g := (fun a=>GzStateBlkA.gzfpA (table d lib) p g a \/ GzReadP.no_buf a).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipLookAllocatedModel GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipLookAllocatedA GzipLookInitFreshA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_irwStmt.
Section Caller.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation pre := (@GzCallA.gz_call_preA rc image AddrAS.img_lo AddrAS.img_hi heap C.gzc_sched_repA C.gzc_rauxv_okA
  C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA (fun l=>H.aresv_ok l resv)).
Local Notation post := (@GzCallA.gz_call_postA rc image heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
  C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).
Local Notation lift := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Theorem native {Context:Type} (resource:(word->option byte)->Context->Prop)
   (local:LazyCallRegion.local_to image GzipGetsNativeFetchA.destination resource) (ghost:Context) D :
  frame_size+176+GzStackDepthsSA.GZERROR_STACK_SA<=D ->
  GzipStage.Asan.native resv D (fun m => resource m ghost) GzipStage.Spec.Inspect.
Proof.
  intros deep p g a1 a2 L R d st lb lib fk m ra sp gp tp t0 t1 t2 s0 s1 a0 b c a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 fr fc lo B args pre0 physical owned fields file runtime apart clients.
  destruct fields as [read [wq [ui [msg [wb [how bound]]]]]].
  pose proof (proj1 read) as (_ & _ & [[zero _]|[size _]] & _).
  - assert (nc:gz_how g<>COPY) by (rewrite how;discriminate).
    eapply (GzipLookInitFreshA.call resv resource local ghost D p g a1 a2 deep zero L R d st lb lib fk m);
      first [eassumption|exact (conj read (conj wq (conj ui (conj msg (conj wb (conj nc bound))))))].
  - eapply (GzipLookAllocatedA.call resv resource local ghost D p g a1 a2 deep size L R d st lb lib fk m);
      first [eassumption|exact (conj read (conj wq (conj ui (conj msg (conj wb (conj how bound))))))].
Qed.

Definition stages {Context:Type} (resource:(word->option byte)->Context->Prop)
   (local:LazyCallRegion.local_to image GzipGetsNativeFetchA.destination resource) (ghost:Context) D (depth : frame_size+176+GzStackDepthsSA.GZERROR_STACK_SA<=D) :=
  GzipStage.Asan.lift resv D (fun m => resource m ghost) GzipStage.Spec.Inspect
    (native resource local ghost D depth).

Definition call {Context:Type} (resource:(word->option byte)->Context->Prop)
   (local:LazyCallRegion.local_to image GzipGetsNativeFetchA.destination resource) (ghost:Context) D (p : Z) (g : gzst) (a1 a2 : word) (depth : frame_size+176+GzStackDepthsSA.GZERROR_STACK_SA<=D) :=
  GzipStage.Asan.lower resv D (fun m => resource m ghost) GzipStage.Spec.Inspect
    (stages resource local ghost D depth) p g a1 a2.

Definition with_read_buffer:=call GzipGetsNativeFetchA.read_buffer GzipGetsNativeFetchA.read_buffer_local.
End Caller.
