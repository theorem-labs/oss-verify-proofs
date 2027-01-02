(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec MState Mem Frame Cells Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun GzErrorS StrError ZHooksS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA ShadowA StackA ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzDpostMonoA GzCallA GzCallInstSA GzDpostSeqA GzReadSAW2 GzRepsCA GzWriteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface AciLocaleSA AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipLookAvailEntryA GzipAvailStartA GzipLookAvailInvokeA LookExistingA GzipReadModeA.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.

Local Notation frame_size:=GzipLookAvailInvokeA.frame_size.
Local Notation window d lib p g := (fun a=>GzStateBlkA.gzfpA (table d lib) p g a \/ GzReadP.no_buf a).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipLookHeaderA GzipLookCopyDataA GzipLookCopyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Pf.GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipLookCopyModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipLookSniffCopyA GzipLookCopyRepresentationA
  GzipLookCopyPostA GzipLookCopyEffectA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipLookCopyFinishA.
Section Caller.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation pre := (@GzCallA.gz_call_preA rc image AddrAS.img_lo AddrAS.img_hi heap C.gzc_sched_repA C.gzc_rauxv_okA
  C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA (fun l=>H.aresv_ok l resv)).
Local Notation post := (@GzCallA.gz_call_postA rc image heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
  C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).
Local Notation lift := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipLookAvailReturnA GzipLookReturnedA .
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Pf.GzqRepCellsP.

Theorem finish {Context:Type} (resource:(word->option byte)->Context->Prop)
    (local:LazyCallRegion.local_to image GzipGetsNativeFetchA.destination resource) (ghost:Context)
    D L R m st d lb lib fk ra sp gp tp fc lo B p g s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 h dx sx Rx last :
  frame_size+4096<=D -> pre D GzReadP.GZLOOK_TICKS_S L R m st d lb lib fk ra sp tp fc lo B ->
  gz_have h=0 -> gz_blks h=gz_blks g -> gz_pos h+gz_skip h+gz_avail_in h<=GZ_OFF_MAX ->
  GzReadRun.gz_msgok h -> GzReadRun.gz_rdWB h ->
  GzipLookSniffCopyA.copied resource ghost D L R m d lb lib fk ra sp gp tp lo B p g s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 h dx sx Rx last ->
  GzipLookAvailReturnA.returned resource ghost D L R m d lb lib fk ra sp gp tp lo B p g s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       0 (GzipLookCopyModel.state h) dx sx Rx last /\ GzReadRun.gz_msgok (GzipLookCopyModel.state h) /\ GzReadRun.gz_rdWB (GzipLookCopyModel.state h).
Proof.
  exact (GzipLookCopyFinishA.finish_budget resv resource local ghost D GzReadP.GZLOOK_TICKS_S L R m st d lb lib fk ra sp gp tp fc lo B p g
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 h dx sx Rx last).
Qed.
End Caller.
