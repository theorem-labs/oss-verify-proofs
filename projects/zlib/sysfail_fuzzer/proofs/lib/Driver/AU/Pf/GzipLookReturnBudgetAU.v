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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDpostMonoAU GzCallAU GzCallInstSAU GzDpostSeqAU GzReadSAUW2 GzRepsCAU GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AciLocaleSAU AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookAvailEntryAU GzipAvailStartAU GzipLookAvailInvokeAU LookExistingAU GzipReadModeAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.

Local Notation frame_size:=GzipLookAvailInvokeAU.frame_size.
Local Notation window d lib p g := (fun a=>GzStateBlkA.gzfpA (table d lib) p g a \/ GzReadP.no_buf a).
Section Caller.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation pre := (@GzCallAU.gz_call_preA rc image AddrAUS.img_lo AddrAUS.img_hi heap C.gzc_sched_repA C.gzc_rauxv_okA
  C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA (fun l=>H.aresv_ok l resv)).
Local Notation post := (@GzCallAU.gz_call_postA rc image heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
  C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).
Local Notation lift := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Lemma return_frame_budget D T L R m st d lb lib fk ra sp tp fc lo B p g sx dx mx libx fc' Rx saved :
  let top:=bv_unsigned sp in
  frame_size<=D -> pre D T L R m st d lb lib fk ra sp tp fc lo B ->
  post D sp tp L R lb lib fk (window d lib p g) lo m sx dx mx libx fc' B Rx ->
  rw_cells image mx (top-frame_size) saved ->
  GzRdOpsNrLeafPfAU.nrl_fpA Rx frame_size top /\ GzLookWalkPfAU.glk_midAU mx Rx top lo saved.
Proof.
  intros top width pre0 parent saved1.
  pose proof pre0 as [(_ & _ & _ & _ & _ & sys & _ & _ & page & _ & _ & _ & _ & _ & oldfp & _) (_ & align & _ & _ & _ & _ & _ & _ & _ & _ & _ & ceiling & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room). fold top in room,align,ceiling.
  change (ATOP+4096<=lo) in page. pose proof (proj1 parent) as (fpk & valid & stack & _). fold top in stack.
  destruct (proj1 (GzipAvailStartAU.facts resv D T L R m st d lb lib fk ra sp tp fc lo B pre0)
      frame_size top ltac:(unfold frame_size;lia) ltac:(lia) ltac:(lia) align) as [geo _].
  destruct (GzDpostSeqAU.gz_fp0A_fpkA AddrAUS.img_lo AddrAUS.img_hi L R Rx lo ltac:(apply Z.leb_le;reflexivity)
    ltac:(apply Z.leb_le;reflexivity) ltac:(lia) fpk oldfp) as (stackfp & _ & text & _).
  assert (foot:GzRdOpsNrLeafPfAU.nrl_fpA Rx frame_size top) by (split;[exact text|eapply rng_sub;[exact stackfp|pose proof (proj1 geo);lia|lia]]).
  split;[exact foot|]. split;[exact saved1|]. split;[|exact (conj valid (conj geo foot))]. destruct stack as (base & limit & bytes).
    split;[exact base|]. split;[unfold frame_size in *;lia|]. intros a band;apply bytes;unfold frame_size in *;lia.
Qed.

End Caller.
