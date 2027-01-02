(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame Mem Cells Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun GzipLookResetInput GzipLookResetModel GzipLookCopyModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallInstSAU GzRepsCAU GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookAvailEntryAU GzipLookAvailReturnAU GzipLookAvailInvokeAU
  GzLookWalkPfAU GzipAvailFrameAU GzipLookReturnedAU GzipLookResetExitAU GzipLookResetPublicAU
  GzipLookResetServiceAU GzipLookResetRestartAU GzipLookResetReadAU GzipGetsNativeFetchAU GzipRuntimePinAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU. Module F:=GzipAvailFrameAU. Module E:=GzipLookAvailEntryAU.
Module Return:=GzipLookAvailReturnAU. Module Exit:=GzipLookResetExitAU.
Local Notation rep:=(GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Local Notation image:=psegsAUS. Local Notation wz:=(Z_to_bv 64). Local Notation table d lib:=(bmapA (DState.d_blocks d) lib).
Local Notation pin:=(GzipRuntimePinAU.pin image AciLocaleSAU.LOCP_SAU).
Definition frame_size:Z:=112.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookResetAfterReadAU.
Theorem call {rc:runConstT} {A:Type} resv (resource:(word->option byte)->A->Prop)
  (local:LazyCallRegion.local_to image GzipGetsNativeFetchAU.destination resource) (ghost:A)
  D L R m st d lb lib fk ra sp gp tp fc lo B p g s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 h z ist dx sx Rx last :
  let target:=GzipLookResetModel.commit (GzipLookResetInput.flag g h) h (GzipLookResetModel.value ist z) in
  frame_size+A_irwStmt.IR_STACK_A<=D -> F.pre resv D GzReadP.GZLOOK_TICKS_S L R m st d lb lib fk ra sp tp fc lo B ->
  pin m tp -> rep m (table d lib) p g -> 0<gz_size h -> GzipLookResetInput.suitable g h -> gz_strm h=GzInf z ist ->
  gz_self h=gz_self g -> gz_blks h=gz_blks g -> GzReadRun.gz_rdWB h ->
  DState.d_sched32 dx=DState.d_sched32 d -> DState.d_cfg dx=DState.d_cfg d -> DState.d_alloc_n dx=DState.d_alloc_n d ->
  E.resumed resource ghost D L R m d lb lib fk ra sp gp tp lo B p g s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (0,h) dx sx Rx last ->
  E.reset_register p (gz_junk g=?0) last ->
  evtF image Rx (fun final=>Return.returned resource ghost D L R m d lb lib fk ra sp gp tp lo B p g s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 0 target dx sx Rx final /\ GzReadRun.gz_rdWB target) last.
Proof.
  intros target depth entry pin0 original size choose stream self names wb sched cfg alloc
    (pad & v4 & v7 & v8 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fr' & fcx & mx & libx &
      -> & cache & saved & prior & kept & live & repr & map & retained) register.
  eapply (GzipLookResetAfterReadAU.restore resv resource local ghost D GzReadP.GZLOOK_TICKS_S L R m st d lb lib fk ra sp gp tp fc lo B p g
     s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 h z ist dx sx Rx _ pad s9 s10 s11);
    try first [assumption|solve [apply Z.leb_le;reflexivity]|solve [intros;reflexivity]].
  do 21 eexists;split;[reflexivity|]. split;[exact cache|]. split;[|exact (conj saved (conj prior (conj kept (conj live (conj repr (conj map retained))))))].
  destruct (gz_junk g=?0);exact register.
Qed.
