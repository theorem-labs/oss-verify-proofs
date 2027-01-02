(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU DriverAstrSerializationFrameAU GzipGetcCallerAU.
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA SAUSpFrame ArmStmtSAU RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzWriteSAU LibRepFullA GzRepsCAU ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameOccA RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA ArmFrameEntSA LibRepA DriverRuntimeKitA GzRhinvCAU LibLawsStateA LibRepAP LblNoDupA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLocaleAU GzArmCallSAU GzipRestoreAU.

Import ListNotations.
Local Open Scope Z_scope.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation lr := DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation rh := GzRhinvCAU.gz_rhinvCA.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAUS.
Section Caller.
Context {rc:runConstT}.
Definition pre resv := @GzCallAU.gz_call_preA rc image AddrAUS.img_lo AddrAUS.img_hi (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI)
      GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA GzCallInstSAU.gzc_errno_addrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ATP GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA atraces_okA (fun layout=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok layout resv).
Lemma ready resv F FB R d s m c la lib ra fc depth ticks :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> fpA F R ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo lr hp AI (arm_ctxA F FB) R d s m c la lib (wz (zt_errno (d_t d))) -> dinv d ->
  0<depth<=ARM_STACK_A-SAU_DS_FRAME -> d_alloc_n d+ticks<2^31 -> frm0 fc -> bv_unsigned ra mod 2=0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv ->
  (exists m0,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m0 /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m) ->
  pre resv depth ticks (ac_L F) R m s d (ac_lb F++la) lib (ac_fk (arm_ctxA F FB)) ra (wz (ac_s1 F)) (wz RATP_A) fc (ac_lo F) (ac_ab F) /\
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free (ac_L F) (GzCallAU.gz_blocksA (ac_lb F++la) lib (ac_fk (arm_ctxA F FB))) 0.
Proof.
  intros ctx stack fp opened.
  eapply GzipGetcCallerAU.ready; try eassumption.
  exact (proj1 (proj1 (DriverAstrSerializationFrameAU.opened
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA hp AI _ _ _ _ _ _ _ _ _) opened)).
Qed.
Lemma source F FB R d s m c idx e g p :
  MemInvAc lr hp AI (arm_ctxA F FB) R d s m c -> dinv d -> ShadowGzipHandle.source d c idx e g p ->
  exists la lib,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo lr hp AI (arm_ctxA F FB) R d s m c la lib (wz (zt_errno (d_t d))) /\
    GzWriteSAU.gz_ahandleAU gd gi rh m d lib p g.
Proof.
  intros mem inv found.
  destruct (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) mem) as [old string].
  destruct (GzipGetcCallerAU.source F FB R d s m c idx e g p old inv found) as (la & lib & opened & hand).
  exists la,lib. split;[|exact hand].
  apply (proj2 (DriverAstrSerializationFrameAU.opened
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA hp AI _ _ _ _ _ _ _ _ _)).
  exact (conj opened string).
Qed.
End Caller.
