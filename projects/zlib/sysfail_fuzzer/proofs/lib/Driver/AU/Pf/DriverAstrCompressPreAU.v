(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CompressPreAU DriverAstrSerializationFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Frame RunConst MState FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Gap Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg RTlsA LayoutA StackA ShadowA ShadowWrA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepA ShadowKitA ArmFrameEntSA GzipInitWalkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameOccA RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require CompressClientStmtAU CompressVersionAU.
Import ListNotations.
Local Open Scope Z_scope.
Module AM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module Contract := CompressClientStmtAU.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation segs := psegsAUS.

Section Pre.
  Context {rc : runConstT}.
  #[local] Abbreviation AI := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA rc).
  Variable resv : list (Z * Z).

  Lemma from_frame F fb R d s m c la lbl err ra fc :
    actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME -> fpA F R ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo LR HP AI (arm_ctxA F fb) R d s m c la lbl err ->
    AM.aresv_ok (ac_L F) resv ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 2 ->
    d_alloc_n d + Contract.ZC_TICKS_A < 2^31 -> dinv d -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
    Contract.zc_preA_e AI resv (ac_L F) R d s (ac_lb F ++ la) lbl (ac_fk (arm_ctxA F fb)) m err ra
      (wz (ac_s1 F)) (wz RATP_A) fc (ac_lo F) Contract.ZC_DMALLOCS Contract.D2W_FREE_RAS_SAE Contract.ZC_VER_C.
  Proof.
    intros ctx top footprint opened reserved free ticks valid even rounding.
    apply DriverAstrSerializationFrameAU.opened in opened as [ordinary _].
    exact (CompressPreAU.from_frame resv F fb R d s m c la lbl err ra fc
           ctx top footprint ordinary reserved free ticks valid even rounding).
  Qed.
End Pre.
