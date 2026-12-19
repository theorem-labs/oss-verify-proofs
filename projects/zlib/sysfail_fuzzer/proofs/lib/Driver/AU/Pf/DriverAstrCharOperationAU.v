(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipPutc Require Spec Combined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCharReadAU DriverAstrCharSiteAU DriverAstrOperationsAU DriverAstrQueryAU DriverAstrWriteLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Spec Require CharCallAU.
From Stdlib Require Import NArith ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverOperationsA DriverRuntimeKitA DriverDispatchA A_sitesA A_minvA ArmFrameKitSA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LibRepFullA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A44_write_defs CoreCallsAU HgetCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A53_sites CharDriverAU CharFrameAU CharLookupAU DriverAstrCharReadAU CharSlotAU CharNoteAU DriverAstrCharSiteAU.
Import ListNotations.
Local Notation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
Local Notation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
Local Notation Kit := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit.
Section Operation.
  Context {rc:runConstT}.
  Lemma lookup resv : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CharDriverAU.HG46_stmt resv LR HP AI.
  Proof.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CharLookupAU.HG46_cl;[exact DriverAstrQueryAU.handle|exact DriverAstrRepAU.kinds|].
    intros F FB R d s m mx c lo mid sv OK ESP BK F64 MC NS DF DK MU WM PR. split.
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.dframeA_keepSA;[exact NS|exact DF|exact MU|exact WM|].
      destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff LR HP AI _ _ _ _ _ _) MC) as (LA & LB & ER & _ & _ & _ & _ & _ & HE & _).
      pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB OK BK)) as SITE.
      assert (VT : V_A (arm_ctxA F FB) + SAU_V_SIZE <= ATOP) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_sitesA.zV_top; eassumption).
      pose proof OK as (_ & L0 & LS & _). cbn [disjoint_from fst snd]. unfold SAU_V_SIZE,ARM_STACK_A,SAU_DS_FRAME in *. change (V_A F+648 <= ATOP) in VT. lia.
    - split;[exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_A53_sites.site_dfk53 LR HP AI F FB R d s m c mx OK MC DK PR)|].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact PR];intros x X;right;exact X.
  Qed.
  Theorem putc resv (service : GzipPutc.Spec.contract (GzipPutc.Combined.image resv)) :
    DriverAstrOperationsAU.operation resv 46%N.
  Proof.
    unfold DriverAstrOperationsAU.operation. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CharDriverAU.sa46_core with (kP:=16)(kN:=1)
      (PS46:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CharSlotAU.PS46c LR HP AI)(E46:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CharSlotAU.E46c LR HP AI).
    - exact (FrameAlignment.AU.arm_frame_aligned LR HP).
    - reflexivity.
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CharDriverAU.KROOM46_stmt;lia.
    - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CharFrameAU.FB46_cl.
    - apply lookup.
    - apply DriverAstrCharReadAU.read.
    - exact (DriverAstrCharSiteAU.run resv service).
    - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CharSlotAU.RF46_cl;first [DriverAstrCallsAU.operation_frame|operation_cell].
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CharSlotAU.GZERR46_cl;first [DriverAstrCallsAU.operation_frame|operation_cell|exact DriverAstrWriteLawsAU.slot].
    - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CharNoteAU.NOTE46_cl;first [exact DriverAstrCallsAU.literal|unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CharDriverAU.KROOM46_stmt;lia|lia].
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_keep.
  Qed.
End Operation.
