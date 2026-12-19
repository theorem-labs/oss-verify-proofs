(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipPutc Require Spec Asan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzRepsCA ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepAP GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require ZiRepA.
From Stdlib Require Import NArith ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverOperationsA DriverRuntimeKitA DriverDispatchA
  A_zsiteSA A_minvA ArmFrameKitSA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LibRepFullA SASpFrame ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A44_write_defs CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Spec Require CharCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A53_sites
 CharDriverA CharFrameA CharLookupA CharReadA CharSlotA CharNoteA CharSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmReadKitSA.
Import ListNotations.
Local Notation LR := LibRepFullA.librepFullA.
Local Notation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation Kit := DriverRuntimeKitA.kit.
Section Operation.
  Context {rc:runConstT}.
  Lemma lookup resv : CharDriverA.HG46_stmt resv LR HP AI.
  Proof.
    apply CharLookupA.HG46_cl;[exact hget0_call|operation_frame|].
    intros F FB R d s m mx c lo mid sv OK ESP BK F64 MC NS DF DK MU WM PR. split.
    - eapply ArmFrameKitSA.dframeA_keepSA;[exact NS|exact DF|exact MU|exact WM|].
      destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAc_iff LR HP AI _ _ _ _ _ _) MC) as (LA & LB & ER & _ & _ & _ & _ & _ & HE & _).
      pose proof (proj1 (ArmFrameKitSA.arm_site_ofSA F FB OK BK)) as SITE.
      assert (VT : V_A (arm_ctxA F FB) + SA_V_SIZE <= ATOP) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zsiteSA.zV_topSA; eassumption).
      pose proof OK as (_ & L0 & LS & _). cbn [disjoint_from fst snd]. unfold SA_V_SIZE,ARM_STACK_A,SA_DS_FRAME in *. change (V_A F+648 <= ATOP) in VT. lia.
    - split;[exact (SA_A53_sites.site_dfk53 LR HP AI F FB R d s m c mx OK MC DK PR)|].
      eapply ArmFrameKitSA.presFA_weakenSA;[|exact PR];intros x X;right;exact X.
  Qed.
  Theorem putc resv (service : GzipPutc.Spec.contract (GzipPutc.Asan.image resv)): DriverOperationsA.operation resv 46%N.
  Proof.
    unfold DriverOperationsA.operation. eapply CharDriverA.sa46_core with (kP:=16)(kN:=1)
      (PS46:=CharSlotA.PS46c LR HP AI)(E46:=CharSlotA.E46c LR HP AI).
    - exact (FrameAlignment.A.arm_frame_aligned LR HP).
    - reflexivity.
    - unfold CharDriverA.KROOM46_stmt;lia.
    - apply CharFrameA.FB46_cl.
    - apply lookup.
    - apply CharReadA.read. intros. eapply (ArmReadKitSA.ADVS50 LR HP AI);first [eassumption|operation_frame].
    - exact (CharSiteA.run resv service).
    - apply CharSlotA.RF46_cl;operation_frame.
    - eapply CharSlotA.GZERR46_cl;first [operation_frame|exact (LibRepAP.LR_GZ_REP_LAW_A_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA)].
    - apply CharNoteA.NOTE46_cl;first [exact note_call|unfold CharDriverA.KROOM46_stmt;lia|lia].
    - exact DriverDispatchA.exit_kit_keep.
  Qed.
End Operation.
