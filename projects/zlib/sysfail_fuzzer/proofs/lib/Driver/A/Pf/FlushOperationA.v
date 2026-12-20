(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require FlushCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverCloseDepthA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipFlush Require Asan.
From Stdlib Require Import NArith ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverOperationsA DriverRuntimeKitA DriverDispatchA PinnedGzipCloseA
  A_zsiteSA A_minvA ArmFrameKitSA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LibRepFullA SASpFrame ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A44_write_defs CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require WriteOperationA SA_A53_sites SA_A49_proof FlushFrameA FlushLookupA FlushByteA
  FlushSlotA FlushErrnumA FlushNoteA FlushSiteA.
Import ListNotations.
Local Notation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
Local Notation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation Kit := DriverRuntimeKitA.kit.
Section Operation.
  Context {rc:runConstT}.
  Lemma lookup resv : SA_A49_proof.HG49_stmt resv LR HP AI.
  Proof.
    apply FlushLookupA.HG49_cl;[exact hget0_call|operation_frame|].
    intros F FB R d s m mx c lo mid sv OK ESP BK F64 MC NS DF DK MU WM PR. split.
    - eapply ArmFrameKitSA.dframeA_keepSA;[exact NS|exact DF|exact MU|exact WM|].
      destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAc_iff LR HP AI _ _ _ _ _ _) MC) as (LA & LB & ER & _ & _ & _ & _ & _ & HE & _).
      pose proof (proj1 (ArmFrameKitSA.arm_site_ofSA F FB OK BK)) as SITE.
      assert (VT : V_A (arm_ctxA F FB) + SA_V_SIZE <= ATOP) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zsiteSA.zV_topSA; eassumption).
      pose proof OK as (_ & L0 & LS & _). cbn [disjoint_from fst snd]. unfold SA_V_SIZE,ARM_STACK_A,SA_DS_FRAME in *. change (V_A F+648 <= ATOP) in VT. lia.
    - split;[exact (SA_A53_sites.site_dfk53 LR HP AI F FB R d s m c mx OK MC DK PR)|].
      eapply ArmFrameKitSA.presFA_weakenSA;[|exact PR];intros x X;right;exact X.
  Qed.
  Theorem flush resv (compress:PinnedGzipCloseA.compress resv) (initialize:PinnedGzipCloseA.initialize resv) :
    DriverOperationsA.operation resv 49%N.
  Proof.
    unfold DriverOperationsA.operation. eapply SA_A49_proof.sa49_core with (kF:=16)(kN:=1)
      (PS49:=FlushSlotA.PS49c LR HP AI)(E49:=FlushSlotA.E49c LR HP AI).
    - exact (FrameAlignment.A.arm_frame_aligned LR HP).
    - reflexivity.
    - lia.
    - apply FlushFrameA.FB49_cl.
    - apply lookup.
    - apply FlushByteA.choice_read.
    - exact (FlushSiteA.run resv
        (GzipFlush.Asan.lift resv DriverCloseDepthA.depth (FlushCallA.call resv compress initialize))).
    - apply FlushSlotA.RF49_cl;operation_frame.
    - eapply FlushErrnumA.GZERR49_cl;first [operation_frame|exact WriteOperationA.slot].
    - apply FlushNoteA.NOTE49_cl;first [exact note_call|lia].
    - exact DriverDispatchA.exit_kit_keep.
  Qed.
End Operation.
