(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipWrite Require WriteAsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require ItemWriteCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipFwrite Require Asan.
From Stdlib Require Import NArith ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverOperationsA DriverRuntimeKitA DriverDispatchA PinnedGzipCloseA
  A_zsiteSA A_minvA ArmFrameKitSA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LibRepFullA SASpFrame ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A44_write_defs CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require WriteOperationA SA_A53_sites 
  ItemSlotA ItemErrnumA ItemNoteA ItemSiteA ItemLookupA ItemByteA SA_A45_proof SA_A45_sites SA_A45_cl_zf SA_A45_cl_stg SA_A45_cl_io SA_A45_cl_out A_dflagA_proof GzipErrorResultA LiteralNoteA.
Import ListNotations.
Local Notation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
Local Notation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation Kit := DriverRuntimeKitA.kit.
Section Operation.
  Context {rc:runConstT}.
  Lemma lookup resv : SA_A45_proof.HG45_stmt resv LR HP AI.
  Proof.
    apply ItemLookupA.lookup;[exact hget0_call|operation_frame| |exact (FrameAlignment.A.arm_frame_aligned LR HP)].
    intros F FB R d s m mx c lo mid sv OK ESP BK F64 MC NS DF DK MU WM PR. split.
    - eapply ArmFrameKitSA.dframeA_keepSA;[exact NS|exact DF|exact MU|exact WM|].
      destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAc_iff LR HP AI _ _ _ _ _ _) MC) as (LA & LB & ER & _ & _ & _ & _ & _ & HE & _).
      pose proof (proj1 (ArmFrameKitSA.arm_site_ofSA F FB OK BK)) as SITE.
      assert (VT : V_A (arm_ctxA F FB) + SA_V_SIZE <= ATOP) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zsiteSA.zV_topSA; eassumption).
      pose proof OK as (_ & L0 & LS & _). cbn [disjoint_from fst snd]. unfold SA_V_SIZE,ARM_STACK_A,SA_DS_FRAME in *. change (V_A F+648 <= ATOP) in VT. lia.
    - split;[exact (SA_A53_sites.site_dfk53 LR HP AI F FB R d s m c mx OK MC DK PR)|].
      eapply ArmFrameKitSA.presFA_weakenSA;[|exact PR];intros x X;right;exact X.
  Qed.
  Theorem write resv (compress:PinnedGzipCloseA.compress resv) (initialize:PinnedGzipCloseA.initialize resv)
      (errors:GzipErrorResultA.either_allocation resv) : DriverOperationsA.operation resv 45%N.
  Proof.
    unfold DriverOperationsA.operation. eapply SA_A45_proof.SA_A45_proof with (kW:=8)(kN:=1)
      (IO45:=SA_A45_sites.io45)(PS45:=ItemSlotA.PS45c LR HP AI)(E45:=ItemSlotA.E45c LR HP AI).
    - exact (FrameAlignment.A.arm_frame_aligned LR HP).
    - reflexivity.
    - lia.
    - apply SA_A45_cl_out.OUT45_cl.
    - apply SA_A45_cl_zf.ZF45_cl2;first [operation_frame|apply SA_A45_cl_io.IOKZ45_io].
    - apply SA_A45_cl_out.FB45_cl.
    - operation_frame.
    - exact (lookup resv).
    - exact (SA_A45_cl_stg.STG45_of resv LR HP AI SA_A45_sites.io45 ltac:(unfold SA_A45_sites.io45;intros;tauto) WriteOperationA.stage).
    - exact (ItemByteA.choice_read resv).
    - unfold SA_A45_proof.FLG45_stmt;intros. eapply SA_A45_sites.FLG45_of;first [eassumption|operation_frame|exact A_dflagA_proof.dsl_flag_specSA].
    - exact (ItemSiteA.run resv
        (GzipFwrite.Asan.lift resv (ItemWriteCallA.call resv (WriteAsan.verified resv compress initialize) errors))).
    - apply ItemSlotA.refile;first [operation_frame|exact (FrameAlignment.A.arm_frame_aligned LR HP)].
    - eapply ItemErrnumA.errnum;first [operation_frame|exact WriteOperationA.slot|exact (FrameAlignment.A.arm_frame_aligned LR HP)].
    - apply ItemNoteA.NOTE49_cl;first [apply LiteralNoteA.note_call_literal;first [operation_cell|operation_runtime]|lia].
    - exact DriverDispatchA.exit_kit_keep.
  Qed.
End Operation.
