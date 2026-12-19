(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipWrite Require WriteAsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require PutsCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipPuts Require Asan.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A53_sites
 PutsDriverA PutsFrameA PutsLookupA PutsStringA PutsSlotA PutsErrorA PutsNoteA PutsAfterA PutsDriverBridgeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require StringOperationA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require PinnedGzipCloseA.
Import ListNotations.
Local Notation LR := LibRepFullA.librepFullA.
Local Notation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation Kit := DriverRuntimeKitA.kit.
Section Operation.
  Context {rc:runConstT}.
  Lemma lookup resv : PutsDriverA.HG47_stmt resv LR HP AI.
  Proof.
    apply PutsLookupA.HG47_cl;[exact hget0_call|operation_frame|].
    intros F FB R d s m mx c lo mid sv OK ESP BK F64 MC NS DF DK MU WM PR. split.
    - eapply ArmFrameKitSA.dframeA_keepSA;[exact NS|exact DF|exact MU|exact WM|].
      destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAc_iff LR HP AI _ _ _ _ _ _) MC) as (LA & LB & ER & _ & _ & _ & _ & _ & HE & _).
      pose proof (proj1 (ArmFrameKitSA.arm_site_ofSA F FB OK BK)) as SITE.
      assert (VT : V_A (arm_ctxA F FB) + SA_V_SIZE <= ATOP) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zsiteSA.zV_topSA; eassumption).
      pose proof OK as (_ & L0 & LS & _). cbn [disjoint_from fst snd]. unfold SA_V_SIZE,ARM_STACK_A,SA_DS_FRAME in *. change (V_A F+648 <= ATOP) in VT. lia.
    - split;[exact (SA_A53_sites.site_dfk53 LR HP AI F FB R d s m c mx OK MC DK PR)|].
      eapply ArmFrameKitSA.presFA_weakenSA;[|exact PR];intros x X;right;exact X.
  Qed.
  Theorem operation resv (compress:PinnedGzipCloseA.compress resv) (initialize:PinnedGzipCloseA.initialize resv) : DriverOperationsA.operation resv 47%N.
  Proof.
    unfold DriverOperationsA.operation. eapply PutsDriverA.sa47_core with (LOCPS:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AciLocaleSA.LOCP_SA)(kC:=0)(kP:=8)(kN:=1)
      (CS47:=PutsStringA.CS47c LR HP AI)(PS47:=PutsAfterA.slot)(E47:=PutsSlotA.E47c LR HP AI).
    - reflexivity.
    - unfold PutsDriverA.KROOM47_stmt;lia.
    - apply PutsFrameA.FB47_cl.
    - apply lookup.
    - apply PutsStringA.CSTR47_cl;[exact (StringOperationA.call resv)| |lia].
      intros F FB R d s m mx c ok _ mem keep fake. exact (SA_A53_sites.site_dfk53 LR HP AI F FB R d s m c mx ok mem fake keep).
    - exact (PutsDriverBridgeA.run resv
        (GzipPuts.Asan.lift resv (PutsCallA.call resv (WriteAsan.verified resv compress initialize)))).
    - exact (PutsAfterA.length_call resv).
    - apply PutsSlotA.RF47_cl;operation_frame.
    - eapply PutsErrorA.GZERR47_cl;first [operation_frame|exact (LibRepAP.LR_GZ_REP_LAW_A_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA)].
    - apply PutsNoteA.NOTE47_cl; first [exact note_call|lia].
    - exact DriverDispatchA.exit_kit_keep.
    - exact (FrameAlignment.A.arm_frame_aligned LR HP).
  Qed.
End Operation.
