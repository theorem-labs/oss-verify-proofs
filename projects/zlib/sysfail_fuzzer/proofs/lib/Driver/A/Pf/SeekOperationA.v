(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import NArith ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require Import OperationBindA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA LibRepFullA LocPin0InstSA GzRepsCA ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require AciRowsSA DriverDispatchA ArmReadKitSA LibRepA LibRepAP GzRhinvCA GzEntA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzReadOperationsA SeekSitesA SA_A50_fb
 SA_A50_cl_rd SA_A50_cl_u16 SA_A50_cl_out SA_A50_cl_note SA_A50_cl_gzerr SA_A50_cl_hget SA_A50_cl_tell.
Local Notation LR := LibRepFullA.librepFullA.
Local Notation HP := LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.

Theorem seek {rc:runConstT} resv : operation resv 50%N.
Proof.
  unfold operation. apply (SeekSitesA.body resv).
  - reflexivity.
  - lia.
  - apply SA_A50_cl_out.OUT50_cl. intros. eapply (ArmReadKitSA.KEEPO50 LR HP AI); first [eassumption|operation_frame].
  - intros F FB sv RNG d s m (OK & _ & BK & _) (c & MC).
    apply (SA_A50_fb.fb50_of_align F FB OK BK). exact (FrameAlignment.A.arm_frame_aligned _ _ _ _ _ _ _ _ _ MC).
  - apply SA_A50_cl_hget.HG50_cl.
    + exact hgetN_call.
    + intros. eapply (ArmReadKitSA.KEEPH50 LR HP AI);first [eassumption|unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.SASpFrame.SA_DS_FRAME in *;lia].
    + intros F FB RNG s m c d i e (la & lb & er & _ & _ & _ & _ & _ & _ & LRm & _) DI SL EE HK HPN.
      exact (GzEntA.gz_entA LR HP (LibRepA.ll_kindsA _ _ LibRepFullA.lib_lawsA_full) m d _ la lb i e LRm DI SL EE HK HPN).
  - apply SA_A50_cl_rd.RD50_cl. intros. eapply (ArmReadKitSA.ADV50 LR HP AI); first [eassumption|operation_frame].
  - apply SA_A50_cl_u16.U16_50_cl. intros. eapply (ArmReadKitSA.ADVS50 LR HP AI); first [eassumption|operation_frame].
  - apply SA_A50_cl_tell.TELL50_cl. exact GzReadOperationsA.gz_query_call.
  - apply SeekSitesA.seek_call.
  - apply SeekSitesA.refile.
  - eapply SA_A50_cl_gzerr.GZERR50_cl;first [operation_frame|exact (LibRepAP.LR_GZ_REP_LAW_A_ok ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA
                       GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA)].
  - eapply SA_A50_cl_note.NOTE50_cl;first [exact note_call|lia].
  - apply LocPin0InstSA.EXIT_KIT_KEEP_lawSA0_inst;[exact DriverDispatchA.exit_kit_aci|].
    rewrite AInstanceFSA.AI_SA_aci. apply AciRowsSA.covb_ok. vm_compute;reflexivity.
  - intros m [(_ & _ & L) _]. exact L.
Qed.
