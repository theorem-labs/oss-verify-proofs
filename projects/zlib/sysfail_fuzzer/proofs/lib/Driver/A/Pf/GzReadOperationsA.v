(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import NArith ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require Import OperationBindA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA GzRepsCA ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA LibRepAP GzRhinvCA ArmReadKitSA ArmGzLeafRetSA ArmGzLeafRetStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require TellBodyA EofBodyA SA_A52_cl SA_A52_cl2 SA_A54_cl SA_A54_cl2.

Theorem gz_query_call {rc : runConstT} :
  ArmGzLeafRetStmtSA.arm_gz_leaf_ret_stmtSA LibRepFullA.librepFullA LibRepA.hpA AInstanceFSA.AI_SA.
Proof.
  eapply ArmGzLeafRetSA.arm_gz_leaf_retSA with (gz_defrep:=GzRepsCA.gz_defrepCA)
    (gz_infrep:=GzRepsCA.gz_infrepCA) (gz_rhinv:=GzRhinvCA.gz_rhinvCA).
  - exact (LibRepAP.LR_GZ_REP_LAW_A_ok ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA
             GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
  - apply ArmReadKitSA.arm_minv_stackSA; operation_frame.
Qed.

Theorem tell_operation {rc : runConstT} resv : operation resv 52%N.
Proof.
  unfold operation. apply TellBodyA.TellBodyAx.
  - reflexivity.
  - eapply SA_A52_cl.GQ52_closeSA; first [operation_frame |exact hget0_call].
  - eapply SA_A52_cl2.TELL52_closeSA; exact gz_query_call.
  - eapply SA_A52_cl.NT52_closeSA; exact note_call.
Qed.

Theorem eof_operation {rc : runConstT} resv : operation resv 54%N.
Proof.
  unfold operation. apply EofBodyA.EofBodyAx.
  - reflexivity.
  - eapply SA_A54_cl.GQ54_closeSA; first [operation_frame |exact hget0_call].
  - eapply SA_A54_cl2.EOF54_closeSA; exact gz_query_call.
  - eapply SA_A54_cl.NT54_closeSA; exact note_call.
Qed.
