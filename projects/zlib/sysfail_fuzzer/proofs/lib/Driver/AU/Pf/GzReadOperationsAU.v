(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import NArith ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top Require Import OperationBindAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA GzRepsCAU ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA LibRepAP GzRhinvCAU QueryStackAU ArmGzLeafRetSA ArmGzLeafRetStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU HgetCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require TellBodyAU EofBodyAU SAU_A52_cl SAU_A52_cl2 SAU_A54_cl SAU_A54_cl2.

Theorem gz_query_call {rc : runConstT} :
  ArmGzLeafRetStmtSA.arm_gz_leaf_ret_stmtSA LibRepFullA.librepFullA LibRepA.hpA AInstanceFSAU.AI_SA.
Proof.
  eapply ArmGzLeafRetSA.arm_gz_leaf_retSA with (gz_defrep:=GzRepsCAU.gz_defrepCA)
    (gz_infrep:=GzRepsCAU.gz_infrepCA) (gz_rhinv:=GzRhinvCAU.gz_rhinvCA).
  - exact (LibRepAP.LR_GZ_REP_LAW_A_ok ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA
             GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
  - apply QueryStackAU.arm_minv_stackSA; first [operation_frame |operation_cell].
Qed.

Theorem tell_operation {rc : runConstT} resv : operation resv 52%N.
Proof.
  unfold operation. apply TellBodyAU.TellBodyAUx.
  - reflexivity.
  - eapply SAU_A52_cl.GQ52_closeSA; first [exact (LibRepA.ll_kindsA _ _ LibRepFullA.lib_lawsA_full) |exact hget0_call].
  - eapply SAU_A52_cl2.TELL52_closeSA; exact gz_query_call.
  - eapply SAU_A52_cl.NT52_closeSA; exact note_literal_call.
Qed.

Theorem eof_operation {rc : runConstT} resv : operation resv 54%N.
Proof.
  unfold operation. apply EofBodyAU.EofBodyAUx.
  - reflexivity.
  - eapply SAU_A54_cl.GQ54_closeSA; first [exact (LibRepA.ll_kindsA _ _ LibRepFullA.lib_lawsA_full) |exact hget0_call].
  - eapply SAU_A54_cl2.EOF54_closeSA; exact gz_query_call.
  - eapply SAU_A54_cl.NT54_closeSA; exact note_literal_call.
Qed.
