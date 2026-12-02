(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import NArith ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require Import OperationBindA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA ZtRepA GzRepsCA F_tramp_sysm_close.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA LibLawsStateA MinvcSysSA GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibLawsSlotA LibLawsFdSlotA LibLawsFdDropA LawsGlueA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SystemOperationsA SA_A34_proof SA_A54_note.

Local Notation LR := LibRepFullA.librepFullA.
Local Notation HP := LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.

Theorem close_fd {rc:runConstT} resv : operation resv 34%N.
Proof.
  unfold operation. apply SA_A34_proof.sa34_proof.
  all: first [exact SystemOperationsA.syscall_memory |exact SystemOperationsA.syscall_state
             |exact F_tramp_sysm_close.tramp_sysm_closeSA_spec |exact SA_A54_note.arg_i54A
             |exact (LibLawsFdDropA.LR_FD_DROP_lawA_ok _ _ _ _ _ _ _ LibRepFullA.rep_lawsA_full)
             |exact (LibLawsFdSlotA.LR_FD_SLOT_lawA_ok ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA)
             |exact (LibLawsSlotA.LR_FD_RANGE_lawA_ok ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA)
             |exact (LawsGlueA.LR_HP_NONE_lawA_of _ _ LibRepFullA.lib_lawsA_full)
             |operation_frame |operation_runtime |operation_cell |reflexivity].
Qed.
