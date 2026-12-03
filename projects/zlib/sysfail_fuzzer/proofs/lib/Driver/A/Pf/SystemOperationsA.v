(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import NArith ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require Import OperationBindA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA ZtRepA GzRepsCA F_tramp_sysm_plan F_tramp_sysm_unlink F_tramp_sysm_get.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA LibLawsStateA MinvcSysSA GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SysMemoryA SA_A31_proof SA_A28_proof SA_A54_note.

Local Notation LR := LibRepFullA.librepFullA.
Local Notation HP := LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.

Theorem syscall_memory {rc : runConstT} : MinvcSysSA.minvc_sysGA_stmt LR HP AI.
Proof. apply SysMemoryA.minvc_sysGA; first [operation_frame |operation_cell]. Qed.

Theorem syscall_errno : forall m d ps LA LBL, LR m d ps LA LBL ->
  (-2^31 <= DslZlibS.zt_errno (DState.d_t d) < 2^31)%Z.
Proof.
  intros m d ps LA LBL H.
  pose proof (LibLawsStateA.LR_ZTINV_lawA_ok ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA
    GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA m d ps LA LBL H) as HI.
  unfold ZtInvU.ztinv, ZtInvU.ZT_ERRNO_RANGE in HI. tauto.
Qed.

Theorem syscall_state : LibLawsStateA.LR_TSYS_lawA LR.
Proof.
  exact (LibLawsStateA.LR_TSYS_lawA_ok ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA
    GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA LibRepFullA.rep_lawsA_full).
Qed.

Theorem unlink_operation {rc : runConstT} resv : operation resv 31%N.
Proof.
  unfold operation. apply SA_A31_proof.sa31_proof.
  all: first [exact syscall_memory |exact syscall_state |exact syscall_errno
             |exact F_tramp_sysm_unlink.tramp_sysm_unlinkSA_walk |exact F_tramp_sysm_get.tramp_sysm_nfdsSA_spec
             |exact SA_A54_note.arg_i54A |operation_runtime |operation_cell |reflexivity].
Qed.

Theorem sysplan_operation {rc : runConstT} resv : operation resv 28%N.
Proof.
  unfold operation. apply SA_A28_proof.sa28A.
  all: first [exact syscall_memory |exact syscall_state |exact syscall_errno
             |exact (F_tramp_sysm_plan.tramp_sysm_planSA_spec rc) |exact report_call
             |operation_frame |reflexivity].
Qed.
