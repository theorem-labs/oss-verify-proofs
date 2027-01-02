(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import NArith ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciCellsSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top Require Import OperationBindAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA ZtRepA GzRepsCAU F_tramp_sysm_plan F_tramp_sysm_unlink F_tramp_sysm_get.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA LibLawsStateA MinvcSysSA GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SysMemoryAU SAU_A31_proof SAU_A54_note.

Local Notation LR := LibRepFullA.librepFullA.
Local Notation HP := LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.

Theorem syscall_memory {rc : runConstT} : MinvcSysSA.minvc_sysGA_stmt LR HP AI.
Proof. apply SysMemoryAU.minvc_sysGA.
  all: first [operation_frame |operation_cell |destruct AciCellsSAU.cell_sysSAU as (iv & I & L & H); cell_end iv I].
Qed.

Theorem syscall_errno : forall m d ps LA LBL, LR m d ps LA LBL ->
  (-2^31 <= DslZlibS.zt_errno (DState.d_t d) < 2^31)%Z.
Proof.
  intros m d ps LA LBL H.
  pose proof (LibLawsStateA.LR_ZTINV_lawA_ok ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA
    GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA m d ps LA LBL H) as HI.
  unfold ZtInvU.ztinv, ZtInvU.ZT_ERRNO_RANGE in HI. tauto.
Qed.

Theorem syscall_state : LibLawsStateA.LR_TSYS_lawA LR.
Proof.
  exact (LibLawsStateA.LR_TSYS_lawA_ok ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA
    GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA LibRepFullA.rep_lawsA_full).
Qed.

Theorem unlink_operation {rc : runConstT} resv : operation resv 31%N.
Proof.
  unfold operation. apply SAU_A31_proof.sa31_proof.
  all: first [exact syscall_memory |exact syscall_state |exact syscall_errno
             |exact F_tramp_sysm_unlink.tramp_sysm_unlinkSAU_walk |exact F_tramp_sysm_get.tramp_sysm_nfdsSAU_spec
             |exact SAU_A54_note.arg_i54A |exact note_literal_call |reflexivity].
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A28_proof LiteralReportAU.
Theorem sysplan_operation {rc : runConstT} resv : operation resv 28%N.
Proof.
  unfold operation. apply SAU_A28_proof.sa28A.
  all: first [exact syscall_memory | exact syscall_state | exact syscall_errno
             | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.F_tramp_sysm_plan.tramp_sysm_planSAU_spec rc) | exact LiteralReportAU.report_call
             | operation_frame | operation_cell | reflexivity].
Qed.
