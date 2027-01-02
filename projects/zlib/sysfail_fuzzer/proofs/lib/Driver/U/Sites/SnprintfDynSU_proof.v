(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr SysStep Image FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Bytes PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import F_memset F_memcpy Stdio_kit F_syscalls StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_pop_arg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Pf_iface F_snfile F_snprintf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import ArgsOkD F_snprintf3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import snprintf_c_proof_r2 SnprintfDynSU SnprintfDynSU_args.
Import ListNotations.
Open Scope Z_scope.

Theorem snprintf_dyn_proofSU : SNPRINTF_DYN_U.
Proof.
  unfold SNPRINTF_DYN_U, snprintf_dyn_stmtSU. intros until canary. cbv zeta.
  intros Ha0 Ha1 Hn Ha2 DST FS STW AD PP FPC ST LO GLO SSP MI FRM POS HDhi HDg Hq.
  destruct (Pf_iface.fmt_static_facts m A fmt FS MI) as (BY & HF & P1 & HA0 & HA).
  pose proof (rw_cells_bound _ _ _ _ DST) as DB. pose proof (bytes_at_bound _ _ _ _ STW) as SB.
  assert (AOK : args_okd D n m lo (bv_unsigned sp) ([a3; a4; a5; a6; a7] ++ stw) args).
  { apply args_dyn_okd; [lia | unfold snprintf_c_proof_r2.SNP_DEPTH in LO; lia | exact AD]. }
  clear AD.
  destruct POS as [HD | HDlo].
  - eapply snprintfd_proof; try eassumption; try lia.
  - eapply snprintf3_proof; try eassumption; try lia.
Qed.
