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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import ArgsOkD F_snprintf3L.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import snprintf_c_proof_r2 SnprintfDynSU SnprintfDynSU_args.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import SnprintfDynSUL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require SnprintfDynSU_proof.
Import ListNotations.
Open Scope Z_scope.

Theorem snprintf_dyn_proofSUL : SNPRINTF_DYNUL.
Proof.
  unfold SNPRINTF_DYNUL, snprintf_dyn_stmtSUL. intros until canary. cbv zeta.
  intros Ha0 Ha1 Hn Ha2 DST FS STW AD PP FPC ST LO GLO SSP MI FRM POS HDhi HDg Hq.
  destruct HDg as [HDg | HDb].
  - exact (SnprintfDynSU_proof.snprintf_dyn_proofSU ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
             s11 t3 t4 t5 t6 F fc m D A n junk fmt stw args ps r lo canary
             Ha0 Ha1 Hn Ha2 DST FS STW AD PP FPC ST LO GLO SSP MI FRM POS HDhi HDg Hq).
  - destruct (Pf_iface.fmt_static_facts m A fmt FS MI) as (BY & HF & P1 & HA0 & HA).
    pose proof (rw_cells_bound _ _ _ _ DST) as DB. pose proof (bytes_at_bound _ _ _ _ STW) as SB.
    assert (AOK : args_okd D n m lo (bv_unsigned sp) ([a3; a4; a5; a6; a7] ++ stw) args).
    { apply args_dyn_okd; [lia | unfold snprintf_c_proof_r2.SNP_DEPTH in LO; lia | exact AD]. }
    clear AD.
    assert (HDlo : D + n <= lo) by (unfold GLOBALS_TOP in GLO; lia).
    eapply snprintf3_proof; try eassumption; try lia.
Qed.
