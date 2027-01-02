(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import zlibVersion_seg_r2.
Open Scope Z_scope.

Theorem zlibVersion_seg_r2 : zlibVersion_seg_r2_stmt.
Proof.
  unfold zlibVersion_seg_r2_stmt. intros until x31. intros K. unfold P_ZLIBVERSION, A_ZVERSION in *.
  zstep. zstep. zstep. exact K.
Qed.

Print Assumptions zlibVersion_seg_r2.
