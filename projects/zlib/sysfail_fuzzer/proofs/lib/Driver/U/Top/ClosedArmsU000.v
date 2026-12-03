(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import NArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require Import AsmBindU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require AsmArmsU_00.

Definition closed_arm_00_U {rc : runConstT} :
  @ArmStmtSU.arm_stmtSUxB rc ZS KD KI KG SD SI SG SF LIBU HPU 0%N :=
  @AsmArmsU_00.arm_00_U rc.
