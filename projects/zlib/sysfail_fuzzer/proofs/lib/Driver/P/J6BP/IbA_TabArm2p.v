(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import Callee6ip Itab6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6BP Require Import IbArmStmt6p IbA_TabArmp.

Theorem tab_step_P : TAB_STEP_P.
Proof. exact (tab_step_P_of (fun fx => @itable_run6p_ok fx)). Qed.
