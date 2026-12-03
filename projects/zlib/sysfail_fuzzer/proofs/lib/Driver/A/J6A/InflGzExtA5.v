(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflArmT6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require InflGzExtA4. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require InflGzExlA8. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require InflGzOsA4. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require InflGzTmA4. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require InflGzFlA4.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require InflArmN6a.    

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Theorem arm_EXLEN_simAT_N : InflArmN6a.arm_stmtA0TN EXLEN.    
Proof. exact (InflGzExlA8.arm_EXLEN_simAT_of InflGzExtA4.arm_EXTRA_coreAT_ok). Qed.
 
Theorem arm_EXLEN_simAT : InflArmT6a.arm_stmtA0T EXLEN.
Proof. exact (InflArmN6a.arm_stmtA0T_of_N EXLEN arm_EXLEN_simAT_N). Qed.

Theorem arm_OS_simAT_N : InflArmN6a.arm_stmtA0TN OS.    
Proof. exact (InflGzOsA4.arm_OS_simAT_of InflGzExtA4.arm_EXTRA_coreAT_ok). Qed.
 
Theorem arm_OS_simAT : InflArmT6a.arm_stmtA0T OS.
Proof. exact (InflArmN6a.arm_stmtA0T_of_N OS arm_OS_simAT_N). Qed.

Theorem arm_TIME_simAT_N : InflArmN6a.arm_stmtA0TN TIME.    
Proof. exact (InflGzTmA4.arm_TIME_simAT_of InflGzExtA4.arm_EXTRA_coreAT_ok). Qed.
 
Theorem arm_TIME_simAT : InflArmT6a.arm_stmtA0T TIME.
Proof. exact (InflArmN6a.arm_stmtA0T_of_N TIME arm_TIME_simAT_N). Qed.

Theorem arm_FLAGS_simAT_N : InflArmN6a.arm_stmtA0TN FLAGS.    
Proof. exact (InflGzFlA4.arm_FLAGS_simAT_of InflGzExtA4.arm_EXTRA_coreAT_ok). Qed.
 
Theorem arm_FLAGS_simAT : InflArmT6a.arm_stmtA0T FLAGS.
Proof. exact (InflArmN6a.arm_stmtA0T_of_N FLAGS arm_FLAGS_simAT_N). Qed.
End FXG.
