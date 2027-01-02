(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipBoundaryTablesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipBoundaryGzExtA4A. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipBoundaryGzExlA8A. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipBoundaryGzOsA4A. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipBoundaryGzTmA4A. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipBoundaryGzFlA4A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipBoundaryCursorA.    

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Theorem arm_EXLEN_simAT_N : GzipBoundaryCursorA.arm_stmtA0TN EXLEN.    
Proof. exact (GzipBoundaryGzExlA8A.arm_EXLEN_simAT_of GzipBoundaryGzExtA4A.arm_EXTRA_coreAT_ok). Qed.
 


Theorem arm_OS_simAT_N : GzipBoundaryCursorA.arm_stmtA0TN OS.    
Proof. exact (GzipBoundaryGzOsA4A.arm_OS_simAT_of GzipBoundaryGzExtA4A.arm_EXTRA_coreAT_ok). Qed.
 


Theorem arm_TIME_simAT_N : GzipBoundaryCursorA.arm_stmtA0TN TIME.    
Proof. exact (GzipBoundaryGzTmA4A.arm_TIME_simAT_of GzipBoundaryGzExtA4A.arm_EXTRA_coreAT_ok). Qed.
 


Theorem arm_FLAGS_simAT_N : GzipBoundaryCursorA.arm_stmtA0TN FLAGS.    
Proof. exact (GzipBoundaryGzFlA4A.arm_FLAGS_simAT_of GzipBoundaryGzExtA4A.arm_EXTRA_coreAT_ok). Qed.
 

End FXG.
