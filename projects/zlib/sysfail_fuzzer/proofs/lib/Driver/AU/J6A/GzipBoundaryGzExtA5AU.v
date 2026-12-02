(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipBoundaryTablesAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipBoundaryGzExtA4AU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipBoundaryGzExlA8AU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipBoundaryGzOsA4AU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipBoundaryGzTmA4AU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipBoundaryGzFlA4AU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipBoundaryCursorAU.    

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Theorem arm_EXLEN_simAT_N : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipBoundaryCursorAU.arm_stmtA0TN OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.EXLEN.    
Proof. exact (GzipBoundaryGzExlA8AU.arm_EXLEN_simAT_of GzipBoundaryGzExtA4AU.arm_EXTRA_coreAT_ok). Qed.
 


Theorem arm_OS_simAT_N : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipBoundaryCursorAU.arm_stmtA0TN OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.OS.    
Proof. exact (GzipBoundaryGzOsA4AU.arm_OS_simAT_of GzipBoundaryGzExtA4AU.arm_EXTRA_coreAT_ok). Qed.
 


Theorem arm_TIME_simAT_N : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipBoundaryCursorAU.arm_stmtA0TN OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.TIME.    
Proof. exact (GzipBoundaryGzTmA4AU.arm_TIME_simAT_of GzipBoundaryGzExtA4AU.arm_EXTRA_coreAT_ok). Qed.
 


Theorem arm_FLAGS_simAT_N : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipBoundaryCursorAU.arm_stmtA0TN OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.FLAGS.    
Proof. exact (GzipBoundaryGzFlA4AU.arm_FLAGS_simAT_of GzipBoundaryGzExtA4AU.arm_EXTRA_coreAT_ok). Qed.
 

End FXG.
