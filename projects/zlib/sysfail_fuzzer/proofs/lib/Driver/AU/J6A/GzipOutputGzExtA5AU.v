(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputLayoutAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompStaticOutputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputTablesAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputGzExtA4AU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputGzExlA8AU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputGzOsA4AU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputGzTmA4AU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputGzFlA4AU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputCursorAU.    

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Theorem arm_EXLEN_simAT_N : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCursorAU.arm_stmtA0TN OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.EXLEN.    
Proof. exact (GzipOutputGzExlA8AU.arm_EXLEN_simAT_of GzipOutputGzExtA4AU.arm_EXTRA_coreAT_ok). Qed.
 


Theorem arm_OS_simAT_N : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCursorAU.arm_stmtA0TN OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.OS.    
Proof. exact (GzipOutputGzOsA4AU.arm_OS_simAT_of GzipOutputGzExtA4AU.arm_EXTRA_coreAT_ok). Qed.
 


Theorem arm_TIME_simAT_N : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCursorAU.arm_stmtA0TN OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.TIME.    
Proof. exact (GzipOutputGzTmA4AU.arm_TIME_simAT_of GzipOutputGzExtA4AU.arm_EXTRA_coreAT_ok). Qed.
 


Theorem arm_FLAGS_simAT_N : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCursorAU.arm_stmtA0TN OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.FLAGS.    
Proof. exact (GzipOutputGzFlA4AU.arm_FLAGS_simAT_of GzipOutputGzExtA4AU.arm_EXTRA_coreAT_ok). Qed.
 

End FXG.
