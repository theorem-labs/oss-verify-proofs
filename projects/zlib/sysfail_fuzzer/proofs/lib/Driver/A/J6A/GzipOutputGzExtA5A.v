(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDecompStaticOutputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputTablesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputGzExtA4A. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputGzExlA8A. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputGzOsA4A. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputGzTmA4A. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputGzFlA4A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputCursorA.    

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Theorem arm_EXLEN_simAT_N : GzipOutputCursorA.arm_stmtA0TN EXLEN.    
Proof. exact (GzipOutputGzExlA8A.arm_EXLEN_simAT_of GzipOutputGzExtA4A.arm_EXTRA_coreAT_ok). Qed.
 


Theorem arm_OS_simAT_N : GzipOutputCursorA.arm_stmtA0TN OS.    
Proof. exact (GzipOutputGzOsA4A.arm_OS_simAT_of GzipOutputGzExtA4A.arm_EXTRA_coreAT_ok). Qed.
 


Theorem arm_TIME_simAT_N : GzipOutputCursorA.arm_stmtA0TN TIME.    
Proof. exact (GzipOutputGzTmA4A.arm_TIME_simAT_of GzipOutputGzExtA4A.arm_EXTRA_coreAT_ok). Qed.
 


Theorem arm_FLAGS_simAT_N : GzipOutputCursorA.arm_stmtA0TN FLAGS.    
Proof. exact (GzipOutputGzFlA4A.arm_FLAGS_simAT_of GzipOutputGzExtA4A.arm_EXTRA_coreAT_ok). Qed.
 

End FXG.
