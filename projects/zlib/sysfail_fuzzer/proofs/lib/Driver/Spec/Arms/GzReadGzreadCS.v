(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadRunPd GzReadDecompBPf GzRdWBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzRdRun39.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadGzreadWS.
Theorem gzread_run : GzRdRun39.gzread_run_stmt.
Proof.
  exact (GzReadGzreadWS.gzread_run_of GzReadRunPd.gz_fetch_runPdL GzReadRunPd.gz_fetch_runPdS
           GzReadDecompBPf.gz_decomp_user_runPdL_B GzReadDecompBPf.gz_decomp_user_runPdS_B GzRdWBridge.gz_rdW_of_oi).
Qed.
