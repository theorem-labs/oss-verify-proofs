(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadRunPd GzReadDecompBPf GzRdWBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzRdDinvS GzRdRunW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzRdRunWPS.
 
Local Ltac prem :=
  first [ exact GzReadRunPd.gz_fetch_runPdL | exact GzReadRunPd.gz_fetch_runPdS
        | exact GzReadDecompBPf.gz_decomp_user_runPdL_B | exact GzReadDecompBPf.gz_decomp_user_runPdS_B
        | exact GzRdWBridge.gz_rdW_of_oi | exact GzReadRunPd.gz_look_runW ].

Theorem gzgetc_run : GzRdDinvS.gzgetc_run_stmt.
Proof. apply GzRdRunW.gzgetc_run_of_runK. eapply GzRdRunWPS.gzgetc_runK_of; prem. Qed.

Theorem gzfread_run : GzRdDinvS.gzfread_run_stmt.
Proof. apply GzRdRunW.gzfread_run_of_runK. eapply GzRdRunWPS.gzfread_runK_of; prem. Qed.

Theorem gzungetc_run : GzRdDinvS.gzungetc_run_stmt.
Proof. apply GzRdRunW.gzungetc_run_of_runK. eapply GzRdRunWPS.gzungetc_runK_of; prem. Qed.
