(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadRun GzReadRunPd GzReadDecompBPf GzRdWBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzRdRunW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadReadW GzRdRunWP.

Local Ltac leaf :=
  first [ exact GzReadRunPd.gz_fetch_runPdL | exact GzReadRunPd.gz_fetch_runPdS
        | exact GzReadDecompBPf.gz_decomp_user_runPdL_B | exact GzReadDecompBPf.gz_decomp_user_runPdS_B
        | exact GzRdWBridge.gz_rdW_of_oi | exact GzReadRunPd.gz_look_runW ].

Theorem gzgetc_runK : GzRdRunW.gzgetc_runK_stmt.
Proof. apply GzRdRunWP.gzgetc_runK_of; leaf. Qed.

Theorem gzfread_runK : GzRdRunW.gzfread_runK_stmt.
Proof. apply GzRdRunWP.gzfread_runK_of; leaf. Qed.

Theorem gzungetc_runK : GzRdRunW.gzungetc_runK_stmt.
Proof. apply GzRdRunWP.gzungetc_runK_of; leaf. Qed.

Theorem gz_read_runW : GzReadRun.gz_read_runW_stmt.
Proof. apply GzReadReadW.gz_read_runW_of; leaf. Qed.
