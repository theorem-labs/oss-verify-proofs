(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallConcP GzRepsC GzReadPW2 GzRocDS AddrPS F_tramp_sys_read
  GzStrErrCalleeP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadLoopInvP GzReadErrStepP GzReadAsmP.

Section AsmCl.
  Context {rc : runConstT}.

  Hypothesis H_GZERR : GzReadErrStepP.GZERR_HYP (rc:=rc).
  Hypothesis H_FETCH : GzReadLoopInvP.FETCH_HYP (rc:=rc).
  Hypothesis H_DECU : GzReadLoopInvP.DECU_HYP (rc:=rc).

  Theorem gz_read_PC :
    @GzReadPW2.gz_read_stmtPW2 rc GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
      GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok
      GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rclient GzCallConcP.gzc_bmap GzRepsC.gz_defrepC
      GzRepsC.gz_infrepC AddrPS.f_gz_read GzRocDS.GZREAD_DEPTH_P.
  Proof using H_GZERR H_FETCH H_DECU.
    exact (GzReadAsmP.gz_read_P H_GZERR H_FETCH H_DECU F_tramp_sys_read.tramp_sys_read_spec
             GzStrErrCalleeP.strerror_gz_spec_S_P).
  Qed.
End AsmCl.
