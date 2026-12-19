(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallConcP GzRepsC GzReadPW2 GzRocDS AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadClose2P GzLookInstP.
Open Scope Z_scope.

Section Close3.
  Context {rc : runConstT}.

  Theorem gz_read_PZ :
    @GzReadPW2.gz_read_stmtPW2 rc GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
      GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok
      GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rclient GzCallConcP.gzc_bmap GzRepsC.gz_defrepC
      GzRepsC.gz_infrepC AddrPS.f_gz_read GzRocDS.GZREAD_DEPTH_P.
  Proof using.
    exact (@GzReadClose2P.gz_read_PH rc (@GzLookInstP.look_inst_P_contract rc)).
  Qed.
End Close3.
