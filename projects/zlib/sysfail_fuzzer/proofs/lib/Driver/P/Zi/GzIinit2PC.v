(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS GzCallConcP GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZiStmtDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadCalleeS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiInit2ZcP GzIinit2P.
Open Scope Z_scope.

Theorem iinit2_gz_spec_zSP_closed : forall {rc : runConstT} (D : Z), ZiStmtDP.ZI_STACK_P <= D ->
  @GzReadCalleeS.iinit2_gz_spec_zS_stmt rc GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP
    GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
    GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_bmap GzRepsC.gz_infrepC
    AddrPS.f_inflateInit2_ AddrPS.a_gz_look_1 D 1.
Proof.
  intros rc D HD. exact (@GzIinit2P.iinit2_gz_spec_zSP rc (@ZiInit2ZcP.init2_zcP_ok rc) D HD).
Qed.
