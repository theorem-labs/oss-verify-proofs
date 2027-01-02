(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadRun GzReadRunL GzReadDecompB.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallConcP GzRepsC AddrPS GzReadPW2 RMallocE RMalloc_iface
  GzReadReadW GzStrErrCalleeP GzReadTopP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require strlen_spec_r2 SnprintfDynSL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzErrorSpecDP.
Open Scope Z_scope.
#[local] Abbreviation PS := GzCallConcP.gzc_psegs.

Section ReadAtP.
  Context {rc : runConstT}.
   
  Hypothesis STRLEN : strlen_spec_r2.strlen_spec_r2_stmt.
  Hypothesis HMALLOC : @RMallocE.rmalloc_stmt_e rc.
  Hypothesis SNP : SnprintfDynSL.SNPRINTF_DYNL.
  Hypothesis HFREE : @RMallocE.rfree_stmt_e rc.
   
  Hypothesis PDL : GzReadRunL.gz_fetch_runPdL_stmt.
  Hypothesis PDS : GzReadRun.gz_fetch_runPdS_stmt.
  Hypothesis DUL : GzReadDecompB.gz_decomp_user_runPdL_stmtB.
  Hypothesis DUS : GzReadDecompB.gz_decomp_user_runPdS_stmtB.

   
  Theorem gzread_at_P : forall Dx Dr : Z, 0 <= Dr -> Dr + 48 <= Dx -> 8240 + 48 <= Dx ->
    @GzReadPW2.gz_read_stmtPW2 rc PS GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP
      GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
      GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rclient GzCallConcP.gzc_bmap
      GzRepsC.gz_defrepC GzRepsC.gz_infrepC AddrPS.f_gz_read Dr ->
    @GzReadPW2.gzread_stmtPW2 rc PS GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP
      GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
      GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rclient GzCallConcP.gzc_bmap
      GzRepsC.gz_defrepC GzRepsC.gz_infrepC AddrPS.f_gzread Dx.
  Proof.
    intros Dx Dr H0 H1 H2 HREAD.
    pose proof (GzReadReadW.gz_read_runW_of PDL PDS DUL DUS) as HRUN.
    pose proof (@GzStrErrCalleeP.strerror_gz_spec_S_P rc) as HSTR.
    pose proof (GzErrorSpecDP.gz_error_spec_s_stmtD_P STRLEN HMALLOC SNP HFREE (fun _ _ => True) 8240
                  ltac:(lia)) as HERRS.
    assert (HDE : 48 + RMalloc_iface.RFREE_STACK <= 8240) by (unfold RMalloc_iface.RFREE_STACK; lia).
    eapply (@GzReadTopP.gzread_at rc Dx Dr 8240).
    all: first [exact HREAD | exact HRUN | exact HSTR | exact HERRS | exact HDE | lia].
  Qed.
End ReadAtP.
