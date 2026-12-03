(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require StrError GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS ArmStmtS GzCallConcP GzRepsC GzOpenS GzWriteS GzSetparamsS
  GzZrC0b GzCompAtCP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdRepP ZdParamsNiHzP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzSetparamsWalkP.
Open Scope Z_scope.

Definition SP38_P : Z := 32 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteS.GZCOMP_STACK_S.


Section Gzsp38.
  Context {rc : runConstT}.
  Variable GZERROR_STACK_S : Z.
  Hypothesis GSE : 0 <= GZERROR_STACK_S <= SP38_P - 32.
  Hypothesis WLFR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWriteRun.gz_write_lfr_stmt.
  Hypothesis ZRF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWriteRun.gz_zero_run_fine_stmt.
  Hypothesis CRB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWriteRun.gz_comp_run_bufs_stmt.
  Hypothesis GZE : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzOpenS.gz_error_spec_s_stmtD rc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_psegs OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_SYS_B OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_RHEAP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rpres OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_lbl_rel OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_sched_rep OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_sched_fp OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rauxv_ok (fun _ _ => False) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_RATP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_prelro0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rclient OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.f_gz_error OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_bmap OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_infrepC GZERROR_STACK_S.
  Hypothesis GZZ : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzZrC0b.zzero_at5 rc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteS.GZZERO_STACK_S 15.
  Hypothesis GZC : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCompAtCP.zcomp_at5_c rc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteS.GZCOMP_STACK_S OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteS.GZCOMP_TICKS_S.
  Hypothesis DPT : forall ni, @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdParamsNiHzP.deflateParams_stmtP_ni rc (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdRepP.srep_def_hz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.f_zcalloc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.f_zcfree 0) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzSetparamsWalkP.TREP_sp0 ni.

  Lemma gzsp_at_SP38_P : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzSetparamsS.gzsetparams_stmtP rc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_psegs OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_SYS_B OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_RHEAP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rpres OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_lbl_rel OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_sched_rep OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_sched_fp OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rauxv_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_RATP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_prelro0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_bmap OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.StrError.strerror_m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.f_gzsetparams SP38_P.
  Proof using GSE WLFR ZRF CRB GZE GZZ GZC DPT.
    apply (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzSetparamsWalkP.gzsetparams_walk rc SP38_P GZERROR_STACK_S).
    all: first [ assumption | (unfold SP38_P, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteS.GZCOMP_STACK_S; lia) ].
  Qed.
End Gzsp38.
