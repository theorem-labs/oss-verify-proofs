(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipOpen Require OpenInnerPlain.
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS GzCallConcP GzRepsC GzDopenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzDopenConcP.
Open Scope Z_scope.

Section GzDopenTop.
  Context {rc : runConstT}.

   
  Theorem gzdopen_spec_s_Ptop : forall F LA,
    @GzDopenS.gzdopen_spec_s_stmt rc GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP
      GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
      GzCallConcP.gzc_rauxv_ok (GzCallConcP.gzc_str_out F LA) GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0
      GzCallConcP.gzc_rclient GzCallConcP.gzc_bmap GzRepsC.gz_defrepC GzRepsC.gz_infrepC AddrPS.f_gzdopen
      GzDopenConcP.GZDOPEN_STACK_P.
  Proof using.
    exact (@GzDopenConcP.gzdopen_spec_s_P rc
             (fun so => OpenInnerPlain.enter so 8272 (Z.le_refl _))).
  Qed.
End GzDopenTop.
