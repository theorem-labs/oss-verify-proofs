(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallConcP GzRepsC GzWriteDS GzWriteSc GzZrPremF GzZrPrem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Gz_writeProofP Gz_initProofSP GzCompInstP GzDinitBridgeSP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzZeroDBridgeP GzCompAtPBind GzCompAtCPg GzCompBodyTopP.
Open Scope Z_scope.

Section GzWriteCInstP.
  Context {rc : runConstT}.

   
  Local Ltac callee_close :=
    first [ exact GzCompAtPBind.zcomp_at5_P | exact GzCompAtPBind.zinit_at5_P_closed | exact GzZrPremF.f2g8
          | exact GzZrPrem.want8 | exact (@GzDinitBridgeSP.dinit_gz_spec_zSP rc)
          | (intros; exact I)
          | (eapply GzCompInstP.inst_h_err; apply Z.leb_le; vm_compute; reflexivity)
          | exact (GzCompBodyTopP.zcomp_body_at5_c_ok 16576 1 ltac:(lia) ltac:(lia))
          | (repeat split; apply Z.leb_le; vm_compute; reflexivity) ].

  Lemma gz_write_stmtPc_concP :
    @GzWriteSc.gz_write_stmtPc rc GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
      GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_bmap GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
      GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rclient
      GzRepsC.gz_defrepC GzRepsC.gz_infrepC.
  Proof.
    eapply Gz_writeProofP.gz_write_proofP.
    -   eapply (@Gz_initProofSP.gz_init_proofP rc (fun _ _ => True)). all: callee_close.
    -   eapply GzZeroDBridgeP.gz_zero_stmtD_at. all: callee_close.
    -   eapply GzCompAtCPg.zcomp_at5_c_general. all: callee_close.
  Qed.
End GzWriteCInstP.
