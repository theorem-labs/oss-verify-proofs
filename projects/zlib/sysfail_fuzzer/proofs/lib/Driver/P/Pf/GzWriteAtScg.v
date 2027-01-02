(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRepsC GzCallConcP GzCompAtCP GzWriteAtSc.

Section GzWriteAtScg.
  Context {rc : runConstT}.

  Lemma zcomp_at5S_c_conc : forall D T,
    @GzWriteAtSc.zcomp_at5S_c rc GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
      GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_bmap GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
      GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rclient
      GzRepsC.gz_defrepC GzRepsC.gz_infrepC D T
    <-> GzCompAtCP.zcomp_at5_c D T.
  Proof. intros D T. split; intros H; exact H. Qed.
End GzWriteAtScg.
