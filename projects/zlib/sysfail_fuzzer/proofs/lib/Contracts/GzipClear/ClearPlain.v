(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzCallConcP GzReadFrameP RF_freeE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzClearerrPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipClear Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipClear Require Plain.
Local Open Scope Z_scope.

Section Link.
Context {rc : runConstT}.

Theorem verified : contract Plain.image.
Proof.
  apply Plain.lift. apply GzClearerrPf.gzclearerr_stmtPS_proof.
  - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_freeE.rfree_spec_e.
  - exact GzCallConcP.gzc_rheap_below.
  - intros st LB m a H In [[T|E]|S].
    + exact (GzCallConcP.gzc_heap_apart_xsys _ _ _ _ H In (or_introl T)).
    + exact (GzCallConcP.gzc_heap_apart_xsys _ _ _ _ H In (or_intror (or_introl E))).
    + exact (GzCallConcP.gzc_heap_apart_xsys _ _ _ _ H In (or_intror (or_intror S))).
  - exact GzCallConcP.gzc_rheap_tsys.
  - exact GzCallConcP.gzc_rauxv_tsys.
  - pose proof GzCallConcP.gzc_tsys_below as Bound.
    unfold GzCallP.GZ_TSYS_BELOW, GzCallP.gz_tsys in Bound.
    match goal with |- ?x + 4 <= ?limit =>
      assert (x + 3 < limit) by (apply Bound; right; split; lia); lia
    end.
  - exact GzCallConcP.gzc_rpres_x.
  - exact GzCallConcP.gzc_sched_below.
  - exact GzCallConcP.gzc_sched_apart_tsys.
  - exact GzCallConcP.gzc_sched_dstate.
  - exact GzCallConcP.gzc_sched_frame.
  - exact GzReadFrameP.gz_defrepC_heap_frame.
  - exact GzReadFrameP.gz_infrepC_heap_frame.
Qed.

Definition lower := Plain.lower verified.
End Link.
