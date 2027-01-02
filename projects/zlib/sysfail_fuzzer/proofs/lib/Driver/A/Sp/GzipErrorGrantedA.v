(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipPrintExecuteA GzipErrorResultA GzErrorCaseStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzipErrorDeniedA.
Local Open Scope Z_scope.

Theorem reaches_formatter {rc : runConstT} resv : @GzipErrorDeniedA.granted rc resv.
Proof.
  apply GzipErrorDeniedA.granted_from_trace. intros L traces. apply (ArmStmtSA.atraces_inA L _ traces).
  unfold ArmStmtSA.ATRACES_A. repeat first [left; reflexivity | right].
Qed.

Theorem returns_with_message {rc : runConstT} resv : @GzipPrintExecuteA.formatted_execution rc resv.
Proof. apply GzipPrintExecuteA.finish. apply reaches_formatter. Qed.

Theorem no_previous_message {rc : runConstT} resv : @GzipErrorResultA.either_allocation rc resv.
Proof.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc L RNG m st d LB LBL FK p g err s lo B prefix no_old not_oom a0p pos a1e range msg path rep owned locale pre.
  destruct (GzErrorCaseStmtSA.gzerr_aefA d) eqn:denied.
  - eapply (GzipErrorDeniedA.allocation_denied resv); first [eassumption|exact (conj no_old (conj (ex_intro _ s eq_refl) (conj not_oom denied)))].
  - exact (GzipErrorResultA.rebuild resv (returns_with_message resv) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc L RNG m st d LB LBL FK p g err s lo B
      prefix no_old not_oom a0p pos a1e range msg path rep owned locale pre denied).
Qed.
