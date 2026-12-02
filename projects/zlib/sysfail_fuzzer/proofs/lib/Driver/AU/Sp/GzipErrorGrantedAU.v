(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintExecuteAU GzipErrorResultAU GzipErrorCasesAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzipErrorDeniedAU.
Local Open Scope Z_scope.

Theorem reaches_formatter {rc : runConstT} resv : @GzipErrorDeniedAU.granted rc resv.
Proof.
  apply GzipErrorDeniedAU.granted_from_trace. intros L traces. apply (ArmStmtSAU.atraces_inA L _ traces).
  unfold ArmStmtSAU.ATRACES_A. repeat first [left; reflexivity | right].
Qed.

Theorem returns_with_message {rc : runConstT} resv : @GzipPrintExecuteAU.formatted_execution rc resv.
Proof. apply GzipPrintExecuteAU.finish. apply reaches_formatter. Qed.

Theorem no_previous_message {rc : runConstT} resv : @GzipErrorResultAU.either_allocation rc resv.
Proof.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc L RNG m st d LB LBL FK p g err s lo B prefix no_old not_oom a0p pos a1e range msg path rep owned locale pre.
  destruct (GzipErrorCasesAU.gzerr_aefA d) eqn:denied.
  - eapply (GzipErrorDeniedAU.allocation_denied resv); first [eassumption|exact (conj no_old (conj (ex_intro _ s eq_refl) (conj not_oom denied)))].
  - exact (GzipErrorResultAU.rebuild resv (returns_with_message resv) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc L RNG m st d LB LBL FK p g err s lo B
      prefix no_old not_oom a0p pos a1e range msg path rep owned locale pre denied).
Qed.
