(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzRunFacts GzCompRunPf GzWriteRun DeflMuFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zr Require GzZrC0dU GzZrC0fU.
Open Scope Z_scope.

Lemma f2g8_of_fuelU : GzCompRunPf.DLOOP_FUEL -> GzZrC0dU.F2G8_stmt.
Proof.
  intros NFF g gh a gh' WW S8 SW E A0.
  destruct (GzCompRunPf.comp_m_drain NFF g (gz_blks g) WW S8 (Permutation_refl _) gh SW)
    as (a1 & gh1 & es & E1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & DR)).
  cbv beta in E1. rewrite E in E1. injection E1 as <- <-. exact (DR A0).
Qed.

Lemma f2g8_U : GzZrC0dU.F2G8_stmt.
Proof. exact (f2g8_of_fuelU DeflMuFuel.dloop_fuel). Qed.

Section GzF2G8DrainU.
  Context {rc : runConstT}.

  Theorem gz_zero_at5U_c' : forall (Dz Tz Dc Tc Di Ti : Z),
    GzZrC0fU.ZCOMPU Dc Tc -> GzZrC0fU.ZINITU Di Ti ->
    48 <= Dz /\ 0 <= Dc /\ Dc + 48 <= Dz /\ 0 <= Di /\ Di + 48 <= Dz /\ 0 <= Tc /\ 0 <= Ti /\ Ti <= Tz /\ 7 + Tc <= Tz ->
    GzZrC0fU.ZZEROU Dz Tz.
  Proof.
    intros Dz Tz Dc Tc Di Ti HCOMP HINIT HB.
    exact (GzZrC0fU.gz_zero_at5U_c Dz Tz Dc Tc Di Ti HCOMP HINIT f2g8_U HB).
  Qed.
End GzF2G8DrainU.
