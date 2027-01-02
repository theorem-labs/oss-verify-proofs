(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From Stdlib Require Import Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState ZHooksS GzErrorS StrError GzWriteRun GzRunFacts GzCompRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzZrC0d.
Open Scope Z_scope.

Lemma want8 : forall g, gz_wok g -> 8 <= gz_want g.
Proof. intros g W. exact (proj1 (proj2 W)). Qed.

Lemma f2g8_of_drain : GzCompRunPf.DLOOP_FUEL -> GzZrC0d.F2G8_stmt.
Proof.
  intros NFF g gh a gh' WW S8 SW E H0.
  destruct (GzCompRunPf.comp_m_drain NFF g (gz_blks g) WW S8 (Permutation_refl _) gh SW)
    as (a0 & gh0 & es & E0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & DR)).
  cbv beta in E0. rewrite E in E0. injection E0 as Ea _. subst a0. exact (DR H0).
Qed.
