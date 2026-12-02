(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZSerDI ZSerS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA A_vsiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Seg Require SA_V_stmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CoreCallsA SA_V3_SUB1_proof SA_V4_SUB14_proof SA_V7_SUB7_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require CompareNotesA CompareLastA CompareLiveA.
Local Open Scope Z_scope.
Definition check {rc : runConstT} := @CompareNotesA.check rc.

Section Compare.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  #[local] Abbreviation row := (CompareNotesA.check resv).

  Local Ltac laws :=
    first [CoreCallsA.operation_runtime |CoreCallsA.operation_cell
      |apply A_vsiteA.vnote_siteA; first [CoreCallsA.operation_runtime |CoreCallsA.operation_cell]].

  Lemma digest : row 1.
  Proof. apply SA_V3_SUB1_proof.V_digest_proofSA; laws. Qed.
  Lemma count : row 2.
  Proof. apply SA_V4_SUB14_proof.V_count_proofSA; laws. Qed.
  Lemma slot : row 5.
  Proof. apply SA_V4_SUB14_proof.V_slot_proofSA; laws. Qed.
  Lemma alloc : row 7.
  Proof. apply SA_V7_SUB7_proof.V_alloc_proofSA; laws. Qed.

  Lemma compare : row 6 -> forall sub, 1 <= sub <= 7 -> row sub.
  Proof.
    intros object sub range.
    assert (cases : sub=1 \/ sub=2 \/ sub=3 \/ sub=4 \/ sub=5 \/ sub=6 \/ sub=7) by lia.
    repeat match goal with h : _ \/ _ |- _ => destruct h as [h|h] end; subst sub;
      first [exact digest |exact count |exact (CompareLastA.last resv) |exact (CompareLiveA.live resv) |exact slot |exact object |exact alloc].
  Qed.
End Compare.
