(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZSerDI ZSerS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require SAU_V_stmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU SAU_V1_proof SAU_V2_proof SAU_V3_proof SAU_V4_proof SAU_V5_proof SAU_V7_proof SAU_VNoteSiteProof SAU_VOP_note_budget.
Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU DriverAstrCallsAU.
Section Compare.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  Definition check := SAU_V_stmts.V_check_stmtSAU resv (ZArmsModelSA.ZSTEPSA resv AddrAUS.d_sc_io)
    (ZArmsModelSA.ZKDA resv) (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv)
    ZSerDI.zser_defS ZSerDI.zser_infS ZSerS.ser_gzS ZSerS.ser_fdS
    DriverAstrRepAU.rep LibRepA.hpA AInstanceFSAU.AI_SA.

  Lemma note : SAU_VOP_note_budget.VOP_note_callerSAU DriverAstrRepAU.rep LibRepA.hpA AInstanceFSAU.AI_SA.
  Proof.
    apply SAU_VNoteSiteProof.VOP_note_closerSAU; first [solve [DriverAstrCallsAU.note_laws] |CoreCallsAU.operation_cell].
  Qed.
  Local Ltac laws := first [DriverAstrCallsAU.operation_frame |CoreCallsAU.operation_cell |exact note].

  Lemma digest : check 1.
  Proof. apply SAU_V1_proof.V_digest_proofSAU; laws. Qed.
  Lemma count : check 2.
  Proof. apply SAU_V2_proof.V_count_proofSAU; laws. Qed.
  Lemma slot : check 5.
  Proof. apply SAU_V5_proof.V_slot_proofSAU; laws. Qed.
  Lemma alloc : check 7.
  Proof. apply SAU_V7_proof.V_alloc_proofSAU; laws. Qed.

  Lemma last : check 3.
  Proof. apply SAU_V3_proof.V_last_proofSAU; laws. Qed.
  Lemma live : check 4.
  Proof. apply SAU_V4_proof.V_live_proofSAU; laws. Qed.
  Lemma compare : check 6 -> forall sub, 1 <= sub <= 7 -> check sub.
  Proof.
    intros object sub range.
    assert (cases : sub=1 \/ sub=2 \/ sub=3 \/ sub=4 \/ sub=5 \/ sub=6 \/ sub=7) by lia.
    repeat match goal with h : _ \/ _ |- _ => destruct h as [h|h] end; subst sub;
      first [exact digest |exact count |exact last |exact live |exact slot |exact object |exact alloc].
  Qed.
End Compare.
