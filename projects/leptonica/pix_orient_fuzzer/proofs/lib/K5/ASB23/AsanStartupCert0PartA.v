(* Machine-generated data computed from the task's compiled program image (decoder-built tables and encoded data blocks); may contain fragments of third-party object code - see NOTICE. No Anthropic licence header applies to this file. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the CONFIG_RSEQ flag: the start-up certificate at CONFIG_RSEQ = 0, startup_cert_0, taken from K5/ASB23/AsanStartupCert.v so that the two certificates are checked in parallel). *)
(* Modified by Theorem Labs, 2026-12: made from K5/ASB23/AsanStartupCert0.v: the part of its certificate for the first branch of the plan's two-way test (AsanCheckSplit.v), so that the parts are checked in parallel. *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.leptonica.pix_orient_fuzzer.lib.K5.AS Require Import AxSymExec3 AsanPlanCore AsanPlan AsanPlanSound StartupCoGen.
From OSSVerify.Proofs.leptonica.pix_orient_fuzzer.lib.K5.ASB23 Require Import AsanTablesA AsanPlanImages.
From OSSVerify.Proofs.leptonica.pix_orient_fuzzer.lib.K5.AS Require Import AsanInit.
From OSSVerify.Proofs.leptonica.pix_orient_fuzzer.lib.K5.ASB23 Require Import AsanStartup StartupGenAsan StartupHSAsan.
From OSSVerify.Proofs.leptonica.pix_orient_fuzzer.lib.K5.AS Require Import AsanCheckSplit.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma startup_cert_0_partA :
  leaf_ok ASEGS IT0 ASAN_A NX0 AsanInit.LIMIT XN0 XE0 XB0 (HS_asan false) KC0 BFUEL
    [NLin 479; NCase true] (startup_shape false) FUEL None (asan_a_init 0) (startup_plan_r false) = true.
Proof.
  refine (leaf_ok_transfer ASEGS IT0 ASAN_A NX0 AsanInit.LIMIT XN0 XE0 XB0 (HS_asan false) KC0 BFUEL
    [NLin 479; NCase true] (startup_shape false) FUEL None (asan_a_init 0) (startup_plan_r false) _).
  vm_cast_no_check (@eq_refl bool true).
Qed.
