(* Machine-generated data computed from the task's compiled program image (decoder-built tables and encoded data blocks); may contain fragments of third-party object code - see NOTICE. No Anthropic licence header applies to this file. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the CONFIG_RSEQ flag: the start-up certificate at CONFIG_RSEQ = 1, startup_cert_1, taken from K5/ASB23/AsanStartupCert.v so that the two certificates are checked in parallel). *)
(* Modified by Theorem Labs, 2026-12: the certificate is joined by tree_cert (AsanCheckSplit.v) from its parts, which AsanStartupCert1Part*.v check with check_fast2; same statement. *)
(* LPS 75d69e00: the start-up certificate at CONFIG_RSEQ = 1 ([AsanStartupCert] has the one over the run's flag). *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.leptonica.pix_orient_fuzzer.lib.K5.AS Require Import AxSymExec3 AsanPlanCore AsanPlan AsanPlanSound StartupCoGen.
From OSSVerify.Proofs.leptonica.pix_orient_fuzzer.lib.K5.ASB23 Require Import AsanTablesA AsanPlanImages.
From OSSVerify.Proofs.leptonica.pix_orient_fuzzer.lib.K5.AS Require Import AsanInit.
From OSSVerify.Proofs.leptonica.pix_orient_fuzzer.lib.K5.ASB23 Require Import AsanStartup StartupGenAsan StartupHSAsan.
From OSSVerify.Proofs.leptonica.pix_orient_fuzzer.lib.K5.AS Require Import AsanCheckSplit.
From OSSVerify.Proofs.leptonica.pix_orient_fuzzer.lib.K5.ASB23 Require Import AsanStartupCert1PartA AsanStartupCert1PartB.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma startup_cert_1 :
  check ASEGS IT0 ASAN_A NX0 AsanInit.LIMIT XN0 XE0 XB0 (HS_asan true) KC0 BFUEL FUEL None (asan_a_init 1) (startup_plan_r true)
  = COk (startup_shape true).
Proof.
  apply (tree_cert ASEGS IT0 ASAN_A NX0 AsanInit.LIMIT XN0 XE0 XB0 (HS_asan true) KC0 BFUEL
    (TLin 479 (TCase TLeaf TLeaf))
    (startup_shape true) FUEL None (asan_a_init 1) (startup_plan_r true)).
  - vm_compute. reflexivity.
  - unfold leaves_ok. cbn [leaves map app fst snd].
    apply Forall_cons; [exact startup_cert_1_partA|].
    apply Forall_cons; [exact startup_cert_1_partB|].
    apply Forall_nil.
Qed.
