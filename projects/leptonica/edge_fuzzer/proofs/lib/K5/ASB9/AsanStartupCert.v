(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the CONFIG_RSEQ flag: one start-up certificate per CONFIG_RSEQ value, over the tables computed from each start state). *)
(* Modified by Theorem Labs, 2026-12: the certificates are computed with check_fast2 and brought back to check by check_fast2_transfer (K5/AS/AsanPlanFast2.v); same statements. *)
(* LPS 75d69e00: ONE CERTIFICATE PER CONFIG_RSEQ VALUE.  [kb_rseq]
   is free under [Run.valid_input], so the start-up is checked from [asan_a_init 0] and from
   [asan_a_init 1], each over the join and hole tables computed from that state ([StartupHSAsan],
   from [StartupGenAsan0] / [StartupGenAsan1]).  [b] below is the run's flag; [rseq_z b] its 0/1. *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.leptonica.edge_fuzzer.lib.K5.AS Require Import AxSymExec3 AsanPlanCore AsanPlan AsanPlanSound StartupCoGen.
From OSSVerify.Proofs.leptonica.edge_fuzzer.lib.K5.ASB9 Require Import AsanTablesA AsanPlanImages.
From OSSVerify.Proofs.leptonica.edge_fuzzer.lib.K5.AS Require Import AsanInit.
From OSSVerify.Proofs.leptonica.edge_fuzzer.lib.K5.ASB9 Require Import AsanStartup StartupGenAsan StartupHSAsan.
From OSSVerify.Proofs.leptonica.edge_fuzzer.lib.K5.AS Require AsanPlanFast2.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.
From Ltac2 Require Import Ltac2 Constr Std Control.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Ltac2 cert_refl (rhs : constr) :=
  let g := Control.goal () in
  let r := constr:(@eq_refl cres $rhs) in
  Std.exact_no_check (Constr.Unsafe.make (Constr.Unsafe.Cast r Constr.Cast.vm g)).

Lemma startup_cert_1 :
  check ASEGS IT0 ASAN_A NX0 AsanInit.LIMIT XN0 XE0 XB0 (HS_asan true) KC0 BFUEL FUEL None (asan_a_init 1) (startup_plan_r true)
  = COk (startup_shape true).
Proof.
  ltac1:(refine (AsanPlanFast2.APF2.check_fast2_transfer ASEGS IT0 ASAN_A NX0 AsanInit.LIMIT XN0 XE0 XB0 (HS_asan true) KC0 BFUEL FUEL None (asan_a_init 1) (startup_plan_r true) (COk (startup_shape true)) _)).
  cert_refl constr:(COk (startup_shape true)).
Qed.

Lemma startup_cert_0 :
  check ASEGS IT0 ASAN_A NX0 AsanInit.LIMIT XN0 XE0 XB0 (HS_asan false) KC0 BFUEL FUEL None (asan_a_init 0) (startup_plan_r false)
  = COk (startup_shape false).
Proof.
  ltac1:(refine (AsanPlanFast2.APF2.check_fast2_transfer ASEGS IT0 ASAN_A NX0 AsanInit.LIMIT XN0 XE0 XB0 (HS_asan false) KC0 BFUEL FUEL None (asan_a_init 0) (startup_plan_r false) (COk (startup_shape false)) _)).
  cert_refl constr:(COk (startup_shape false)).
Qed.

Lemma startup_cert : forall b : bool,
  check ASEGS IT0 ASAN_A NX0 AsanInit.LIMIT XN0 XE0 XB0 (HS_asan b) KC0 BFUEL FUEL None (asan_a_init (rseq_z b)) (startup_plan_r b)
  = COk (startup_shape b).
Proof. ltac1:(intros [|]; [exact startup_cert_1 | exact startup_cert_0]). Qed.
