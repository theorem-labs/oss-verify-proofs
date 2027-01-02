(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: for LPS 727298f3, the 202 run is checked at each value of the run's CONFIG_RSEQ flag from the state Bo0CertK_201.v computes, with the plan's fresh variables renumbered for the longer run (vsh_202), and the main phase's entry states (HS_as0) are computed from that run (PlanRegenK.collect_handoffs), not recorded. *)
(* Modified by Theorem Labs, 2026-12: the plan moved to lib/Bo0PlansK.v, and the run at each CONFIG_RSEQ flag to lib/Bo0CertK_202_0.v and lib/Bo0CertK_202_1.v; same names and statements. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.Riscv Require Import Instr.
From OSSVerify.jsoncons.fuzz_bigint.images Require Import AsanUbsan.
From OSSVerify.Proofs.jsoncons.fuzz_bigint.lib Require Import AxSymExec3K AsanPlanCoreK AsanPlanK AsanNodesExtraDefsK AsanInitK Bo0DefsK Bo0ResK Bo0CertK_201 PlanRegenK.
From OSSVerify.Proofs.jsoncons.fuzz_bigint.lib Require Export Bo0PlansK Bo0CertK_202_0 Bo0CertK_202_1.
Import ListNotations. Import AX2K. Import APCK. Import APK.
Open Scope Z_scope.
(* [comment removed for export] *)
(* the main phase's entry states, per rz: handoffs 0 and 1.  Written as a
   case on [r] at the top so a proof about [HS_as0 r] splits with
   [destruct (Z.eqb r 1)] and then computes. *)
Definition HS_as0 (r : Z) : nat -> option acs := if Z.eqb r 1 then HS_as0_1 else HS_as0_0.
Lemma cert_202_0 :
  check ASEGS0 IT0 ASAN0 NX0 AsanInitK.LIMIT 0 XN0 XE0 XB0 (HS_as0 0) KC0 BFUEL FUEL None (HS_202 0) planK_202_k = COk shape_202.
Proof. exact cert_202_at0. Qed.
Lemma cert_202_1 :
  check ASEGS0 IT0 ASAN0 NX0 AsanInitK.LIMIT 1 XN0 XE0 XB0 (HS_as0 1) KC0 BFUEL FUEL None (HS_202 1) planK_202_k = COk shape_202.
Proof. exact cert_202_at1. Qed.
Lemma cert_202 : forall r, 0 <= r <= 1 ->
  check ASEGS0 IT0 ASAN0 NX0 AsanInitK.LIMIT r XN0 XE0 XB0 (HS_as0 r) KC0 BFUEL FUEL None (HS_202 r) planK_202_k = COk shape_202.
Proof. intros r Hr. assert (r = 0 \/ r = 1) as [-> | ->] by lia; [exact cert_202_0 | exact cert_202_1]. Qed.
