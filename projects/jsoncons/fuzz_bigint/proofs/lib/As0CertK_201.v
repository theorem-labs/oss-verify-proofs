(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: for LPS 727298f3, the 201 run is checked at each value of the run's CONFIG_RSEQ flag from the state As0CertK_root.v computes, with the plan's fresh variables renumbered for the longer run (vsh_201), and the state it hands off at 202 is computed from that run (PlanRegenK.collect_handoffs), not recorded. *)
(* Modified by Theorem Labs, 2026-12: the plan moved to lib/As0PlansK.v, and the run at each CONFIG_RSEQ flag to lib/As0CertK_201_0.v and lib/As0CertK_201_1.v; same names and statements. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.Riscv Require Import Instr.
From OSSVerify.jsoncons.fuzz_bigint.images Require Import Asan.
From OSSVerify.Proofs.jsoncons.fuzz_bigint.lib Require Import AxSymExec3K AsanPlanCoreK AsanPlanK AsanPlanFastK AsanNodesExtraDefsK AsanInitK As0DefsK As0ResK As0CertK_root PlanRegenK.
From OSSVerify.Proofs.jsoncons.fuzz_bigint.lib Require Export As0PlansK As0CertK_201_0 As0CertK_201_1.
Import ListNotations. Import AX2K. Import APCK. Import APK.
Open Scope Z_scope.
Definition HS_202 (r : Z) : acs := if Z.eqb r 1 then HS_202_1 else HS_202_0.
Definition JS_as0_201 (r : Z) (h : nat) : option acs := if Nat.eqb h 202 then Some (HS_202 r) else None.
Lemma cert_201_0 :
  check ASEGS0 IT0 ASAN0 NX0 AsanInitK.LIMIT 0 XN0 XE0 XB0 (JS_as0_201 0) KC0 BFUEL FUEL None (HS_201 0) planK_201_k = COk shape_201.
Proof. exact cert_201_at0. Qed.
Lemma cert_201_1 :
  check ASEGS0 IT0 ASAN0 NX0 AsanInitK.LIMIT 1 XN0 XE0 XB0 (JS_as0_201 1) KC0 BFUEL FUEL None (HS_201 1) planK_201_k = COk shape_201.
Proof. exact cert_201_at1. Qed.
Lemma cert_201 : forall r, 0 <= r <= 1 ->
  check ASEGS0 IT0 ASAN0 NX0 AsanInitK.LIMIT r XN0 XE0 XB0 (JS_as0_201 r) KC0 BFUEL FUEL None (HS_201 r) planK_201_k = COk shape_201.
Proof. intros r Hr. assert (r = 0 \/ r = 1) as [-> | ->] by lia; [exact cert_201_0 | exact cert_201_1]. Qed.
