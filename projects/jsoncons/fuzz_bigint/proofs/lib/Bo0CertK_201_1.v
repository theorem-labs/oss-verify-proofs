(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: for LPS 727298f3, the 201 run is checked at each value of the run's CONFIG_RSEQ flag from the state Bo0CertK_root.v computes, with the plan's fresh variables renumbered for the longer run (vsh_201), and the state it hands off at 202 is computed from that run (PlanRegenK.collect_handoffs), not recorded. *)
(* Modified by Theorem Labs, 2026-12: the part of lib/Bo0CertK_201.v at theorem-labs/oss-verify-proofs commit 1993f7b908b36a9ac1fcb4577d6ea3fa7fd1e147 for CONFIG_RSEQ flag 1, cut from it so that the two flags are checked at the same time, and the run goes through check_fast (lib/AsanPlanFastK.v), as on the asan build; the same certificate. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.Riscv Require Import Instr.
From OSSVerify.jsoncons.fuzz_bigint.images Require Import AsanUbsan.
From OSSVerify.Proofs.jsoncons.fuzz_bigint.lib Require Import AxSymExec3K AsanPlanCoreK AsanPlanK AsanPlanFastK AsanNodesExtraDefsK AsanInitK Bo0DefsK Bo0ResK PlanRegenK Bo0PlansK Bo0CertK_root_1.
Import ListNotations. Import AX2K. Import APCK. Import APK.
Open Scope Z_scope.
Definition HSL_201_1 : list (nat * acs) := Eval vm_compute in
  collect_handoffs 6 (fun js => APKF.check_fast ASEGS0 IT0 ASAN0 NX0 AsanInitK.LIMIT 1 XN0 XE0 XB0 js KC0 BFUEL FUEL None HS_201_1 planK_201_k) [].
Definition HS_202_1 : acs := hstate HSL_201_1 HS_201_1 202.
Definition JS_201_1 (h : nat) : option acs := if Nat.eqb h 202 then Some HS_202_1 else None.
Lemma cert_201_at1 : check ASEGS0 IT0 ASAN0 NX0 AsanInitK.LIMIT 1 XN0 XE0 XB0 JS_201_1 KC0 BFUEL FUEL None HS_201_1 planK_201_k = COk shape_201.
Proof. rewrite <- APKF.check_fast_eq. vm_cast_no_check (@eq_refl cres (COk shape_201)). Qed.
