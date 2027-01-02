(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: for LPS 727298f3, the root run is checked at each value of the run's CONFIG_RSEQ flag, with the plan's fresh variables renumbered for the longer run (vsh_root), and the state it hands off at 201 is computed from that run (PlanRegenK.collect_handoffs), not recorded. *)
(* Modified by Theorem Labs, 2026-12: the part of lib/Bo0CertK_root.v at theorem-labs/oss-verify-proofs commit 1993f7b908b36a9ac1fcb4577d6ea3fa7fd1e147 for CONFIG_RSEQ flag 1, cut from it so that the two flags are checked at the same time, and the run goes through check_fast (lib/AsanPlanFastK.v), as on the asan build; the same certificate. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.Riscv Require Import Instr.
From OSSVerify.jsoncons.fuzz_bigint.images Require Import AsanUbsan.
From OSSVerify.Proofs.jsoncons.fuzz_bigint.lib Require Import AxSymExec3K AsanPlanCoreK AsanPlanK AsanPlanFastK AsanNodesExtraDefsK AsanInitK Bo0DefsK Bo0ResK PlanRegenK Bo0PlansK.
Import ListNotations. Import AX2K. Import APCK. Import APK.
Open Scope Z_scope.
Definition HSL_root_1 : list (nat * acs) := Eval vm_compute in
  collect_handoffs 4 (fun js => APKF.check_fast ASEGS0 IT0 ASAN0 NX0 AsanInitK.LIMIT 1 XN0 XE0 XB0 js KC0 BFUEL FUEL None (asan0_init 1) planK_root_k) [].
Definition HS_201_1 : acs := hstate HSL_root_1 (asan0_init 1) 201.
Definition JS_root_1 (h : nat) : option acs := if Nat.eqb h 201 then Some HS_201_1 else None.
Lemma cert_root_at1 : check ASEGS0 IT0 ASAN0 NX0 AsanInitK.LIMIT 1 XN0 XE0 XB0 JS_root_1 KC0 BFUEL FUEL None (asan0_init 1) planK_root_k = COk shape_root.
Proof. rewrite <- APKF.check_fast_eq. vm_cast_no_check (@eq_refl cres (COk shape_root)). Qed.
