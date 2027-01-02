(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: added for LPS 727298f3 with the main-entry hand-off tables me_R0_tab to me_B4_tab of this unit's BBoot/MainEntryPiecesAsan.v, each now taken at a value of the run's CONFIG_RSEQ flag and built from the states the renumbered recorded plan reaches in the build (collect_handoffs) from the start-up's computed state, in place of the recorded hand-off states this unit's BBoot/MainEntryHScutAsan.v held. *)
(* Modified by Theorem Labs, 2026-12: cut from lib/BBoot/MainEntryRegenAsan.v, the lists of hand-off states at CONFIG_RSEQ value 1; each plan is run once for each of its hand-offs. *)
(* The hand-off states of the main entry at CONFIG_RSEQ value 1.  MainEntryRegenAsan.v joins them with those at the other
   value and makes the tables; the two values do not need each other, so each has a file.

   The plan of R0 has two hand-offs.  Each other plan here is one path to one hand-off: its split is in R0, and each refused
   mmap ends in a spin.  So the run reaches each hand-off once, and the last number of each line, the most states to
   collect, is the number of its hand-offs.  A further run would only test that a state implies itself.  A state here is a
   hint: the certificates MainEntryCertAsan*.v run each plan again and check it. *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.mbedtls.fuzz_pkcs7.lib.ABoot Require Import AxSymExec3 AsanPlanCore AsanPlan. From OSSVerify.Proofs.mbedtls.fuzz_pkcs7.lib.BBoot Require Import AsanCertDefs. From OSSVerify.Proofs.mbedtls.fuzz_pkcs7.lib.ABoot Require Import PlanCut PlanRegen. From OSSVerify.Proofs.mbedtls.fuzz_pkcs7.lib.BBoot Require Import StartupRegenAsan MainEntryPiecesAsan.
Import ListNotations. Import AX2. Import APC. Import AP.
Open Scope Z_scope.

(* [me_col_1 cs0 p n]: the first [n] hand-off states that the check of [p] from [cs0] reaches. *)
Definition me_col_1 (cs0 : acs) (p : plan) (n : nat) : list (nat * acs) :=
  collect_handoffs n (fun js => s2_check NX1 1 IT1 js cs0 p) [].

Definition HSL_R0_1 : list (nat * acs) := Eval vm_compute in me_col_1 (HS_0 1) me_R0_planR 2.
Definition HSm_1000_1 : acs := hstate HSL_R0_1 (HS_0 1) 1000.
Definition HSm_1001_1 : acs := hstate HSL_R0_1 (HS_0 1) 1001.
Definition HSL_A1_1 : list (nat * acs) := Eval vm_compute in me_col_1 HSm_1000_1 me_A1_planR 1.
Definition HSm_1010_1 : acs := hstate HSL_A1_1 HSm_1000_1 1010.
Definition HSL_A2_1 : list (nat * acs) := Eval vm_compute in me_col_1 HSm_1010_1 me_A2_planR 1.
Definition HSm_1011_1 : acs := hstate HSL_A2_1 HSm_1010_1 1011.
Definition HSL_A3_1 : list (nat * acs) := Eval vm_compute in me_col_1 HSm_1011_1 me_A3_planR 1.
Definition HSm_1012_1 : acs := hstate HSL_A3_1 HSm_1011_1 1012.
Definition HSL_A4_1 : list (nat * acs) := Eval vm_compute in me_col_1 HSm_1012_1 me_A4_planR 1.
Definition HSm_1013_1 : acs := hstate HSL_A4_1 HSm_1012_1 1013.
Definition HSL_B1_1 : list (nat * acs) := Eval vm_compute in me_col_1 HSm_1001_1 me_B1_planR 1.
Definition HSm_1020_1 : acs := hstate HSL_B1_1 HSm_1001_1 1020.
Definition HSL_B2_1 : list (nat * acs) := Eval vm_compute in me_col_1 HSm_1020_1 me_B2_planR 1.
Definition HSm_1021_1 : acs := hstate HSL_B2_1 HSm_1020_1 1021.
Definition HSL_B3_1 : list (nat * acs) := Eval vm_compute in me_col_1 HSm_1021_1 me_B3_planR 1.
Definition HSm_1022_1 : acs := hstate HSL_B3_1 HSm_1021_1 1022.
Definition HSL_B4_1 : list (nat * acs) := Eval vm_compute in me_col_1 HSm_1022_1 me_B4_planR 1.
Definition HSm_1023_1 : acs := hstate HSL_B4_1 HSm_1022_1 1023.
Definition HSL_A5_1 : list (nat * acs) := Eval vm_compute in me_col_1 HSm_1013_1 me_A5_planR 1.
Definition HSL_B5_1 : list (nat * acs) := Eval vm_compute in me_col_1 HSm_1023_1 me_B5_planR 1.
