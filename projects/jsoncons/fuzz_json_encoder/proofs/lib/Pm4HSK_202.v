(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: changed HS_202; added T202_f, T202_t; taken in part from projects/jsoncons/fuzz_json_cursor/proofs/lib/Pm8HSK_202.v, lines 5-8, 13-19. *)
(* Modified by Theorem Labs, 2026-12: the tables T202_f and T202_t moved to lib/Pm4TabK_0.v and lib/Pm4TabK_1.v. *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.Riscv Require Import Instr.
From OSSVerify.jsoncons.fuzz_json_encoder.images Require Import Asan.
From OSSVerify.Proofs.jsoncons.fuzz_json_encoder.lib Require Import AxSymExec3K AsanPlanCoreK AsanPlanK Pm4DefsK Pm4PlanK Pm4HSK_201.
From OSSVerify.Proofs.jsoncons.fuzz_json_encoder.lib Require Export Pm4TabK_0 Pm4TabK_1.
Import ListNotations. Import AX2K. Import APCK. Import APK.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* Per CONFIG_RSEQ flag (_f: rz 0, _t: rz 1), the state that Pm4TabK_0.v and Pm4TabK_1.v compute from Pm4PlanK's plans. *)
Definition HS_202 (b : bool) : acs := if b then tget T202_t 202 else tget T202_f 202.
