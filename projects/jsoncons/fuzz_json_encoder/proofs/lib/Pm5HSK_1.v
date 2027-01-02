(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: changed HS_1; added TM_f, TM_t; taken in part from projects/jsoncons/fuzz_json_cursor/proofs/lib/Pm9HSK_1.v, lines 5-8, 13-20. *)
(* Modified by Theorem Labs, 2026-12: the tables TM_f and TM_t moved to lib/Pm5TabK_0.v and lib/Pm5TabK_1.v. *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.Riscv Require Import Instr.
From OSSVerify.jsoncons.fuzz_json_encoder.images Require Import AsanUbsan.
From OSSVerify.Proofs.jsoncons.fuzz_json_encoder.lib Require Import AxSymExec3K AsanPlanCoreK AsanPlanK Pm5DefsK Pm5PlanK Pm5HSK_201 Pm5HSK_202.
From OSSVerify.Proofs.jsoncons.fuzz_json_encoder.lib Require Export Pm5TabK_0 Pm5TabK_1.
Import ListNotations. Import AX2K. Import APCK. Import APK.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* Per CONFIG_RSEQ flag (_f: rz 0, _t: rz 1), the state that Pm5TabK_0.v and Pm5TabK_1.v compute from Pm5PlanK's plans. *)
Definition HS_1 (b : bool) : acs := if b then tget TM_t 1 else tget TM_f 1.
