(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2027-01: the licence lines above are added from the deleted file
   projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/Spec/ZInstL.v,
   SHA-256 baf99d2ca04ff3efd1449f9262926707066aab730d823e109715e6f9189536b4, with the same code but for load lines. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Prelim ZApi ZHarness ZApiL ZHarnessL.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require ZApiInstL. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require ZApiOkL.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Import ListNotations.
Open Scope Z_scope.

Definition the_zapiL : zapiL := ZApiInstL.zinstL.
Definition the_zapiL_ok : zapiL_ok the_zapiL := ZApiOkL.zinstL_ok.
(* [comment removed for export] *)
Global Opaque the_zapiL.
