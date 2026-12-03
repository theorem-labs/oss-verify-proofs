(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: module paths for zlib/example_large_fuzzer. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim ZApi ZHarness.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require ZApiInst ZApiOk.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition the_zapi : zapi := ZApiInst.zinst.
Definition the_zapi_ok : zapi_ok the_zapi := ZApiOk.zinst_ok.
(* [comment removed for export] *)
Global Opaque the_zapi.
