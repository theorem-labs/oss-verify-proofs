(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: module names for the proof library of zlib/compress_roundtrip_full_fuzzer. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import MemRel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import ItableMem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import BvAux.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import RefZApi.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import ZProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import ZIface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section KZF.

End KZF.
