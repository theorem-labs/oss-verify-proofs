(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefInffast3.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 6 of its 39 lines of code are new or changed and 3 lines of the source are left out. *)

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInffast2.



From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require InffastMem.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.InffastMem.ItableMem2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require InffastCtx.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.InffastCtx.ISLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InffastModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InffastMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InffastCtx.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInffast1.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInffast2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.


Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).


Definition xslot_ok (o : Z) : Prop := o = 8 \/ o = 16 \/ o = 64 \/ o = 72.

Section Walk.


Local Ltac brc :=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
  rewrite ?mod64_id by lia; rewrite ?mod32_id by lia; lia.


Local Ltac mlia := Z.to_euclidean_division_equations; lia.






Definition len_step (inp : arr) (fin hold bits val e : Z) : Z * Z * Z * Z :=
  if e =? 0 then (fin, hold, bits, val)
  else if bits <? e then (fin + 1, (hold + arr_get inp fin * 2 ^ bits) / 2 ^ e, bits + 8 - e, (hold + arr_get inp fin * 2 ^ bits) mod 2 ^ e + val)
  else (fin, hold / 2 ^ e, bits - e, hold mod 2 ^ e + val).

End Walk.


Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
