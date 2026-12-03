(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim ZApi ZHarness ZApiC ZApiF ZHarnessF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition zf_clen_ok (za : zapiF) : Prop :=
  forall d : list Z, ZF_MIN <= zlength d <= ZF_MAX -> Forall (fun b => 0 <= b < 256) d ->
  let cl := CLENF za (zlength d) in
  let '(_, clen, buf) := test_flush_pure za d cl in
  2 <= clen <= cl /\ zlength buf = cl /\ Forall (fun b => 0 <= b < 256) buf.
