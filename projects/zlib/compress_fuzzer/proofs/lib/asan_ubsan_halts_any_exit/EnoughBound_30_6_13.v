(* SPDX-License-Identifier: MIT *)

From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import EnoughDP.
From Stdlib Require Import ZArith.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

Lemma eb_30_6_13 : enough_bound 30 6 13 = Some 210.
Proof. vm_cast_no_check (eq_refl (Some 210)). Qed.
