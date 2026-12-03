(* SPDX-License-Identifier: MIT *)

From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import EnoughDP.
From Stdlib Require Import ZArith.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

Lemma eb_30_6_14 : enough_bound 30 6 14 = Some 338.
Proof. vm_cast_no_check (eq_refl (Some 338)). Qed.
