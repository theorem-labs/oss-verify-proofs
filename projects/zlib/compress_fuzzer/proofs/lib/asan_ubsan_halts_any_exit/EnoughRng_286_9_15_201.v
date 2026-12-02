(* SPDX-License-Identifier: MIT *)

From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import EnoughDP EnoughFitsB12 EnoughSplit.
From Stdlib Require Import ZArith List Lia.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

Lemma rng_286_9_15_201 : Z.leb (fst (eoutF (Z.to_nat 15 + 1) 15 9 (snd (cntR 15 286)) 18 201 (0, PM.empty unit))) 852 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
