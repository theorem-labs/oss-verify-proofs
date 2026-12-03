(* SPDX-License-Identifier: MIT *)

From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import EnoughDP EnoughFitsB12 EnoughSplit.
From Stdlib Require Import ZArith List Lia.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

Lemma rng_286_9_15_278 : fst (eoutF (Z.to_nat 15 + 1) 15 9 (snd (cntR 15 286)) 9 278 (0, PM.empty unit)) = 852.
Proof. vm_cast_no_check (@eq_refl Z 852). Qed.
