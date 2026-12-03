(* SPDX-License-Identifier: MIT *)

From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import EnoughDP EnoughFitsB12 EnoughSplit.
From Stdlib Require Import ZArith List Lia.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

Lemma rng_286_9_14_206 : Z.leb (fst (eoutF (Z.to_nat 14 + 1) 14 9 (snd (cntR 14 286)) 27 206 (0, PM.empty unit))) 822 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
