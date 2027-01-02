(* SPDX-License-Identifier: MIT *)
(** * EnoughRng_286_9_15_234 — one range of the enough.c table search.

    One range (n = 234..246) of enough_run 286 9 15's
    table search, from a fresh memo: it stays <= 852.

    Made mechanically, like the other per-range files; keep them alike. *)

From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import EnoughDP EnoughFitsB12 EnoughSplit.
From Stdlib Require Import ZArith List Lia.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

Lemma rng_286_9_15_234 : Z.leb (fst (eoutF (Z.to_nat 15 + 1) 15 9 (snd (cntR 15 286)) 13 234 (0, PM.empty unit))) 852 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
