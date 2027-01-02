(* SPDX-License-Identifier: MIT *)
(** * EnoughRng_286_9_14_271 — one range of the enough.c table search.

    The last range (n = 271..286) of enough_run 286 9 14's
    table search, from a fresh memo: it reaches the maximum, 822.

    Made mechanically, like the other per-range files; keep them alike. *)

From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import EnoughDP EnoughFitsB12 EnoughSplit.
From Stdlib Require Import ZArith List Lia.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

Lemma rng_286_9_14_271 : fst (eoutF (Z.to_nat 14 + 1) 14 9 (snd (cntR 14 286)) 16 271 (0, PM.empty unit)) = 822.
Proof. vm_cast_no_check (@eq_refl Z 822). Qed.
