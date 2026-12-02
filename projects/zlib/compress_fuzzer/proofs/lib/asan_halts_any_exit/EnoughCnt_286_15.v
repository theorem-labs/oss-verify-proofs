(* SPDX-License-Identifier: MIT *)
(** * EnoughCnt_286_15 — the enough.c count phase for 286 symbols, max length 15.

    Its total, 18418653064601104, is the first component of enough_run 286 9 15.

    Made mechanically, like the other per-range files; keep them alike. *)

From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import EnoughDP EnoughFitsB12 EnoughSplit.
From Stdlib Require Import ZArith List Lia.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

Lemma cnt_286_15 : fst (cntR 15 286) = 18418653064601104.
Proof. vm_cast_no_check (@eq_refl Z 18418653064601104). Qed.
