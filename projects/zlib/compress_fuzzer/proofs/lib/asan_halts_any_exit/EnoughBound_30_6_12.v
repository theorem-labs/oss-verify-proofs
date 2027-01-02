(* SPDX-License-Identifier: MIT *)
(** * EnoughBound_30_6_12 — enough_bound 30 6 12, from EnoughFitsB10.v's oracle cells.

    SPLIT: one VM certificate per file,
    moved verbatim (statement and proof) so that each file's build
    stays short. *)

From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import EnoughDP.
From Stdlib Require Import ZArith.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

Lemma eb_30_6_12 : enough_bound 30 6 12 = Some 148.
Proof. vm_cast_no_check (eq_refl (Some 148)). Qed.
