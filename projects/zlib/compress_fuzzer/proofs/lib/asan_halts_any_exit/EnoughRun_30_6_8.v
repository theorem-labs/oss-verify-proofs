(* SPDX-License-Identifier: MIT *)
(** * EnoughRun_30_6_8 — the enough.c oracle cell (30, 6, 8), from EnoughCheck.v.

    SPLIT: one VM certificate per file,
    moved verbatim (statement and proof) so that each file's build
    stays short. *)

From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import EnoughDP.
From Stdlib Require Import ZArith.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

Example c_30_6_8 : enough_run 30 6 8 = Some (23827, Some 92).
Proof. vm_cast_no_check (@eq_refl (option (Z * option Z)) (Some (23827, Some 92))). Qed.
