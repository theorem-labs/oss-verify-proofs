(* SPDX-License-Identifier: MIT *)
(** * EnoughRun_286_9_12 — the enough.c oracle cell (286, 9, 12), from EnoughCheck.v.

    SPLIT: one VM certificate per file,
    moved verbatim (statement and proof) so that each file's build
    stays short. *)

From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import EnoughDP.
From Stdlib Require Import ZArith.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

Example c_286_9_12 : enough_run 286 9 12 = Some (1910677623397, Some 800).
Proof. vm_cast_no_check (@eq_refl (option (Z * option Z)) (Some (1910677623397, Some 800))). Qed.
