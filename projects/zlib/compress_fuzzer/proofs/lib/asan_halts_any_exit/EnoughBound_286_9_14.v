(* SPDX-License-Identifier: MIT *)
(** * EnoughBound_286_9_14 — the enough.c cell (286, 9, 14), range-split.

    enough_bound 286 9 14: the table search, range by range
    (EnoughRng_286_9_14_3 .. EnoughRng_286_9_14_271), assembled by
    EnoughSplit.enough_run_open / enough_phase_segs.

    Made mechanically, like the other per-range files; keep them alike. *)

From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import EnoughDP EnoughFitsB12 EnoughSplit.
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import
  EnoughRng_286_9_14_3 EnoughRng_286_9_14_171 EnoughRng_286_9_14_206 EnoughRng_286_9_14_233 EnoughRng_286_9_14_253 EnoughRng_286_9_14_271.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

Lemma eb_286_9_14 : enough_bound 286 9 14 = Some 822.
Proof.
  unfold enough_bound.
  rewrite (enough_run_open 286 9 14 14 9) by reflexivity.
  rewrite (enough_phase_segs 14 9 286 (snd (cntR 14 286))
            [(168%nat, 3); (35%nat, 171); (27%nat, 206); (20%nat, 233); (18%nat, 253); (16%nat, 271)])
    by (reflexivity || lia).
  rewrite !seg_max_cons, seg_max_nil.
  pose proof (proj1 (Z.leb_le _ _) rng_286_9_14_3) as R0.
  pose proof (proj1 (Z.leb_le _ _) rng_286_9_14_171) as R1.
  pose proof (proj1 (Z.leb_le _ _) rng_286_9_14_206) as R2.
  pose proof (proj1 (Z.leb_le _ _) rng_286_9_14_233) as R3.
  pose proof (proj1 (Z.leb_le _ _) rng_286_9_14_253) as R4.
  pose proof rng_286_9_14_271 as R5.
  cbv iota.
  match goal with |- Some ?x = _ => replace x with 822
    by (change (2 ^ 9) with 512; lia) end.
  reflexivity.
Qed.
