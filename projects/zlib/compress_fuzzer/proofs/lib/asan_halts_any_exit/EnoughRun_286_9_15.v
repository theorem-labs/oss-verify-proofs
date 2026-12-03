(* SPDX-License-Identifier: MIT *)
(** * EnoughRun_286_9_15 — the enough.c cell (286, 9, 15), range-split.

    enough_run 286 9 15: the count phase (EnoughCnt_286_15) and the table
    search, range by range (EnoughRng_286_9_15_3 .. EnoughRng_286_9_15_278),
    assembled by EnoughSplit.enough_run_open / enough_phase_segs.

    Made mechanically, like the other per-range files; keep them alike. *)

From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import EnoughDP EnoughFitsB12 EnoughSplit.
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import EnoughCnt_286_15
  EnoughRng_286_9_15_3 EnoughRng_286_9_15_141 EnoughRng_286_9_15_179 EnoughRng_286_9_15_201 EnoughRng_286_9_15_219 EnoughRng_286_9_15_234 EnoughRng_286_9_15_247 EnoughRng_286_9_15_258 EnoughRng_286_9_15_268 EnoughRng_286_9_15_278.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

Example c_286_9_15 : enough_run 286 9 15 = Some (18418653064601104, Some 852).
Proof.
  rewrite (enough_run_open 286 9 15 15 9) by reflexivity.
  rewrite cnt_286_15.
  rewrite (enough_phase_segs 15 9 286 (snd (cntR 15 286))
            [(138%nat, 3); (38%nat, 141); (22%nat, 179); (18%nat, 201); (15%nat, 219); (13%nat, 234); (11%nat, 247); (10%nat, 258); (10%nat, 268); (9%nat, 278)])
    by (reflexivity || lia).
  rewrite !seg_max_cons, seg_max_nil.
  pose proof (proj1 (Z.leb_le _ _) rng_286_9_15_3) as R0.
  pose proof (proj1 (Z.leb_le _ _) rng_286_9_15_141) as R1.
  pose proof (proj1 (Z.leb_le _ _) rng_286_9_15_179) as R2.
  pose proof (proj1 (Z.leb_le _ _) rng_286_9_15_201) as R3.
  pose proof (proj1 (Z.leb_le _ _) rng_286_9_15_219) as R4.
  pose proof (proj1 (Z.leb_le _ _) rng_286_9_15_234) as R5.
  pose proof (proj1 (Z.leb_le _ _) rng_286_9_15_247) as R6.
  pose proof (proj1 (Z.leb_le _ _) rng_286_9_15_258) as R7.
  pose proof (proj1 (Z.leb_le _ _) rng_286_9_15_268) as R8.
  pose proof rng_286_9_15_278 as R9.
  match goal with |- Some (_, Some ?x) = _ => replace x with 852
    by (change (2 ^ 9) with 512; lia) end.
  reflexivity.
Qed.
