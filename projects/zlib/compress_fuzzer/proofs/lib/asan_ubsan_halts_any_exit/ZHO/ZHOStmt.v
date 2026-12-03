(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Import
  Base Bits Huff Trees BtWin.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** live-symbol indicator at the entry state *)
Definition zho_live (s : TSt) (k n : Z) : bool :=
  Z.ltb 0 (t_freq (ts_trees s k) n).

(** the integer Kraft sum of [C] over live symbols, in units of [2^-15] *)
Definition zho_kraft (s : TSt) (k : Z) (C : Z -> Z) : Z :=
  wsum (fun n => (if zho_live s k n then 1 else 0) * 2 ^ (15 - C n))
       0 (Z.to_nat (sd_elems k)).

(** frequency-weighted cost of a length assignment [L] at entry freqs *)
Definition zho_cost (s : TSt) (k : Z) (L : Z -> Z) : Z :=
  wsum (fun n => t_freq (ts_trees s k) n * L n) 0 (Z.to_nat (sd_elems k)).

(* per-kind slack: the L tree carries the adjust corner window;
   the D tree (30 symbols) needs far less.  The constants have an LP
   margin of +5,157 at the coarse2 family (kink-enumerated).
   *)
Definition ZHO_K (k : Z) : Z := if Z.eqb k TK_D then 2048 else 12288.

(* The theorem itself is PROVEN as ZHOMain.build_tree_cost_opt_main
   (zero axioms).  This file carries only the
   DEFINITIONS, so the spelling stays the single source of truth.
   *)
