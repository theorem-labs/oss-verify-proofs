(* SPDX-License-Identifier: MIT *)
(** A Z read as a 64-bit word: the contracts' coercion, so that a symbol's address (a Z) can stand where a statement
    needs a word. *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.

Definition zw (z : Z) : bv 64 := Z_to_bv 64 z.
