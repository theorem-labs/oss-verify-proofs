(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.

(* uncompress2 receives a pointer to the source length. uncompress takes
   the length by value and has no caller-owned length cell to update. *)
Definition cell (length_ptr : option Z) : Z :=
  match length_ptr with Some p => p | None => 0%Z end.
