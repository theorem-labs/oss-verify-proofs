(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.

(* A wrapper has already allocated its own frame at the size_t call.
   Only the remaining depth is required at that entry. *)
Inductive route := Wrapper | SizeT.

Definition select {A : Type} (r : route) (outer inner : A) :=
  match r with Wrapper => outer | SizeT => inner end.
Definition budget r (total used : Z) := select r total (total - used)%Z.
