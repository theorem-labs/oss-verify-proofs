(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith.
Open Scope Z_scope.

Definition ISY_ENTRY : Z := 0xa2178.     (* inflateSync *)
Definition ISY_RA1 : Z := 0xa21e8.       (* the return site of `jal __asan_stack_malloc_0` at 0xa21e4 *)
Definition ISY_C : Z := 0xa2280.         (* after the fake frame's header and shadow: inflateStateCheck starts *)
Definition ISY_B : Z := 0xa2368.         (* cut B: the parameter checks passed *)
Definition ISY_DR : Z := 0xa2408.        (* the drain loop's head *)
Definition ISY_S1 : Z := 0xa246c.        (* the head of the search over buf *)
Definition ISY_J : Z := 0xa24e0.         (* the join after the search over buf: have := got *)
Definition ISY_E : Z := 0xa24f4.         (* cut E: the first-time drain is done *)
Definition ISY_S2 : Z := 0xa2544.        (* the head of the search over next_in *)
Definition ISY_G : Z := 0xa25ac.         (* cut G: the input search is done *)
Definition ISY_RST_RA : Z := 0xa2670.    (* the return site of `jal inflateReset` at 0xa266c *)
Definition ISY_X : Z := 0xa2794.         (* the exit: a1 = the return code *)

Definition ISY_DESCR : Z := 0x1b9d3.     (* the frame description string *)
Definition ISY_MAGIC : Z := 1102416563.  (* 0x41b58ab3, the live-frame magic *)

Definition ISY_IRESET : Z := 0x9b494.    (* flush A's inflateReset *)
