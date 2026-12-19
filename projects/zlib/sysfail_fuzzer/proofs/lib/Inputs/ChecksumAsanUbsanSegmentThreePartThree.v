(* Machine-generated data computed from the task's compiled program image. *)
(* Modified by Theorem Labs, 2026-11: encode the four native loader segments as Rocq primitive strings for the zlib scripted driver library. *)
(* Modified by Theorem Labs, 2026-11: store hexadecimal characters 8388608 through 11354111 of loader segment 003 in this table. *)
(* Modified by Theorem Labs, 2026-12: construct hexadecimal zero runs when computing the segment bytes. *)
From Stdlib Require Import PrimString.
Import PrimInt63.
Local Open Scope uint63_scope.

Definition bytes : PrimString.string := Eval vm_compute in
  PrimString.make 2965504 "0"%char63.
