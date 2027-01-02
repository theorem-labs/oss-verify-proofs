(* SPDX-License-Identifier: MIT *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.

(* compress leaves a4 unconstrained. compress2 takes its level in a4. *)
Inductive operation := DefaultLevel (unused_a4 : word) | ExplicitLevel.
