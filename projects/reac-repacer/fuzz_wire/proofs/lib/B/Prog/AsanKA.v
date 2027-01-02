(* Modified by Theorem Labs: copied from this unit's lib/A/Prog/AsanKA.v (itself from proofs/libreac/fuzz_decode/lib/A/Prog/AsanKA.v at recipes) for reac-repacer/fuzz_uci's image B: Img0 is lib/B/Img0.v; nothing else changed. *)
(* Theorem Labs, 2026-11: the line above describes reac-repacer/fuzz_uci's lib/B/Prog/AsanKA.v; this file is that file for reac-repacer/fuzz_wire's image B, with its module paths changed from fuzz_uci to fuzz_wire. *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.reac_repacer.fuzz_wire.lib.Lib Require Import PropExec MState Mem Exec Frame.
From OSSVerify.Proofs.reac_repacer.fuzz_wire.lib.B Require Import Img0.
Open Scope Z_scope.

Definition off_stk (sp : word) (K a n : Z) : Prop := a + n <= bv_unsigned sp - K \/ bv_unsigned sp <= a.
