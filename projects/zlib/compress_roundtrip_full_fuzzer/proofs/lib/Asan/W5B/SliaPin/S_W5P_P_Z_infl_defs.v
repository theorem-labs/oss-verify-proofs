(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*         slia pin shim: the B donor's named slia_W5P_P_Z_infl_defs over the tree's W5P/P/Z_infl_defs.v (tactic only, no global override) *)
(* w5-carry r2 (unit-d): P/Z_infl_defs.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt 620ddb4510741d870eef9dc9434ed987 *)
                                               
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.InflateArms ubsan_halts.Z.Inflate ubsan_halts.Z.RefInflateSafeD
  ubsan_halts.Z.RefInflateSafeTY ubsan_halts.Z.RefInflateArmLib.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_infl_defs.

Ltac slia_W5P_P_Z_infl_defs :=
  first [ exact I | k1i_isep_fast | k1_zsep_fast
        | solve [ repeat (match goal with |- _ /\ _ => split end);
                  first [ exact I | k1i_isep_fast | k1_zsep_fast | lia | isep | zsep ] ]
        | lia ].
