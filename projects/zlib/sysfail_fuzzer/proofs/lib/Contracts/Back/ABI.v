(* SPDX-License-Identifier: MIT *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf.

Definition start (rom : heap) (s : registers) (pc a0 a1 a2 a3 a4 : word) :=
  MS (mkR (x1 s) (x2 s) (x3 s) (x4 s) (x5 s) (x6 s) (x7 s) (x8 s)
    (x9 s) a0 a1 a2 a3 a4 (x15 s) (x16 s)
    (x17 s) (x18 s) (x19 s) (x20 s) (x21 s) (x22 s) (x23 s) (x24 s)
    (x25 s) (x26 s) (x27 s) (x28 s) (x29 s) (x30 s) (x31 s))
    (fr s) pc (fc s) None (mem s) rom.
