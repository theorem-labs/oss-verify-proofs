(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateInit Require Import Spec.

Definition start (rom : heap) (r : registers) (pc pv version size : Z) (i : request) :=
  MS (mkR (x1 r) (x2 r) (x3 r) (x4 r) (x5 r) (x6 r) (x7 r) (x8 r) (x9 r)
    (Z_to_bv 64 pv) (Z_to_bv 64 (compression i)) (Z_to_bv 64 8) (Z_to_bv 64 (window i))
    (Z_to_bv 64 (memory_level i)) (Z_to_bv 64 (strategy i)) (Z_to_bv 64 version) (Z_to_bv 64 size)
    (x18 r) (x19 r) (x20 r) (x21 r) (x22 r) (x23 r) (x24 r) (x25 r) (x26 r)
    (x27 r) (x28 r) (x29 r) (x30 r) (x31 r)) (fr r) (Z_to_bv 64 pc) (fc r) None (mem r) rom.
