(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame FP MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Intervals.
Open Scope Z_scope.

Definition post (rom : heap) (r : registers) W (P : heap -> Prop) (v : Z) ms :=
  exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (fc' : bv 32) (m' : heap),
    ms = MS (mkR (x1 r) (x2 r) (x3 r) (x4 r) t0 t1 t2 (x8 r) (x9 r) (Z_to_bv 64 v)
           a1 a2 a3 a4 a5 a6 a7 (x18 r) (x19 r) (x20 r) (x21 r) (x22 r) (x23 r)
           (x24 r) (x25 r) (x26 r) (x27 r) t3 t4 t5 t6)
           (fr r) (ret_pc (x1 r)) fc' None m' rom
    /\ frm0 fc' /\ 0 <= v < 2^64 /\ munch W (mem r) m' /\ P m'.

Lemma preserve rom r W P v ms :
  post rom r W P v ms -> modifies (Intervals.covered W) (mem r) (ms_mem ms).
Proof.
  intros Post. unfold post in Post.
  Operation.expose_memory Post ms. apply Intervals.preserve. assumption.
Qed.
