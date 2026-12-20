(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec Frame Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Dictionary Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Import ShadowSite.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateCarDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Intervals.
Import ListNotations.
Open Scope Z_scope.

Record invocation := issue {
  base : site; buffer : Z; length_ptr : Z; capacity : Z; old_bytes : list byte; old_length : word
}.

Section Shadow.
Variable segs : list Segment.
Variable high first last : Z.
Variable entry : site -> Prop.
Variable aligned : Z -> Prop.
Variable clear : site -> Z -> Prop.
Variable slice : footprint -> heap -> Z -> Z -> Prop.

Definition destination p size := high <= p \/ (first <= p /\ p + size <= last).

Definition ready i :=
  let s := base i in let r := regs s in
  let dp := buffer i in let lp := length_ptr i in let n := capacity i in
  entry s /\ InflateCarDef.CAR (state s) /\
  rw_cells segs (mem r) dp [CB (Z.to_nat n) (old_bytes i)] /\ 32768 <= n < 2^32 /\ 0 < dp /\
  rw_cells segs (mem r) lp [C4 (old_length i)] /\
  aligned lp /\ destination dp n /\ destination lp 4 /\
  (dp + n <= low s \/ bv_unsigned (x2 r) <= dp) /\ (lp + 4 <= low s \/ bv_unsigned (x2 r) <= lp) /\
  (forall a, (dp <= a < dp + n \/ lp <= a < lp + 4) -> clear s a) /\
  (lp + 4 <= dp \/ dp + n <= lp) /\
  slice (range s) (mem r) dp n /\ slice (range s) (mem r) lp 4.

End Shadow.

Definition outputs i :=
  [(buffer i, buffer i + capacity i); (length_ptr i, length_ptr i + 4)].
Definition writes i :=
  outputs i ++ [(low (base i), bv_unsigned (x2 (regs (base i))))].
