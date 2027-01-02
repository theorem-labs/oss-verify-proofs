(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec Mem Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Leaf Spatial Binders Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Operation.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipQuery Require ABI.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipMismatch Require Import Spec.
Import ListNotations.
Local Open Scope Z_scope.

Record site (T : Type) := here { r : registers; ptr : Z; low : Z; data : T }.
Arguments here {T} _ _ _ _.
Arguments r {T} _.
Arguments ptr {T} _.
Arguments low {T} _.
Arguments data {T} _.
Definition top {T} (s : site T) := bv_unsigned (x2 (r s)).
Definition frame {T} (s : site T) (w : word) := top s - 32 <= bv_unsigned w < top s.

Section Machine.
Variable segs : list Segment.
Variable pc : Z.
Definition start {T} (s : site T) :=
  at_pc (seg_rom segs) (r s) (Z_to_bv 64 pc) (x10 (r s)).
Definition done_at {T} (s : site T) m v a b c :=
  ABI.returned (seg_rom segs) (r s) m v a b c (x14 (r s)).

Definition direct {T} (reader : bool) (pre : site T -> Prop) : layout.
Proof.
  refine {| Operation.context := site T; Operation.argument := fun _ => reader;
    Operation.memory := fun s => mem (r s);
    Operation.scratch := fun s w => if reader then False else frame s w;
    Operation.valid := pre; Operation.run := fun s Q => evt segs Q (start s);
    Operation.returns := fun s v ms =>
      if reader then exists a b c, ms = done_at s (mem (r s)) v a b c
      else exists a b m, ms = done_at s m v a b (x13 (r s)) /\
        (forall x, 0 <= x < 2^64 -> ~ (top s - 32 <= x < top s) -> m (wa x) = mem (r s) (wa x)) /\
        mem_inv segs m /\ stk segs m (low s) (top s) |}.
  - intros s P Q. apply evt_mono.
  - intros s v ms Post w Outside. destruct reader.
    + destruct Post as (a & b & c & ->). reflexivity.
    + destruct Post as (a & b & m & -> & Same & _).
      specialize (Same _ (bv_unsigned_in_range 64 w) Outside).
      assert (E : wa (bv_unsigned w) = w) by (apply bv_eq; rewrite wa_unsigned; [reflexivity|exact (bv_unsigned_in_range 64 w)]).
      rewrite E in Same. exact Same.
Defined.

Definition shadow (reader : bool) (pre : site footprint -> Prop) : layout.
Proof.
  refine {| Operation.context := site footprint; Operation.argument := fun _ => reader;
    Operation.memory := fun s => mem (r s); Operation.scratch := frame;
    Operation.valid := pre; Operation.run := fun s Q => evtF segs (data s) Q (start s);
    Operation.returns := fun s v ms =>
      exists a b c m, ms = done_at s m v a b c /\
        munch [(top s - 32, top s)] (mem (r s)) m /\ wmono segs (mem (r s)) m /\
        mem_inv segs m /\ stk segs m (low s) (top s) |}.
  - intros s P Q. apply evtF_mono.
  - intros s v ms (a & b & c & m & -> & Same & _) w Outside. exact (Same w (conj Outside I)).
Defined.
End Machine.
