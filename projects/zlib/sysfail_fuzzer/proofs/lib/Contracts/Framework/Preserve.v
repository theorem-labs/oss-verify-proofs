(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
Open Scope Z_scope.

(* Each allocator defines its own client addresses. A call can also write
   selected client cells, including the result length and the schedule tick. *)
Definition footprint (client writes : Z -> Prop) : region :=
  fun w => ~ (client (bv_unsigned w) /\ ~ writes (bv_unsigned w)).

Lemma preserve (client writes : Z -> Prop) (m n : heap) :
  (forall a, 0 <= a < 2^64 -> client a -> ~ writes a -> n (wa a) = m (wa a)) ->
  modifies (footprint client writes) m n.
Proof.
  intros H w Outside. destruct (decide (n w = m w)) as [E|E]; [exact E|].
  exfalso. apply Outside. intros [C W]. apply E.
  assert (B : 0 <= bv_unsigned w < 2^64) by exact (bv_unsigned_in_range 64 w).
  assert (Eq : wa (bv_unsigned w) = w) by (apply bv_eq; now rewrite wa_unsigned).
  specialize (H _ B C W). now rewrite Eq in H.
Qed.
