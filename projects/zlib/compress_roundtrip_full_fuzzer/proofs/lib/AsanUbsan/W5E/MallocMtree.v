(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5E.MallocMtree — the ASan allocator's malloc tree issues only memory requests (          ,           ).  NEW.
    The B side of        /        (W5E/MallocJA, MallocJch, RtcaMallocJ) reads one model fact,
    [mtree_malloc_k : forall n, mtree (a_malloc_k n)], which A takes from ZL2/RtMSpecAProgFree.  That module also
    Requires W5D.ImplJA (for its asan_whole_prog_free), so its closure reaches the A rt_sig (W5A/A/RT_iface): the
    rt_sig taint pass flags every B reader.  The six lemmas below are RtMSpecAProgFree's mtree_fixed .. mtree_malloc_k
    word for word, over the model alone (ZL2 RtMSpecA / RtPairMem), with no runtime in their closure. *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode ubsan_halts.Lib.Ceiling Core.Lib.NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtMSpec Core.ZL2.RtPairSim
  Asan.ZL2.RtPairA Asan.ZL2.RtPairMem Asan.ZL2.RtMSpecA.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Local Open Scope Z_scope.

Section PF.
Context {CE__ : Ceiling} {AR__ : AsanRes}.
Local Notation St := Prog.PState.

Lemma mtree_fixed : forall a l, mtree (St:=St) (a_fixed a l).
Proof. intros a l. unfold a_fixed. mt. Qed.
Lemma mtree_rmap : forall x y, mtree (St:=St) (a_rmap x y).
Proof. intros x y. unfold a_rmap. apply mtree_fixed. Qed.
Lemma mtree_refill : mtree (St:=St) a_refill.
Proof. unfold a_refill. mt. all: first [apply mtree_rmap | apply mtree_fixed]. Qed.
Lemma mtree_chunk : mtree (St:=St) a_chunk_table.
Proof. unfold a_chunk_table. mt. all: apply mtree_fixed. Qed.
Lemma mtree_grant : forall n, mtree (St:=St) (a_grant n).
Proof. intros n. unfold a_grant. mt. Qed.
Lemma mtree_malloc_k : forall n, mtree (St:=St) (a_malloc_k n).
Proof.
  intros n. unfold a_malloc_k. destruct (a_from_primary n).
  - apply mtree_bind; [apply mtree_refill|]. intros _. mt.
  - apply mtree_bind; [apply mtree_grant|]. intros p. apply mtree_bind; [apply mtree_chunk|]. intros _. mt.
Qed.
End PF.
