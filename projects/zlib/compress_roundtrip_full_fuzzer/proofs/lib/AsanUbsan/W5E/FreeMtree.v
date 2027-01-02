(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5E.FreeMtree — the ASan allocator's free tree issues only memory requests (              ,           ).  NEW.
    The B side of the free cores (W5E/FreeJA, FreeJch, RtcaFreeJ) reads one model fact,
    [mtree_free_k : forall p, mtree (a_free_k p)], which A takes from ZL2/RtMSpecAProgFree.  That module Requires
    W5D.ImplJA, so its closure reaches the A rt_sig (          's W5E/MallocMtree header).  The five lemmas below are
    RtMSpecAProgFree's mtree_flush .. mtree_free_k word for word, over the model alone, with mtree_fixed / mtree_rmap
    from           's W5E/MallocMtree (the same text as A's). *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode ubsan_halts.Lib.Ceiling Core.Lib.NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtMSpec Core.ZL2.RtPairSim
  Asan.ZL2.RtPairA Asan.ZL2.RtPairMem Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.MallocMtree.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Local Open Scope Z_scope.

Section PF.
Context {CE__ : Ceiling} {AR__ : AsanRes}.
Local Notation St := Prog.PState.

Lemma mtree_flush : forall mb len, mtree (St:=St) (a_flush mb len).
Proof. intros mb len. unfold a_flush. cbv zeta. mt. Qed.
Lemma mtree_unmap : forall mb len, mtree (St:=St) (a_unmap mb len).
Proof. intros mb len. unfold a_unmap. mt. Qed.
Lemma mtree_item : mtree (St:=St) a_item.
Proof.
  unfold a_item. mt.
  all: first [apply mtree_rmap | apply mtree_fixed | apply mtree_flush | apply mtree_unmap
             | (unfold a_release; apply mtree_bind; [apply mtree_flush| intros ?; apply mtree_unmap])].
Qed.
Lemma mtree_items : forall k, mtree (St:=St) (a_items k).
Proof.
  induction k as [|k IH]; cbn [a_items]; [apply mtree_ret|]. apply mtree_bind; [apply mtree_item|]. intros _. exact IH.
Qed.
Lemma mtree_free_k : forall p, mtree (St:=St) (a_free_k p).
Proof. intros p. unfold a_free_k. apply mtree_bind; [apply mtree_pick|]. intros bs. apply mtree_items. Qed.
End PF.
