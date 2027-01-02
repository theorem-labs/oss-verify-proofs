(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): ZL2/RtMSpecBProgFree.v from ZL2/RtMSpecAProgFree.v, stage md5                                  *)
(** * ZL2.RtMSpecBProgFree — R1 piece (b) prog_free, route A4 (          s3), at the ASan instance: the ASan whole
      program is prog_free (              ImplJA r1, silent := the memory requests, A4 r4 mem_node) wherever the
      plain one is and has no cut, from A4's start relation.                ,              NEW.

    - [mtree_*]: the ASan allocator's trees issue only memory requests (RtPfDrvB's MTdm .. MTgf).
    - [asan_whole_prog_free]: ZL2.RtPfDrvB.rt_pfA at silentJ := mem_node, alA := RtMSpecAPair.alA with asan_laws
      (A4 premise 2, r1) and PhiA = True (tglob_PhiA).  Its plain-side premises (prog_free and no cut of the plain
      whole program, HP [] at the plain start, tglob PhiP) are discharged at A5 from the plain side, as for piece (a). *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode ubsan_halts.Lib.Ceiling Core.Lib.NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtMSpec Core.ZL2.RtPairSim
  Asan.ZL2.RtPairA Asan.ZL2.RtPairMem Asan.ZL2.RtMSpecA AsanUbsan.ZL2.RtMSpecAPair AsanUbsan.ZL2.RtMSpecALaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2.RtPfDrvB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.ImplJA.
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

Lemma mt_dm : forall n, mtree (al_dm alA n).
Proof. intros n. change (al_dm alA n) with (raw_mallocA n). unfold raw_mallocA. apply mtree_bind; [apply mtree_malloc_k|]. intros p. apply mtree_ret. Qed.
Lemma mt_df : forall b, mtree (al_df alA b).
Proof. intros b. change (al_df alA b) with (raw_freeA b). unfold raw_freeA. apply mtree_free_k. Qed.
Lemma mt_gm : forall n, mtree (al_gm alA n).
Proof. intros n. change (al_gm alA n) with (g_malloc_sA n). unfold g_malloc_sA. apply mtree_bind; [apply mtree_malloc_k|]. intros p. apply mtree_ret. Qed.
Lemma mt_gf : forall p, mtree (al_gf alA p).
Proof. intros p. change (al_gf alA p) with (g_free_sA p). unfold g_free_sA. apply mtree_free_k. Qed.

(** THE PIECE (b): the ASan whole program is prog_free where the plain one is and has no cut *)
Theorem asan_whole_prog_free : forall (PhiP : node -> Model -> Prop) (HP : list (Prog.bptr * Z) -> St -> Model -> Prop)
    (alP' : rt_alloc), alloc_laws PhiP HP alP' ->
  forall cu u2win (stP stA : Z) (fuel : nat) (argv : list (list Z)) (s1 s2 : St) (mo1 mo2 : Model),
    HP [] s1 mo1 -> HA [] s2 mo2 -> OBS s1 mo1 s2 mo2 ->
    tglob nstep_ok PhiP (rt_whole_g alP' cu u2win stP fuel argv s1) mo1 ->
    ImplJA.prog_free nstep_ok nexit mem_node (rt_whole_g alP' cu u2win stP fuel argv s1) mo1 ->
    (forall tr, ~ tcut nstep_ok (rt_whole_g alP' cu u2win stP fuel argv s1) mo1 tr) ->
    ImplJA.prog_free nstep_ok nexit mem_node (rt_whole_g alA cu u2win stA fuel argv s2) mo2.
Proof.
  intros PhiP HP alP' LP cu u2win stP stA fuel argv s1 s2 mo1 mo2 H1 H2 HO G1 PF HC.
  refine (RtPfDrvB.rt_pfA mem_node _ _ _ PhiP PhiA HP HA alP' alA LP asan_laws mt_dm mt_df mt_gm mt_gf
            cu u2win stP stA fuel argv s1 s2 mo1 mo2 H1 H2 HO G1 (tglob_PhiA _ _) PF HC).
  - intros n Hn Hm. destruct n; cbn in Hn, Hm; contradiction.
  - intros c Hm. exact Hm.
  - intros n Hn. exact Hn.
Qed.
End PF.
