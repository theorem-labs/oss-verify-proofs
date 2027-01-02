(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.RtMSpecANRw — the no-refusal theorem for the narrowed ASan model, assembled (          ,           route
      (ii),        s4,        NR-a).                ,              NEW.

    [asan_nr]: from a model where the accounting invariant [INV A mo WHOLEB] holds (ZL2.RtMSpecANRa: the address
    space, the touch ghost [MInv A], the budget and the placement), no path of the ASan whole program stops at a
    refused memory request.  It is NR-b's spend bound (ZL2.RtMSpecASpendH.whole_grant_spend: every memory node met
    is a good one and the grants are counted) composed by ZL2.RtMSpecANR.asan_whole_no_stuck with the node facts
    of ZL2.RtMSpecANRa.  A theorem, no premise but the invariant at main entry. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Ceiling Core.Lib.NodesRt ubsan_halts.Lib.Decode.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtPairSim Asan.ZL2.RtPairA
  Asan.ZL2.RtMSpecA AsanUbsan.ZL2.RtMSpecAPair AsanUbsan.ZL2.RtMSpecASpend AsanUbsan.ZL2.RtMSpecASpendH
  AsanUbsan.ZL2.RtMSpecANR AsanUbsan.ZL2.RtMSpecANRa.
Import ListNotations.
Local Open Scope Z_scope.

Section W.
Context {CE__ : Ceiling} {AR__ : AsanRes}.
Variable A : list (Z * Z).

Ltac bsplit' := repeat match goal with H : (_ && _) = true |- _ => apply andb_prop in H; destruct H end.
Ltac zb' := repeat match goal with
  | H : (_ <=? _) = true |- _ => apply Z.leb_le in H
  | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
  | H : (_ =? _) = true |- _ => apply Z.eqb_eq in H end.

Lemma nr_node_ok : forall n mo g rsp mo' evs, INV A mo g -> mem_node n -> gcost n <= g -> g < PEN ->
  nstep n mo rsp mo' evs -> mem_granted n rsp.
Proof.
  intros n mo g rsp mo' evs HI Hm Hc HP H.
  destruct n; try contradiction; cbn [gcost] in Hc; cbn [mem_granted].
  - unfold PEN in *. lia.
  - destruct ((addr =? 0) && (flags =? A_ANON) && (prot =? A_PROT) && (0 <? len)) eqn:E1.
    + bsplit'. zb'. subst addr flags prot. unfold A_ANON, A_PROT in H.
      exact (grant_ok A len ltac:(unfold PEN in *; lia) mo g rsp mo' evs HI ltac:(lia) H).
    + destruct ((flags =? A_FIXED) && (prot =? A_PROT) && good_fixed addr len) eqn:E2; [| unfold PEN in *; lia].
      apply andb_prop in E2 as [E2 Hgf]. apply andb_prop in E2 as [Ef Ep]. apply Z.eqb_eq in Ef, Ep. subst flags prot.
      unfold A_FIXED, A_PROT in H.
      exact (fixed_ok A addr len Hgf mo g rsp mo' evs HI H).
  - destruct (good_unmap addr len) eqn:E; [| unfold PEN in *; lia].
    exact (munmap_ok addr len mo rsp mo' evs E H).
  - unfold PEN in *. lia.
  - exact I.
Qed.

Lemma nr_node_keep : forall n mo g rsp mo' evs, INV A mo g -> gcost n <= g -> g < PEN ->
  nstep_ok n mo rsp mo' evs -> INV A mo' (g - gcost n).
Proof.
  intros n mo g rsp mo' evs HI Hc HP [H _].
  destruct n; cbn [gcost] in *; try (unfold PEN in *; lia); rewrite ?Z.sub_0_r;
    try (match type of H with nstep_rt ?n _ _ _ _ => exact (obs_keep A n mo g rsp mo' evs I H HI) end); try (cbn [nstep_rt nstep] in H; contradiction).
  - cbn [nstep_rt] in H.
    destruct ((addr =? 0) && (flags =? A_ANON) && (prot =? A_PROT) && (0 <? len)) eqn:E1.
    + bsplit'. zb'. subst addr flags prot. unfold A_ANON, A_PROT in H.
      replace (Z.max 0 len) with len by lia.
      exact (grant_keep A len ltac:(unfold PEN in *; lia) mo g rsp mo' evs HI ltac:(lia) H).
    + destruct ((flags =? A_FIXED) && (prot =? A_PROT) && good_fixed addr len) eqn:E2; [| unfold PEN in *; lia].
      apply andb_prop in E2 as [E2 Hgf]. apply andb_prop in E2 as [Ef Ep]. apply Z.eqb_eq in Ef, Ep. subst flags prot.
      unfold A_FIXED, A_PROT in H. rewrite Z.sub_0_r.
      exact (fixed_keep A addr len Hgf mo g rsp mo' evs HI H).
  - cbn [nstep_rt] in H. destruct (good_unmap addr len) eqn:E; [| unfold PEN in *; lia]. rewrite Z.sub_0_r.
    exact (munmap_keep A addr len mo g rsp mo' evs E H HI).
  - cbn [nstep_rt] in H. destruct ((advice =? A_DONTNEED) && good_madv addr len); [| unfold PEN in *; lia].
    rewrite Z.sub_0_r. exact (madvise_keep A addr len advice mo g rsp mo' evs H HI).
Qed.

(** the narrowed model's no-refusal theorem *)
Theorem asan_nr : forall cu u2win stage fuel argv (s : Prog.PState) mo,
  INV A mo WHOLEB -> forall tr, ~ tstuck nstep_ok (rt_whole_g alA cu u2win stage fuel argv s) mo tr.
Proof.
  intros cu u2win stage fuel argv s mo HI tr.
  exact (asan_whole_no_stuck (INV A) nr_node_ok nr_node_keep cu u2win stage fuel argv s mo HI tr).
Qed.
End W.
