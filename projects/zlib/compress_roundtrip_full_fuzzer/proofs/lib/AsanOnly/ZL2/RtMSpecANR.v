(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.RtMSpecANR — the no-refusal theorem for the narrowed ASan model (          ,           route (ii),
             s4): no path of the ASan whole program stops at a refused memory request.                ,
                   NEW.  PART 1: the composition, over an accounting invariant and its two node facts.

    [no_stuck_of_spend]: a tree whose spend ([RtMSpecASpend.tsp gcost]) fits a budget below the shape penalty, from a
    model where the invariant [INV mo g] holds at that budget, has no [tstuck] path, provided
    - [NODE_ok]: at every memory node met (so, by the budget, a GOOD one) under INV, every answer lps gives is a
      granted one;
    - [NODE_keep]: every granted step keeps INV, at the budget less the node's cost.
    [asan_whole_no_stuck] then applies it to the whole program by NR-b's whole_grant_spend.  PART 2
    (ZL2.RtMSpecANRa) gives the invariant and proves both node facts. *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Ceiling Core.Lib.NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtPairSim Asan.ZL2.RtPairA
  Asan.ZL2.RtMSpecA AsanOnly.ZL2.RtMSpecAPair AsanOnly.ZL2.RtMSpecASpend AsanOnly.ZL2.RtMSpecASpendH.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Local Open Scope Z_scope.

(** at a memory request lps's runtime relation is its node relation *)
Lemma nstep_rt_mem : forall n mo rsp mo' evs, mem_node n -> nstep n mo rsp mo' evs -> nstep_rt n mo rsp mo' evs.
Proof. intros n mo rsp mo' evs Hm H. destruct n; try contradiction; exact H. Qed.

Section NR.
Context {CE__ : Ceiling} {AR__ : AsanRes}.
Variable INV : Model -> Z -> Prop.

Hypothesis NODE_ok : forall n mo g rsp mo' evs, INV mo g -> mem_node n -> gcost n <= g -> g < PEN ->
  nstep n mo rsp mo' evs -> mem_granted n rsp.

Hypothesis NODE_keep : forall n mo g rsp mo' evs, INV mo g -> gcost n <= g -> g < PEN ->
  nstep_ok n mo rsp mo' evs -> INV mo' (g - gcost n).

Theorem no_stuck_of_spend : forall {R} (t : itree node R) g (B : R -> Z) mo tr,
  tsp gcost t g B -> INV mo g -> g < PEN -> ~ tstuck nstep_ok t mo tr.
Proof.
  intros R t. induction t as [r|n k IH|k IH]; intros g B mo tr Hs HI HP; cbn [tstuck tsp] in *.
  - intros [].
  - destruct Hs as [Hc Hk]. intros [[_ (Hm & (rsp & mo' & evs & Hn) & Hno)] | (rsp & mo' & evs & tr' & Hst & Ht & _)].
    + apply (Hno rsp mo' evs). split; [exact (nstep_rt_mem n mo rsp mo' evs Hm Hn)|].
      (*                 's B cure, ported (    guard of RtPairA: nstep_ok's second conjunct is a match on the node; a memory request
         is never NOpenR) *)
      destruct n; try contradiction; exact (NODE_ok _ mo g rsp mo' evs HI Hm Hc HP Hn).
    + pose proof (gcost_nn n).
      exact (IH rsp (g - gcost n) B mo' tr' (Hk rsp) (NODE_keep n mo g rsp mo' evs HI Hc HP Hst) ltac:(lia) Ht).
  - intros (bs & Ht). exact (IH bs g B mo tr (Hs bs) HI HP Ht).
Qed.

Theorem asan_whole_no_stuck : forall cu u2win stage fuel argv (s : Prog.PState) mo,
  INV mo WHOLEB -> forall tr, ~ tstuck nstep_ok (rt_whole_g alA cu u2win stage fuel argv s) mo tr.
Proof using CE__ AR__ INV NODE_ok NODE_keep.
  intros cu u2win stage fuel argv s mo HI tr.
  pose proof (whole_grant_spend cu u2win stage fuel argv s WHOLEB (fun _ _ => 0) ltac:(lia)
                ltac:(intros; pose proof WHOLEB_lt_PEN; rewrite WHOLEB_val; lia)) as HS.
  exact (no_stuck_of_spend _ WHOLEB _ mo tr HS HI WHOLEB_lt_PEN).
Qed.
End NR.
