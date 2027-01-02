(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtHeapFO —                    (          s2: W3's real heap instance, piece 3). NEW, DRAFT.

    Spec/MSafe's [mspec] (Lib/Nodes' [nstep] / [nsafe]) gives ZL2/MSafeFORt's [mspec_fo] (Lib/NodesRt's [nstep_rt] /
    [nsafe_rt]) for EVERY program: the two pairs differ only at NOpen, where Nodes' [nsafe] already refuses ".." and
    asks for no slash, so it implies [nsafe_rt], and under it NodesRt's "dirref" test ("." or "..") is Nodes' "."
    test, so [nstep_rt] is [nstep] ([nstep_rt_of_nsafe]).  [twf_fo_of_twf] / [mspec_fo_of_mspec]. *)

From Stdlib Require Import ZArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
Require LinuxProcessSemantics.LinuxProcessSem.Sys.Fs.Open.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes Core.Lib.NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad
  ubsan_halts.Spec.MSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.MSafeFORt.
Import ubsan_halts.Lib.ITree.Exc.

Lemma nsafe_rt_of_nsafe : forall n mo, nsafe n mo -> nsafe_rt n mo.
Proof.
  intros n mo H. destruct n; try exact H.
  (*           (#2049 NodesRt): a name of PATH_MAX bytes or more is always nsafe_rt *)
  cbn [nsafe_rt]. match goal with |- context [(path_max <=? ?l)%nat] => destruct (path_max <=? l)%nat end;
    [exact I | exact H].
Qed.

Lemma nstep_rt_nsafe_eq : forall n mo eff mo' evs, nsafe n mo -> nstep_rt n mo eff mo' evs -> nstep n mo eff mo' evs.
Proof.
  intros n mo eff mo' evs Hs H.
  destruct n; try exact H.
  (*           (#2049 NodesRt): under nsafe the name is shorter than PATH_MAX, so nstep_rt is nstep *)
  cbn [nsafe] in Hs. destruct Hs as (_ & _ & Hlen & _).
  apply (proj2 (Nat.leb_gt _ _)) in Hlen.
  cbn [nstep_rt] in H. rewrite Hlen in H. exact H.
Qed.

Lemma twf_fo_of_twf : forall {R} (t : itree node R) mo (P : R -> Model -> Prop), twf t mo P -> twf_fo t mo P.
Proof.
  intros R t. induction t as [r|n k IH|k IH]; intros mo P H; cbn in *.
  - exact H.
  - destruct H as [Hs Hst]. split; [exact (nsafe_rt_of_nsafe n mo Hs)|].
    intros rsp mo' evs Hrt. exact (IH rsp mo' P (Hst rsp mo' evs (nstep_rt_nsafe_eq n mo rsp mo' evs Hs Hrt))).
  - intros bs. exact (IH bs mo P (H bs)).
Qed.

Lemma mspec_fo_of_mspec : forall {St A} (P : @assn St) (m : M St A) (Q : A -> @assn St),
  mspec P m Q -> mspec_fo P m Q.
Proof.
  intros St A P m Q H s mo HP. specialize (H s mo HP).
  unfold etwf in H. unfold etwf_fo. exact (twf_fo_of_twf _ mo _ H).
Qed.
