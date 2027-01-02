(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2 TsafeQA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require RSim.

Lemma tsafeQ_nsafe_mono : forall {nd : Type} nstep (ns1 ns2 : nd -> Model -> Prop) fstep astep acct {R}
    RNG A (t : itree nd R) mo Q,
  (forall n mo, ns1 n mo -> ns2 n mo) ->
  tsafeQ nd nstep ns1 fstep astep acct RNG A t mo Q -> tsafeQ nd nstep ns2 fstep astep acct RNG A t mo Q.
Proof.
  intros nd nstep ns1 ns2 fstep astep acct R RNG A t. revert RNG A.
  induction t as [r|n k IH]; intros RNG A mo Q HN Ht; cbn in *; [exact Ht|].
  destruct Ht as (Ha & Hs & Hk). split; [exact Ha|]. split; [exact (HN _ _ Hs)|].
  intros rsp mo' evs Hst. destruct (Hk rsp mo' evs Hst) as (RNG' & A' & HF & HA & HT).
  exists RNG', A'. split; [exact HF|]. split; [exact HA|]. exact (IH rsp RNG' A' mo' Q HN HT).
Qed.

Lemma tsafeQ_tglob : forall nstep (ns : node -> Model -> Prop) fstep astep acct {R} RNG A (t : itree node R) mo Q,
  tsafeQ node nstep ns fstep astep acct RNG A t mo Q -> RSim.tglob nstep ns t mo.
Proof.
  intros nstep ns fstep astep acct R RNG A t. revert RNG A.
  induction t as [r|n k IH]; intros RNG A mo Q Ht; cbn in *; [exact I|].
  destruct Ht as (_ & Hs & Hk). split; [exact Hs|].
  intros rsp mo' evs Hst. destruct (Hk rsp mo' evs Hst) as (RNG' & A' & _ & _ & HT). exact (IH rsp RNG' A' mo' Q HT).
Qed.
