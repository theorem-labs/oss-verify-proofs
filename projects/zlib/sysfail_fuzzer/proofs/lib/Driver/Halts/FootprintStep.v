(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import TsafeQA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokGenSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.

Module A := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AProto.
Module AU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AProto.

Lemma weaken_footprint_step nd nstep nsafe f1 f2 astep acct
    (Hle : forall n rsp R R', f1 n rsp R R' -> f2 n rsp R R') :
  forall X (t : itree nd X) R A mo Q,
    tsafeQ nd nstep nsafe f1 astep acct R A t mo Q ->
    tsafeQ nd nstep nsafe f2 astep acct R A t mo Q.
Proof.
  intros X t. induction t as [x|n k IH]; intros R A0 mo Q H.
  - exact H.
  - destruct H as (Ha & Hn & Hk). split; [exact Ha|]. split; [exact Hn|].
    intros rsp mo' evs Hstep.
    destruct (Hk rsp mo' evs Hstep) as (R' & A' & HR & HA & Hsafe).
    exists R', A'. split; [exact (Hle _ _ _ _ HR)|].
    split; [exact HA|exact (IH rsp _ _ _ _ Hsafe)].
Qed.

Lemma recorded_footprint_step n rsp R R' :
  MokGenSA.fstepS2_SA n rsp R R' -> A.fstepS n rsp R R'.
Proof.
  destruct n; try exact (fun H => H).
  cbn [MokGenSA.fstepS2_SA].
  destruct (Z.eqb _ AsanCtrl.MADV_DONTNEED); intros H; [exact (conj H I)|exact H].
Qed.

Lemma combined_recorded_footprint_step n rsp R R' :
  MokGenSA.fstepS2_SA n rsp R R' -> AU.fstepS n rsp R R'.
Proof. exact (recorded_footprint_step n rsp R R'). Qed.
