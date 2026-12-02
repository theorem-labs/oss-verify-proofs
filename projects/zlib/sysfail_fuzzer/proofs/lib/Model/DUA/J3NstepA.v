(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import RSim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require NodesA.
Import ListNotations.
Import ITree.Exc.

 
Definition noNR (n : node) : Prop :=
  match n with NMmap _ _ _ flags => mmap_noreserve_b (Z_to_bv 64 flags) = false | _ => True end.

 
Definition PhiNR (Phi : node -> Model -> Prop) : node -> Model -> Prop := fun n mo => Phi n mo /\ noNR n.

Lemma nstep_nstepA : forall n mo rsp mo' evs, nstep n mo rsp mo' evs -> NodesA.nstepA n mo rsp mo' evs.
Proof.
  intros n mo rsp mo' evs H. destruct n; try exact H.
   
Qed.

Lemma nstepA_nstep : forall n mo rsp mo' evs, noNR n -> NodesA.nstepA n mo rsp mo' evs -> nstep n mo rsp mo' evs.
Proof.
  intros n mo rsp mo' evs Hn H. destruct n; try exact H.
   
Qed.

 
Lemma tglob_conseqS : forall (step step' : node -> Model -> resp -> Model -> list event -> Prop) (Phi Phi' : node -> Model -> Prop)
    {R} (t : itree node R) mo,
  (forall n mo rsp mo' evs, step' n mo rsp mo' evs -> step n mo rsp mo' evs) -> (forall n mo, Phi n mo -> Phi' n mo) ->
  tglob step Phi t mo -> tglob step' Phi' t mo.
Proof.
  intros step step' Phi Phi' R t. induction t as [r|n k IH]; intros mo Hs HP H; cbn in *; [exact I|].
  destruct H as [Hn Hk]. split; [exact (HP _ _ Hn)|]. intros rsp mo' evs Hst. exact (IH _ _ Hs HP (Hk _ _ _ (Hs _ _ _ _ _ Hst))).
Qed.

Lemma tpath_toA : forall {R} (t : itree node R) mo tr r mo',
  tpath nstep t mo tr r mo' -> tpath NodesA.nstepA t mo tr r mo'.
Proof.
  intros R t. induction t as [r0|n k IH]; intros mo tr r mo' H; cbn in *; [exact H|].
  destruct H as (rsp & mo1 & evs & tr' & Hs & Hp & ->). exists rsp, mo1, evs, tr'.
  split; [exact (nstep_nstepA _ _ _ _ _ Hs)|]. split; [exact (IH _ _ _ _ _ Hp)| reflexivity].
Qed.

Lemma texit_toA : forall {R} (t : itree node R) mo tr,
  texit nstep nexit t mo tr -> texit NodesA.nstepA NodesA.nexitA t mo tr.
Proof.
  intros R t. induction t as [r0|n k IH]; intros mo tr H; cbn in *; [exact H|].
  destruct H as [H|(rsp & mo1 & evs & tr' & Hs & Hx & ->)]; [left; exact H| right].
  exists rsp, mo1, evs, tr'. split; [exact (nstep_nstepA _ _ _ _ _ Hs)|]. split; [exact (IH _ _ _ Hx)| reflexivity].
Qed.

Lemma tpath_ofA : forall (Phi : node -> Model -> Prop) {R} (t : itree node R) mo tr r mo',
  tglob NodesA.nstepA (PhiNR Phi) t mo -> tpath NodesA.nstepA t mo tr r mo' -> tpath nstep t mo tr r mo'.
Proof.
  intros Phi R t. induction t as [r0|n k IH]; intros mo tr r mo' G H; cbn in *; [exact H|].
  destruct G as [(_ & Hn) Gk]. destruct H as (rsp & mo1 & evs & tr' & Hs & Hp & ->). exists rsp, mo1, evs, tr'.
  split; [exact (nstepA_nstep _ _ _ _ _ Hn Hs)|]. split; [exact (IH _ _ _ _ _ (Gk _ _ _ Hs) Hp)| reflexivity].
Qed.

Lemma texit_ofA : forall (Phi : node -> Model -> Prop) {R} (t : itree node R) mo tr,
  tglob NodesA.nstepA (PhiNR Phi) t mo -> texit NodesA.nstepA NodesA.nexitA t mo tr -> texit nstep nexit t mo tr.
Proof.
  intros Phi R t. induction t as [r0|n k IH]; intros mo tr G H; cbn in *; [exact H|].
  destruct G as [(_ & Hn) Gk]. destruct H as [H|(rsp & mo1 & evs & tr' & Hs & Hx & ->)]; [left; exact H| right].
  exists rsp, mo1, evs, tr'. split; [exact (nstepA_nstep _ _ _ _ _ Hn Hs)|].
  split; [exact (IH _ _ _ (Gk _ _ _ Hs) Hx)| reflexivity].
Qed.

 
Theorem rsim_toA : forall {S1 S2 A B} (Phi1 Phi2 : node -> Model -> Prop) (R : @rel S1 S2) (m1 : Monad.M S1 A)
    (m2 : Monad.M S2 B) (Q : A -> B -> @rel S1 S2),
  rsim nstep nstep nexit nexit Phi1 Phi2 R m1 m2 Q ->
  rsim nstep NodesA.nstepA nexit NodesA.nexitA Phi1 (PhiNR Phi2) R m1 m2 Q.
Proof.
  intros S1 S2 A B Phi1 Phi2 R m1 m2 Q [H12 H21]. split.
  - intros s1 mo1 s2 mo2 HR G1 G2.
    assert (G2' : tglob nstep Phi2 (m2 s2) mo2)
      by (exact (tglob_conseqS NodesA.nstepA nstep (PhiNR Phi2) Phi2 _ mo2 nstep_nstepA (fun n mo H => proj1 H) G2)).
    destruct (H12 s1 mo1 s2 mo2 HR G1 G2') as (P & X). split.
    + intros tr ra moa' Hp. destruct (P tr ra moa' Hp) as (rb & mob' & Hpb & HRES).
      exists rb, mob'. split; [exact (tpath_toA _ _ _ _ _ Hpb)| exact HRES].
    + intros tr Hx. exact (texit_toA _ _ _ (X tr Hx)).
  - intros s2 mo2 s1 mo1 HR G2 G1.
    assert (G2' : tglob nstep Phi2 (m2 s2) mo2)
      by (exact (tglob_conseqS NodesA.nstepA nstep (PhiNR Phi2) Phi2 _ mo2 nstep_nstepA (fun n mo H => proj1 H) G2)).
    destruct (H21 s2 mo2 s1 mo1 HR G2' G1) as (P & X). split.
    + intros tr ra moa' Hp. exact (P tr ra moa' (tpath_ofA Phi2 _ _ _ _ _ G2 Hp)).
    + intros tr Hx. exact (X tr (texit_ofA Phi2 _ _ _ G2 Hx)).
Qed.
