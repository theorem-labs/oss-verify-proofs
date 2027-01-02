(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.RtMSpecAUnr — R1 piece (a): unr_free of the ASan whole program, by A4 from the PLAIN model's no-Unr
      (          s2: the reference-run fact is discharged at A5 from the plain model's proved no-Unr through A4, never
      a hypothesis of the ASan top).                ,              NEW.

    - [rsim_unr21]: A4's rsim, its ASan-to-plain half: an ASan path to an Unr leaf is a plain path to an Unr leaf
      (RtPairSim RES matches Unr with Unr only) or a plain cut.
    - [asan_whole_unr_free]: at A4's start relation (HP [] / HA [] / OBS), if the plain whole program
      (rt_whole_g alP') reaches no Unr on a granted path and has no cut, the ASan whole program (rt_whole_g alA)
      reaches no Unr on a granted path: ImplJA.unr_free's body at step := nstep_ok.  The whole-program rsim is
      RtPairADrv's (main_pair, then rs_exit_model), built as rt_pairA_traces builds it.
    - r1 (A4 r4): RtMSpecALaws r1 asan_laws has no premise, so neither has this (r0 took the NMadvise premise).
    - [tpath_ok_rt]: a granted path is an nstep_rt path, so a plain no-Unr fact at nstep_rt (Lib/ITree
      leaves_unreachable_m nstep_rt, M1-style) gives the premise here. *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode ubsan_halts.Lib.Ceiling Core.Lib.NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Monad ubsan_halts.Spec.MSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtMSpec Core.ZL2.RtPairSim
  Asan.ZL2.RtPairA Asan.ZL2.RtMSpecA AsanUbsan.ZL2.RtMSpecAPair AsanUbsan.ZL2.RtMSpecALaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtPairADrv.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Local Open Scope Z_scope.

Section U.
Context {CE__ : Ceiling} {AR__ : AsanRes}.
Local Notation St := Prog.PState.

Lemma tpath_ok_rt : forall {R} (t : itree node R) mo tr r mo',
  tpath nstep_ok t mo tr r mo' -> tpath nstep_rt t mo tr r mo'.
Proof.
  intros R t. induction t as [r0|n k IH|k IH]; intros mo tr r mo' Hp; cbn [tpath] in Hp |- *.
  - exact Hp.
  - destruct Hp as (rsp & mo1 & evs & tr' & [Hs _] & Hp & ->). exists rsp, mo1, evs, tr'.
    split; [exact Hs|]. split; [exact (IH rsp mo1 tr' r mo' Hp)| reflexivity].
  - destruct Hp as [bs Hp]. exists bs. exact (IH bs mo tr r mo' Hp).
Qed.

Lemma rsim_unr21 : forall {A B} (PhiP PhiA : node -> Model -> Prop) (R : St -> Model -> St -> Model -> Prop)
    (m1 : Monad.M St A) (m2 : Monad.M St B) (Q : A -> B -> St -> Model -> St -> Model -> Prop) s1 mo1 s2 mo2,
  rsim nstep_ok nstep_ok nexit nexit PhiP PhiA R m1 m2 Q -> R s1 mo1 s2 mo2 ->
  tglob nstep_ok PhiP (m1 s1) mo1 -> tglob nstep_ok PhiA (m2 s2) mo2 ->
  (forall tr mo', ~ tpath nstep_ok (m1 s1) mo1 tr Unr mo') -> (forall tr, ~ tcut nstep_ok (m1 s1) mo1 tr) ->
  forall tr mo', ~ tpath nstep_ok (m2 s2) mo2 tr Unr mo'.
Proof.
  intros A B PhiP PhiA R m1 m2 Q s1 mo1 s2 mo2 [_ H21] HR G1 G2 HU HC tr mo' Hp.
  destruct (H21 s2 mo2 s1 mo1 HR G2 G1) as [HP _].
  destruct (HP tr Unr mo' Hp) as [(rb & mob' & Hpb & HRes)|Hc]; [| exact (HC tr Hc)].
  destruct rb as [|[b sb]]; [exact (HU tr mob' Hpb)| destruct HRes].
Qed.

(** THE PIECE: the ASan whole program reaches no Unr on a granted path, from the plain one *)
Theorem asan_whole_unr_free : forall (PhiP : node -> Model -> Prop) (HP : list (Prog.bptr * Z) -> St -> Model -> Prop)
    (alP' : rt_alloc),
  alloc_laws PhiP HP alP' ->
  forall cu u2win (stP stA : Z) (fuel : nat) (argv : list (list Z)) (s1 s2 : St) (mo1 mo2 : Model),
  HP [] s1 mo1 -> HA [] s2 mo2 -> OBS s1 mo1 s2 mo2 ->
  tglob nstep_ok PhiP (rt_whole_g alP' cu u2win stP fuel argv s1) mo1 ->
  (forall tr mo', ~ tpath nstep_ok (rt_whole_g alP' cu u2win stP fuel argv s1) mo1 tr Unr mo') ->
  (forall tr, ~ tcut nstep_ok (rt_whole_g alP' cu u2win stP fuel argv s1) mo1 tr) ->
  forall tr mo', ~ tpath nstep_ok (rt_whole_g alA cu u2win stA fuel argv s2) mo2 tr Unr mo'.
Proof.
  intros PhiP HP alP' LP cu u2win stP stA fuel argv s1 s2 mo1 mo2 H1 H2 HO G1 HU HC.
  apply (rsim_unr21 PhiP PhiA (fun s1 mo1 s2 mo2 => HP [] s1 mo1 /\ HA [] s2 mo2 /\ OBS s1 mo1 s2 mo2)
           (rt_whole_g alP' cu u2win stP fuel argv) (rt_whole_g alA cu u2win stA fuel argv)
           (fun (_ _ : Empty_set) _ _ _ _ => True) s1 mo1 s2 mo2).
  - unfold rt_whole_g. eapply rsim_bind;
      [exact (RtPairADrv.main_pair PhiP PhiA HP HA alP' alA LP asan_laws cu u2win stP stA fuel argv)|].
    intros c c'. cbv beta. apply rsim_pure. intros <-.
    apply RtPairADrv.rs_exit_model; [apply RtPairADrv.OBS_obs_stable| apply RtPairADrv.OBS_so].
  - exact (conj H1 (conj H2 HO)).
  - exact G1.
  - apply tglob_PhiA.
  - exact HU.
  - exact HC.
Qed.

(** the same, with the plain premise at nstep_rt (an M1-style leaves_unreachable fact) *)
Corollary asan_whole_unr_free_rt : forall (PhiP : node -> Model -> Prop)
    (HP : list (Prog.bptr * Z) -> St -> Model -> Prop) (alP' : rt_alloc),
  alloc_laws PhiP HP alP' ->
  forall cu u2win (stP stA : Z) (fuel : nat) (argv : list (list Z)) (s1 s2 : St) (mo1 mo2 : Model),
  HP [] s1 mo1 -> HA [] s2 mo2 -> OBS s1 mo1 s2 mo2 ->
  tglob nstep_ok PhiP (rt_whole_g alP' cu u2win stP fuel argv s1) mo1 ->
  (forall tr mo', ~ tpath nstep_rt (rt_whole_g alP' cu u2win stP fuel argv s1) mo1 tr Unr mo') ->
  (forall tr, ~ tcut nstep_ok (rt_whole_g alP' cu u2win stP fuel argv s1) mo1 tr) ->
  forall tr mo', ~ tpath nstep_ok (rt_whole_g alA cu u2win stA fuel argv s2) mo2 tr Unr mo'.
Proof.
  intros PhiP HP alP' LP cu u2win stP stA fuel argv s1 s2 mo1 mo2 H1 H2 HO G1 HU HC.
  eapply asan_whole_unr_free; try eassumption.
  intros tr mo' Hp. exact (HU tr mo' (tpath_ok_rt _ _ _ _ _ Hp)).
Qed.
End U.
