(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*           the A twin of B                           (B -> A names) *)
(** * ZL2W.RtMSpecAR1S —          (team-lead     /     (b), N-11-25): the ASan whole program is safe at the nodes
      the PIO walk reads ([RtSafeX.r1p_pr]) wherever the plain one is, through A4 r5's one-sided simulation at the
      stop relation [RtSafeX.nexitX] (ZL2/RtPairADrvNX). NEW, beside ZL2W/RtMSpecAR1N.

    - [whole_rsimNX]: RtMSpecAR1N.whole_rsimN at nexitX (RtPairADrvNX.main_pair at the ASan calls' memory trees
      RtMSpecAProgFree.mt_dm .. mt_gf, then rs_exit_model);
    - [asan_whole_safeN]: a stop of the ASan run at an unsafe read or fstat is an [xcode] exit; the simulation gives
      the plain run the same exit (same events, same code); a safe plain run has none (RtSafeX.tsafe_no_xexit); so
      the ASan run has none, and it is safe (RtSafeX.texitX_safe);
    - [asan_whole_safeN_rt]: the same from the plain run's whole lps safety (nsafe_rt along nstep_rt), the form
      RtPlainR1PB.r1p_unr_tsafe proves at the plain partner. *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode ubsan_halts.Lib.Ceiling Core.Lib.NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Monad ubsan_halts.Spec.MSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtMSpec Core.ZL2.RtPairSim
  Asan.ZL2.RtPairA Asan.ZL2.RtMSpecA AsanOnly.ZL2.RtMSpecAPair AsanOnly.ZL2.RtMSpecALaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2.RtSafeX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtPairSimN Asan.ZL2.RtPairAN
  Asan.ZL2.RtPairADrvNX AsanOnly.ZL2.RtMSpecAProgFree.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Local Open Scope Z_scope.

Section US.
Context {CE__ : Ceiling} {AR__ : AsanRes}.
Local Notation St := Prog.PState.

(** the whole programs under A4 r5 at the stop relation: ASan matched by plain, one-sided, no cut *)
Lemma whole_rsimNX : forall (PhiP : node -> Model -> Prop) (HP : list (Prog.bptr * Z) -> St -> Model -> Prop)
    (alP' : rt_alloc),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtPairAN.alloc_laws_ang PhiP HP alP' ->
  forall cu u2win (stP stA : Z) (fuel : nat) (argv : list (list Z)),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtPairSimN.rsimN nstep_ok nstep_ok nexitX nexitX
    PhiP PhiA
    (fun s1 mo1 s2 mo2 => HP [] s1 mo1 /\ HA [] s2 mo2 /\ OBS s1 mo1 s2 mo2)
    (rt_whole_g alP' cu u2win stP fuel argv) (rt_whole_g alA cu u2win stA fuel argv)
    (fun (_ _ : Empty_set) _ _ _ _ => True).
Proof.
  intros PhiP HP alP' LP cu u2win stP stA fuel argv.
  unfold rt_whole_g. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtPairSimN.rsimN_bind;
    [apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtPairADrvNX.main_pair;
       first [ exact LP | exact asan_laws
             | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2.RtMSpecAProgFree.mt_dm
             | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2.RtMSpecAProgFree.mt_df
             | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2.RtMSpecAProgFree.mt_gm
             | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2.RtMSpecAProgFree.mt_gf ]|].
  intros c c'. cbv beta. apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtPairSimN.rsimN_pure.
    intros <-.
  apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtPairADrvNX.rs_exit_model;
    [apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtPairADrvNX.OBS_obs_stable
    | apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtPairADrvNX.OBS_so].
Qed.

(** THE TRANSFER: the ASan whole program is [r1p_pr]-safe wherever the plain one is *)
Theorem asan_whole_safeN : forall (PhiP : node -> Model -> Prop)
    (HP : list (Prog.bptr * Z) -> St -> Model -> Prop) (alP' : rt_alloc),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtPairAN.alloc_laws_ang PhiP HP alP' ->
  forall cu u2win (stP stA : Z) (fuel : nat) (argv : list (list Z)) (s1 s2 : St) (mo1 mo2 : Model),
  HP [] s1 mo1 -> HA [] s2 mo2 -> OBS s1 mo1 s2 mo2 ->
  tglob nstep_ok PhiP (rt_whole_g alP' cu u2win stP fuel argv s1) mo1 ->
  tsafe nstep_ok r1p_pr (rt_whole_g alP' cu u2win stP fuel argv s1) mo1 ->
  tsafe nstep_ok r1p_pr (rt_whole_g alA cu u2win stA fuel argv s2) mo2.
Proof.
  intros PhiP HP alP' LP cu u2win stP stA fuel argv s1 s2 mo1 mo2 H1 H2 HO G1 S1.
  apply texitX_safe. intros tr fs Hx.
  destruct (whole_rsimNX PhiP HP alP' LP cu u2win stP stA fuel argv s2 mo2 s1 mo1 (conj H1 (conj H2 HO))
              (tglob_PhiA _ _) G1) as [_ E21].
  exact (tsafe_no_xexit _ _ tr fs S1 (E21 _ Hx)).
Qed.

(** the same from the plain run's whole lps safety *)
Corollary asan_whole_safeN_rt : forall (PhiP : node -> Model -> Prop)
    (HP : list (Prog.bptr * Z) -> St -> Model -> Prop) (alP' : rt_alloc),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtPairAN.alloc_laws_ang PhiP HP alP' ->
  forall cu u2win (stP stA : Z) (fuel : nat) (argv : list (list Z)) (s1 s2 : St) (mo1 mo2 : Model),
  HP [] s1 mo1 -> HA [] s2 mo2 -> OBS s1 mo1 s2 mo2 ->
  tglob nstep_ok PhiP (rt_whole_g alP' cu u2win stP fuel argv s1) mo1 ->
  tsafe nstep_rt nsafe_rt (rt_whole_g alP' cu u2win stP fuel argv s1) mo1 ->
  tsafe nstep_ok r1p_pr (rt_whole_g alA cu u2win stA fuel argv s2) mo2.
Proof.
  intros PhiP HP alP' LP cu u2win stP stA fuel argv s1 s2 mo1 mo2 H1 H2 HO G1 S1.
  exact (asan_whole_safeN PhiP HP alP' LP cu u2win stP stA fuel argv s1 s2 mo1 mo2 H1 H2 HO G1 (tsafe_rt_pr _ _ S1)).
Qed.
End US.
