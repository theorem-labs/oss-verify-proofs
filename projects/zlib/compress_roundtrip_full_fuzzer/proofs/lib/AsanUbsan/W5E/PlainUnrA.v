(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): W5E/PlainUnrA.v from W5D/PlainUnrA.v, stage md5                                  *)
(** * W5E.PlainUnrA — A5 (      ,           ;           s1, route (b) of the PLAIN fix): the plain partner's main
      never reaches Unr at a fuel where the ASan whole program is unr-free and stops nowhere.  NEW.
    From CLOSED sources only: A4's main rsim (ZL2/RtPairADrv.rt_pairA, the statement ZL2/RtPairA.rt_pairA_stmt) and
    RtPairSim.rsim_unr (an Unr path of one side is an Unr path or a refusal stop of the other).  The ASan side's
    premises are A4E's own (unr_free of the whole program) and the no-stop theorem (asan_nr).  [whole_main_unr] /
    [whole_main_nostop]: Unr and stop at main are Unr and stop at the whole program (main >>= exit). *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes Core.Lib.NodesRt ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtMSpec Core.ZL2.RtPairSim
  Asan.ZL2.RtPairA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJA.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.

Section PlainUnr.
Context {CE__ : Ceiling}.

(** an Unr path of main is an Unr path of main >>= exit *)
Lemma whole_main_unr : forall (al : rt_alloc) cu u2win stage fuel argv (s : PState) mo,
  unr_free nstep_ok (rt_whole_g al cu u2win stage fuel argv s) mo ->
  forall tr mo', ~ tpath nstep_ok (rt_main_g al cu u2win stage fuel argv s) mo tr Unr mo'.
Proof.
  intros al cu u2win stage fuel argv s mo H tr mo' Hp. apply (H tr mo').
  unfold rt_whole_g, Spec.Monad.mbind, ebind. rewrite <- (app_nil_r tr).
  apply tpath_bind. exists tr, Unr, mo', []. split; [exact Hp|].
  split; [cbn; repeat split| reflexivity].
Qed.

(** a refusal stop of main is one of main >>= exit *)
Lemma whole_main_nostop : forall (al : rt_alloc) cu u2win stage fuel argv (s : PState) mo,
  (forall tr, ~ tstuck nstep_ok (rt_whole_g al cu u2win stage fuel argv s) mo tr) ->
  forall tr, ~ tstuck nstep_ok (rt_main_g al cu u2win stage fuel argv s) mo tr.
Proof.
  intros al cu u2win stage fuel argv s mo H tr Hs. apply (H tr).
  unfold rt_whole_g, Spec.Monad.mbind, ebind. apply tstuck_bind_l. exact Hs.
Qed.

(** route (b): the plain main is unr-free where the ASan whole program is unr-free and never stops *)
Theorem plain_main_unr : rt_pairA_stmt ->
  forall (PhiP PhiA : node -> Model -> Prop) (HP HA : list (bptr * Z) -> PState -> Model -> Prop)
         (alP' alA' : rt_alloc),
    alloc_laws PhiP HP alP' -> alloc_laws PhiA HA alA' ->
    forall cu u2win (stP stA : Z) (fuel : nat) (argv : list (list Z)) (sP sA : PState) (moP moA : Model),
      HP [] sP moP -> HA [] sA moA -> OBS sP moP sA moA ->
      tglob nstep_ok PhiP (rt_whole_g alP' cu u2win stP fuel argv sP) moP ->
      tglob nstep_ok PhiA (rt_whole_g alA' cu u2win stA fuel argv sA) moA ->
      unr_free nstep_ok (rt_whole_g alA' cu u2win stA fuel argv sA) moA ->
      (forall tr, ~ tstuck nstep_ok (rt_whole_g alA' cu u2win stA fuel argv sA) moA tr) ->
      forall tr mo', ~ tpath nstep_ok (rt_main_g alP' cu u2win stP fuel argv sP) moP tr Unr mo'.
Proof.
  intros PAIR PhiP PhiA HP HA alP' alA' LP LA cu u2win stP stA fuel argv sP sA moP moA H1 H2 HO G1 G2 U2 N2 tr mo' Hp.
  pose proof (PAIR PhiP PhiA HP HA alP' alA' LP LA cu u2win stP stA fuel argv) as RS.
  assert (G1m : tglob nstep_ok PhiP (rt_main_g alP' cu u2win stP fuel argv sP) moP).
  { unfold rt_whole_g, Spec.Monad.mbind in G1. exact (tglob_ebind_l _ _ _ _ _ G1). }
  assert (G2m : tglob nstep_ok PhiA (rt_main_g alA' cu u2win stA fuel argv sA) moA).
  { unfold rt_whole_g, Spec.Monad.mbind in G2. exact (tglob_ebind_l _ _ _ _ _ G2). }
  destruct (rsim_unr nstep_ok nstep_ok nexit nexit PhiP PhiA _ _ _ _ sP moP sA moA RS (conj H1 (conj H2 HO)) G1m G2m tr)
    as [U12 _].
  destruct (U12 (ex_intro _ mo' Hp)) as [(mo2' & Hp2)|(tr0 & tr1 & _ & Hs)].
  - exact (whole_main_unr alA' cu u2win stA fuel argv sA moA U2 tr mo2' Hp2).
  - exact (whole_main_nostop alA' cu u2win stA fuel argv sA moA N2 tr0 Hs).
Qed.
End PlainUnr.
