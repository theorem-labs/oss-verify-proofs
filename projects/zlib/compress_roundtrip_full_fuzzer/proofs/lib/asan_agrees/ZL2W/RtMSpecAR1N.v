(** * ZL2W.RtMSpecAR1N — R1P under        (C) (          s1): the ASan whole program reaches no Unr on a granted
      path, from the plain one, through A4 r5 (           ZL2.RtPairSimN / RtPairAN / RtPairADrvN), with NO plain
      no-cut premise.                ,              NEW.

    - [asan_whole_unr_freeN]: live ZL2.RtMSpecAUnr.asan_whole_unr_free with two changes: the plain law is A4 r5's
      budgeted ANGELIC law [RtPairAN.alloc_laws_ang] (its instance at the plain heap is unit-d's ANG instance), and
      the plain [~ tcut] premise is gone. A4 r5's one-sided [rsimN] has no cut branch: an ASan Unr path IS a plain
      Unr path with the same events ([RtPairSimN.rsimN_unr]).
    - The whole-program rsimN is RtPairADrvN's (main_pair, then rs_exit_model), built as rt_pairA_tracesAP builds it.
    - [asan_whole_unr_freeN_rt]: the same with the plain premise at nstep_rt, as live asan_whole_unr_free_rt. *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import ITree Nodes Decode Ceiling NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Prelim Monad MSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require Import RtMSpec RtPairSim RtPairA RtMSpecA RtMSpecAPair RtMSpecALaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require RtPairSimN RtPairAN RtPairADrvN RtMSpecAUnr.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module SN := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairSimN expanded *)
(* kitfix4 alias stage: Module AN := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairAN expanded *)
(* kitfix4 alias stage: Module DN := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairADrvN expanded *)
(* kitfix4 alias stage: Module UA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecAUnr expanded *)

Section UN.
Context {CE__ : Ceiling} {AR__ : AsanRes}.
Local Notation St := Prog.PState.

(** the whole programs under A4 r5: ASan matched by plain, one-sided, no cut *)
Lemma whole_rsimN : forall (PhiP : node -> Model -> Prop) (HP : list (Prog.bptr * Z) -> St -> Model -> Prop)
    (alP' : rt_alloc),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairAN.alloc_laws_ang PhiP HP alP' ->
  forall cu u2win (stP stA : Z) (fuel : nat) (argv : list (list Z)),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairSimN.rsimN nstep_ok nstep_ok nexit nexit PhiP PhiA
    (fun s1 mo1 s2 mo2 => HP [] s1 mo1 /\ HA [] s2 mo2 /\ OBS s1 mo1 s2 mo2)
    (rt_whole_g alP' cu u2win stP fuel argv) (rt_whole_g alA cu u2win stA fuel argv)
    (fun (_ _ : Empty_set) _ _ _ _ => True).
Proof.
  intros PhiP HP alP' LP cu u2win stP stA fuel argv.
  unfold rt_whole_g. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairSimN.rsimN_bind;
    [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairADrvN.main_pair PhiP PhiA HP HA alP' alA LP asan_laws cu u2win stP stA fuel argv)|].
  intros c c'. cbv beta. apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairSimN.rsimN_pure. intros <-.
  apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairADrvN.rs_exit_model; [apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairADrvN.OBS_obs_stable| apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairADrvN.OBS_so].
Qed.

(** THE PIECE: the ASan whole program reaches no Unr on a granted path, from the plain one, with no cut premise *)
Theorem asan_whole_unr_freeN : forall (PhiP : node -> Model -> Prop)
    (HP : list (Prog.bptr * Z) -> St -> Model -> Prop) (alP' : rt_alloc),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairAN.alloc_laws_ang PhiP HP alP' ->
  forall cu u2win (stP stA : Z) (fuel : nat) (argv : list (list Z)) (s1 s2 : St) (mo1 mo2 : Model),
  HP [] s1 mo1 -> HA [] s2 mo2 -> OBS s1 mo1 s2 mo2 ->
  tglob nstep_ok PhiP (rt_whole_g alP' cu u2win stP fuel argv s1) mo1 ->
  (forall tr mo', ~ tpath nstep_ok (rt_whole_g alP' cu u2win stP fuel argv s1) mo1 tr Unr mo') ->
  forall tr mo', ~ tpath nstep_ok (rt_whole_g alA cu u2win stA fuel argv s2) mo2 tr Unr mo'.
Proof.
  intros PhiP HP alP' LP cu u2win stP stA fuel argv s1 s2 mo1 mo2 H1 H2 HO G1 HU tr mo' Hp.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairSimN.rsimN_unr nstep_ok nstep_ok nexit nexit PhiP PhiA
              (fun s1 mo1 s2 mo2 => HP [] s1 mo1 /\ HA [] s2 mo2 /\ OBS s1 mo1 s2 mo2)
              (rt_whole_g alP' cu u2win stP fuel argv) (rt_whole_g alA cu u2win stA fuel argv)
              (fun (_ _ : Empty_set) _ _ _ _ => True) s1 mo1 s2 mo2
              (whole_rsimN PhiP HP alP' LP cu u2win stP stA fuel argv)
              (conj H1 (conj H2 HO)) G1 (tglob_PhiA _ _) tr (ex_intro _ mo' Hp)) as [mo1' Hp1].
  exact (HU tr mo1' Hp1).
Qed.

(** the same, with the plain premise at nstep_rt (an M1-style leaves_unreachable fact) *)
Corollary asan_whole_unr_freeN_rt : forall (PhiP : node -> Model -> Prop)
    (HP : list (Prog.bptr * Z) -> St -> Model -> Prop) (alP' : rt_alloc),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairAN.alloc_laws_ang PhiP HP alP' ->
  forall cu u2win (stP stA : Z) (fuel : nat) (argv : list (list Z)) (s1 s2 : St) (mo1 mo2 : Model),
  HP [] s1 mo1 -> HA [] s2 mo2 -> OBS s1 mo1 s2 mo2 ->
  tglob nstep_ok PhiP (rt_whole_g alP' cu u2win stP fuel argv s1) mo1 ->
  (forall tr mo', ~ tpath nstep_rt (rt_whole_g alP' cu u2win stP fuel argv s1) mo1 tr Unr mo') ->
  forall tr mo', ~ tpath nstep_ok (rt_whole_g alA cu u2win stA fuel argv s2) mo2 tr Unr mo'.
Proof.
  intros PhiP HP alP' LP cu u2win stP stA fuel argv s1 s2 mo1 mo2 H1 H2 HO G1 HU.
  apply (asan_whole_unr_freeN PhiP HP alP' LP cu u2win stP stA fuel argv s1 s2 mo1 mo2 H1 H2 HO G1).
  intros tr mo' Hp. exact (HU tr mo' (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecAUnr.tpath_ok_rt _ _ _ _ _ Hp)).
Qed.
End UN.
