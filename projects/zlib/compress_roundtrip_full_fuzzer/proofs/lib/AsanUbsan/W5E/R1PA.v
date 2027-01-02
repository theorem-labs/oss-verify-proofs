(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): W5E/R1PA.v from W5D/R1PA.v, stage md5                                  *)
(*          (team-lead     /    , N-11-25): r1p_prog_free and r1p_core restated:    's tsafe premise asked lps's
   nsafe_rt at EVERY node of the ASan program at every fuel, which is false (nsafe is False at NMadvise, which the
   ASan free issues); now the ASan program's safety is RtSafeX.r1p_pr (nsafe at NRead / NFstat, the only nodes the
   PIO walk reads) along nstep_ok, and it comes from the PLAIN partner's same safety at the plain fuel, through
   ZL2W/RtMSpecAR1S.asan_whole_safeN (the one-sided simulation at the stop relation RtSafeX.nexitX). *)
(** * W5E.R1PA — R1P's assembly (       ,           ;           s3,    with the foreign inputs NAMED; r2          
    s5: the plain fact is a pointwise premise, no Section hypothesis; r3           s1        (C) +        s2: no plain
    no-cut, A4 r5's angelic law, a direct prog_free).  NEW.

    AsmTopRtJ's R1P asks, at main's model, for SOME fuel at which the whole ASan program is [unr_free], [prog_free]
    and [sinv] (kexc t_nil), at step := RtPairA's [nstep_ok] and silent := RtPairSim's [mem_node] (      's
    W5D/SilentJA instance).  This text composes the pieces at the generic whole program
    [rt_whole_g alA cu u2win stA fuel argv] (      's W5D/A4EAw identifies AsmTopRtJ's Wm with it), from A4's start
    relation (HP [] / HA [] / OBS):
    - unr_free: [ZL2W.RtMSpecAR1N.asan_whole_unr_freeN] (              , through A4 r5's one-sided [rsimN]: the plain
      law is the budgeted ANGELIC [RtPairAN.alloc_laws_ang], and there is NO plain no-cut premise), from the plain
      run's tglob and no-Unr;
    - prog_free:          (    /    ) [ZL2W.RtR1PGenX.gm_rt_whole_prog_freeX] at [alA] (its four allocator calls
      are memory trees: [RtMSpecBProgFree.mt_dm] .. [mt_gf]), from the descriptor invariant [RtPlainR1PB.INVF] at
      the ASan state, carried across OBS from the plain state ([r1p_invf_obs]), and the ASan program's safety at
      the nodes the PIO walk reads ([RtSafeX.r1p_pr]), from the plain one ([ZL2W.RtMSpecAR1S.asan_whole_safeN]);
    - sinv: [W5E.RtSinvDrv.rt_sinvA] (       , the (a)-form) at PhiA / HA / alA / [asan_laws], with no stuck request
      from [ZL2.RtMSpecANRw.asan_nr] (live: the no-refusal theorem, from the accounting invariant at main entry) and
      tglob from [RtMSpecALaws.tglob_PhiA].
    The three silent-instance facts are       's W5D/SilentJA lemmas, restated here (same proofs).
    The plain side's fuel adequacy (tglob and no Unr at SOME fuel, owner unit-d) and INVF are PREMISES of [r1p_core]
    at r1p_core's OWN plain state [s1 mo1] (r2: vacuity catch 12; r1's Section hypothesis over every HP [] state and
    every argv was false).  At the instance (      's R1PInstA) they are met at the plain partner [(sP0, moP inp t)]
    by the first two conjuncts of unit-d's [RtPlainR1PB.r1p_plain_three131] (valid_argv, tid bound) and by
    [RtPlainR1PB.INVF_moP]; the other premises by HP [] (the plain partner's heap entry), [RtMSpecALaws.HA_init]
    (HA []), OBS (the partner states agree),       's [InvMainA.inv_main] ([INV A mo WHOLEB] at main entry), and the
    law [alloc_laws_ang] by unit-d's [RtPlainAngR.plain_laws_ang]. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode ubsan_halts.Lib.Ceiling Core.Lib.NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtMSpec Core.ZL2.RtPairSim
  Asan.ZL2.RtPairA Asan.ZL2.RtPairMem Asan.ZL2.RtMSpecA AsanUbsan.ZL2.RtMSpecAPair AsanUbsan.ZL2.RtMSpecALaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2.RtMSpecASpend
  AsanUbsan.ZL2.RtMSpecASpendH AsanUbsan.ZL2.RtMSpecANR AsanUbsan.ZL2.RtMSpecANRa.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2.RtMSpecBProgFree
  AsanUbsan.ZL2.RtMSpecANRw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtPairAN.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.RtSinvDrv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtMSpecAR1N.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtPlainR1PB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtR1PGenB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtSafeX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtR1PGenX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtMSpecAR1S.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Local Open Scope Z_scope.

(**       's W5D/SilentJA, restated: the silent instance [mem_node] at step [nstep_ok] *)
Lemma r1p_silent_obs : forall n, obs_node n -> ~ mem_node n.
Proof. intros n Ho Hm. destruct n; cbn in Ho, Hm; tauto. Qed.

Lemma r1p_silent_exit : forall c, ~ mem_node (NExit c).
Proof. intros c Hm. exact Hm. Qed.

Lemma r1p_silent_noev : forall n mo1 rsp mo2 evs, mem_node n -> nstep_ok n mo1 rsp mo2 evs -> evs = [].
Proof.
  intros n mo1 rsp mo2 evs Hm Hok. destruct Hok as (Hs & _).
  destruct n; cbn in Hm; try contradiction; unfold nstep_rt in Hs; cbn [nstep] in Hs; destruct Hs as [He _]; exact He.
Qed.

(** INVF reads only the fd table and the file-system image, which OBS's obs_eq keeps (m_fd, m_fsys) *)
Lemma r1p_invf_obs : forall (s1 : Prog.PState) mo1 (s2 : Prog.PState) mo2,
  OBS s1 mo1 s2 mo2 -> RtPlainR1PB.INVF mo1 -> RtPlainR1PB.INVF mo2.
Proof.
  intros s1 mo1 s2 mo2 (_ & Hfd & _ & Hfs & _) H k e He.
  unfold m_fds, m_fs in *. rewrite <- Hfd in He. exact (H k e He).
Qed.

Section R1PA.
Context {CE__ : Ceiling} {AR__ : AsanRes}.
Local Notation St := Prog.PState.

(** prog_free of the ASan whole program from its safety at the nodes the PIO walk reads (        ,     /     
    RtSafeX.r1p_pr along nstep_ok; lps's whole nsafe_rt safety is false at the ASan free's NMadvise) *)
Lemma r1p_prog_free : forall cu u2win stA fuel argv (s1 : St) mo1 (s2 : St) mo2,
  OBS s1 mo1 s2 mo2 -> RtPlainR1PB.INVF mo1 ->
  tsafe nstep_ok RtSafeX.r1p_pr (rt_whole_g alA cu u2win stA fuel argv s2) mo2 ->
  ImplJA.prog_free nstep_ok nexit mem_node (rt_whole_g alA cu u2win stA fuel argv s2) mo2.
Proof.
  intros cu u2win stA fuel argv s1 mo1 s2 mo2 HO HI HSF.
  exact (RtR1PGenX.gm_rt_whole_prog_freeX alA mt_dm mt_df mt_gm mt_gf cu u2win stA fuel argv s2 mo2
           (r1p_invf_obs s1 mo1 s2 mo2 HO HI) HSF).
Qed.

(** the plain partner's allocator and its budgeted ANGELIC laws (A4 r5; instantiated by the plain side) *)
Variables (PhiP : node -> Model -> Prop) (HP : list (Prog.bptr * Z) -> St -> Model -> Prop) (alP' : rt_alloc).
Hypothesis LP : RtPairAN.alloc_laws_ang PhiP HP alP'.

Variables (cu : list Z -> Z -> Z * list Z * Z) (u2win : list Z -> Z -> bool) (stP stA : Z) (argv : list (list Z)).

(** R1P's three model premises at ONE fuel, from A4's start relation, the accounting invariant at main entry, the
    descriptor invariant at the plain state, and the plain whole program's fuel adequacy (tglob, no Unr) and its
    safety at the nodes the PIO walk reads (        ,     /      RtSafeX.r1p_pr along nstep_ok) AT THIS plain state
    [s1 mo1] (last premise; owner unit-d); the ASan program's safety comes from the plain one through
    ZL2W/RtMSpecAR1S.asan_whole_safeN *)
Theorem r1p_core : forall (A : list (Z * Z)) (s1 : St) (mo1 : Model) (s2 : St) (mo2 : Model),
  HP [] s1 mo1 -> HA [] s2 mo2 -> OBS s1 mo1 s2 mo2 -> INV A mo2 WHOLEB -> RtPlainR1PB.INVF mo1 ->
  (exists fuel : nat,
    tglob nstep_ok PhiP (rt_whole_g alP' cu u2win stP fuel argv s1) mo1
    /\ (forall tr mo', ~ tpath nstep_ok (rt_whole_g alP' cu u2win stP fuel argv s1) mo1 tr Unr mo')
    /\ tsafe nstep_ok RtSafeX.r1p_pr (rt_whole_g alP' cu u2win stP fuel argv s1) mo1) ->
  exists fuel : nat,
    ImplJA.unr_free nstep_ok (rt_whole_g alA cu u2win stA fuel argv s2) mo2
    /\ ImplJA.prog_free nstep_ok nexit mem_node (rt_whole_g alA cu u2win stA fuel argv s2) mo2
    /\ ImplJA.sinv nstep_ok nexit mem_node (rt_whole_g alA cu u2win stA fuel argv s2) mo2
         (ImplJA.kexc (fun (_ : Empty_set) (_ : St) (_ : Model) => ubsan_halts.GzW.S1.ShapeAlg.t_nil)).
Proof using CE__ AR__ PhiP HP alP' LP cu u2win stP stA argv.
  intros A s1 mo1 s2 mo2 H1 H2 HO HI HF PL.
  destruct PL as (fuel & G1 & U1 & S1).
  exists fuel. split; [| split].
  - intros tr mo'.
    exact (RtMSpecAR1N.asan_whole_unr_freeN PhiP HP alP' LP cu u2win stP stA fuel argv s1 s2 mo1 mo2 H1 H2 HO G1 U1
             tr mo').
  - exact (r1p_prog_free cu u2win stA fuel argv s1 mo1 s2 mo2 HO HF
             (RtMSpecAR1S.asan_whole_safeN PhiP HP alP' LP cu u2win stP stA fuel argv s1 s2 mo1 mo2 H1 H2 HO G1 S1)).
  - exact (RtSinvDrv.rt_sinvA mem_node r1p_silent_obs r1p_silent_exit r1p_silent_noev PhiA HA alA asan_laws
             cu u2win stA fuel argv s2 mo2 H2 (tglob_PhiA _ _) (asan_nr A cu u2win stA fuel argv s2 mo2 HI)).
Qed.
End R1PA.
