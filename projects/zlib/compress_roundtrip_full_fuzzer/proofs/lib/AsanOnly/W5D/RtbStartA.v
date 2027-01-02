(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5D.RtbStartA — A5 (      ,           ;           s3b): main at RTA -> main at RT_B.  NEW.
           's start-up hands main STARTM / ASTA at RTA (W5A RT_rep), and with W5A/A/StartupRtA5 (79e593ae) also the
    class-5 fact [C5 Σ (ms_mem ms)] (fs_cls_rep_v at class 5 and the initial class state fs0_init 5).  AsmTopRtJ runs
    at RT := g-residue's RTB (W5AB/RTB_rec: rts = rtsA * fsst; ART_B = ART_A + frames = [] + the class-5 fake-stack
    facts; every other field is RTA's through fst).
    - [startm_rtb]: main's entry at RTA with the class-5 fact IS main's entry at RTB at the ghost [fs0_init 5];
    - [gh_rtb]: GH at RTB IS GH at RTA (conversion).
    [C5_at] spells        's [C5 Σ (ms_mem ms)] out (the same proposition by conversion), so this file needs no start-up
    text. *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.MState
  ubsan_halts.Lib.Mem ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Exec Asan.Lib.ImageA Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_fs_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AB.RT_B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AB.RTB_rec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.DrvMainA1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJA.
Import ListNotations.
Open Scope Z_scope.

(**        's class-5 start-up fact at the memory of main's entry state, spelled out *)
Definition C5_at (Σ : rtsA) (ms : machine_state) : Prop :=
  fs_hintv (l_FSB (lay Σ)) 5 (ms_mem ms) (fss_hint (fs0_init 5))
  /\ fs_flags (l_FSB (lay Σ)) 5 (ms_mem ms) (fss_flags (fs0_init 5))
  /\ fs_free_frames (l_FSB (lay Σ)) 5 (ms_mem ms) (fss_flags (fs0_init 5)).

Lemma busy_from_rep0 : forall n p, busy_from (repeat 0 n) p = [].
Proof. induction n as [|n IH]; intros p; cbn [repeat busy_from]; [reflexivity|]. rewrite Z.eqb_refl. apply IH. Qed.

Lemma flags_ok_g0 : flags_ok 5 (fss_flags (fs0_init 5)).
Proof.
  unfold fs0_init. cbn [fss_flags]. split.
  - rewrite repeat_length. unfold NF. rewrite Z2Nat.id; [reflexivity| lia].
  - apply Forall_forall. intros z Hz. apply repeat_spec in Hz. left. exact Hz.
Qed.

(** no class-5 frame is out at the initial class state *)
Lemma frames_B_g0 : forall (Σ : rtsA), frames_B (Σ, fs0_init 5) = [].
Proof. intros Σ. unfold frames_B, fs0_init. cbn [snd fss_flags]. rewrite busy_from_rep0. reflexivity. Qed.

Lemma art_b_main : forall (Σ : rtsA) (m : mem),
  ART_A Σ m -> frames Σ = [] ->
  fs_hintv (l_FSB (lay Σ)) 5 m (fss_hint (fs0_init 5)) ->
  fs_flags (l_FSB (lay Σ)) 5 m (fss_flags (fs0_init 5)) ->
  fs_free_frames (l_FSB (lay Σ)) 5 m (fss_flags (fs0_init 5)) ->
  ART_B (Σ, fs0_init 5) m.
Proof.
  intros Σ m HA HF Hh Hfl Hfr. unfold ART_B, FSB_B. cbn [fst snd].
  split; [exact HA|]. split; [exact HF|]. split; [exact Hh|]. split; [exact Hfl|]. split; [exact Hfr|].
  split; [exact flags_ok_g0|]. split; [unfold fs0_init; cbn [fss_hint]; lia|].
  unfold fs5_busy_rep, fs0_init. cbn [snd fss_flags]. rewrite busy_from_rep0. constructor.
Qed.

Theorem startm_rtb : forall OUT ERR XENV LIB (argv : list (list byte)) (Σ : rtsA) (usp ap : Z) (ms : machine_state),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.DrvMainA1.STARTM RTA OUT ERR XENV LIB argv Σ usp
    ap ms -> C5_at Σ ms ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.DrvMainA1.STARTM RTB OUT ERR XENV LIB argv (Σ,
    fs0_init 5) usp ap ms.
Proof.
  intros OUT ERR XENV LIB argv Σ usp ap ms HS HC.
  destruct HS as (gp & t0 & t1 & t2 & s0 & s1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3 & s4 & s5 & s6 & s7
                  & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & F & fc & m & Ems & HART & HMI & HCLX & HARGV & HST & HSIG
                  & U16 & UA & ULO).
  subst ms. destruct HC as (Hh & Hfl & Hfr). cbn [ms_mem entry_st] in Hh, Hfl, Hfr.
  pose proof HSIG as (HL & HFR & HSIG').
  exists gp, t0, t1, t2, s0, s1, a2, a3, a4, a5, a6, a7, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, t3, t4, t5, t6, F, fc, m.
  split; [reflexivity|].
  split; [exact (art_b_main Σ m HART HFR Hh Hfl Hfr)|].
  split; [exact HMI|]. split; [exact HCLX|]. split; [exact HARGV|]. split; [exact HST|].
  split; [| exact (conj U16 (conj UA ULO))].
  split; [exact HL|].
  split; [exact (frames_B_g0 Σ)|].
  exact HSIG'.
Qed.

(** GH at RTB is GH at RTA: RTB's allow list and ARTM are RTA's through fst *)
Lemma gh_rtb : forall (Σ : rtsA) (g : fsst) (ms : machine_state) (c : config),
  GH RTA Σ ms c -> GH RTB (Σ, g) ms c.
Proof. intros Σ g ms c H. exact H. Qed.
