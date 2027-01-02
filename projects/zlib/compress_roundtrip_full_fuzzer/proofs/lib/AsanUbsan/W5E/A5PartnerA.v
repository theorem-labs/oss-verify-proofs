(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): W5E/A5PartnerA.v from W5D/A5PartnerA.v, stage md5                                  *)
(** * W5E.A5PartnerA — the A5 top's PARTNER (R1 row PT;       ,           ;           /        /        rulings).
      NEW.  For an ASan hole of the run on input [inp] with tid [t], the plain partner is the plain run's main-entry
      model on the SAME inp with the same tid: [with_tid t (init_model .. inp)] at the plain image's entry.  A4's OBS
      holds between them because both have the non-VM parts of [init_model .. inp] with the tid set:
    - [strip_eq]: the non-VM parts are equal (fd tables and pipes, io, fs, proc, limits, time), which is A4's obs_eq;
    - [init_strip]: two initial models on the same inp, whatever their VM arguments (reserved segments, brk, mmap base,
      sp, memory limit), with the same tid set, are strip-equal (the memory limit lives in the VM);
    - [clear_mat_strip]: the top's model state [clear_mat] (W5D/JInstS) keeps the non-VM parts;
    - [OBS_of_strip]: the stdout buffers equal + strip_eq give A4's OBS;
    - [a4e_partner]: W5D/A4EA's a4e_core at such a partner: the ASan whole program's tsem at the hole's model is the
      plain whole program's at the partner (no refusal stop on either side: the NR theorem and its plain twin).
    The hole's frame (its non-VM parts are those of the ASan run's initial model with the tid set) is        's
    start-up deliverable (          s1, its        route by node statements); [hole_partner_strip] turns it into the
    partner's strip_eq. *)

From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes Core.Lib.NodesRt ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtMSpec Core.ZL2.RtPairSim
  Asan.ZL2.RtPairA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.A4EA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5D.JInstS.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.

Local Notation knil := (kexc (fun (_ : Empty_set) (_ : PState) (_ : Model) => t_nil)).

(** the non-VM parts of two models are equal *)
Definition strip_eq (m1 m2 : Model) : Prop :=
  m_fd m1 = m_fd m2 /\ m_io m1 = m_io m2 /\ m_fsys m1 = m_fsys m2 /\ m_proc m1 = m_proc m2
  /\ m_lim m1 = m_lim m2 /\ m_time m1 = m_time m2.

Lemma strip_eq_refl : forall m, strip_eq m m.
Proof. intros m. repeat split. Qed.

Lemma strip_eq_sym : forall m1 m2, strip_eq m1 m2 -> strip_eq m2 m1.
Proof. intros m1 m2 (E1 & E2 & E3 & E4 & E5 & E6). repeat split; symmetry; assumption. Qed.

Lemma strip_eq_trans : forall m1 m2 m3, strip_eq m1 m2 -> strip_eq m2 m3 -> strip_eq m1 m3.
Proof.
  intros m1 m2 m3 (E1 & E2 & E3 & E4 & E5 & E6) (F1 & F2 & F3 & F4 & F5 & F6).
  repeat split; etransitivity; eassumption.
Qed.

(** two initial models on the same input, with the same tid set, whatever their VM arguments *)
Lemma init_strip : forall r1 r2 b1 b2 mb1 mb2 sp1 sp2 lim1 lim2 inp t,
  strip_eq (with_tid t (init_model r1 b1 mb1 sp1 lim1 inp)) (with_tid t (init_model r2 b2 mb2 sp2 lim2 inp)).
Proof. intros. repeat split; reflexivity. Qed.

(** the top's model state keeps the non-VM parts *)
Lemma clear_mat_strip : forall m, strip_eq (clear_mat m) m.
Proof. intros m. repeat split; reflexivity. Qed.

(** A4's OBS from equal stdout buffers and equal non-VM parts *)
Lemma OBS_of_strip : forall (s1 s2 : PState) mo1 mo2, ps_so s1 = ps_so s2 -> strip_eq mo1 mo2 -> OBS s1 mo1 s2 mo2.
Proof.
  intros s1 s2 mo1 mo2 Hs (E1 & E2 & E3 & E4 & E5 & E6). split; [exact Hs|].
  unfold obs_eq. repeat split; assumption.
Qed.

(**        's frame form (W5A/AS/AsanPlanSound's mstrip, through its mstrip_parts: the five parts equal and every
    re-tidded proc equal) and the hole's tid give strip_eq against the re-tidded initial model.  Stated over
    mstrip_parts' CONCLUSION, so this file needs no W5A/AS import; the top applies it to mstrip_parts. *)
Lemma strip_eq_of_parts : forall (m m0 : Model) (t : word),
  (m_fd m = m_fd m0 /\ m_io m = m_io m0 /\ m_fsys m = m_fsys m0 /\ m_lim m = m_lim m0 /\ m_time m = m_time m0
   /\ forall t', m_proc (with_tid t' m) = m_proc (with_tid t' m0)) ->
  m_tid m = Some t -> strip_eq m (with_tid t m0).
Proof.
  intros m m0 t (E1 & E2 & E3 & E4 & E5 & E6) Ht.
  assert (Ep : m_proc m = m_proc (with_tid t m)).
  { destruct m as [fd vm io fs p lim tm]. destruct p. unfold m_tid in Ht. cbn in Ht |- *. subst. reflexivity. }
  repeat split; try assumption. rewrite Ep. exact (E6 t).
Qed.

(** the hole's frame gives the partner's strip_eq: the hole's model is strip-equal to the ASan run's initial model
    with the tid set, and that is strip-equal to the plain run's (init_strip) *)
Lemma hole_partner_strip : forall (mo : Model) rA bA mbA spA limA rP bP mbP spP limP inp t,
  strip_eq mo (with_tid t (init_model rA bA mbA spA limA inp)) ->
  strip_eq (with_tid t (init_model rP bP mbP spP limP inp)) (clear_mat mo).
Proof.
  intros mo rA bA mbA spA limA rP bP mbP spP limP inp t H.
  eapply strip_eq_trans; [| apply strip_eq_sym; apply clear_mat_strip].
  eapply strip_eq_trans; [apply init_strip with (r2 := rA) (b2 := bA) (mb2 := mbA) (sp2 := spA) (lim2 := limA)|].
  apply strip_eq_sym. exact H.
Qed.

Section Partner.
Context {CE__ : Ceiling}.

(** A4E at the partner: a4e_core with OBS from strip_eq *)
Theorem a4e_partner : rt_pairA_traces_stmt ->
  forall (PhiP PhiA : node -> Model -> Prop) (HP HA : list (bptr * Z) -> PState -> Model -> Prop)
         (alP' alA' : rt_alloc),
    alloc_laws PhiP HP alP' -> alloc_laws PhiA HA alA' ->
    forall cu u2win (stP stA : Z) (fuel : nat) (argv : list (list Z)) (sP sA : PState) (moP moA : Model),
      ps_so sP = ps_so sA -> strip_eq moP moA ->
      HP [] sP moP -> HA [] sA moA ->
      tglob nstep_ok PhiP (rt_whole_g alP' cu u2win stP fuel argv sP) moP ->
      tglob nstep_ok PhiA (rt_whole_g alA' cu u2win stA fuel argv sA) moA ->
      (forall tr, ~ tstuck nstep_ok (rt_whole_g alP' cu u2win stP fuel argv sP) moP tr) ->
      (forall tr, ~ tstuck nstep_ok (rt_whole_g alA' cu u2win stA fuel argv sA) moA tr) ->
      t_eq (tsem nstep_ok nexit (rt_whole_g alA' cu u2win stA fuel argv sA) moA knil)
           (tsem nstep_ok nexit (rt_whole_g alP' cu u2win stP fuel argv sP) moP knil).
Proof.
  intros PAIR PhiP PhiA HP HA alP' alA' LP LA cu u2win stP stA fuel argv sP sA moP moA Hso HS H1 H2 G1 G2 N1 N2.
  exact (a4e_core PAIR PhiP PhiA HP HA alP' alA' LP LA cu u2win stP stA fuel argv sP sA moP moA H1 H2
           (OBS_of_strip sP sA moP moA Hso HS) G1 G2 N1 N2).
Qed.
End Partner.
