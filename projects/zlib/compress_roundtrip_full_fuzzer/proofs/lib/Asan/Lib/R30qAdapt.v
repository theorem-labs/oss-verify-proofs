(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* R30qAdapt.v - frozen r30p shapes of [Run.valid_input] and [Run.valid_input_either], and the maps into them.

   lps ledger 38 (lps #1776) appends [fs_image_real (in_image_fs inp) = true] to both predicates. A replayed
   (KReplay) proof that takes such a hypothesis apart by its conjunct shape recorded the r30p shape in its case
   parameters, so it no longer type-checks. The fix keeps those proofs: each match on such a hypothesis [H] is
   replayed on [valid_input_r30p_of inp H] (or [valid_input_either_r30p_of inp H]) instead, whose type unfolds to
   the recorded shape. Each map holds on r30p (where the shapes are equal) and on r30q2 (one more conjunct). *)
From LinuxProcessSemantics.LinuxProcessSem Require Import Fs State Run.

(* Run.valid_input at r30p, conjunct for conjunct. *)
Definition valid_input_r30p (inp : ProcInput) : Prop :=
  valid_argv (in_argv inp) /\ valid_envp (in_envp inp) /\ valid_image inp
  /\ True
  /\ valid_creds inp /\ valid_nofile (in_nofile inp)
  /\ valid_sigmask inp /\ valid_hwcap (in_hwcap inp)
  /\ in_abort_terminal inp = false
  /\ in_va_size inp = Sv48
  /\ valid_urandom inp.

(* Run.valid_input_either at r30p. *)
Definition valid_input_either_r30p (inp : ProcInput) : Prop :=
  valid_argv (in_argv inp) /\ valid_envp (in_envp inp) /\ valid_image inp
  /\ True
  /\ valid_creds inp /\ valid_nofile (in_nofile inp)
  /\ valid_sigmask inp /\ valid_hwcap (in_hwcap inp)
  /\ in_va_size inp = Sv48
  /\ valid_urandom inp.

Lemma valid_input_r30p_of : forall inp, valid_input inp -> valid_input_r30p inp.
Proof. intros inp H. unfold valid_input in H. unfold valid_input_r30p. tauto. Qed.

Lemma valid_input_either_r30p_of : forall inp, valid_input_either inp -> valid_input_either_r30p inp.
Proof. intros inp H. unfold valid_input_either in H. unfold valid_input_either_r30p. tauto. Qed.
