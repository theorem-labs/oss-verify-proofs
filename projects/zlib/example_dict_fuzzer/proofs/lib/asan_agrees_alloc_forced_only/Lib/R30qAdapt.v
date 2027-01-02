(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: written or adapted for zlib/example_large_fuzzer. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/example_large_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/R30qAdapt.v, with only its comments or blank lines changed. *)
From LinuxProcessSemantics.LinuxProcessSem Require Import Fs State Run.

Definition valid_input_r30p (inp : ProcInput) : Prop :=
  valid_argv (in_argv inp) /\ valid_envp (in_envp inp) /\ valid_fs (in_fs inp)
  /\ fs_keys_relative (in_image_fs inp)
  /\ valid_creds inp /\ valid_nofile (in_nofile inp)
  /\ valid_sigmask inp /\ valid_hwcap (in_hwcap inp)
  /\ in_abort_terminal inp = false
  /\ in_va_size inp = Sv48
  /\ valid_urandom inp.

Definition valid_input_either_r30p (inp : ProcInput) : Prop :=
  valid_argv (in_argv inp) /\ valid_envp (in_envp inp) /\ valid_fs (in_fs inp)
  /\ fs_keys_relative (in_image_fs inp)
  /\ valid_creds inp /\ valid_nofile (in_nofile inp)
  /\ valid_sigmask inp /\ valid_hwcap (in_hwcap inp)
  /\ in_va_size inp = Sv48
  /\ valid_urandom inp.

Lemma valid_input_r30p_of : forall inp, valid_input inp -> valid_input_r30p inp.
Proof. intros inp H. unfold valid_input in H. unfold valid_input_r30p. tauto. Qed.

Lemma valid_input_either_r30p_of : forall inp, valid_input_either inp -> valid_input_either_r30p inp.
Proof. intros inp H. unfold valid_input_either in H. unfold valid_input_either_r30p. tauto. Qed.
