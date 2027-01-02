(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * LM.LimComm —                   (LimMono, the HMISS arms).  NEW.
    Model transformers that CASE on a model field do not commute with [setlim] by conversion (the case is stuck on
    a variable model); each lemma here commutes one of them by a case split.  The arm proofs rewrite with them
    before the finishing pass. *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Monad Specs.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import SyscallTable Dispatch.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimDefs.
Import ListNotations.

(** rt_sigprocmask's mask install: an abort pending and unblocked kills, else only the mask moves *)
Lemma sdm_setlim : forall L x m, setlim L (sigmask_deliver_model x m) = sigmask_deliver_model x (setlim L m).
Proof.
  intros L x m. unfold sigmask_deliver_model.
  change (m_sigabrt_pending (setlim L m)) with (m_sigabrt_pending m).
  change (m_sigpipe_pending (setlim L m)) with (m_sigpipe_pending m).
  destruct (m_sigabrt_pending m && negb (sigabrt_blocked x))%bool; [reflexivity|].
  destruct (m_sigpipe_pending m && negb (sigpipe_blocked x))%bool; reflexivity.
Qed.

Lemma sdm_limit : forall x m, vm_limit (m_vmmaps (sigmask_deliver_model x m)) = vm_limit (m_vmmaps m).
Proof.
  intros x m. unfold sigmask_deliver_model.
  destruct (m_sigabrt_pending m && negb (sigabrt_blocked x))%bool; [reflexivity|].
  destruct (m_sigpipe_pending m && negb (sigpipe_blocked x))%bool; reflexivity.
Qed.
