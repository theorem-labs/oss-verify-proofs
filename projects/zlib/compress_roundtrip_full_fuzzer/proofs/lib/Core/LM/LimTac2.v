(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * LM.LimTac2 —                   (LimMono, the HMISS arms).  NEW.
    lim_fin3: LimTac's lim_fin2 plus [congruence] (a "<> None" goal whose scrutinee a hypothesis already fixes) and
    the LimComm commutations, for the arms lim_auto2 leaves open.  Only the HMISS arm files use it, so the 180 arm
    lemmas already built are untouched. *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Monad Specs.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import SyscallTable Dispatch.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimUnf.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimTac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimComm.
Import ListNotations.

Ltac lim_comm := repeat (first [rewrite sdm_setlim in * ]).

Ltac lim_fin3 :=
  lim_flat; try lim_okeq; lim_follow;
  first
    [ lim_okeq | reflexivity | eassumption | congruence
    | match goal with
      | |- _ \/ _ => first [left; solve [lim_fin3] | right; solve [lim_fin3]]
      | |- exists _, _ => solve [lim_fin3]
      | |- _ /\ _ => solve [lim_fin3]
      | |- context [match _ with _ => _ end] => progress lim_follow; solve [lim_fin3]
      end ].

(** LimF of one arm, with the commutations and the third finishing pass for what lim_auto2 leaves *)
Ltac lim_auto3 :=
  lim_auto2; lim_comm; try solve [lim_fin3 | lim_fin2 | lim_fin | left; lim_fin | right; lim_fin].
