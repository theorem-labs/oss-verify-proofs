(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * LM.LimInvDefs —                   (LimMono route (a),           s1: unit-d takes the 4 VM arms).  NEW.
    The invariant alone, with lps as its only dependency, so the VM-arm lemmas (brk / munmap / mremap / mmap keep
    [Inv], unit-d's half) build without the LM chain.  [Inv m]: every vm_maps entry of m ends at or below 2^64.
    LM/LimInv Requires this text; [ArmInv] is the per-arm statement the table assembly reads. *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State Monad Specs.
Import ListNotations.
Open Scope Z_scope.

Definition maps_in_space (l : list (word * word)) : Prop :=
  forall a sz, In (a, sz) l -> bv_unsigned a + bv_unsigned sz <= two_pow_64.

Definition Inv (m : Model) : Prop := maps_in_space (vm_maps (m_vmmaps m)).

(** one arm keeps Inv at every input whose syscall number is the arm's *)
Definition ArmInv (a : SpecArm) : Prop :=
  forall i m x m' evs, bv_unsigned (in_sysno i) = sa_no a -> Inv m -> sa_spec a i m (Ok x m' evs) -> Inv m'.
