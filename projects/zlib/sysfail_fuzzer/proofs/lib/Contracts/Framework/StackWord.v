(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Handle.
Open Scope Z_scope.

(* An aligned length in the wrapper's stack frame occupies one full granule. *)
Definition access segs R m p :=
  p mod 8 = 0 /\ shz0 segs m p 8 /\ amem_rng p 8 /\ rng R p 8 /\
  rng R (p / 2 ^ 3 + 2147450880) 1.

Definition slot (segs : list Segment) (R : footprint) (p : Z) : assertion.
Proof.
  pose (S := Handle.checked segs p 8).
  refine {| support := support S; holds := fun m => access segs R m p |}.
  intros m n E [A [B [C D]]].
  destruct (local S _ _ E (conj A (conj B C))) as [_ [Read _]].
  exact (conj A (conj Read (conj C D))).
Defined.
