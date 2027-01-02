(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require
  Target Channel Conditional Factor OptionalCell Resource.
Open Scope Z_scope.

Definition fields (segs : list Segment) (p : Z) (cs : list cell) : assertion.
Proof.
  refine {| support := Channel.span p (Z.of_nat (cells_size cs));
            holds := fun m => rw_cells segs m p cs |}.
  intros m n E H. exact (Target.transfer segs _ _ _ _ _ E H (fun _ h => h)).
Defined.

(* The handle check covers a full allocation, even for a query that
   owns only two fields. The remainder of the allocation can be framed. *)
Definition checked (segs : list Segment) (p n : Z) : assertion.
Proof.
  pose (zone := fun i => shadow_of p <= i < shadow_of p + Z.of_nat (nshz p n)).
  refine {| support := fun x => zone (bv_unsigned x);
            holds := fun m => p mod 8 = 0 /\ shz0 segs m p n /\ amem_rng p n |}.
  intros m m' E [Aligned [Read Bounds]]. split; [exact Aligned|]. split; [|exact Bounds].
  eapply (DrvAgree.bytes_at_magree segs zone m m').
  - intros i I S. assert (Eq : m' (wa i) = m (wa i)) by (apply E; rewrite wa_unsigned by lia; exact S).
    split; [exact Eq|]. unfold wview. rewrite Eq. auto.
  - exact Read.
  - unfold zone. rewrite repeat_length. lia.
Defined.

Definition present p body watch :=
  Conditional.require (p <> 0) (Resource.Build_resource body watch).

Ltac extract p body m watch :=
  let atoms := eval cbn [holds Resource.both fields OptionalCell.slot] in (holds body m) in
  OptionalCell.decompose p atoms watch.

Ltac expose condition :=
  lazymatch goal with
  | |- Factor.factor _ ?R => change (Factor.factor condition R)
  end.
