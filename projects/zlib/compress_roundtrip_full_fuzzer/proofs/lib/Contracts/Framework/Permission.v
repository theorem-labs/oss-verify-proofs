(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Framework Require Import Spatial.
Local Open Scope Z_scope.

Definition writable (segs : list Segment) (p len : Z) : assertion.
Proof.
  refine {| support := fun w => p <= bv_unsigned w < p + len;
            holds := fun m => 0 <= p /\ p + len <= 2^64 /\
              forall i, 0 <= i < len -> wview segs m (Z_to_bv 64 (p + i)) <> None |}.
  intros m n E (Lo & Hi & W). split; [exact Lo|]. split; [exact Hi|].
  intros i H. specialize (W i H). unfold wview in *. rewrite E; [exact W|].
  rewrite Z_to_bv_unsigned. unfold bv_wrap. rewrite Z.mod_small; [lia|].
  change (0 <= p + i < 2^64). lia.
Defined.
