(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Framework Require Protected.
Import ListNotations.
Local Open Scope Z_scope.

Definition fields := Z -> Z -> Z -> Z -> Z -> Z -> Prop.

(* A flush may consume only a prefix of the supplied input. The public
   pointers move relative to this call, even when the totals are nonzero. *)
Definition push (header : fields) (private : assertion) (n : heap)
    (src len dst room consumed produced tin tout : Z)
    (written : list Z -> Prop) (store : list Z -> Z -> list Z -> list Z)
    (old bytes : list Z) :=
  header (src + consumed) (len - consumed) tin (dst + produced) (room - produced) tout /\
  holds private n /\ written (store old 0 bytes).

Definition pull (header : fields) (private : assertion) (n : heap)
    (src ni ai dst offset produced ao tin tout rc ok : Z)
    (written : list Z -> Prop) (store : list Z -> Z -> list Z -> list Z)
    (old bytes : list Z) :=
  header ni ai tin (dst + offset + produced) ao tout /\
  (rc = ok -> ni = src + tin) /\ holds private n /\ written (store old offset bytes).

Definition close_output {C : Type} (cells : list C -> Prop) (chunk : nat -> list byte -> C)
    (counter : word -> C) (total : Z) :=
  exists prefix suffix, cells [chunk 40%nat prefix; counter (Z_to_bv 64 total); chunk 64%nat suffix].

Definition close_input {C : Type} (cells : list C -> Prop) (chunk : nat -> list byte -> C)
    (header : list C) :=
  exists suffix, cells (header ++ [chunk 64%nat suffix]).

Theorem retain {P : assertion} {m n : heap} (A : Z -> Prop) :
  holds P m -> Protected.keeps A m n ->
  (forall a, support P a -> A (bv_unsigned a)) -> holds P n.
Proof. intros H E S. exact (Protected.lift E _ S H). Qed.
