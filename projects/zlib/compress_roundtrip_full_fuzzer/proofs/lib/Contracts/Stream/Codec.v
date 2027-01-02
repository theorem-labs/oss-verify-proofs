(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Framework Require Permission Protected Resource.
Local Open Scope Z_scope.

(* Direct calls return a writable array. The shadow runtime keeps write
   permission in its allocator state and returns just the byte values. *)
Inductive access := Writable | Readback.

Definition buffer policy rom segs p bs :=
  let A := Protected.contents rom p bs in
  match policy with
  | Writable => Resource.both A (Permission.writable segs p (Z.of_nat (length bs)))
  | Readback => A
  end.

Section Call.
Variable policy : access.
Variable rom : heap.
Variable segs : list Segment.
Variable store : list Z -> Z -> list Z -> list Z.
Variable m : heap.
Variable p : Z.
Variable old out : list Z.
Variables n capacity : Z.
Variable rest : Prop.

Definition destination := buffer policy rom segs p (map (Z_to_bv 8) (store old 0 out)).
Let used := Z.of_nat (length out).

Definition packed :=
  holds destination m /\
  match policy with
  | Writable => n = used /\ used <= capacity /\ Forall (fun c => 0 <= c < 256) out /\ rest
  | Readback => used = n /\ 0 <= n <= capacity /\ Forall (fun c => 0 <= c < 256) out /\ rest
  end.

Lemma compress_size : packed ->
  holds destination m /\ n = used /\ 0 <= n <= capacity /\
  Forall (fun c => 0 <= c < 256) out /\ rest.
Proof.
  unfold packed. destruct policy; intros (B & E & L & F & R).
  - assert (S : 0 <= n <= capacity) by (unfold used in *; lia).
    exact (conj B (conj E (conj S (conj F R)))).
  - exact (conj B (conj (eq_sym E) (conj L (conj F R)))).
Qed.

(* A decoder can report a length different from its initialized prefix.
   Only the prefix is bounded by the supplied capacity. *)
Definition expanded :=
  holds destination m /\ used <= capacity /\ 0 <= n < 2^64 /\ rest.

Lemma expand_size : expanded ->
  holds destination m /\ 0 <= used <= capacity /\ 0 <= n < 2^64 /\ rest.
Proof.
  intros (B & L & N & R). exact (conj B (conj (conj (Nat2Z.is_nonneg _) L) (conj N R))).
Qed.
End Call.
