(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Framework Require Import Spatial.
Local Open Scope Z_scope.

(* z_stream's first 48 bytes are public cursors. The remaining 64 bytes
   belong to the same assertion as the private allocations. *)
Definition area (p : Z) (blocks : Z -> Prop) a :=
  p + 48 <= a < p + 112 \/ blocks a.

Section Representation.
Context {B S : Type} (inside : B -> Z -> Prop) (rep : heap -> Z -> B -> S -> Prop).

Definition shadow
    (stable : forall m n p bs s, rep m p bs s ->
      (forall a, area p (inside bs) (bv_unsigned a) -> n a = m a) -> rep n p bs s)
    p bs s : assertion :=
  {| support := fun x => area p (inside bs) (bv_unsigned x);
     holds := fun m => rep m p bs s;
     local := fun m n E H => stable m n p bs s H E |}.

Definition direct segs
    (stable : forall m n p bs s, rep m p bs s ->
      (forall a, 0 <= a < 2^64 -> area p (inside bs) a ->
       n (Z_to_bv 64 a) = m (Z_to_bv 64 a) /\
       (wview segs m (Z_to_bv 64 a) <> None -> wview segs n (Z_to_bv 64 a) <> None)) ->
      rep n p bs s)
    (p : Z) (bs : B) (s : S) : assertion.
Proof.
  refine (shadow _ p bs s). intros m n q chunks state H E. apply (stable m n q chunks state H).
  intros a V A. assert (K : n (Z_to_bv 64 a) = m (Z_to_bv 64 a)).
  { apply E. rewrite Z_to_bv_unsigned, bv_wrap_small by exact V. exact A. }
  split; [exact K|]. unfold wview. rewrite K. auto.
Defined.
End Representation.

Lemma keep p (blocks : Z -> Prop) P (m n : heap) :
  (forall x, support P x -> area p blocks (bv_unsigned x)) ->
  holds P m ->
  (forall a, 0 <= a < 2^64 -> area p blocks a -> n (Z_to_bv 64 a) = m (Z_to_bv 64 a)) ->
  holds P n.
Proof.
  intros D H E. refine (local P m n _ H). intros x X.
  specialize (E (bv_unsigned x) (bv_unsigned_in_range _ x) (D x X)).
  assert (X0 : Z_to_bv 64 (bv_unsigned x) = x).
  { apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small, bv_unsigned_in_range. }
  now rewrite X0 in E.
Qed.
