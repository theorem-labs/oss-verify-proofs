(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Framework Require Import Spatial.
Local Open Scope Z_scope.

(* Some machine models specify an effect by listing the words left
   unchanged. A successful allocation may add new heap cells. *)
Definition effect (A : region) (m n : heap) :=
  agrees A m n /\ forall x, m x <> None -> n x <> None.

Definition keep (A : region) (m n : heap) :=
  forall P, (forall x, support P x -> A x) -> holds P m -> holds P n.

Lemma lift {A m n} : effect A m n -> keep A m n.
Proof. intros [E _] P D. apply local. intros x H. exact (E _ (D _ H)). Qed.

Lemma lower {A m n} : keep A m n -> agrees A m n.
Proof.
  intro H. exact (H (snapshot A m) (fun _ h => h) (fun _ _ => eq_refl)).
Qed.

Lemma same A m : effect A m m.
Proof. split; [intros x _; reflexivity|auto]. Qed.

Lemma restrict (A B : region) m n :
  (forall x, B x -> A x) -> effect A m n -> effect B m n.
Proof.
  intros D E. split; [|exact (proj2 E)]. apply lower.
  intros P S. apply (lift E P (fun x H => D x (S x H))).
Qed.

Lemma compose (A B C : region) m n p :
  (forall x, C x -> A x /\ B x) ->
  effect A m n -> effect B n p -> effect C m p.
Proof.
  intros D E F. split.
  - apply lower. intros P S H.
    exact (lift F P (fun x h => proj2 (D x (S x h)))
      (lift E P (fun x h => proj1 (D x (S x h))) H)).
  - intros x H. exact (proj2 F x (proj2 E x H)).
Qed.

Section Loads.
Variable load : heap -> word -> nat -> option (list byte).
Hypothesis empty : forall m n a, load n a O = load m a O.
Hypothesis step : forall (m n : heap) a k,
  n a = m a -> load n (a + 1)%bv k = load m (a + 1)%bv k ->
  load n a (S k) = load m a (S k).
Hypothesis next : forall a : word, bv_unsigned a + 1 < 2^64 ->
  bv_unsigned (a + 1)%bv = bv_unsigned a + 1.

Definition span (a : word) (len : nat) : region := fun x =>
  exists i, 0 <= i < Z.of_nat len /\ x = Z_to_bv 64 (bv_unsigned a + i).

Definition reading (a : word) len (v : option (list byte)) (bound : bv_unsigned a + Z.of_nat len <= 2^64) : assertion.
Proof.
  refine {| support := span a len; holds := fun m => load m a len = v |}.
  intros m n E H. rewrite <- H. clear H v. revert a bound E.
  induction len as [|k IH]; intros a B E; [apply empty|].
  apply step.
  - apply E. exists 0. split; [lia|]. rewrite Z.add_0_r, Z_to_bv_bv_unsigned. reflexivity.
  - destruct k as [|k]; [apply empty|].
    pose proof (next a ltac:(lia)) as N.
    apply IH; [rewrite N; lia|].
    intros x (i & I & Eq). apply E. exists (1 + i). split; [lia|].
    rewrite Eq, N, Z.add_assoc. reflexivity.
Defined.

Lemma read A m n len (a : word) :
  effect A m n ->
  (forall i, 0 <= i < Z.of_nat len -> A (Z_to_bv 64 (bv_unsigned a + i))) ->
  bv_unsigned a + Z.of_nat len <= 2^64 ->
  load n a len = load m a len.
Proof.
  intros E D B. refine (lift E (reading a len (load m a len) B) _ eq_refl).
  intros x (i & I & ->). exact (D i I).
Qed.
End Loads.
