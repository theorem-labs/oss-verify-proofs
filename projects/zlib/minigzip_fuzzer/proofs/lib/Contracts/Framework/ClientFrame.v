(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.Contracts.Framework Require Import Spatial.
Local Open Scope Z_scope.

Record interpretation := {
  owned : Z -> Prop;
  outside : list (Z * Z) -> Z -> Prop;
  writable : heap -> word -> Prop
}.

Section Client.
Variable I : interpretation.
Definition kept sp a := sp <= a \/ owned I a.

(* The caller owns the memory above the stack pointer and the regions
   selected by its build. Output buffers can overlap that memory. *)
Definition contract (sp : word) X (m n : heap) :=
  forall a, 0 <= a < 2^64 -> kept (bv_unsigned sp) a -> outside I X a ->
    n (Z_to_bv 64 a) = m (Z_to_bv 64 a) /\
    (writable I m (Z_to_bv 64 a) -> writable I n (Z_to_bv 64 a)).

Definition readable (sp : word) X : region := fun x =>
  kept (bv_unsigned sp) (bv_unsigned x) /\ outside I X (bv_unsigned x).

Theorem frame_rule sp X m n P :
  contract sp X m n -> (forall x, support P x -> readable sp X x) ->
  holds P m -> holds P n.
Proof.
  intros H Cover. apply local. intros x Use.
  destruct (Cover x Use) as [Owner Out].
  pose proof (bv_unsigned_in_range 64 x) as R. unfold bv_modulus in R. cbn in R.
  pose proof (proj1 (H (bv_unsigned x) ltac:(lia) Owner Out)) as E.
  now rewrite Z_to_bv_bv_unsigned in E.
Qed.

Lemma byte_kept sp X m n x :
  contract sp X m n -> kept (bv_unsigned sp) (bv_unsigned x) ->
  outside I X (bv_unsigned x) -> n x = m x.
Proof.
  intros H K O. pose proof (frame_rule sp X m n (snapshot (readable sp X) m)
    H (fun _ h => h) (fun _ _ => eq_refl)) as F.
  exact (F x (conj K O)).
Qed.

Lemma refl sp X m : contract sp X m m.
Proof. intros a _ _ _. split; [reflexivity|exact (fun h => h)]. Qed.

Lemma trans sp X m n p :
  contract sp X m n -> contract sp X n p -> contract sp X m p.
Proof.
  intros F G a R K O. destruct (F a R K O) as [E W]. destruct (G a R K O) as [E' W'].
  exact (conj (eq_trans E' E) (fun h => W' (W h))).
Qed.

Lemma weaken sp sp' X X' m n :
  contract sp' X m n -> bv_unsigned sp' <= bv_unsigned sp ->
  (forall a, outside I X' a -> outside I X a) -> contract sp X' m n.
Proof.
  intros F Stack W a R K O. apply F; [exact R| |exact (W _ O)].
  destruct K as [S|S]; [left; lia|right; exact S].
Qed.
End Client.
