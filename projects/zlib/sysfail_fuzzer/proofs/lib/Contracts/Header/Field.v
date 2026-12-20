(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec Mem Arr Step Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Cells32 Factor.
Import ListNotations.
Open Scope Z_scope.

Definition done (ss : list Segment) p h := Cells32.at32 ss (p + 72) (Z_to_bv 64 (gzh_done h)).
Definition location (p : option Z) := match p with Some a => a | None => 0 end.

Definition shadow (ss : list Segment) (a : Z) : assertion.
Proof.
  refine {| support := fun x => x = Z_to_bv 64 a;
            holds := fun m => u8ro ss m a [Z_to_bv 8 0] |}.
  intros m n E (L & U & R). split; [exact L|]. split; [exact U|].
  intros [|i] I; [|cbn in I; lia].
  specialize (R O I). cbn zeta. unfold mrd. rewrite E; [exact R|].
  cbn. now rewrite Z.add_0_r.
Defined.

Definition exists_part {T : Type} {P : T -> Prop} {A : Prop}
    (f : forall x, Factor.factor (P x) A) : Factor.factor (exists x, P x) A.
Proof.
  refine {| Factor.rest := exists x, Factor.rest (f x) |}.
  split.
  - intros [x H]. destruct (proj1 (Factor.split_iff (f x)) H) as [R X].
    split; [exists x; exact R|exact X].
  - intros [[x R] X]. exists x. exact (proj2 (Factor.split_iff (f x)) (conj R X)).
Defined.

Definition addressed {P A : Z -> Prop} p
    (f : forall x, Factor.factor (P x) (A x)) :
    Factor.factor (exists x, p = Some x /\ P x) (A (location p)).
Proof.
  refine {| Factor.rest := exists x, p = Some x /\ Factor.rest (f x) |}.
  split.
  - intros [x [-> H]]. destruct (proj1 (Factor.split_iff (f x)) H) as [R X].
    split; [exists x; auto|exact X].
  - intros [[x [-> R]] X]. exists x. split; [reflexivity|].
    exact (proj2 (Factor.split_iff (f x)) (conj R X)).
Defined.

Ltac extract ss rep cells :=
  intros m ha k h; unfold rep;
  refine (Factor.earlier _ (Factor.later _ _));
  refine (addressed (A := fun p => holds (done ss p h) m) (ha k) _);
  intros p; unfold cells; do 3 apply Factor.earlier;
  apply exists_part; intro ex; apply exists_part; intro nm; apply exists_part; intro cm;
  change (holds (done ss p h) m) with (rw_cells ss m (p + 72) [C4 (Z_to_bv 64 (gzh_done h))]);
  Factor.select_fact.
