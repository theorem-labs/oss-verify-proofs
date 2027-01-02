(*        (edition os1): names the          model defined and the #2049          model does not, restated over
   #2049's own definitions so the package texts that name them read the same. The two ceilings are the ends of
   the range of [alloc_top] over [valid_sp] (alloc_top h = sp - stack_max_size, sp in [sp_window_lo,
   sp_window_hi]); the same range is           's Lib/Ceiling.v [alloc_ceiling_range]. *)

From Stdlib Require Import ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State.
From LinuxProcessSemantics.Riscv Require Import Prelude.
Local Open Scope Z_scope.

Definition alloc_ceiling : Z := sp_window_hi - stack_max_size.
Definition alloc_ceiling_lo : Z := sp_window_lo - stack_max_size.

Lemma alloc_ceiling_val : alloc_ceiling = 0x7fffff800000.
Proof. reflexivity. Qed.

Lemma alloc_ceiling_lo_val : alloc_ceiling_lo = 0x7fff7f800000.
Proof. reflexivity. Qed.

Lemma bv_eqb_sym : forall {n} (a b : bv n), bv_eqb a b = bv_eqb b a.
Proof. intros n a b. unfold bv_eqb. apply Z.eqb_sym. Qed.
