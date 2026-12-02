(*            (shared C5               , rules                ):                           ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* b2 (                ), seat of             ,             a NEW text of the both layer (it has no ASan template): the arithmetic the UBSan trap checks' side goals need, stated ONCE for every walk of the both image (            's ruling F1). It holds no number of any image and Requires no image: the standard library, the instruction set and the stepper's two image-free libraries. *)
(* Where each comes from. negmask_mod64: J6U/If6_1.v l.164-170 = the ASan text J6A/If6a_1.v l.60-66, word for word; its
   twin                   no longer states it and takes it from here. land7_mod8, land1_mod2:             l.173-176,
   word for word. lxor_lt1_eq and the tactic ub_nullkeep: the closer of J6U/If6_1.v l.293-301, with one more case for
   a flag that is the literal 1 (the both inflate_fast keeps "lencode is not null" in frame cell 152 and loads it,
   where the UBSan image keeps it in a register).
   The one large literal below, 2147483648, is 2 ^ 31 as a number (LITERALS: not a shadow address). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymAux.
Local Open Scope Z_scope.

(** the mask `not (sllw -1, e)` as a 64-bit number: 2 ^ e - 1 (lmask, dmask, the second-level index mask) *)
Lemma negmask_mod64 : forall e, 0 <= e < 32 -> Z.lxor (zaluw ALU_SLL (-1) e) (-1) mod 2 ^ 64 = 2 ^ e - 1.
Proof.
  intros e He. rewrite zaluw_sll_m1 by lia. rewrite Z.lxor_m1_r. unfold Z.lnot, Z.pred.
  pose proof (Z.pow_le_mono_r 2 e 31 ltac:(lia) ltac:(lia)). pose proof (Z.pow_pos_nonneg 2 e ltac:(lia) ltac:(lia)).
  change (2 ^ 31) with 2147483648 in *. change (2 ^ 64) with 18446744073709551616 in *.
  Z.to_euclidean_division_equations; lia.
Qed.

(** `and x,y,7; bnez` (an 8-aligned pointer) and `and x,y,1; bnez` (a 2-aligned code entry) *)
Lemma land7_mod8 : forall x, 0 <= x -> Z.land x 7 = x mod 8.
Proof. intros x Hx. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma land1_mod2 : forall x, 0 <= x -> Z.land x 1 = x mod 2.
Proof. intros x Hx. change 1 with (Z.ones 1). rewrite Z.land_ones by lia. reflexivity. Qed.

(** two nonnegative numbers whose xor is below 1 are equal (the test `xor a,b,c; seqz a,a`) *)
Lemma lxor_lt1_eq : forall o k, 0 <= o -> 0 <= k -> Z.lxor o k < 1 -> o = k.
Proof.
  intros o k Ho Hk H. apply Z.lxor_eq.
  assert (0 <= Z.lxor o k) by (apply Z.lxor_nonneg; split; intros _; assumption). lia.
Qed.

Ltac ub_mlia := Z.to_euclidean_division_equations; lia.

(** "pointer arithmetic keeps null-ness": `snez a,p; seqz b,q; xor a,a,b; beqz a,<trap>` leaves the side goal
    Z.lxor (p is not null) (q is null) <> 0, with q the result (or, in the second form, p xor an offset). *)
Ltac ub_nullkeep :=
  lazymatch goal with
  | |- Z.lxor (if 0 <? ?a then 1 else 0) (if ?b <? 1 then 1 else 0) <> 0 =>
      destruct (Z.ltb_spec 0 a); [| exfalso; ub_mlia]; destruct (Z.ltb_spec b 1); [exfalso| discriminate];
      first [ ub_mlia
            | match goal with H0 : Z.lxor ?o ?k < 1 |- _ =>
                let HE := fresh "HE" in
                assert (HE : o = k) by (apply lxor_lt1_eq; [ub_mlia | ub_mlia | exact H0]); clear H0; ub_mlia end ]
  | |- Z.lxor 1 (if ?b <? 1 then 1 else 0) <> 0 =>
      destruct (Z.ltb_spec b 1); [exfalso; ub_mlia | discriminate]
  end.
