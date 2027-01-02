(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/zspec/zmodel/InflateInvFastA.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.zspec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms InflateGarbBase InflateGarbFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.zspec.zmodel Require Import InflateInv InflateInvRun.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_InflateInvFastA () := KReplay.lz_vm "##`pI:9OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit5zspec6zmodel;InflateFast3ffs00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s]+7Numbers7BinNums1Z01C!t~w5f_len!tc>t!sB<3pow!u$@2!sD=8positive!sKI3C;!urj?!ur&InvFastA5Loops6cps_ok!ua<6to_na!v%>div!u>G1!y/29Datatypes3nat!y3>6moduloI!w5?!sd==mod_pos_boundK!z[72eq!tl4!s@,0C4!t%&9micromega;ZifyClasses7rew_iff!u6=of!v_Amax!t2B5mkrelC!tq77iff_sym!t,34Znat5Nat2Z7inj!tp$!t3Dapp!sK68ZifyInst@!u@%_!y$%_eq!tC>9is_nonneg!uo<8max_spec!wB9or!wB89SatDivModCZ_mod!t4&!t;'!sWBdiv!sW2!tl;>pow!yO$!sN%!tr84True!z;>:pow!t6C7div_mod!xL83no!yO>add!yl>ul!{{Aneg!{{%!sM+5!x]%PreOmega1Z;div_0_r_ext!sL>mod!sL'K!~C;4list01I!wf5:ZM!zM,!tv$Proof!#9@3!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'!zf7!su%5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op205K!uOA1!sF<6option02!uQF5!t[I3!uME2!wn<8B!t<&C!z_@CZ!sT$Checker_sou!xK?bool00K!sFA1!t@A=!t@0C!{;<4fin!#3J88eq_ind_r!|>@!yzG7!wOI!#<:85Fals!#6'5!#9&$Z2Nat2id!#5}@pos!#:cA;!#<|%_rev!v+23Nat3add!s=7mul!wm<3nat!#C1-!sE71!teB6mkapp2!#6B+!uS$8PeanoNa!ti,!#=[A!sI/!si7!#8B5!si3!#8e><eq_decidab!#H_-!#6|7!}o7!#7p:2!yND5Psatz06!sOK5!sOK7!sOK!trL4!#3m=3Pol!#5K-!#F$53!vVN1!}h@3!}hF6!sJF!#66E!sIF5!#H%73and!#N|m!#L0&GarbFast<copy_while3G!t4|:!t4$tailG!#Q>w;!u<-!#OS~ops?!vO/_ok!xFE7!{4>N02!t~~oops9!#QS$_le!#9J2Peano2l!#9G;Nat2Z6inj_le!w|x8fset_len!z6t!uy'3cpn!v~~oops=!{A,_ok!u@|=f_len_!vO'!uJ~ops>!yJ&!t<~!t<-<!t<'hift!#B^76!#B^$!ul~!ul%!~8,_eq".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.


Fixpoint cpn (x : ffx) (n : nat) (f : ffs) : ffs :=
  match n with O => f | S n' => cpn x n' (cp1 x f) end.

Definition from_add (fr : fromptr) (n : Z) : fromptr :=
  match fr with FWin j => FWin (j + n) | FOut j => FOut (j + n) end.

Lemma from_add_0 : forall fr, from_add fr 0 = fr.
Proof. intros [j|j]; cbn; rewrite Z.add_0_r; reflexivity. Qed.
Lemma from_succ_add : forall fr n, from_add (from_succ fr) n = from_add fr (n + 1).
Proof. intros [j|j] n; cbn; f_equal; lia. Qed.

Lemma cpn_add : forall x m n f, cpn x (m + n) f = cpn x n (cpn x m f).
Proof. induction m as [|m IH]; intros n f; cbn; [reflexivity | apply IH]. Qed.


Lemma cpn_fields : forall x n f,
  f_in (cpn x n f) = f_in f /\ f_hold (cpn x n f) = f_hold f /\ f_bits (cpn x n f) = f_bits f
  /\ f_len (cpn x n f) = f_len f /\ f_dist (cpn x n f) = f_dist f /\ f_op (cpn x n f) = f_op f
  /\ f_out (cpn x n f) = f_out f + Z.of_nat n /\ f_from (cpn x n f) = from_add (f_from f) (Z.of_nat n)
  /\ arr_len (f_ob (cpn x n f)) = arr_len (f_ob f).
Proof.
  intros x. induction n as [|n IH]; intros f.
  - cbn [cpn]. rewrite from_add_0. repeat split; try reflexivity. lia.
  - cbn [cpn]. destruct (IH (cp1 x f)) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9).
    rewrite A1, A2, A3, A4, A5, A6, A7, A8, A9. destruct f as [i o h b l d op fr ob]. unfold cp1. cbn.
    rewrite from_succ_add, arr_len_set. repeat split; try reflexivity; try lia. f_equal. lia.
Qed.

Lemma cp1_set_op : forall x f v, cp1 x (fset_op f v) = fset_op (cp1 x f) v.
Proof. intros x [] v; reflexivity. Qed.
Lemma cp1_set_len : forall x f v, cp1 x (fset_len f v) = fset_len (cp1 x f) v.
Proof. intros x [] v; reflexivity. Qed.
Lemma cpn_set_op : forall x n f v, cpn x n (fset_op f v) = fset_op (cpn x n f) v.
Proof. induction n as [|n IH]; intros f v; cbn; [reflexivity|]. rewrite cp1_set_op. apply IH. Qed.
Lemma cpn_set_len : forall x n f v, cpn x n (fset_len f v) = fset_len (cpn x n f) v.
Proof. induction n as [|n IH]; intros f v; cbn; [reflexivity|]. rewrite cp1_set_len. apply IH. Qed.
Lemma fset_op_op : forall f a b, fset_op (fset_op f a) b = fset_op f b.
Proof. intros [] a b; reflexivity. Qed.
Lemma fset_len_len : forall f a b, fset_len (fset_len f a) b = fset_len f b.
Proof. intros [] a b; reflexivity. Qed.
Lemma fset_len_same : forall f, fset_len f (f_len f) = f.
Proof. intros []; reflexivity. Qed.
Lemma f_op_set_op : forall f v, f_op (fset_op f v) = v.  Proof. intros [] v; reflexivity. Qed.
Lemma f_len_set_len : forall f v, f_len (fset_len f v) = v.  Proof. intros [] v; reflexivity. Qed.
Lemma f_len_set_op : forall f v, f_len (fset_op f v) = f_len f.  Proof. intros [] v; reflexivity. Qed.
Lemma f_len_cp1 : forall x f, f_len (cp1 x f) = f_len f.  Proof. intros x []; reflexivity. Qed.


Section Loops.
  Variable x : ffx.

  Lemma copy_op_eqN : forall n f, f_op f = Z.of_nat (S n) -> f_op f < 2 ^ 32 ->
    loopZ (f_op f) (copy_op_step x) f = fset_op (cpn x (S n) f) 0.
  Proof.
    induction n as [|n IH]; intros f Hop Hlt.
    - rewrite loopZ_step by lia. unfold copy_op_step at 1. rewrite f_op_set_op.
      assert (Eop : f_op (cp1 x f) = f_op f) by (destruct f; reflexivity). rewrite Eop, Hop.
      change (wrap32 (Z.of_nat 1 - 1)) with 0. cbn. reflexivity.
    - rewrite loopZ_step by lia. unfold copy_op_step at 1. rewrite f_op_set_op.
      assert (Eop : f_op (cp1 x f) = f_op f) by (destruct f; reflexivity).
      rewrite Eop, Hop. rewrite (wrap32_id (Z.of_nat (S (S n)) - 1)) by lia.
      replace (Z.of_nat (S (S n)) - 1 =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb].
      replace (Z.of_nat (S (S n)) - 1) with (Z.of_nat (S n)) by lia.
      specialize (IH (fset_op (cp1 x f) (Z.of_nat (S n)))). rewrite f_op_set_op in IH.
      rewrite (IH eq_refl ltac:(lia)). rewrite cpn_set_op, fset_op_op. reflexivity.
  Qed.

  Lemma copy_op_eq : forall f, 1 <= f_op f < 2 ^ 32 -> copy_op x f = fset_op (cpn x (Z.to_nat (f_op f)) f) 0.
  Proof.
    intros f H. change (copy_op x f) with (loopZ (f_op f) (copy_op_step x) f).
    destruct (Z.to_nat (f_op f)) as [|n] eqn:E; [lia|].
    apply copy_op_eqN; lia.
  Qed.

  Lemma copy_while3_eqN : forall q f fuel r, 0 <= r <= 2 -> f_len f = 3 * Z.of_nat q + r -> f_len f < 2 ^ 32 -> Z.of_nat q <= fuel ->
    loopZ fuel (copy_while3_step x) f = fset_len (cpn x (3 * q) f) r.
  Proof.
    induction q as [|q IH]; intros f fuel r Hr Hl Hlt Hf.
    - cbn [cpn Nat.mul]. destruct (Z_le_gt_dec fuel 0).
      + rewrite loopZ_le0 by lia. rewrite <- (fset_len_same f) at 1. f_equal. lia.
      + rewrite loopZ_step by lia. unfold copy_while3_step at 1. replace (2 <? f_len f) with false by (symmetry; apply Z.ltb_ge; lia).
        rewrite <- (fset_len_same f) at 1. f_equal. lia.
    - rewrite loopZ_step by lia. unfold copy_while3_step at 1. replace (2 <? f_len f) with true by (symmetry; apply Z.ltb_lt; lia).
      rewrite !f_len_cp1. rewrite (wrap32_id (f_len f - 3)) by lia.
      specialize (IH (fset_len (cp1 x (cp1 x (cp1 x f))) (f_len f - 3)) (fuel - 1) r Hr).
      rewrite f_len_set_len in IH. rewrite (IH ltac:(lia) ltac:(lia) ltac:(lia)).
      rewrite cpn_set_len, fset_len_len. replace (3 * S q)%nat with (3 + 3 * q)%nat by lia. rewrite (cpn_add x 3). reflexivity.
  Qed.

  Lemma copy_while3_eq : forall f q r, 0 <= r <= 2 -> f_len f = 3 * Z.of_nat q + r -> f_len f < 2 ^ 32 ->
    copy_while3 x f = fset_len (cpn x (3 * q) f) r.
  Proof. intros f q r Hr Hl Hlt. change (copy_while3 x f) with (loopZ (f_len f) (copy_while3_step x) f). apply copy_while3_eqN; lia. Qed.

  Lemma copy_do3_eqN : forall q f fuel r, 0 <= r <= 2 -> f_len f = 3 * Z.of_nat (S q) + r -> f_len f < 2 ^ 32 -> Z.of_nat (S q) <= fuel ->
    loopZ fuel (copy_do3_step x) f = fset_len (cpn x (3 * S q) f) r.
  Proof.
    induction q as [|q IH]; intros f fuel r Hr Hl Hlt Hf.
    - rewrite loopZ_step by lia. unfold copy_do3_step at 1. rewrite !f_len_cp1, f_len_set_len. rewrite (wrap32_id (f_len f - 3)) by lia.
      replace (2 <? f_len f - 3) with false by (symmetry; apply Z.ltb_ge; lia).
      change (cp1 x (cp1 x (cp1 x f))) with (cpn x 3 f). cbn [Nat.mul Nat.add]. f_equal. lia.
    - rewrite loopZ_step by lia. unfold copy_do3_step at 1. rewrite !f_len_cp1, f_len_set_len. rewrite (wrap32_id (f_len f - 3)) by lia.
      replace (2 <? f_len f - 3) with true by (symmetry; apply Z.ltb_lt; lia).
      specialize (IH (fset_len (cp1 x (cp1 x (cp1 x f))) (f_len f - 3)) (fuel - 1) r Hr).
      rewrite f_len_set_len in IH. rewrite (IH ltac:(lia) ltac:(lia) ltac:(lia)).
      rewrite cpn_set_len, fset_len_len. replace (3 * S (S q))%nat with (3 + 3 * S q)%nat by lia. rewrite (cpn_add x 3). reflexivity.
  Qed.

  Lemma copy_do3_eq : forall f q r, 0 <= r <= 2 -> f_len f = 3 * Z.of_nat (S q) + r -> f_len f < 2 ^ 32 ->
    copy_do3 x f = fset_len (cpn x (3 * S q) f) r.
  Proof. intros f q r Hr Hl Hlt. change (copy_do3 x f) with (loopZ (f_len f + 1) (copy_do3_step x) f). apply copy_do3_eqN; lia. Qed.

  Lemma copy_tail_eq : forall f r, 0 <= r <= 2 -> f_len f = r -> copy_tail x f = cpn x (Z.to_nat r) f.
  Proof.
    intros f r Hr Hl. unfold copy_tail. rewrite f_len_cp1, Hl.
    assert (E : r = 0 \/ r = 1 \/ r = 2) by lia. destruct E as [-> | [-> | ->]]; reflexivity.
  Qed.

  Lemma copy_w3_tail : forall f, 0 <= f_len f < 2 ^ 32 ->
    copy_tail x (copy_while3 x f) = fset_len (cpn x (Z.to_nat (f_len f)) f) (f_len f mod 3).
  Proof.
    intros f Hl.
    set (q := Z.to_nat (f_len f / 3)). set (r := f_len f mod 3).
    assert (Hr : 0 <= r <= 2) by (subst r; pose proof (Z.mod_pos_bound (f_len f) 3); lia).
    assert (Hq : f_len f = 3 * Z.of_nat q + r) by (subst q r; rewrite Z2Nat.id by (apply Z.div_pos; lia); apply Z.div_mod; lia).
    rewrite (copy_while3_eq f q r Hr Hq ltac:(lia)).
    rewrite (copy_tail_eq _ r Hr) by apply f_len_set_len.
    rewrite cpn_set_len. rewrite <- cpn_add. f_equal. f_equal. lia.
  Qed.

  Lemma copy_d3_tail : forall f, 3 <= f_len f < 2 ^ 32 ->
    copy_tail x (copy_do3 x f) = fset_len (cpn x (Z.to_nat (f_len f)) f) (f_len f mod 3).
  Proof.
    intros f Hl.
    set (q := Z.to_nat (f_len f / 3 - 1)). set (r := f_len f mod 3).
    assert (Hr : 0 <= r <= 2) by (subst r; pose proof (Z.mod_pos_bound (f_len f) 3); lia).
    assert (Hq : f_len f = 3 * Z.of_nat (S q) + r).
    { subst q r. pose proof (Z.div_mod (f_len f) 3 ltac:(lia)). pose proof (Z.div_le_lower_bound (f_len f) 3 1 ltac:(lia) ltac:(lia)).
      rewrite Nat2Z.inj_succ, Z2Nat.id by lia. lia. }
    rewrite (copy_do3_eq f q r Hr Hq ltac:(lia)).
    rewrite (copy_tail_eq _ r Hr) by apply f_len_set_len.
    rewrite cpn_set_len. rewrite <- cpn_add. f_equal. f_equal. lia.
  Qed.

  Variable ON : Z.

  Definition cps_ok (f : ffs) (n : nat) : Prop := forall k, (k < n)%nat -> cp1_ok ON (cpn x k f) = true.

  Lemma cps_ok_intro : forall f n, 0 <= f_out f -> f_out f + Z.of_nat n <= ON ->
    match f_from f with FWin _ => True | FOut i => 0 <= i < f_out f end -> cps_ok f n.
  Proof.
    intros f n H0 Hn Hfr k Hk. unfold cp1_ok.
    destruct (cpn_fields x k f) as (_ & _ & _ & _ & _ & _ & Eo & Efr & _). rewrite Eo, Efr.
    apply andb_true_intro; split.
    - apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia.
    - destruct (f_from f) as [j|j]; cbn [from_add]; [reflexivity|].
      apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia.
  Qed.

  Lemma cps_ok_le : forall f n m, (m <= n)%nat -> cps_ok f n -> cps_ok f m.
  Proof. intros f n m H C k Hk. apply C. lia. Qed.
  Lemma cps_ok_shift : forall f n m, cps_ok f (m + n) -> cps_ok (cpn x m f) n.
  Proof. intros f n m C k Hk. rewrite <- cpn_add. apply C. lia. Qed.
  Lemma cps_ok_set_op : forall f n v, cps_ok f n -> cps_ok (fset_op f v) n.
  Proof. intros f n v C k Hk. rewrite cpn_set_op. specialize (C k Hk). destruct (cpn x k f); exact C. Qed.
  Lemma cps_ok_set_len : forall f n v, cps_ok f n -> cps_ok (fset_len f v) n.
  Proof. intros f n v C k Hk. rewrite cpn_set_len. specialize (C k Hk). destruct (cpn x k f); exact C. Qed.

  Lemma cps_ok_at : forall f n k, cps_ok f n -> (k < n)%nat -> cp1_ok ON (cpn x k f) = true.
  Proof. intros f n k C Hk. apply C. exact Hk. Qed.
  Ltac cps k C := let H := fresh in pose proof (cps_ok_at _ _ k C ltac:(cbn; lia)) as H; cbn [cpn] in H; rewrite H; clear H.

  Lemma copy_opG_okN : forall n f, f_op f = Z.of_nat (S n) -> f_op f < 2 ^ 32 -> cps_ok f (S n) ->
    loop_okN (S n) (copy_op_step x) (cp1_ok ON) f = true.
  Proof.
    induction n as [|n IH]; intros f Hop Hlt C.
    - cbn [loop_okN]. cps 0%nat C. cbn [andb]. unfold copy_op_step. destruct (negb _); reflexivity.
    - cbn [loop_okN]. cps 0%nat C. cbn [andb]. unfold copy_op_step at 1. rewrite f_op_set_op.
      assert (Eop : f_op (cp1 x f) = f_op f) by (destruct f; reflexivity).
      rewrite Eop, Hop. rewrite (wrap32_id (Z.of_nat (S (S n)) - 1)) by lia.
      replace (Z.of_nat (S (S n)) - 1 =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb].
      apply IH; [rewrite f_op_set_op; lia | rewrite f_op_set_op; lia |].
      apply cps_ok_set_op. apply (cps_ok_shift f (S n) 1). exact C.
  Qed.

  Lemma copy_opG_ok : forall f, 1 <= f_op f < 2 ^ 32 -> cps_ok f (Z.to_nat (f_op f)) -> copy_opG x ON f = true.
  Proof.
    intros f H C. unfold copy_opG, loopZ_ok.
    destruct (Z.to_nat (f_op f)) as [|n] eqn:E; [lia|]. apply copy_opG_okN; [lia | lia | exact C].
  Qed.

  Lemma ok3_of : forall f, cps_ok f 3 -> ok3 x ON f = true.
  Proof.
    intros f C. unfold ok3. cps 0%nat C. cps 1%nat C. cps 2%nat C. reflexivity.
  Qed.

  Lemma copy_while3G_okN : forall q f fuel r, 0 <= r <= 2 -> f_len f = 3 * Z.of_nat q + r -> f_len f < 2 ^ 32 ->
    cps_ok f (3 * q) ->
    loop_okN fuel (copy_while3_step x) (fun f => if 2 <? f_len f then ok3 x ON f else true) f = true.
  Proof.
    induction q as [|q IH]; intros f fuel r Hr Hl Hlt C.
    - destruct fuel as [|fuel]; [reflexivity|]. cbn [loop_okN].
      replace (2 <? f_len f) with false by (symmetry; apply Z.ltb_ge; lia). cbn [andb].
      unfold copy_while3_step. replace (2 <? f_len f) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
    - destruct fuel as [|fuel]; [reflexivity|]. cbn [loop_okN].
      replace (2 <? f_len f) with true by (symmetry; apply Z.ltb_lt; lia).
      rewrite (ok3_of f) by (apply (cps_ok_le f (3 * S q)); [lia | exact C]). cbn [andb].
      unfold copy_while3_step at 1. replace (2 <? f_len f) with true by (symmetry; apply Z.ltb_lt; lia).
      rewrite !f_len_cp1. rewrite (wrap32_id (f_len f - 3)) by lia.
      apply (IH _ fuel r Hr); [rewrite f_len_set_len; lia | rewrite f_len_set_len; lia |].
      apply cps_ok_set_len. change (cp1 x (cp1 x (cp1 x f))) with (cpn x 3 f). apply cps_ok_shift.
      replace (3 + 3 * q)%nat with (3 * S q)%nat by lia. exact C.
  Qed.

  Lemma copy_while3G_ok : forall f q r, 0 <= r <= 2 -> f_len f = 3 * Z.of_nat q + r -> f_len f < 2 ^ 32 ->
    cps_ok f (3 * q) -> copy_while3G x ON f = true.
  Proof. intros f q r Hr Hl Hlt C. unfold copy_while3G, loopZ_ok. apply (copy_while3G_okN q f _ r); assumption. Qed.

  Lemma copy_do3G_okN : forall q f fuel r, 0 <= r <= 2 -> f_len f = 3 * Z.of_nat (S q) + r -> f_len f < 2 ^ 32 ->
    cps_ok f (3 * S q) ->
    loop_okN fuel (copy_do3_step x) (ok3 x ON) f = true.
  Proof.
    induction q as [|q IH]; intros f fuel r Hr Hl Hlt C.
    - destruct fuel as [|fuel]; [reflexivity|]. cbn [loop_okN]. rewrite (ok3_of f C). cbn [andb].
      unfold copy_do3_step. rewrite !f_len_cp1, f_len_set_len. rewrite (wrap32_id (f_len f - 3)) by lia.
      replace (2 <? f_len f - 3) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
    - destruct fuel as [|fuel]; [reflexivity|]. cbn [loop_okN].
      rewrite (ok3_of f) by (apply (cps_ok_le f (3 * S (S q))); [lia | exact C]). cbn [andb].
      unfold copy_do3_step at 1. rewrite !f_len_cp1, f_len_set_len. rewrite (wrap32_id (f_len f - 3)) by lia.
      replace (2 <? f_len f - 3) with true by (symmetry; apply Z.ltb_lt; lia).
      apply (IH _ fuel r Hr); [rewrite f_len_set_len; lia | rewrite f_len_set_len; lia |].
      apply cps_ok_set_len. change (cp1 x (cp1 x (cp1 x f))) with (cpn x 3 f). apply cps_ok_shift.
      replace (3 + 3 * S q)%nat with (3 * S (S q))%nat by lia. exact C.
  Qed.

  Lemma copy_do3G_ok : forall f q r, 0 <= r <= 2 -> f_len f = 3 * Z.of_nat (S q) + r -> f_len f < 2 ^ 32 ->
    cps_ok f (3 * S q) -> copy_do3G x ON f = true.
  Proof. intros f q r Hr Hl Hlt C. unfold copy_do3G, loopZ_ok. apply (copy_do3G_okN q f _ r); assumption. Qed.

  Lemma copy_tailG_ok : forall f r, 0 <= r <= 2 -> f_len f = r -> cps_ok f (Z.to_nat r) -> copy_tailG x ON f = true.
  Proof.
    intros f r Hr Hl C. unfold copy_tailG. rewrite f_len_cp1, Hl.
    assert (E : r = 0 \/ r = 1 \/ r = 2) by lia. destruct E as [-> | [-> | ->]]; cbn [Z.eqb Z.ltb negb Pos.eqb Z.compare Pos.compare].
    - reflexivity.
    - cps 0%nat C. reflexivity.
    - cps 0%nat C. cps 1%nat C. reflexivity.
  Qed.

  Lemma copy_w3_tailG : forall f, 0 <= f_len f < 2 ^ 32 -> cps_ok f (Z.to_nat (f_len f)) ->
    copy_while3G x ON f = true /\ copy_tailG x ON (copy_while3 x f) = true.
  Proof.
    ltac2:(KReplay.run1z (kr_t_InflateInvFastA ()) [] "#%;,p%1p%2p%3p%4p%5p'2g0000S10g001KS11g001fS12g002BS13g002`S14f0O1O2g004;S15Q!s7%g004Wg0054S16g005RS17g0067S18O1O1S19Q16Q17!s%1!sB&:O1S1;!s2%<O1S1=O2S1>O2!t7$6\S1?f1g008BS1@Q14f1O1O1O2Q1@g008bS1AQ14f2O1Q!tM$9?S1B!t++CO2!tp$9dS1Dg00:CS1EQ14f3O1Q1C!t2$:cS1Fg00;AS1GQ14f4!sB&Q15Q13!s1$S1HQ11Q12!s7$!sh$5!sL&S1I!sQ&I!s6$O2pB1000g00;hS1JQ1DQ1@Q!tu%!s[,KO1S1L!tO$<BS1MQ1Df2Q1LO3S1NeQ1Ng00<\S1OQ!sB%3!sk,6!sk+PO1S1QO3!sJ$Fg00=CS1Rf3!uj$=cS1S!t~$PO2O3S1Tg00>@S1U!ta$F!t#%O1Q1R!sf%O1!s?$Dg00>e!s9%Q1Rf1!sI$!xj$!t7%Df1f0O3g00?B!s1$2O3i201ypB0120i211x!s1$1S1Vf3Q!t`%Q1J!sw&3!x-%Q!s5$SQ13f0O2!sW'WQ1P!u5$?eS1X!sI$!t{%F!uw$Ff0!sP%!u+$Wg00@JS1YQ1P!s%$!t1%PO2O<O<f0O4Q!ul$A7S1Z!xF%!x0%Rf4!{1&A\S1[!s:$!vz$8!vz+\!sE$B>S1]!xi$!xz%\O2!v8'S!s7'S1^Q1\O3O2!y:'\Q13!sO,^Q13O3O2O2!s['!t9$9!t9+_O2S1`!x0%BXS1aQ14f:!zD+!u%%!s8$!s5,!s_$b!zP0<!sX&!z@'!zF+CIS1cQ14f;!sz4;!sz%!so+!th$=!th+d!sr4D:Q19Q!}\%e!v4'9!sy,=!|F,>!sc1S1f!sK'9O2S1gg00DbS1hg00E>!s|%f1O3pB0000i222Ha!xZ$2S1iQ1gQ1h!sf'!t$/!sF$jg00EbS1kQ14f>!~:,FCS1l!wN'C!wN$S1mO1S1n!s<'4f?!z-$F\S1og00G9S1p!sS$A!sC&!v&&qO2!w/&!s:'O2O3!tV%Q!#3@$!s?'Q!#354@!sn+r!v@&r!#352GVS1s!sR/!sM$!u+$2S1t!zD'C!sx&A!sx+u!wE&u!sQ$!sx-H=S1v!sR/Q1m!un'!uT$B!s>+3!uA'g00HcS1w!sE1!s]+!tI$C!s>+!s2$!u|,A!sD/S1x!sY,D!s;+y!s;$!v<+4fE!zB%5!s2&!xM$!sG+f1O2S1zQ12f1!yO$O2S1{fD!se,G!se-H!se&f=!#4e$!{>&f6O2S1|!zF'}f?!#9#$}!}&%IIS1~g00IiS2!#:p$JUS21Q!s3&K5S22Q1F!tY$23g00KSS24Q1F!sE$L1S25g00LUS26!s;'M@S27g00M_S28Q28g00N?S29Q25Q!sL&Q27Q!sB$Q29g00N_S2:!sB:OCS2;!tz%OnS2<!v`$3O2S2=g00PQS2>Q!s<&CO2S2?O4g00Q8S2@O7S2Ag00QXS2BQ28!tl$R:S2C!t:7Q!tQ9Q!tL$Q!t<$R^S2Dg00SES2E!tA$8O2S2FO4Q!t<%G!skBFQ2>Q2?!sV&O7O8Q!th&Q!tc;!syFD!uw'9O2S2H!t+-g00Sh!sd,!sF$Ig00TJS2Jf0f2Q1Jg00U<S2Kg00U\S2LO2S2MQ1MQ!s9$V<f0f2O2Q2LO3dg00Vh!wH%f1O3S2NO4S2Oi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB01!tj$!#3:&zQ15f!#7o0Q1{!#5E,6f0f7fGO2i277__arith!sz$7i286__sat4!s6$8i29!s6%3!s6$9i2:2H7!t@$:i2;2H6!s2$;!#=[$n20010!s#$12!s/&i2<1r!sc$<i2=2q0!s2$=i2>2H5!s2$>i2?2H!t?%?i2@2H!t;%@i2A2H2!s2$Ai2B2H1!s2$Bi2C!tc%!s6%Ci2D!s6%!sR%D!ty%!u7'E2z!tB%Ei2F2H!s2%Fi2G4cst!th%Gi2H6heq_!tl&Hi2I5!s6$!s5$Ii2J1H!s1$J!#3\+0O2S2PQ12f0!#3\%g00WGS2!#?|$K!s+$!#8o&6O1Q1oQ1pQ1Cf0!#8U'!#Bf'2R!#A9$K1z!vo$KQ!#:#$!#Ct$Q!#=f$!#D%'2S!#4j+5!#<m1!s~$7!sP+T!#<012UQ1eQ1fQ1iQ1j!t4&!#@A'2VQ!#:u-9!u+-Q1_!u,+!#?^&!#:\+S2W!#:_%!#?z'2X!#:b5!#?y&S2Y!#6p$2Y!zf0S2ZQ!#:`$!sP,[Q!#:X4!#?m&S2\!#:X$2\!#:X/S2]Q!#:V$!sP,^!#:Y2!#@|&!#:Y,S2_Q!#:W$!sC'S2`!#:Z2!#@k&!s2&!sb,aQ1d!sM,!#?'&S2bQ!#:N1?O1O2S2c!#9j%?O!#9j$S2dQ1nf>!sO,A!sO%!#A]$!#<<%!sO$f!#:>25!uq,gQ1~Q20O1Q!#9x+WeS2h!#4n%!#9n'XCS2i!#7kU?g00XgS2jQ2=!#5}&6S2kQ2IQ2O!|7$!}y%!~3%5Q1mg00YNS2l!tr'mf!|y%7!}i'012>!s+$?!#3R<!sR$<i2L1!}O%L!s+$@!s+$A!s+$B!~<%!}b%i2M!~v%!s_%M!s+$C!t?%O3Q1RQ1L!u~$YkQ1Kg00ZIQ!}&,2SQ!|;22VQ2WQ2XQ2ZQ2[Q2]Q2^Q2_Q2`Q!xi+!xZ+2cQ2d!x7,@!x7%nf>Q2eQ!x,+2g!sU$!wu1Q23!wk'!#>'9Q2G!#;8+GO8!w?;!#8i+2PQ1z!#8Q0Q!#Ac$f3O2!wQ[!wLG!wB5!vyjH!vj6!vg3!{Y1Q2A!za=H!zP]!u}YO4O2O6!#6l+5!#6l/Rf2O1O2f1O2O3!#QM%2RO!#Oy%f2Q2RO3S2oeQ2oQ!#Uz1!#8M&O1S2p!sY&Df4Q2pO3S2qeQ2qg00ZjS2r!sB%!sa$4f!#XA$2sg00[US2tg00[lS2ug00\CS2vQ!s%$g00\bS2w!sS%xO1S2yf5O2S2zQ1@!#Ru$S2{!#VR&!#Qh&!t,%2S2|!u\05!s;%}!#Tv%4O2S2~O2S30O3Q!#Vg?VQ2sQ2|Q!#U:DQ1Y!tN&!s,+!#U=$!tb&O<Q2{Q30g00]AS3!#Wk%!sy-Fg00]gS32!sv$!s%%og00^GS33Q2zQ2}Q!s]:^jS34!s]-pg00_JS35Q2y!uy$!tX%CO2S36f5!v1&!#X9+!v>%37OB!v{&Q2~!uiIf4f4!sn%f4O2O<OBO<Q!#[T'5!s\$\O1S38O3S39!wt'!tN&^O3S3:!wHB!t~,37Q38!tF$\O1!wYK\!s%$!u`%\!#Yh,3:Q1Z!#AS$!#6>$Rf6!#@u$[!#NI%Q!#YI,!s6%!z%,f6O2S3;f6!#YF+f6!#YE-3;!#YE1f7O2!se$!#Ze$4f<!w;%<!t5/!s>+!{=3!sS&=!s2'!#Zd,!#?,%!tI-=!tI+S3>!sj,=!sj%?!tT-!~$$!#?&'3@!uk1Q!s7%!tX-3@O2S3AQ3@!tP-3@!tL0A!#\63q!up&aQ!#V4-2n!#E$2!#Tv&!#D}0Q!#[[$!#Ur'2e!s^-x!sR3!#EN3!#U$&!#EK/EO!#5]-A!s9+!u|$BO!#EZ&!s:'!#Y83!s?'!#ET5F!sn+!#Xi%3C!uK0!#EQ%!sM'!#EN5G!sh+DO2!w#$D!#EN/!#EK%!sM'!#EH2H!s>+!#EH'!#EE%H!sX5!t?$I!t?+!s5'!#Xy1!sG'!sY,J!s8/!#EK,K!#X4,KO!#Xs&MQ1Ff>!#79/IO1O2f@O2O3fJ!sf,M!zb%F!si&N!si&S3G!#Eb&!#Xd+g00_mS3HQ1RfNO1!|o%]!#3i+!s:%3S3IQ1lQ3!t@$S3JeQ3Jp-0p-0Q!#3@%!s%3g00`SS3KQ20g00a3S3Lg00a_S3M!sD%bHS3N!s1%c1!sZ$!v\$Og00cZS3PQ1FQ!#:h&!s%4yO1S3QO1S3RO1S3SO1S3TO1S3UO1S3VO1S3WO1S3XO2S3YO3S3ZQ!tG'dCS3[!s1&lS3\!s1%eMS3]!#mc$2S3^Q!tO%3VO2S3_O3!sd%!s<&2xO2S3`Q!ts,w!s]%aO3S3bO3O3g00ekS3cO2S3dQ!u}$Q!s/cL!tS'N!s+$O!tN,3XO1S3eO2S3fO3S3g!sP'[!s+$!uD+WO2S3hO3Q!ts%Q!tn%i!t/'!s/b!tn+Y!tw4_O3S3j!td1\!s+$]Q!#qz'O2S3k!ty'UO2S3lO3S3m!wB03TO2S3n!sq1!s\'2yO2S3oO3S3p!uy4`O3S3q!s7-!wt$rO3S3sO3!s$'!v2&t!uK't!uT4!u=+!tg+n!tp1RO2S3u!s:'pQ3r!t''S3v!t0+w!t#F!sv%SO2S3x!s:'u!xJ:QO2S3yO3S3z!tI-!v5%wO2S3{!tP%|!tY'}!tY+~!tY4f!s/'lQ3o!v5,40!sP&!s/>!sk,!}%&Q3_Q!w$%!sk&1!sY'!s/a!wj6!vr+!uH5!v^+!v<+aQ!v1&42!ti+3!s^4!w++xO3S44!s='y!s/'r!sl$S45!uW-6!sl4!{x'!sg6qQ!sb%O3S47!si&!u4=uQ42!t8-8!v3'8!sY4hQ!su3!tf+!u]0}!t@3v!tQ9!~&+lO3S49!uG=!sO+oO3!w%&!u$+!s|4m!uX-|!sM,!#P-%!sb'!s${!#Yn,fWS4:!uH$!s+-!#lz$8O2f4!#QY&O4f2!s>&6O2O4f1!sR05O2f3!s2&7O2O4O4S4;!#U|Ag00g5S4<!#[$U!#k]$!$&B%2S4=Q2j!s<';O2S4>!#ks&4?Q!#\294?O6O7!#WN+!#Wp9!s=:A!#lAC!#m~@Q2D!u=-!#8Z,4@!u1&g00gYS4A!sm7f:O6S4B!#mq0!u7Qk!s_,!w1F:O2S4CQ2jg00h=S4D!#>}$h`S4!sG$2?Q4>O3S4FQ4@O3!#_\&!tlD!xl;!vrZ>Q!xh-G!uPHB!wD1HQ2j!sk,O7!tY;!w^:;O6S4I!tGA!t2%!#by'S4J!t7%!vH~!vH8C!tO+K!#t+Dj!sV,!v3=!umAC!{Z$!um'!tAG!#f=+!v?~!v?<!y7,7!y7-L!u6I!sb+!#4P%M!va$L!vabL!vaN!tA%!vaP!svA=!u9$!#yo&!sraL!sr$@!srhC!sr$D!s2$!#4;'=O3S4NQ4L!#4;'!#5FIF!st-NQ4M!#4{,!s$3!#iM@i2N4__x!$7^$Ni2O4__x3!s4$Oi2P4__x4!s4$Pi2Q4__x!s^%Qi2R4__x!#zX$Ri2S4__x!#zr$Si2T4__x8!s4$Ti2U4__p!#|P$Ui2V4__p!t>%V!#Q]@!#RK'f!#RF$4OQ4OQ!#oe&!#WC0f7O2f:!#V@'2!#UW%f6!#y$+:O2S4Pf8!#X;-!#^?,!sE$Q!s]&9f:!#[G%f<!s9'!#[=,!s]-7O2S4!#`]%f4f7!#^n,7!#[},f4!se99!sG+7f9!sb-!t<$2S4S!sD'!se-!sU&<O3S4T!s5&;!s5%U!s5'!um,9O2f<O2O3S4V!uA,oQ4Pf;!v%,!s+V126!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$Vf0Q4SQ15f8!#VV$4Wf9fCf8fOQ14fSO1fGQ1RfPO1fEf1f=f>fDfFfHfJfLfMO!#lh$7i2W2H!$$/$Wi2X!#tS$6!s6$Xi2Y!s6%!$%S$Yi2Z2H!zN%Z!s+$:!$&J>[2r!#nR$[!s+$=!s+$;!s+$>!s+$?!s+$!#nd$!#nR$!$%_%!t<%!tR'\2z!#rs$\!s+$Ai2]2z!$&M$]!s+$!#oB$E!s+$!#oH$G!s+$HO!}Z%Ii2^5heq_!$&@$^!x,$!#m~&6O1O1Q2tQ2uQ2yf!yQ$@!#oV$O3g00iCQ!$/_&i^p,1xp,2ONf7O3Q2L!#mn$!sC$kDS4X!sF+g00lhp,1x!{?%Y!sT&g00nIf7f4f3f2f!#jx&2TO2S4Z!yl&3Q2TO3S4[!#pX%38O2S4\Q39!#jO+6!u3$_O1S4]O3S4!uI%F!#hk%Q1`O3S4_!#jOB6!sV+J!sc,O2S4`Q4]Q1`!#jYJ_!s%$!sj%_O2O<S4a!#j\%4_!u'+!w6&:O1O1S4b!w9,!v@$cQ1@!tM'dO3S4!$HA'!#he&:!sC%f!#aU/7!s;%gQ3;O2S4hO3S4i!#qaB4bQ4f!#qaL:O1!s,+!#qa&!t[$O<S4jQ4dQ4h!#q$7Q!#qZ0Q33Q4cQ4g!sS:!#qP/Q!#qK'36f7!ua&!wo,!un$OBS4k!vV&Q3;!#q@I6f6!#q@%6!u9%lOBO<f3O4Q4iQ1Z!#tB$!#oR&!#@`%m!#oU%8!#6v18O!#oU0!zj$nf8!#7%,8!#ld-4n!#oU29O!#oU0>O1!t21!s;-!y#1!s;$S4o!s2'!#oR/>O!#oR/4o!#n+3!$-x%!tK-AQ!$Ep-4pO2S4q!tY04p!tU2!sK%rQ4p!tM-4p!tI0r!#pu+4s!$Lb/!#nj&O2S4t!s{$aQ!#oF,S4u!#ih+BO!$5r0y!$5c14v!#og%!$EF'4w!sd,C!sd13B!sd3x!#oy5F!sp+y!#o|/GO!#o|3!#m{&O2Q3D!$6I,4z!#op%!#nk'4{!#os5!#n0&S4|O2Q15Q4|!su&!sn'}!#ov%!sP,~!#oy/3EO!#oj$E!#oj/S5!#om&!#n{'51!#op2!#nc+!$6:+52!#os%!sC'S53!#ov2K!s^+!#o7$!sb+4!t#&!sG'S55!s\,L!s;+6!s;$1Q!#o,'MO!#o,%57Q3GfLf;!$5n04!uM,8f=f2O1Q58Q!#o@+5O!#o@45O3S59Q1lQ59!{V+!$1ZT!#GmB>g0108!s4$Hg010[Q1!#yv$!#Q,%5:!#Ha'5:!#Gt%!$EE$2MQ2N!#=@%!$2O915f0!#s%%5f1!$RO2!$2]%SO1!v?%!$/^'W!#?$$!s+$Y!$/X;!#@+_!s+$!#?~%!s+$!#?x;i2_3En!tA%_!s+$!$Bd$I!s+$^S5;g0119f7!#;n%7O1O1S5<!#;k%4O2S5=Q4ZQ4[eQ4[Q4\Q39eQ39Q2rg012bS5>!sR&6O2S5?!sn&9!sn%@!|,%!#<#'!#<Y$5A!#5d+!y4$S5BO2!#<-+5>Q1RQ12g013<Q5?Q5A!#:[S!#?L'4`OBQ5@Q5B!#<jL9O1!s,+!#<j&!tw$O<!$+o$4^Q!#@wM!#@h%WQ1_O1Q!#@414eQ!#>zG1WQ!#@V&Q!#>>$1oQ4gQ1Wf6O1S5CO2!#>MP!#=[+5CQ!#<}74mQ3<Q3>Q!$&t,f:!~L&1Q!#N-&!#<A%:O2S5D!#N9'Q12f:!#:0-5D!#<s2;!~v%4qQ4sQ!#:%$4uQ4vQ4wQ!#8i14yQ4zQ4{Q4}Q4~Q50Q51Q52Q53Q54Q!#5?$!#50-57!z60KO!#}f%fL!#:<+OO!#~L+PO!$WZ0!$WD,!#5?$P!#}Y5!s:%3S5EQ1lQ5E!{1%FeQ5F!#Rz$!#S$A!#lw;hO3S5G!s='!#p7'l!#yV0!sf'!#ze'i!s8=!#{$=e!u,%HO3!t?4Y!t?9!t65!t,'!#n|'!#y5+n!s~+!#o8+!#vh'zQ3p!#mK,3cO2S5I!#p[&!#uO35H!s_'_!#v<-!u[4!#{m'!#xG3!tR9!s/%pQ3q!#o+1!t_%J!t_'1!t84!#~N'h!#w0-!sV<!xC,l!sV6!up+!#u{5!ve,3z!#uo$5KO3S5L!tr&M!sa4lQ5L!u9+N!t1'J!sN4n!v9,!sy%O!td2!sb+!t2-5O!#sU_!#>B'!#qxCQ!#qsWF!#k%/S5P!#qX:5P!#qX~!#qXF!#fl+!#p{~!#p{'!#gL%!#b[$F!#cC-!#pXr!#p'B4@!#onJI!soG!#l7}!#n{B!#r0%!#n{D!#r09<O6Q!#qX~!#qX>M!#lWH!#k_$M!uX[=O6!t/G!#m`s!#kx02FO3S5QQ4H!#kx5!#KHY!#myqL!srh!~B-5QQ4C!#n_Q5QQ2DQ4=!#nT;!#nVB!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$Vi2`4__p!#n~$`i2a4__p!#n~$a!#B-G!#n0'0!#Bu$RQ5R!#n05|!#n%65!#jt%7!#mw3!#mm'8!#mm48!#m-2!#mc':!#mc'f>!s9'!sS<6!sS,@!s9'!#mI3!#m'+6!#m'&Q4TQ4UQ4VQ12!#m%%!#lU1!#m,~!#m,/!s+$`!s+$af0!#^M%UO!#^M&2fQ!s0%4SQ4Wf9fEfCf8fQ!sL&!#mJ$RO1!#mH1KfMfOO!#R&$!#Sd5!y2$!#m&C!sR$!#Sv~!#Sv,!s+$!#So%!#lv&!s+$^f5O5O7Q2QQ10g013^g015<p,1xQ5=!zn%Sf3O2S5TQ10Q1MQ2KQ!#lJ,f0!#l<%i2b1f!uj$bg016YQ5Tf3f2g018FQ!sj%g019mQ5SQ1@f3O1f3g01;[f7!s6&Q5=g01=GQ1DQ5<Q1DQ1?f8f0O2i2c1n!t&$cf5Q2tQ5=!sZ&O2f0O6O4O4O5Q4Yg01=c!#mi,5;O6O6O4i2d2En!uh$di2e2H!$h5$ei2f2H!#oo$!$wC$!$a$%i2g1C!t?$gi2h2Hl!s2$h!uU%o").
Qed.

  Lemma copy_d3_tailG : forall f, 3 <= f_len f < 2 ^ 32 -> cps_ok f (Z.to_nat (f_len f)) ->
    copy_do3G x ON f = true /\ copy_tailG x ON (copy_do3 x f) = true.
  Proof.
    intros f Hl C.
    set (q := Z.to_nat (f_len f / 3 - 1)). set (r := f_len f mod 3).
    assert (Hr : 0 <= r <= 2) by (subst r; pose proof (Z.mod_pos_bound (f_len f) 3); lia).
    assert (Hq : f_len f = 3 * Z.of_nat (S q) + r).
    { subst q r. pose proof (Z.div_mod (f_len f) 3 ltac:(lia)). pose proof (Z.div_le_lower_bound (f_len f) 3 1 ltac:(lia) ltac:(lia)).
      rewrite Nat2Z.inj_succ, Z2Nat.id by lia. lia. }
    assert (En : Z.to_nat (f_len f) = (3 * S q + Z.to_nat r)%nat) by lia.
    split.
    - apply (copy_do3G_ok f q r Hr Hq ltac:(lia)). apply (cps_ok_le f (Z.to_nat (f_len f))); [lia | exact C].
    - rewrite (copy_do3_eq f q r Hr Hq ltac:(lia)). apply (copy_tailG_ok _ r Hr); [apply f_len_set_len|].
      apply cps_ok_set_len. apply cps_ok_shift. rewrite <- En. exact C.
  Qed.
End Loops.


Definition obytes (ON : Z) (ob : arr) : Prop := arr_len ob = ON /\ forall i, 0 <= i < ON -> 0 <= arr_get ob i < 256.

Definition src_ok (x : ffx) (ON : Z) (f : ffs) (n : Z) : Prop :=
  match f_from f with
  | FWin j => 0 <= j /\ j + n <= arr_len (x_window x)
  | FOut j => 0 <= j /\ j + n <= ON
  end.

Lemma cpn_obytes : forall x ON n f,
  (forall i, 0 <= i < arr_len (x_window x) -> 0 <= arr_get (x_window x) i < 256) ->
  obytes ON (f_ob f) -> src_ok x ON f (Z.of_nat n) -> obytes ON (f_ob (cpn x n f)).
Proof.
  intros x ON. induction n as [|n IH]; intros f Hw OB SRC; cbn [cpn]; [exact OB|].
  apply IH; [exact Hw | |].
  - destruct f as [i o h b l d op fr ob]. unfold cp1. destruct fr as [j|j]; cbn; cbn in OB, SRC; destruct OB as [L B];
      (split; [rewrite arr_len_set; exact L|]);
      intros k Hk; rewrite arr_get_set; unfold arr_inb; rewrite L;
      (destruct (Z.eqb_spec o k); cbn [andb]; [| apply B; exact Hk]);
      (destruct ((0 <=? o) && (o <? ON)); [| apply B; exact Hk]); [apply Hw; lia | apply B; lia].
  - destruct f as [i o h b l d op fr ob]. destruct fr as [j|j]; cbn in SRC |- *; lia.
Qed.
