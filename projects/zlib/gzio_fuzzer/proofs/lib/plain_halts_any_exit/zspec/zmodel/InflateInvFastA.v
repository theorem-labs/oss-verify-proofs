(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/zspec/zmodel/InflateInvFastA.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.zspec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms InflateGarbBase InflateGarbFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.zspec.zmodel Require Import InflateInv InflateInvRun.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_InflateInvFastA () := KReplay.lz_vm "##a#I:9OSSVerify6Proofs4zlib;gzio_fuzzer3libDplain_halts_any_exit5zspec6zmodel;InflateFast3ffs00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s]+7Numbers7BinNums1Z01C!u#x5f_len!td>t!sB<3pow!u%@2!sD=8positive!sKI3C;!usk?!us&InvFastA5Loops6cps_ok!ub<6to_na!v&>div!u?G1!y129Datatypes3nat!y5>6moduloI!w6?!sd==mod_pos_boundK!z]72eq!tl4!s@,0C4!t%&9micromega;ZifyClasses7rew_iff!u6=of!v_Amax!t2B5mkrelC!tq77iff_sym!t,34Znat5Nat2Z7inj!tp$!t3Dapp!sK68ZifyInst@!u@%_!y$%_eq!tC>9is_nonneg!uo<8max_spec!wB9or!xE>>pow!xE$!t2%!sh84True!sj>:pow!tr'!ul59SatDivModCZ_mod!sP&!sWJdiv!sW2!tT;7div_mod!xL83no!yO>add!yl>ul!{{Aneg!{{%!sM+5!x]%PreOmega1Z;div_0_r_ext!sL>mod!sL'K!~C;4list01I!vV5:ZM!zM,!tv$Proof!#9B3!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'!#3&6!su%5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op205K!uOA1!sF<6option02!uQF5!t[I3!uME2!wn<8B!t<&C!z_@CZ!sT$Checker_sou!xK?bool00K!sFA1!t@A=!t@0C!{;<4fin!#3J88eq_ind_r!|>@!yzG7!wOI!#<:85Fals!#755!#9&$Z2Nat2id!#5}@pos!#:cA;!#<|%_rev!v+23Nat3add!s=7mul!wm<3nat!#C2-!sE71!teB6mkapp2!#6B+!uS$8PeanoNa!ti,!#=[A!sI/!si7!#8B5!si3!#8e><eq_decidab!#Ha-!#6|7!}o7!#7p:2!yND5Psatz06!sOK5!sOK7!sOK!trL4!#3m=3Pol!#5K-!#F$53!vVN1!}h@3!}hF6!sJF!#66E!sIF5!#H%73and!#N~n!#L1&GarbFast<copy_while3G!t5}:!t5$tailG!#QBx;!u>-!#OW~oops?!vR/_ok!xJE7!{8>N02!u#~!u#$9!#QX$_le!#9O2Peano2l!#9L;Nat2Z6inj_le!x#y8fset_len!z;u!u{'3cpn!w%~!w%$=!{G,_ok!uB}=f_len_!vR'!uL~oops>!yO&!t=~!t=/<!t='hift!#Bi76!#Bi$!un~!un&!~@,_eq".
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
    ltac2:(KReplay.run1z (kr_t_InflateInvFastA ()) [] "#%:wp%1p%2p%3p%4p%5p'2g0000S10g001LS11g001gS12g002CS13g002aS14f0O1O2g004=S15Q!s7%g004Yg0056S16g005TS17g0069S18O1O1S19Q16Q17!s%1!sB&:O1S1;!s2%<O1S1=O2S1>O2!t7$6^S1?f1g008ES1@Q14f1O1O1O2Q1@g008eS1AQ14f2O1Q!tM$9BS1B!t++CO2!tp$9gS1Dg00:FS1EQ14f3O1Q1C!t2$:fS1Fg00;DS1GQ14f4!sB&Q15Q13!s1$S1HQ11Q12!s7$!sh$5!sL&S1I!sQ&I!s6$O2pB1000g00;kS1JQ1DQ1@Q!tu%!s[,KO1S1L!tO$<ES1MQ1Df2Q1LO3S1NeQ1Ng00<_S1OQ!sB%3!sk,6!sk+PO1S1QO3!sJ$Fg00=FS1Rf3!uj$=fS1S!t~$PO2O3S1Tg00>CS1U!ta$F!t#%O1Q1R!sf%O1!s?$Dg00>h!s9%Q1Rf1!sI$!xj$!t7%Df1f0O3g00?E!s1$2O3i201ypB0120i211x!s1$1S1Vf3Q!t`%Q1J!sw&3!x-%Q!s5$SQ13f0O2!sW'WQ1P!u5$?hS1X!sI$!t{%F!uw$Ff0!sP%!u+$Wg00@MS1YQ1P!s%$!t1%PO2O<O<f0O4Q!ul$A:S1Z!xF%!x0%Rf4!{1&A_S1[!s:$!vz$8!vz+\!sE$BAS1]!xi$!xz%\O2!v8'S!s7'S1^Q1\O3O2!y:'\Q13!sO,^Q13O3O2O2!s['!t9$9!t9+_O2S1`!x0%B[Q19Q!{l%a!tD'9O2!u0'=!zV,>!z%'!s+%S1b!sK'9O2S1cg00CCS1dg00C_!s|%f1O3pB0000i222Ha!vj$2S1eQ1cQ1d!sf'!t$/!sF$fg00DCS1gQ14f<!|-+!sT%!s8$!s5,!uI$h!|:0>!ua+i!u&1g00E4S1jQ14f=!s}4=!s}%!sr+!vU$?!sr+k!sr5eS1l!t?/g00FFS1m!wQ'C!wQ$S1nO1S1o!s<'!s{$g00F_S1pg00G<S1q!sS$kO2!u9&!tE'O2O3!t>%Q!#34$!s?'Q!#3%4@!ty+r!w|&r!#3%2GYS1s!sR/!sM$!tu$2S1t!z8'C!sx&A!sx+u!vG&u!sQ$!sx-H@S1v!sR/Q1n!u_'!v_$B!s>+3!uA'g00HfS1w!sE1!s]+!tI$C!s>+!s2$!u|,A!sD1!sV'D!ty+x!s;$!v9+4fEO1O2S1y!uQ$!s5$!z1$!sJ+f!sE$zQ12f1!{3$O2S1{fD!sh,G!y0%!se$H!se&f;!#4Y$!yE&f6O2S1|!|&'}f=!#8s$}!|v%ILS1~g00IlS2!#:d$JXS21Q!s3&K8S22Q1F!tY$23g00KVS24Q1F!sE$L4S25g00LXS26!s;'MCS27g00MbS28Q28g00NBS29Q25Q!sL&Q27Q!sB$Q29g00NbS2:!sB:OFS2;!tz%P1S2<!vc$3O2S2=g00PTS2>Q!s<&CO2S2?O4g00Q;S2@O7S2Ag00Q[S2BQ28!tl$R=S2C!t:7Q!tQ9Q!tL$Q!t<$RaS2Dg00SHS2E!tA$8O2S2FO4Q!t<%G!skBFQ2>Q2?!sV&O7O8Q!th&Q!tc;!syFD!uw'9O2S2H!t+-g00Sk!sd,!sF$Ig00TMS2Jf0f2Q1Jg00U?S2Kg00U_S2LO2S2MQ1MQ!s9$V?f0f2O2Q2LO3dg00Vk!wH%f1O3S2NO4S2Oi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB01!tj$!#3:&zQ15f1!~z0Q1{!#7%,6f0f7fGO2i277__arith!sz$7i286__sat2!s6$8i29!s6%1!s6$9i2:2H7!t@$:i2;2H6!s2$;!#=O$n20010!s#$12!s/&i2<1r!sc$<i2=2q0!s2$=i2>2H5!s2$>i2?2H4!s2$?i2@2H3!s2$@i2A2H!tW%Ai2B2H!tS%B!tY%!to'C!to%!sZ%Ci2D!s6%!sv%Di2E2z!tB%Ei2F2H!s2%Fi2G4cst!th%Gi2H6heq_!tl&Hi2I5!s6$!s5$Ii2J1H!s1$J!#3\+0O2S2PQ12f0!#3\%g00WJS2!#?p$K!s+$!#8`&6O1Q1pQ1qQ1Cf0!#8U'!#BZ'2R!#A,$K1z!vo$KQ!#9p$!#Ch$Q1aQ1bQ1eQ1fQ!#;|$7!s`+S!#4v+7!#;$1!t2$!#>W'2T!#=x12U!t4&!#@5'2VQ!#:f-9!u+-Q1_O2Q2T!#:P+S2W!#:S%!t1,X!#:V5:!sD+Y!#6d$2Y!zZ0S2ZQ!#:T$!sP,[Q!#:L4;!sD+\!#:L$2\!#:L/S2]Q!#:J$!sP,^!#:M2!#?T+!#:M'S2_Q!#:K$!sC'S2`!#:N2!#?5+!#?/$!sb+a!t#&!sG'S2b!s\$iQ!#:E1?O1O2S2c!#9^%?O!#9^$S2dQ1of>!sO,A!sO%e!sO&B!sO+f!#:225!uq,gQ1~Q20O1Q!#9l+WhS2h!#4b%!#9b'XFS2i!#7_U?g00XjS2jQ2=!#5q&6S2kQ2IQ2O!|'$!}9%!}/%5Q1ng00YQS2l!tr'mf!|m%7i2L!}[%!s6%L!{Y$>!s+$?!#3P<!sR$<i2M1!}M%M!s+$@!s+$A!s+$!~x%F!}`%!t%'!#32+O3Q1RQ1L!u~$YnQ1Kg00ZLQ!|v92SQ2UQ2VQ2WQ2XQ2ZQ2[Q2]Q2^Q2_Q2`Q2aQ!xZ22cQ2!#Ft'4f@O1O2f>Q2eQ!x&+2g!sR$!wr1Q23!wh'!#=t9Q2G!#;%+GO8!w<;!#8Z+2PQ1z!#8B0Q!#AT$f3O!#6S$7!wDU!w?Y!vvjH!vj6!vg3!{V1Q2A!z^=H!zM'!u}~!u}0O4O2O6!#6]+5!#6]/Rf2!yF$1O2O3!#Q2%2RO!#O^%f2Q2RO3S2neQ2nQ!#U_1!#8\&O1S2o!sY&Df4Q2oO3S2peQ2pg00ZmS2q!sB%!sa$4f!#W~$2rg00[XS2sg00[oS2tg00\FS2uQ!s%$g00\eS2v!sS%wO1S2xf5O2S2yQ1@!#RZ$S2z!#V7&!#QM&!t,%2S2{!u\05!s;%|!#T[%4O2S2}O2S2~O3Q!#VL?VQ2rQ2{Q!#TwDQ1Y!tN&!s,+!#Tz$!tb&O<Q2zQ2~g00]DS30!#WP$!sy-Fg00]jS3!sv%!s%%pg00^JS32Q2yQ2|Q!s]:^mS33!s]-qg00_MS34Q2x!uy$!tX%CO2S35f5!v1&!#Wv+!v>%36OB!v{&Q2}!uiIf4f4!sn%f4O2O<OBO<Q!#[9'5!s\$\O1S37O3S38!wt'!tN&^O3S39!wHB!t~,36Q37!tF$\O1!wYK\!s%$!u`%\!#YM,39Q1Z!#AD$!#6;$Rf6!#@Z$[!#N:%Q!#Y-,!s6%!z%,f6O2S3:f6!#Y'+f6!#Y&-3:!#Y&1f7O!#Pj$[!#Vq-S3;!t5/!s>+!{=3!sS&<!s2'!#ZI,!#?&%!tI-<!tI+S3=!sj,=!sj%>!tT-!~$$!#X&'3?!uk1Q!s7%!tX-3?O2S3@Q3?!tP-3?!tL0@!#[s3k!up&!#E$3!#TX+!#:^&B!#D}1x!#Dn0Q!#Y_$C!s^4CO!#Y_5E!uO+A!sm3lQ!#U7,!#EW/!s[$!#3B&3AO!#G^&!ss'!#Y53!s?'!#E]5F!tO+BO2S3CQ15Q3B!sm&!sk's!sP/!#EZ5G!sk+D!uh%3D!#EZ/!#EW%!sM'!#ET2H!s>+!#ET'!#EQ%H!sX5!t?$I!t?+!s5'!#Xy1!sG'!sY,J!s8/!#EW,KO!#X4+KO!#Xs&MQ1Ff>!#7H/IO1O2f@O2O3fJ!sf,M!zq%F!si&N!si&S3G!#En&!#Xd+g00`0S3HQ1RfNO1!|~%]!#3x+!s:%3S3IQ1mQ3!t@$S3JeQ3Jp-0p-0Q!#3O%!s%3g00`VS3KQ20g00a6S3Lg00abS3M!sD%bKS3N!s1%c4!sZ$!v\$Og00c]S3PQ1FQ!#:w&!s%4xO1S3QO1S3RO1S3SO1S3TO1S3UO1S3VO1S3WO1S3XO2S3YO3S3ZQ!tG'dFS3[!s1&oS3\!s1%ePS3]!#mW$2S3^Q!tO%3VO2S3_O3!sd%!s<&2wO2S3`Q!ts,v!s]%aO3S3bO3O3g00enS3cO2S3dQ!u}$Q!s/cL!tS'N!s+$O!tN,3XO1S3eO2S3fO3S3g!sP'[!s+$!uD+WO2S3hO3Q!ts%Q!tn%i!t/'!s/b!tn+Y!tw4_O3S3j!td1\!s+$]Q!#qn'O2S3k!ty'UO2S3lO3S3m!wB03TO2S3n!sq1!s\'2xO2S3oO3S3p!uy4`O3S3q!s7-!wt$rO3S3sO3!s$'!v2&t!uK't!uT4!u=+!tg+n!tp1RO2S3u!s:'pQ3r!t''S3v!t0+w!t#F!sv%SO2S3x!s:'u!xJ:QO2S3yO3S3z!tI-!v5%vO2S3{!tP%|!tY'}!tY+~!tY4f!s/'lQ3o!v5,40!sP&!s/>!sk,!}%&Q3_Q!w$%!sk&1!sY'!s/a!wj6!vr+!uH5!v^+!v<+aQ!v1&42!ti+3!s^4!w++xO3S44!s='y!s/'r!sl$S45!uW-6!sl4!{x'!sg6qQ!sb%O3S47!si&!u4=uQ42!t8-8!v3'8!sY4hQ!su3!tf+!u]0}!t@3v!tQ9!~&+lO3S49!uG=!sO+oO3!w%&!u$+!s|4m!uX-|!sM,!#P=%!sb'!s${!#Yz,fZS4:!uH$!s+-!#lz$8O2f4!#Qh&O4f2!s>&6O2O4f1!sR05O2f3!s2&7O2O4O4S4;!#V3Ag00g8S4<!#[4U!#k]$!$&6%2S4=Q2j!s<';O2S4>!#ks&4?Q!#\>94?O6O7!#W]+!#X#9!s=:A!#lAC!#m~@Q2D!u=-!#8Z,4@!u1&g00g\S4A!sm7f:O6S4B!#mq0!u7Qk!s_,!w1F:O2S4CQ2jg00h@S4D!#>}$hcS4!sG$2?Q4>O3S4FQ4@O3!#_h&!tlD!xl;!vrZ>Q!xh-G!uPHB!wD1HQ2j!sk,O7!tY;!w^:;O6S4I!tGA!t2%!#c,'S4J!t7%!vH~!vH8C!tO+K!#t+Dj!sV,!v3=!umAC!{Z$!um'!tAG!#fI+!v?~!v?<!y7,7!y7-L!u6I!sb+!#4P%M!va$L!vabL!vaN!tA%!vaP!svA=!u9$!#yo&!sraL!sr$@!srhC!sr$D!s2$!#4;'=O3S4NQ4L!#4;'!#5FIF!st-NQ4M!#4{,!s$3!#i\@i2N4__x!$7R$Ni2O4__x3!s4$Oi2P4__x4!s4$Pi2Q4__x!s^%Qi2R4__x!#zX$Ri2S4__x!#zr$Si2T4__x8!s4$Ti2U4__p!#|P$Ui2V4__p!t>%V!#Q]@!#RK'f!#RF$4OQ4OQ!#oq&!#WF0f7O2f:!#V@'2!$2}%f6!#y$+:O2S4Pf8!#X>-!#^N,!sE$Q!s]&9f:!#[V%f<!s9'!#[L,!s]-7O2S4!#`l%f4f7!#^},7!#\4,f4!se99!sG+7f9!sb-!t<$2S4S!sD'!se-!sU&<O3S4T!s5&;!s5%U!s5'!um,9O2f<O2O3S4V!uA,pQ4Pf;!v%,!s+V126!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$Vf0Q4SQ15f8!#VV$4Wf9fCf8fOQ14fSO1fGQ1RfPO1fEf1f=f>fDfFfHfJfLfMOC!#n/$i2W2H!#m'$W!s+$D!s+$Ci2X2H!z:%X!s+$:!$&6>Y2r!#nM$Y!s+$=!s+$;!s+$>!s+$?!s+$!#n_$!#nM$!tN%Di2Z!#v~$!$&_$Zi2[!s6%6!s6$[i2\2z!#s&$\!s+$Ai2]2z!$&]$]!s+$!#oQ$E!s+$!#oW$G!s+$HO!}Z%Ii2^5heq_!$&@$^!x,$!#n5&6O1O1Q2sQ2tQ2xf!yQ$@!#oe$O3g00iFQ!$/_&iap,1xp,2ONf7O3Q2L!#m}$!sC$kHS4X!sF+g00lmp,1x!{?%Y!sT&g00nOf7f4f3f2f!#k/'EQ!$%|-4ZO2S4[!y{&3Q4ZO3S4!#hz$DQ3!sw$]Q38!#jm+6!uB$_O1S4^O3S4_Q!#]s'6O1Q1`O3S4`!#jmB6!sV+J!sc,O2S4aQ4^Q1`!#jwJ_!s%$!sj%_O2O<S4b!#jz%4`!u'+!wE&:O1O1S4c!wH,!uV$dQ1@!tM'eO3S4f!uI'!#i'&:!sC%g!#ad/7!s;%hQ3:O2S4iO3S4j!#r#B4cQ4g!#r#L:O1!s,+!#r#&!t[$O<S4kQ4eQ4i!#qF7Q!#qx0Q32Q4dQ4h!sS:!#qn/Q!#qi'35f7!ua&!wo,!un$OBS4l!vV&Q3:!#q^I6f6!#q^%6!u9%mOBO<f3O4Q4jQ1Z!#t`$!#op&!#@o%n!#os%8!#7,18O!#os08O2S4of8!#78,8!#m&-4o!#os29O!#os0>O1!t21!s;-!y#1!s;$S4p!s2'!#op/>O!#op/4p!#nJ3!$/;%!tK-AQ!$F#-4qO2S4r!tY04q!tU2!sK%sQ4q!tM-4q!tI0s!#q;+4t!$Le/!$Em&O2S4u!s{$!#p#3!$Di'4v!#j'+D!u/%hQ3C!#9R-S4w!#o}%!#oV'4xQ1y!#ot2!#m^'4y!$6S14z!#ow%F!sI+{!#oz/!sa$!}6'4yO2Q3D!$6S,4|!#oq%!t1,}!#ot5!#n-&S4~O2Q15Q4~!u~&!sn&5!#ot&!sP+51!#ow/3EO!#oh$E!#oh/S52!#ok%!#ny'53!#on2!#na+!$6D+54!#oq%!sC'S55!#ot2K!s^+!#o5$!sb+6!t#&!sG'S57!s\,L!s;+8!s;$1Q!#o''MO!#o'%59Q3GfLf9!$5x04!uM,:f;f2O1Q5:Q!#o>+5O!#o>45O3S5;Q1mQ5;!{E+!$1gT!#GkB>g010?!s4$Hg010bQ1!#z'$!#Q'%5<!#H_'5<!#Gr%!$EC$2MQ2N!#=>%!$2\915f0!#s#%5f1!$T12!$2j%SO1!v?%!$/k'!#@\/!$/e;!#@>S!s+$Z!s+$[!s+$!#?|%!s+$!#?v;i2_3En!tA%_!s+$!$Bb$I!s+$^S5=g011@f7!#;]%7O1O1S5>!#;Z%4O2S5?Q4[Q4\eQ4\Q4]Q38eQ38Q2qg012jS5@!sR&6O2S5A!sn&9!sn%B!|,%!#;n'!#<H$5C!#5S+9!s8%DO2!#;u+5@Q1RQ12g013DQ5AQ5C!#:JS!#?;'4aOBQ5BQ5D!#<YL9O1!s,+!#<Y&!tw$O<!$+|$4_Q!#@fM!#@W%WQ1_O1Q!#?{14fQ!#>iG1WQ!#@E&Q!#>,$1pQ4hQ1Wf6O1S5EO2!#><P!#=J+5EQ!#<l74nQ3;Q3=Q!$'%,f:!~L&1Q!#N+&!#<0%:O2S5F!#N7'Q12f:!#9w-5F!#<b2;!~v%4rQ4tQ!#9p44vQ4wQ4xQ4zQ4{Q4|Q4}Q50Q51Q52Q53Q54Q55Q56Q!#5?$!#50-59!z60KO!#}d%fL!#:]+OO!#~J+PO!$WX0!$WB,!#5?$P!#}W5!s:%3S5GQ1mQ5G!{1%HeQ5H!#Rx$!#R~A!#lu;hO3S5I!s='!#p5'l!#yT0!sf'!#zc'i!s8=!#z~=e!u,%JO3!t?4Y!t?9!t65!t,'!#nz'!#y3+n!s~+!#o6+!#vf'zQ3p!#mI,3cO2S5K!#pY&!#uM35J!s_'_!#v:-!u[4!#{k'!#xE3!tR9!s/%pQ3q!#o&1!t_%L!t_'1!t84!#~L'h!#w--!sV<!xC,l!sV6!up+!#uy5!ve,3z!#um$5MO3S5N!tr&O!sa4lQ5N!u9+P!t1'L!sN4n!v9,!sy%Q!td2!sb+!t2-5Q!#sS_!#>B'!#qvCQ!#qqWF!#k#/S5R!#qV:5R!#qV~!#qVF!#fj+!#py~!#py'!#gJ%!#bY$F!#cA-!#pVr!#p%B4@!#olJI!soG!#l5}!#nyB!#r-%!#nyD!#r-9<O6Q!#qV~!#qV>M!#lUH!#k]$M!uX[=O6!t/G!#m^s!#kv02FO3S5SQ4H!#kv5!#KHY!#mwqL!srh!~B-5SQ4C!#n]Q5SQ2DQ4=!#nR;!#nTB!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$Vi2`4__p!#n|$`i2a4__p!#n|$a!#B-G!#n-'0!#Bu$TQ5T!#n-5|!#n#65!#jr%7!#mu3!#mk'8!#mk48!#m+2!#ma':!#ma'f>!s9'!sS<6!sS,@!s9'!#mG3!#m%+6!#m%&Q4TQ4UQ4VQ12!#m#%!#lS1!#m'~!#m'/!s+$`!s+$af0!#^<%UO!#^<&2fQ!s0%4SQ4Wf9fEfCf8fQ!sL&!#mH$RO1!#mF1KfMfOO!#R&$!#Sd5!y2$!#m<C!sR$!#Sv~!#Sv,!s+$!#So%!#lt&!s+$^f5O5O7Q2QQ10g013fg015Ep,1xQ5?!zn%Uf3O2S5VQ10Q1MQ2KQ!#lH,f0!#l:%i2b1f!uj$bg016cQ5Vf3f2g018QQ!sj%g01:9Q5UQ1@f3O1f3g01;hf7!s6&Q5?g01=UQ1DQ5>Q1DQ1?f8f0O2i2c1n!t&$cf5Q2sQ5?!sZ&O2f0O6O4O4O5Q4Yg01>1!#mg,5=O6O6O4i2d2En!uh$di2e2H!$h5$ei2f2H!#om$!$wA$!$a5%i2g1!x5%gi2h2Hl!s2$h!uU%o").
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
