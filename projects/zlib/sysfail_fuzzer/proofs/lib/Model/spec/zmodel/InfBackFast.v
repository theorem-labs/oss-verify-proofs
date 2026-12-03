(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate InfBackFast to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/zspec/zmodel/InflateIeqFast.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms InfBack.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

 
Definition fE (f : ffs) : ffs := fset_ob f (arr_make 0 0).
Definition xwin (x : ffx) (w : arr) : ffx :=
  mkFX (x_input x) (x_last x) (x_beg x) (x_end x) (x_wsize x) (x_whave x) (x_wnext x) w (x_lmask x) (x_dmask x)
       (x_sane x).

Definition SR (a b : fstep) : Prop :=
  match a, b with
  | FCont f1, FCont f2 => fE f1 = fE f2
  | FBreak f1 m1 g1, FBreak f2 m2 g2 => fE f1 = fE f2 /\ m1 = m2 /\ g1 = g2
  | _, _ => False
  end.

 
Lemma loopZ_lock2b : forall {A} (R : A -> A -> Prop) (step1 step2 : A -> bool * A) n a1 a2,
  R a1 a2 ->
  (forall a1 a2, R a1 a2 -> fst (step1 a1) = fst (step2 a2) /\ R (snd (step1 a1)) (snd (step2 a2))) ->
  R (loopZ n step1 a1) (loopZ n step2 a2).
Proof.
  intros A R step1 step2 n. enough (G : forall k a1 a2, R a1 a2 ->
    (forall a1 a2, R a1 a2 -> fst (step1 a1) = fst (step2 a2) /\ R (snd (step1 a1)) (snd (step2 a2))) ->
    R (loopZ (Z.of_nat k) step1 a1) (loopZ (Z.of_nat k) step2 a2)).
  { intros a1 a2 H HS. destruct (Z.le_gt_cases n 0).
    - rewrite !loopZ_le0 by lia. exact H.
    - rewrite <- (Z2Nat.id n) by lia. apply G; assumption. }
  induction k as [|k IH]; intros a1 a2 H HS.
  - rewrite !loopZ_le0 by lia. exact H.
  - rewrite !(loopZ_step (Z.of_nat (S k))) by lia. destruct (HS a1 a2 H) as [E HR].
    destruct (step1 a1) as [c1 b1]; destruct (step2 a2) as [c2 b2]. cbn [fst snd] in E, HR. subst c2.
    replace (Z.of_nat (S k) - 1) with (Z.of_nat k) by lia.
    destruct c1; [apply IH; [exact HR | exact HS] | exact HR].
Qed.

 
Ltac fE_split E :=
  lazymatch type of E with fE ?A = fE ?B =>
    destruct A as [?i ?o ?h ?b ?l ?d ?op ?fr ?ob1]; destruct B as [?i' ?o' ?h' ?b' ?l' ?d' ?op' ?fr' ?ob2];
    unfold fE, fset_ob in E; cbn [f_in f_out f_hold f_bits f_len f_dist f_op f_from] in E;
    injection E as <- <- <- <- <- <- <- <-
  end.

Lemma cp1_rel : forall x x' A B, fE A = fE B -> fE (cp1_bk x A) = fE (cp1 x' B).
Proof. intros x x' A B E. fE_split E. reflexivity. Qed.

Lemma copy_op_rel : forall x x' A B, fE A = fE B -> fE (copy_op_bk x A) = fE (copy_op x' B).
Proof.
  intros x x' A B E. pose proof E as E0. fE_split E. unfold copy_op_bk, copy_op. cbn [f_op].
  apply (loopZ_lock2b (fun a b => fE a = fE b)); [exact E0|].
  intros a1 a2 E1. fE_split E1. split; reflexivity.
Qed.

Lemma copy_while3_rel : forall x x' A B, fE A = fE B -> fE (copy_while3_bk x A) = fE (copy_while3 x' B).
Proof.
  intros x x' A B E. pose proof E as E0. fE_split E. unfold copy_while3_bk, copy_while3. cbn [f_len].
  apply (loopZ_lock2b (fun a b => fE a = fE b)); [exact E0|].
  intros a1 a2 E1. fE_split E1. cbn [f_len]. destruct (2 <? _); split; reflexivity.
Qed.

Lemma copy_do3_rel : forall x x' A B, fE A = fE B -> fE (copy_do3_bk x A) = fE (copy_do3 x' B).
Proof.
  intros x x' A B E. pose proof E as E0. fE_split E. unfold copy_do3_bk, copy_do3. cbn [f_len].
  apply (loopZ_lock2b (fun a b => fE a = fE b)); [exact E0|].
  intros a1 a2 E1. fE_split E1. split; reflexivity.
Qed.

Lemma copy_tail_rel : forall x x' A B, fE A = fE B -> fE (copy_tail_bk x A) = fE (copy_tail x' B).
Proof.
  intros x x' A B E. fE_split E. unfold copy_tail_bk, copy_tail. cbn [f_len].
  destruct (negb (_ =? 0)); [| reflexivity]. cbn. destruct (1 <? _); reflexivity.
Qed.

 
Lemma fE_ob : forall A ob, fE (fset_ob A ob) = fE A.
Proof. intros [] ob. reflexivity. Qed.
Lemma fE_eq_ob : forall B C, fE B = fE C -> C = fset_ob B (f_ob C).
Proof. intros B C E. fE_split E. reflexivity. Qed.

 
Lemma fset_in_ob : forall f ob v, fset_in (fset_ob f ob) v = fset_ob (fset_in f v) ob. Proof. intros [] ob v; reflexivity. Qed.
Lemma fset_out_ob : forall f ob v, fset_out (fset_ob f ob) v = fset_ob (fset_out f v) ob. Proof. intros [] ob v; reflexivity. Qed.
Lemma fset_hold_ob : forall f ob v, fset_hold (fset_ob f ob) v = fset_ob (fset_hold f v) ob. Proof. intros [] ob v; reflexivity. Qed.
Lemma fset_bits_ob : forall f ob v, fset_bits (fset_ob f ob) v = fset_ob (fset_bits f v) ob. Proof. intros [] ob v; reflexivity. Qed.
Lemma fset_len_ob : forall f ob v, fset_len (fset_ob f ob) v = fset_ob (fset_len f v) ob. Proof. intros [] ob v; reflexivity. Qed.
Lemma fset_dist_ob : forall f ob v, fset_dist (fset_ob f ob) v = fset_ob (fset_dist f v) ob. Proof. intros [] ob v; reflexivity. Qed.
Lemma fset_op_ob : forall f ob v, fset_op (fset_ob f ob) v = fset_ob (fset_op f v) ob. Proof. intros [] ob v; reflexivity. Qed.
Lemma fset_from_ob : forall f ob v, fset_from (fset_ob f ob) v = fset_ob (fset_from f v) ob. Proof. intros [] ob v; reflexivity. Qed.
Lemma fset_ob_ob : forall f ob v, fset_ob (fset_ob f ob) v = fset_ob f v. Proof. intros [] ob v; reflexivity. Qed.
Lemma f_in_ob : forall f ob, f_in (fset_ob f ob) = f_in f. Proof. reflexivity. Qed.
Lemma f_out_ob : forall f ob, f_out (fset_ob f ob) = f_out f. Proof. reflexivity. Qed.
Lemma f_hold_ob : forall f ob, f_hold (fset_ob f ob) = f_hold f. Proof. reflexivity. Qed.
Lemma f_bits_ob : forall f ob, f_bits (fset_ob f ob) = f_bits f. Proof. reflexivity. Qed.
Lemma f_len_ob : forall f ob, f_len (fset_ob f ob) = f_len f. Proof. reflexivity. Qed.
Lemma f_dist_ob : forall f ob, f_dist (fset_ob f ob) = f_dist f. Proof. reflexivity. Qed.
Lemma f_op_ob : forall f ob, f_op (fset_ob f ob) = f_op f. Proof. reflexivity. Qed.
Lemma f_from_ob : forall f ob, f_from (fset_ob f ob) = f_from f. Proof. reflexivity. Qed.
Lemma f_ob_ob : forall f ob, f_ob (fset_ob f ob) = ob. Proof. reflexivity. Qed.
Lemma fdrop_ob : forall f ob op, fdrop (fset_ob f ob) op = fset_ob (fdrop f op) ob. Proof. intros [] ob op; reflexivity. Qed.
Lemma fpull_ob : forall x w f ob, fpull (xwin x w) (fset_ob f ob) = fset_ob (fpull x f) ob.
Proof. intros x w [] ob; reflexivity. Qed.
Lemma fpull2_if_ob : forall x w f ob, fpull2_if (xwin x w) (fset_ob f ob) = fset_ob (fpull2_if x f) ob.
Proof. intros x w [] ob. unfold fpull2_if. cbn. destruct (_ <? 15); reflexivity. Qed.
Lemma xw_input : forall x w, x_input (xwin x w) = x_input x. Proof. reflexivity. Qed.
Lemma xw_last : forall x w, x_last (xwin x w) = x_last x. Proof. reflexivity. Qed.
Lemma xw_beg : forall x w, x_beg (xwin x w) = x_beg x. Proof. reflexivity. Qed.
Lemma xw_end : forall x w, x_end (xwin x w) = x_end x. Proof. reflexivity. Qed.
Lemma xw_wsize : forall x w, x_wsize (xwin x w) = x_wsize x. Proof. reflexivity. Qed.
Lemma xw_whave : forall x w, x_whave (xwin x w) = x_whave x. Proof. reflexivity. Qed.
Lemma xw_wnext : forall x w, x_wnext (xwin x w) = x_wnext x. Proof. reflexivity. Qed.
Lemma xw_lmask : forall x w, x_lmask (xwin x w) = x_lmask x. Proof. reflexivity. Qed.
Lemma xw_dmask : forall x w, x_dmask (xwin x w) = x_dmask x. Proof. reflexivity. Qed.
Lemma xw_sane : forall x w, x_sane (xwin x w) = x_sane x. Proof. reflexivity. Qed.

 
Lemma copy_op_ex : forall x w A ob, exists ob', copy_op (xwin x w) (fset_ob A ob) = fset_ob (copy_op_bk x A) ob'.
Proof.
  intros x w A ob. eexists. apply fE_eq_ob. apply copy_op_rel. symmetry. apply fE_ob.
Qed.
Lemma copy_while3_ex : forall x w A ob,
  exists ob', copy_while3 (xwin x w) (fset_ob A ob) = fset_ob (copy_while3_bk x A) ob'.
Proof.
  intros x w A ob. eexists. apply fE_eq_ob. apply copy_while3_rel. symmetry. apply fE_ob.
Qed.
Lemma copy_do3_ex : forall x w A ob, exists ob', copy_do3 (xwin x w) (fset_ob A ob) = fset_ob (copy_do3_bk x A) ob'.
Proof.
  intros x w A ob. eexists. apply fE_eq_ob. apply copy_do3_rel. symmetry. apply fE_ob.
Qed.
Lemma copy_tail_ex : forall x w A ob, exists ob', copy_tail (xwin x w) (fset_ob A ob) = fset_ob (copy_tail_bk x A) ob'.
Proof.
  intros x w A ob. eexists. apply fE_eq_ob. apply copy_tail_rel. symmetry. apply fE_ob.
Qed.

 
Ltac rnorm :=
  repeat progress rewrite ?xw_input, ?xw_last, ?xw_beg, ?xw_end, ?xw_wsize, ?xw_whave, ?xw_wnext, ?xw_lmask, ?xw_dmask,
    ?xw_sane, ?fpull2_if_ob, ?fpull_ob, ?fdrop_ob, ?fset_in_ob, ?fset_out_ob, ?fset_hold_ob, ?fset_bits_ob, ?fset_len_ob,
    ?fset_dist_ob, ?fset_op_ob, ?fset_from_ob, ?fset_ob_ob, ?f_in_ob, ?f_out_ob, ?f_hold_ob, ?f_bits_ob, ?f_len_ob,
    ?f_dist_ob, ?f_op_ob, ?f_from_ob, ?f_ob_ob.
Ltac rcopy :=
  first
  [ match goal with |- context [copy_op (xwin ?x ?w) (fset_ob ?A ?ob)] =>
      let o := fresh "ob" in let E := fresh "E" in destruct (copy_op_ex x w A ob) as [o E]; rewrite E; clear E end
  | match goal with |- context [copy_while3 (xwin ?x ?w) (fset_ob ?A ?ob)] =>
      let o := fresh "ob" in let E := fresh "E" in destruct (copy_while3_ex x w A ob) as [o E]; rewrite E; clear E end
  | match goal with |- context [copy_do3 (xwin ?x ?w) (fset_ob ?A ?ob)] =>
      let o := fresh "ob" in let E := fresh "E" in destruct (copy_do3_ex x w A ob) as [o E]; rewrite E; clear E end
  | match goal with |- context [copy_tail (xwin ?x ?w) (fset_ob ?A ?ob)] =>
      let o := fresh "ob" in let E := fresh "E" in destruct (copy_tail_ex x w A ob) as [o E]; rewrite E; clear E end ].



Ltac val_tac :=
  cbv beta zeta;
  repeat (first [ progress rnorm
                | rcopy
                | match goal with |- context [if ?c then _ else _] =>
                    lazymatch c with true => fail | false => fail | _ => destruct c; cbv iota end end ]);
  eexists; reflexivity.

 
Ltac peel :=
  first
  [ progress rnorm
  | rcopy
  | lazymatch goal with |- SR (let a := ?E1 in @?B1 a) (let b := ?E2 in @?B2 b) =>
      let v := fresh "v" in pose (v := E1);
      first
      [ change (SR (B1 v) (B2 v)); cbv beta
      | let H := fresh "H" in let o := fresh "ob" in
        assert (H : exists o', E2 = fset_ob v o') by (subst v; val_tac);
        destruct H as [o H]; change (SR (B1 v) (B2 E2)); cbv beta; rewrite H; clear H ]
    end
  | lazymatch goal with |- SR (if ?c then _ else _) _ =>
      lazymatch c with true => fail | false => fail | _ => destruct c; cbv iota end end
  | lazymatch goal with |- SR (if true then _ else _) _ => cbv iota end
  | lazymatch goal with |- SR (if false then _ else _) _ => cbv iota end ].

Ltac leaf_rel :=
  cbn [SR]; rewrite ?fE_ob; first [ reflexivity | split; [reflexivity | split; reflexivity] ].



Local Ltac rbv :=
  repeat (first [ progress rnorm | rcopy ]);
  lazymatch goal with
  | |- exists o', fset_ob ?X ?O = fset_ob ?Y o' => exists O; reflexivity
  | |- exists o', (let b := ?A2 in @?B2 b) = fset_ob (let a := ?A1 in @?B1 a) o' =>
      let v := fresh "v" in pose (v := A1);
      lazymatch type of A1 with
      | ffs =>
          let H := fresh "H" in let o := fresh "ob" in
          assert (H : exists o, A2 = fset_ob v o) by (subst v; rbv);
          destruct H as [o H];
          change (exists o', B2 A2 = fset_ob (B1 v) o'); rewrite H; cbv beta; clearbody v; clear H; rbv
      | _ =>
          let H := fresh "H" in
          assert (H : A2 = v) by (subst v; rnorm; reflexivity);
          change (exists o', B2 A2 = fset_ob (B1 v) o'); rewrite H; cbv beta; clearbody v; clear H; rbv
      end
  | |- exists o', (if ?c then _ else _) = fset_ob (if ?c then _ else _) _ =>
      destruct c; cbv iota; rbv
  end.

 
Local Ltac peel2 :=
  first
  [ progress rnorm
  | rcopy
  | lazymatch goal with |- SR (let a := ?E1 in @?B1 a) (let b := ?E2 in @?B2 b) =>
      let v := fresh "v" in pose (v := E1);
      first
      [ change (SR (B1 v) (B2 v)); cbv beta
      | let H := fresh "H" in let o := fresh "ob" in
        assert (H : exists o', E2 = fset_ob v o') by (subst v; rbv);
        destruct H as [o H]; change (SR (B1 v) (B2 E2)); rewrite H; cbv beta; clear H ]
    end
  | lazymatch goal with |- SR (if ?c then _ else _) _ =>
      lazymatch c with true => fail | false => fail | _ => destruct c; cbv iota end end
  | lazymatch goal with |- SR (if true then _ else _) _ => cbv iota end
  | lazymatch goal with |- SR (if false then _ else _) _ => cbv iota end ].

Lemma dodist_rel0 : forall k x w s here f ob,
  SR (dodist_bk k x s here f) (dodist k (xwin x w) s here (fset_ob f ob)).
Proof.
  induction k as [|k IH]; intros x w s here f ob.
  { cbn [dodist_bk dodist SR]. symmetry. apply fE_ob. }
  cbn beta iota delta [dodist_bk dodist].
  do 10 (try peel2). all: do 10 (try peel2). all: repeat peel2.
  all: first [ leaf_rel | apply IH ].
Qed.

Lemma dolen_rel0 : forall k x w s here f ob,
  SR (dolen_bk k x s here f) (dolen k (xwin x w) s here (fset_ob f ob)).
Proof.
  induction k as [|k IH]; intros x w s here f ob.
  { cbn [dolen_bk dolen SR]. symmetry. apply fE_ob. }
  cbn beta iota delta [dolen_bk dolen].
  repeat peel.
  all: first [ leaf_rel | apply dodist_rel0 | apply IH ].
Qed.

Lemma fast_trip_rel : forall x w s f g, fE f = fE g -> SR (fast_trip_bk x s f) (fast_trip (xwin x w) s g).
Proof.
  intros x w s f g E. rewrite (fE_eq_ob f g E). unfold fast_trip_bk, fast_trip.
  repeat peel. apply dolen_rel0.
Qed.
