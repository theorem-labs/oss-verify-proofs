(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateFast InfBack.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import InffastSafe.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition snowin (s : inflate_state) : inflate_state := iset_window s (arr_make 0 0).

 
Definition xagree (x x' : ffx) : Prop :=
  x_input x' = x_input x /\ x_beg x' = x_beg x /\ x_whave x' = x_whave x /\ x_sane x' = x_sane x
  /\ x_wnext x' = x_wnext x /\ x_wsize x' = x_wsize x /\ x_lmask x' = x_lmask x /\ x_dmask x' = x_dmask x.
Definition sagree (s s' : inflate_state) : Prop :=
  is_distcode s' = is_distcode s /\ is_lencode s' = is_lencode s /\ (forall p i, code_at s' p i = code_at s p i).

Lemma copy_op_bk_x : forall x x' f, copy_op_bk x' f = copy_op_bk x f. Proof. unfold copy_op_bk, cp1_bk. reflexivity. Qed.
Lemma copy_while3_bk_x : forall x x' f, copy_while3_bk x' f = copy_while3_bk x f. Proof. unfold copy_while3_bk, cp1_bk. reflexivity. Qed.
Lemma copy_do3_bk_x : forall x x' f, copy_do3_bk x' f = copy_do3_bk x f. Proof. unfold copy_do3_bk, cp1_bk. reflexivity. Qed.
Lemma copy_tail_bk_x : forall x x' f, copy_tail_bk x' f = copy_tail_bk x f. Proof. unfold copy_tail_bk, cp1_bk. reflexivity. Qed.
Local Lemma copy_op_bk_fx : forall x x', copy_op_bk x' = copy_op_bk x. Proof. intros x x'. unfold copy_op_bk, cp1_bk. reflexivity. Qed.
Local Lemma copy_while3_bk_fx : forall x x', copy_while3_bk x' = copy_while3_bk x. Proof. intros x x'. unfold copy_while3_bk, cp1_bk. reflexivity. Qed.
Local Lemma copy_do3_bk_fx : forall x x', copy_do3_bk x' = copy_do3_bk x. Proof. intros x x'. unfold copy_do3_bk, cp1_bk. reflexivity. Qed.
Local Lemma copy_tail_bk_fx : forall x x', copy_tail_bk x' = copy_tail_bk x. Proof. intros x x'. unfold copy_tail_bk, cp1_bk. reflexivity. Qed.
Lemma fpull_x : forall x x' f, x_input x' = x_input x -> fpull x' f = fpull x f.
Proof. intros x x' f H. unfold fpull. rewrite H. reflexivity. Qed.
Lemma fpull2_if_x : forall x x' f, x_input x' = x_input x -> fpull2_if x' f = fpull2_if x f.
Proof. intros x x' f H. unfold fpull2_if. rewrite !(fpull_x x x') by exact H. reflexivity. Qed.
Local Lemma fpull_fx : forall x x', x_input x' = x_input x -> fpull x' = fpull x.
Proof. intros x x' H. unfold fpull. rewrite H. reflexivity. Qed.
Local Lemma let_congr : forall (T U : Type) (a1 a2 : T) (b1 b2 : T -> U),
  a1 = a2 -> (forall v, b1 v = b2 v) -> (let v := a1 in b1 v) = (let v := a2 in b2 v).
Proof. intros T U a1 a2 b1 b2 Ha Hb. rewrite <- Ha. exact (Hb a1). Qed.
Local Lemma if_congr : forall (U : Type) (c1 c2 : bool) (t1 t2 e1 e2 : U),
  c1 = c2 -> t1 = t2 -> e1 = e2 -> (if c1 then t1 else e1) = (if c2 then t2 else e2).
Proof. intros U c1 c2 t1 t2 e1 e2 Hc Ht He. rewrite Hc, Ht, He. reflexivity. Qed.

 
Local Ltac walk IH CA :=
  lazymatch goal with
  | |- ?a = ?a => reflexivity
  | |- (let v := ?A1 in @?B1 v) = (let w := ?A2 in @?B2 w) =>
      refine (let_congr _ _ A1 A2 B1 B2 _ _);
      [ walk IH CA | let v := fresh "v" in intro v; cbv beta; walk IH CA ]
  | |- (if ?c1 then ?t1 else ?e1) = (if ?c2 then ?t2 else ?e2) =>
      refine (if_congr _ c1 c2 t1 t2 e1 e2 _ _ _); [ walk IH CA | walk IH CA | walk IH CA ]
  | |- dodist_bk _ _ _ _ _ = dodist_bk _ _ _ _ _ => apply IH
  | |- code_at _ _ _ = code_at _ _ _ => apply CA
  | |- _ => progress f_equal; walk IH CA
  end.

Local Ltac agree_rw x x' s s' XA SA :=
  destruct XA as (Ain & Abeg & Awh & Asane & Awn & Aws & Alm & Adm);
  destruct SA as (Sdc & Slc & Sca);
  rewrite ?(copy_op_bk_fx x x'), ?(copy_while3_bk_fx x x'), ?(copy_do3_bk_fx x x'), ?(copy_tail_bk_fx x x');
  repeat rewrite (fpull_x x x' _ Ain); repeat rewrite (fpull2_if_x x x' _ Ain);
  rewrite ?Abeg, ?Awh, ?Asane, ?Awn, ?Aws, ?Alm, ?Adm, ?Sdc, ?Slc, ?Sca.

Lemma dodist_bk_agree : forall k x x' s s' here f, xagree x x' -> sagree s s' ->
  dodist_bk k x' s' here f = dodist_bk k x s here f.
Proof.
  induction k as [|k IH]; intros x x' s s' here f XA SA; [reflexivity|].
  pose proof (fun h g => IH x x' s s' h g XA SA) as IH'.
  destruct XA as (Ain & Abeg & Awh & Asane & Awn & Aws & Alm & Adm).
  destruct SA as (Sdc & Slc & Sca).
  cbn beta iota delta [dodist_bk].
  rewrite ?(copy_op_bk_fx x x'), ?(copy_while3_bk_fx x x'), ?(copy_do3_bk_fx x x'), ?(copy_tail_bk_fx x x'),
    ?(fpull_fx x x' Ain), ?Ain, ?Abeg, ?Awh, ?Asane, ?Awn, ?Aws, ?Alm, ?Adm, ?Sdc, ?Slc.
  walk IH' Sca.
Qed.

Lemma dolen_bk_agree : forall k x x' s s' here f, xagree x x' -> sagree s s' ->
  dolen_bk k x' s' here f = dolen_bk k x s here f.
Proof.
  induction k as [|k IH]; intros x x' s s' here f XA SA; [reflexivity|].
  pose proof (fun h g => IH x x' s s' h g XA SA) as IH'.
  pose proof (fun h g => dodist_bk_agree 4 x x' s s' h g XA SA) as DD.
  cbn [dolen_bk]. agree_rw x x' s s' XA SA. rewrite ?IH', ?DD. reflexivity.
Qed.

Lemma fast_trip_bk_agree : forall x x' s s' f, xagree x x' -> sagree s s' ->
  fast_trip_bk x' s' f = fast_trip_bk x s f.
Proof.
  intros x x' s s' f XA SA. pose proof (fun h g => dolen_bk_agree 4 x x' s s' h g XA SA) as DL.
  unfold fast_trip_bk. agree_rw x x' s s' XA SA. rewrite DL. reflexivity.
Qed.

Lemma sagree_snowin : forall s, sagree s (snowin s).
Proof.
  intros s. split; [reflexivity|]. split; [reflexivity|].
  intros p i. unfold code_at. destruct p; reflexivity.
Qed.

 
Lemma window_ok_agree : forall x x' ON WN f, xagree x x' -> window_ok x' ON WN f = window_ok x ON WN f.
Proof. intros x x' ON WN f (Ain & Abeg & Awh & Asane & Awn & Aws & Alm & Adm). unfold window_ok. rewrite Awn, Aws. reflexivity. Qed.

Lemma dodist_ok_agree : forall k x x' s s' IN ON WN here f, xagree x x' -> sagree s s' ->
  dodist_ok x' s' IN ON WN k here f = dodist_ok x s IN ON WN k here f.
Proof.
  induction k as [|k IH]; intros x x' s s' IN ON WN here f XA SA; [reflexivity|].
  pose proof (fun h g => IH x x' s s' IN ON WN h g XA SA) as IH'.
  pose proof (fun g => window_ok_agree x x' ON WN g XA) as WA.
  cbn [dodist_ok]. rewrite ?WA. agree_rw x x' s s' XA SA. rewrite ?IH'. reflexivity.
Qed.

Lemma dolen_ok_agree : forall k x x' s s' IN ON WN here f, xagree x x' -> sagree s s' ->
  dolen_ok x' s' IN ON WN k here f = dolen_ok x s IN ON WN k here f.
Proof.
  induction k as [|k IH]; intros x x' s s' IN ON WN here f XA SA; [reflexivity|].
  pose proof (fun h g => IH x x' s s' IN ON WN h g XA SA) as IH'.
  pose proof (fun h g => dodist_ok_agree 4 x x' s s' IN ON WN h g XA SA) as DD.
  cbn [dolen_ok]. agree_rw x x' s s' XA SA. rewrite ?IH', ?DD. reflexivity.
Qed.

Lemma trip_ok_agree : forall x x' s s' IN ON WN f, xagree x x' -> sagree s s' ->
  trip_ok x' s' IN ON WN f = trip_ok x s IN ON WN f.
Proof.
  intros x x' s s' IN ON WN f XA SA. pose proof (fun h g => dolen_ok_agree 4 x x' s s' IN ON WN h g XA SA) as DL.
  unfold trip_ok. agree_rw x x' s s' XA SA. rewrite DL. reflexivity.
Qed.

 
Lemma iterK_nat_ext : forall {A B} n (st st' : A -> A + B) a, (forall a, st' a = st a) -> iterK_nat n st' a = iterK_nat n st a.
Proof.
  intros A B n. induction n as [|n IH]; intros st st' a H; cbn [iterK_nat]; [reflexivity|].
  rewrite H. destruct (st a); [apply IH; exact H | reflexivity].
Qed.
Lemma iterZ_ext : forall {A B} n (st st' : A -> A + B) dflt a, (forall a, st' a = st a) -> iterZ n st' dflt a = iterZ n st dflt a.
Proof. intros A B n st st' dflt a H. rewrite !iterZ_nat. rewrite (iterK_nat_ext _ st st' a H). reflexivity. Qed.
