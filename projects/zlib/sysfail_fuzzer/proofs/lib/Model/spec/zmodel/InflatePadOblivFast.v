(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate InflatePadOblivFast to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/zspec/zmodel/InflateTin.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms InflatePadObliv InflatePad.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

 

Section Fast.
Variable p : list Z.

Definition xpd (x : ffx) : ffx :=
  mkFX (arr_padp p (x_input x)) (x_last x) (x_beg x) (x_end x) (x_wsize x) (x_whave x) (x_wnext x) (x_window x)
       (x_lmask x) (x_dmask x) (x_sane x).

Definition fsx (st : fstep) : ffs := match st with FCont f => f | FBreak f _ _ => f end.
 
Definition SF (g1 g2 : ffs) : Prop := g1 = g2 /\ 4 <= f_in g2.
Definition SS (r1 r2 : fstep) : Prop := r1 = r2 /\ 4 <= f_in (fsx r2).

Lemma letF_SF : forall (t t' : ffs) (B1 B2 : ffs -> ffs), SF t t' ->
  (forall y, 4 <= f_in y -> SF (B1 y) (B2 y)) -> SF (let y := t in B1 y) (let y := t' in B2 y).
Proof. intros t t' B1 B2 [-> H] HB. exact (HB t' H). Qed.
Lemma letF_SS : forall (t t' : ffs) (B1 B2 : ffs -> fstep), SF t t' ->
  (forall y, 4 <= f_in y -> SS (B1 y) (B2 y)) -> SS (let y := t in B1 y) (let y := t' in B2 y).
Proof. intros t t' B1 B2 [-> H] HB. exact (HB t' H). Qed.
Lemma letZ_SF : forall {T} (t t' : T) (B1 B2 : T -> ffs), t = t' -> (forall y, SF (B1 y) (B2 y)) ->
  SF (let y := t in B1 y) (let y := t' in B2 y).
Proof. intros T t t' B1 B2 -> HB. exact (HB t'). Qed.
Lemma letZ_SS : forall {T} (t t' : T) (B1 B2 : T -> fstep), t = t' -> (forall y, SS (B1 y) (B2 y)) ->
  SS (let y := t in B1 y) (let y := t' in B2 y).
Proof. intros T t t' B1 B2 -> HB. exact (HB t'). Qed.
Lemma if_SF : forall (b b' : bool) (l1 l2 r1 r2 : ffs), b = b' -> SF l1 r1 -> SF l2 r2 ->
  SF (if b then l1 else l2) (if b' then r1 else r2).
Proof. intros b b' l1 l2 r1 r2 -> H1 H2. destruct b'; assumption. Qed.
Lemma if_SS : forall (b b' : bool) (l1 l2 r1 r2 : fstep), b = b' -> SS l1 r1 -> SS l2 r2 ->
  SS (if b then l1 else l2) (if b' then r1 else r2).
Proof. intros b b' l1 l2 r1 r2 -> H1 H2. destruct b'; assumption. Qed.

 
Lemma f_in_fpull : forall x f, f_in (fpull x f) = f_in f + 1. Proof. reflexivity. Qed.
Lemma f_in_cp1 : forall x f, f_in (cp1 x f) = f_in f. Proof. reflexivity. Qed.
Lemma f_in_copy_op : forall x f, f_in (copy_op x f) = f_in f.
Proof.
  intros x f. unfold copy_op. apply (loopZ_invP (fun g => f_in g = f_in f)); [| reflexivity].
  intros a Ha. rewrite <- Ha. reflexivity.
Qed.
Lemma f_in_copy_while3 : forall x f, f_in (copy_while3 x f) = f_in f.
Proof.
  intros x f. unfold copy_while3. apply (loopZ_invP (fun g => f_in g = f_in f)); [| reflexivity].
  intros a Ha. rewrite <- Ha. cbv beta. destruct (2 <? f_len a); reflexivity.
Qed.
Lemma f_in_copy_do3 : forall x f, f_in (copy_do3 x f) = f_in f.
Proof.
  intros x f. unfold copy_do3. apply (loopZ_invP (fun g => f_in g = f_in f)); [| reflexivity].
  intros a Ha. rewrite <- Ha. reflexivity.
Qed.
Lemma f_in_copy_tail : forall x f, f_in (copy_tail x f) = f_in f.
Proof. intros x f. unfold copy_tail. cbv zeta. destruct (negb (f_len f =? 0)); [destruct (1 <? f_len (cp1 x f))|]; reflexivity. Qed.
Lemma f_in_fpull2_if : forall x f, f_in f <= f_in (fpull2_if x f).
Proof. intros x f. unfold fpull2_if. destruct (f_bits f <? 15); cbn [f_in fpull fset_in fset_bits fset_hold]; lia. Qed.

Local Ltac fin :=
  repeat progress (rewrite ?f_in_copy_op, ?f_in_copy_while3, ?f_in_copy_do3, ?f_in_copy_tail, ?f_in_cp1, ?f_in_fpull;
                   cbn [fsx f_in fset_in fset_out fset_hold fset_bits fset_len fset_dist fset_op fset_from fset_ob fdrop]);
  lia.

 
Lemma fpull_SF : forall x f, 4 <= f_in f -> SF (fpull (xpd x) f) (fpull x f).
Proof.
  intros x f H. split; [| rewrite f_in_fpull; lia].
  unfold fpull. cbv zeta. cbn [xpd x_input]. rewrite arr_get_padp by lia. reflexivity.
Qed.
Lemma fpull2_if_SF : forall x f, 4 <= f_in f -> SF (fpull2_if (xpd x) f) (fpull2_if x f).
Proof.
  intros x f H. unfold fpull2_if. destruct (f_bits f <? 15); [| split; [reflexivity | exact H]].
  destruct (fpull_SF x f H) as [E1 F1]. rewrite E1.
  destruct (fpull_SF x (fpull x f) F1) as [E2 F2]. rewrite E2. split; [reflexivity | exact F2].
Qed.



Lemma x_last_xpd : forall x, x_last (xpd x) = x_last x. Proof. reflexivity. Qed.
Lemma x_beg_xpd : forall x, x_beg (xpd x) = x_beg x. Proof. reflexivity. Qed.
Lemma x_end_xpd : forall x, x_end (xpd x) = x_end x. Proof. reflexivity. Qed.
Lemma x_wsize_xpd : forall x, x_wsize (xpd x) = x_wsize x. Proof. reflexivity. Qed.
Lemma x_whave_xpd : forall x, x_whave (xpd x) = x_whave x. Proof. reflexivity. Qed.
Lemma x_wnext_xpd : forall x, x_wnext (xpd x) = x_wnext x. Proof. reflexivity. Qed.
Lemma x_window_xpd : forall x, x_window (xpd x) = x_window x. Proof. reflexivity. Qed.
Lemma x_lmask_xpd : forall x, x_lmask (xpd x) = x_lmask x. Proof. reflexivity. Qed.
Lemma x_dmask_xpd : forall x, x_dmask (xpd x) = x_dmask x. Proof. reflexivity. Qed.
Lemma x_sane_xpd : forall x, x_sane (xpd x) = x_sane x. Proof. reflexivity. Qed.
Lemma cp1_xpd : forall x f, cp1 (xpd x) f = cp1 x f. Proof. reflexivity. Qed.
Lemma copy_op_xpd : forall x f, copy_op (xpd x) f = copy_op x f.
Proof. intros x f. unfold copy_op. apply loopZ_ext. intros g. cbv beta. rewrite cp1_xpd. reflexivity. Qed.
Lemma copy_while3_xpd : forall x f, copy_while3 (xpd x) f = copy_while3 x f.
Proof. intros x f. unfold copy_while3. apply loopZ_ext. intros g. cbv beta. rewrite !cp1_xpd. reflexivity. Qed.
Lemma copy_do3_xpd : forall x f, copy_do3 (xpd x) f = copy_do3 x f.
Proof. intros x f. unfold copy_do3. apply loopZ_ext. intros g. cbv beta. rewrite !cp1_xpd. reflexivity. Qed.
Lemma copy_tail_xpd : forall x f, copy_tail (xpd x) f = copy_tail x f.
Proof. intros x f. unfold copy_tail. rewrite !cp1_xpd. reflexivity. Qed.

Local Ltac xrefl :=
  rewrite ?x_last_xpd, ?x_beg_xpd, ?x_end_xpd, ?x_wsize_xpd, ?x_whave_xpd, ?x_wnext_xpd, ?x_window_xpd, ?x_lmask_xpd,
          ?x_dmask_xpd, ?x_sane_xpd, ?copy_op_xpd, ?copy_while3_xpd, ?copy_do3_xpd, ?copy_tail_xpd, ?cp1_xpd;
  reflexivity.



Local Ltac xleafF :=
  lazymatch goal with
  | |- SF (fpull _ _) _ => apply fpull_SF; assumption
  | |- SF (fpull2_if _ _) _ => apply fpull2_if_SF; assumption
  | |- _ => split; [xrefl | fin]
  end.
Local Ltac xleafS :=
  lazymatch goal with
  | |- SS (dodist _ _ _ _ _) _ => idtac
  | |- SS (dolen _ _ _ _ _) _ => idtac
  | |- _ => split; [xrefl | fin]
  end.
Local Ltac xsim :=
  lazymatch goal with
  | |- SS (let y := ?t in @?B1 y) (let y' := ?t' in @?B2 y') =>
      lazymatch type of t with
      | ffs => refine (letF_SS t t' B1 B2 _ _); [xsim | let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy; cbv beta; xsim]
      | _ => refine (letZ_SS t t' B1 B2 _ _); [xrefl | let y := fresh "y" in intros y; cbv beta; xsim]
      end
  | |- SF (let y := ?t in @?B1 y) (let y' := ?t' in @?B2 y') =>
      lazymatch type of t with
      | ffs => refine (letF_SF t t' B1 B2 _ _); [xsim | let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy; cbv beta; xsim]
      | _ => refine (letZ_SF t t' B1 B2 _ _); [xrefl | let y := fresh "y" in intros y; cbv beta; xsim]
      end
  | |- SS (if ?b then _ else _) (if ?b' then _ else _) => refine (if_SS b b' _ _ _ _ _ _ _); [xrefl | xsim | xsim]
  | |- SF (if ?b then _ else _) (if ?b' then _ else _) => refine (if_SF b b' _ _ _ _ _ _ _); [xrefl | xsim | xsim]
  | |- SF _ _ => xleafF
  | |- SS _ _ => xleafS
  end.

Lemma dodist_SS : forall k x s here f, 4 <= f_in f -> SS (dodist k (xpd x) s here f) (dodist k x s here f).
Proof.
  induction k as [|k IH]; intros x s here f H; cbn beta iota delta [dodist]; [split; [reflexivity | exact H]|].
  xsim. all: apply IH; assumption.
Qed.
Lemma dolen_SS : forall k x s here f, 4 <= f_in f -> SS (dolen k (xpd x) s here f) (dolen k x s here f).
Proof.
  induction k as [|k IH]; intros x s here f H; cbn beta iota delta [dolen]; [split; [reflexivity | exact H]|].
  xsim. all: first [apply dodist_SS; assumption | apply IH; assumption].
Qed.
Lemma fast_trip_SS : forall x s f, 4 <= f_in f -> SS (fast_trip (xpd x) s f) (fast_trip x s f).
Proof.
  intros x s f H. unfold fast_trip. destruct (fpull2_if_SF x f H) as [E F]. rewrite E. cbv zeta.
  apply dolen_SS. exact F.
Qed.

 
Lemma iterK_ext_inv : forall {A B} (P : A -> Prop) (s1 s2 : A -> A + B) n a, P a ->
  (forall a, P a -> s1 a = s2 a /\ (forall a', s2 a = inl a' -> P a')) -> iterK_nat n s1 a = iterK_nat n s2 a.
Proof.
  intros A B P s1 s2 n. induction n as [|n IH]; intros a Pa H; cbn [iterK_nat]; [reflexivity|].
  destruct (H a Pa) as [E K]. rewrite E. destruct (s2 a) as [a'|b] eqn:Es; [| reflexivity].
  apply IH; [exact (K a' eq_refl) | exact H].
Qed.
Lemma fstepF_SS : forall x s f, 4 <= f_in f ->
  fstepF (xpd x) s f = fstepF x s f /\ (forall f', fstepF x s f = inl f' -> 4 <= f_in f').
Proof.
  intros x s f H. destruct (fast_trip_SS x s f H) as [E F]. unfold fstepF. rewrite E. split; [reflexivity|].
  intros f'. revert F. destruct (fast_trip x s f) as [g|g mode msg]; cbn [fsx]; intros F Eg; [| discriminate Eg].
  destruct ((f_in g <? x_last x) && (f_out g <? x_end x)); [| discriminate Eg]. injection Eg as <-. exact F.
Qed.

Lemma fx_of_spad : forall w, fx_of (spad p w) = xpd (fx_of w). Proof. intros [s c r]. reflexivity. Qed.
Lemma f0_of_spad : forall w, f0_of (spad p w) = f0_of w. Proof. intros [s c r]. reflexivity. Qed.
Lemma fast_fin_spad : forall s c r x q, fast_fin s (cpad p c) r (xpd x) q = spad p (fast_fin s c r x q).
Proof. intros s c r x [f mm]. destruct mm as [[mode [msg|]]|]; reflexivity. Qed.

 
Lemma fast_spad : forall (w : iw), 4 <= ic_next_in (w_c w) -> inflate_fast (spad p w) = spad p (inflate_fast w).
Proof.
  intros w H. rewrite !inflate_fast_eq. rewrite fx_of_spad, f0_of_spad.
  change (w_s (spad p w)) with (w_s w). change (ic_avail_in (w_c (spad p w))) with (ic_avail_in (w_c w)).
  change (ic_avail_out (w_c (spad p w))) with (ic_avail_out (w_c w)).
  rewrite !iterZ_nat.
  rewrite (iterK_ext_inv (fun f => 4 <= f_in f) (fstepF (xpd (fx_of w)) (w_s w)) (fstepF (fx_of w) (w_s w)) _ (f0_of w)
             ltac:(exact H) (fun f Hf => fstepF_SS (fx_of w) (w_s w) f Hf)).
  change (w_c (spad p w)) with (cpad p (w_c w)). change (w_r (spad p w)) with (w_r w).
  destruct (iterK_nat _ _ _) as [a|q]; apply fast_fin_spad.
Qed.
End Fast.

 

 
Definition Pc (w : iw) : Prop :=
  4 <= ir_next (w_r w) /\ 0 <= ir_have (w_r w) /\ 0 <= ir_left (w_r w) /\ 0 <= is_length (w_s w).

Section Disp.
Variable p : list Z.

Definition Pn (n0 : Z) (w : iw) : Prop :=
  n0 <= ir_next (w_r w) /\ 0 <= ir_have (w_r w) /\ 0 <= ir_left (w_r w) /\ 0 <= is_length (w_s w).


Definition kPn {A} (m : AM A) : Prop := forall n0, 4 <= n0 -> HL p (Pn n0) m (fun _ => Pn n0) (Mn n0).
Definition kQn {A} (m : AM A) : Prop := forall n0, 4 <= n0 -> HL p (Pn n0) m (fun _ => Mn n0) (Mn n0).
Definition kCn {A} (m : AM A) : Prop := forall n0, 4 <= n0 -> HL p (Pn n0) m (fun _ _ => True) (fun _ => True).
Definition kTn {A} (m : AM A) : Prop := HL p (fun _ => True) m (fun _ _ => True) (fun _ => True).

Lemma Pn_Mn : forall n0 w, Pn n0 w -> Mn n0 w. Proof. intros n0 w P. exact (proj1 P). Qed.

Lemma kPn_bind : forall {A B} (m : AM A) (f : A -> AM B), kPn m -> (forall a, kPn (f a)) -> kPn (abind m f).
Proof. intros A B m f Hm Hf n0 N0. apply (HL_bind p) with (Q := fun _ => Pn n0); [exact (Hm n0 N0) | intros a; exact (Hf a n0 N0)]. Qed.
Lemma kQn_bindP : forall {A B} (m : AM A) (f : A -> AM B), kPn m -> (forall a, kQn (f a)) -> kQn (abind m f).
Proof. intros A B m f Hm Hf n0 N0. apply (HL_bind p) with (Q := fun _ => Pn n0); [exact (Hm n0 N0) | intros a; exact (Hf a n0 N0)]. Qed.
Lemma kQn_bindM : forall {A B} (m : AM A) (f : A -> AM B), kQn m -> (forall a, kM p (f a)) -> kQn (abind m f).
Proof. intros A B m f Hm Hf n0 N0. apply (HL_bind p) with (Q := fun _ => Mn n0); [exact (Hm n0 N0) | intros a; exact (Hf a n0 N0)]. Qed.
Lemma kCn_bindP : forall {A B} (m : AM A) (f : A -> AM B), kPn m -> (forall a, kCn (f a)) -> kCn (abind m f).
Proof.
  intros A B m f Hm Hf n0 N0. apply (HL_bind p) with (Q := fun _ => Pn n0); [| intros a; exact (Hf a n0 N0)].
  apply (HL_conseq p) with (P := Pn n0) (Q := fun _ => Pn n0) (L := Mn n0); [exact (Hm n0 N0) | auto | auto | auto].
Qed.
Lemma kCn_bindT : forall {A B} (m : AM A) (f : A -> AM B), kCn m -> (forall a, kTn (f a)) -> kCn (abind m f).
Proof. intros A B m f Hm Hf n0 N0. apply (HL_bind p) with (Q := fun _ _ => True); [exact (Hm n0 N0) | intros a; exact (Hf a)]. Qed.
Lemma kTn_bind : forall {A B} (m : AM A) (f : A -> AM B), kTn m -> (forall a, kTn (f a)) -> kTn (abind m f).
Proof. intros A B m f Hm Hf. apply (HL_bind p) with (Q := fun _ _ => True); [exact Hm | intros a; exact (Hf a)]. Qed.
Lemma kQn_kCn : forall {A} (m : AM A), kQn m -> kCn m.
Proof. intros A m H n0 N0. apply (HL_conseq p) with (P := Pn n0) (Q := fun _ => Mn n0) (L := Mn n0); [exact (H n0 N0) | auto | auto | auto]. Qed.
Lemma kM_kQn : forall {A} (m : AM A), kM p m -> kQn m.
Proof. intros A m H n0 N0. apply (HL_conseq p) with (P := Mn n0) (Q := fun _ => Mn n0) (L := Mn n0); [exact (H n0 N0) | exact (Pn_Mn n0) | auto | auto]. Qed.
Lemma kPn_if : forall {A} (b : bool) (m1 m2 : AM A), kPn m1 -> kPn m2 -> kPn (if b then m1 else m2). Proof. intros A b; destruct b; auto. Qed.
Lemma kQn_if : forall {A} (b : bool) (m1 m2 : AM A), kQn m1 -> kQn m2 -> kQn (if b then m1 else m2). Proof. intros A b; destruct b; auto. Qed.
Lemma kCn_if : forall {A} (b : bool) (m1 m2 : AM A), kCn m1 -> kCn m2 -> kCn (if b then m1 else m2). Proof. intros A b; destruct b; auto. Qed.
Lemma kTn_if : forall {A} (b : bool) (m1 m2 : AM A), kTn m1 -> kTn m2 -> kTn (if b then m1 else m2). Proof. intros A b; destruct b; auto. Qed.

 
Lemma kTn_aret : forall {A} (a : A), kTn (aret a). Proof. intros A a w _. split; [exact I | reflexivity]. Qed.
Lemma kTn_gs : forall {A} (f : inflate_state -> A), kTn (gs f). Proof. intros A f w _. split; [exact I | reflexivity]. Qed.
Lemma kTn_us : forall f, kTn (us f). Proof. intros f w _. split; [exact I | reflexivity]. Qed.

 
Lemma kPn_aret : forall {A} (a : A), kPn (aret a). Proof. intros A a n0 N0 w H. split; [exact H| reflexivity]. Qed.
Lemma kPn_gs : forall {A} (f : inflate_state -> A), kPn (gs f). Proof. intros A f n0 N0 w H. split; [exact H| reflexivity]. Qed.
Lemma kPn_gc : forall {A} (f : icall -> A), (forall c, f (cpad p c) = f c) -> kPn (gc f).
Proof. intros A f Hf n0 N0 w H. split; [exact H|]. unfold gc. cbn [spad w_c]. rewrite Hf. reflexivity. Qed.
Lemma kPn_gr : forall {A} (f : iregs -> A), kPn (gr f). Proof. intros A f n0 N0 w H. split; [exact H| reflexivity]. Qed.
Lemma kPn_uc : forall f, (forall c, f (cpad p c) = cpad p (f c)) -> kPn (uc f).
Proof. intros f Hf n0 N0 w H. split; [exact H|]. unfold uc, wset_c. cbn [spad w_s w_c w_r]. rewrite Hf. reflexivity. Qed.
Lemma kPn_us : forall f, (forall s, 0 <= is_length s -> 0 <= is_length (f s)) -> kPn (us f).
Proof. intros f Hf n0 N0 w (A & B & C & D). split; [exact (conj A (conj B (conj C (Hf _ D))))| reflexivity]. Qed.
Lemma kPn_ur : forall f, (forall r, ir_next (f r) = ir_next r /\ ir_have (f r) = ir_have r /\ ir_left (f r) = ir_left r) ->
  kPn (ur f).
Proof.
  intros f Hf n0 N0 w (A & B & C & D). destruct (Hf (w_r w)) as (E1 & E2 & E3). split; [| reflexivity].
  change (Pn n0 (wset_r w (f (w_r w)))). unfold Pn. cbn [w_r w_s wset_r]. rewrite E1, E2, E3.
  exact (conj A (conj B (conj C D))).
Qed.
Lemma kPn_areturn : forall {A} rc, kPn (@areturn A rc). Proof. intros A rc n0 N0 w _. split; [exact I| reflexivity]. Qed.
Lemma kPn_aleave : forall {A}, kPn (@aleave A). Proof. intros A n0 N0 w H. split; [exact (proj1 H)| reflexivity]. Qed.
Lemma kPn_PULLBYTE : kPn PULLBYTE.
Proof.
  intros n0 N0 w (A & B & C & D). unfold PULLBYTE. cbn [spad w_r]. destruct (ir_have (w_r w) =? 0) eqn:EH;
    [split; [exact A| reflexivity]|].
  split.
  - unfold Pn. cbn [w_r w_s wset_r ir_next ir_have ir_left]. pose proof (wrap32_range (ir_have (w_r w) - 1)). lia.
  - cbn [spad w_c w_s w_r cpad ic_input icset_input wset_r fres]. rewrite arr_get_padp by lia. reflexivity.
Qed.
Lemma kPn_NEEDBITS_k : forall k n, kPn (NEEDBITS_k k n).
Proof.
  induction k as [|k IH]; intros n; cbn [NEEDBITS_k]; [apply kPn_aret|].
  apply kPn_bind; [apply kPn_gr|]. intros b. apply kPn_if; [| apply kPn_aret].
  apply kPn_bind; [apply kPn_PULLBYTE | intros ?; apply IH].
Qed.
Lemma kPn_NEEDBITS : forall n, kPn (NEEDBITS n). Proof. intros n. apply kPn_NEEDBITS_k. Qed.
Lemma kPn_BITS : forall n, kPn (BITS n). Proof. intros n. apply kPn_gr. Qed.
Lemma kPn_HOLD : kPn HOLD. Proof. apply kPn_gr. Qed.
Lemma kPn_DROPBITS : forall n, kPn (DROPBITS n). Proof. intros n. apply kPn_ur. intros r. cbn. repeat split. Qed.
Lemma kPn_INITBITS : kPn INITBITS. Proof. apply kPn_ur. intros r. cbn. repeat split. Qed.
Lemma kPn_BYTEBITS : kPn BYTEBITS. Proof. apply kPn_ur. intros r. cbn. repeat split. Qed.
Lemma kPn_set_mode : forall m, kPn (set_mode m). Proof. intros m. apply kPn_us. intros s H. exact H. Qed.
Lemma kPn_set_msg : forall m, kPn (set_msg m). Proof. intros m. apply kPn_uc. intros [? ? ? ? ? ? ? ? ? ? ?]. reflexivity. Qed.
Lemma kPn_go_bad : forall m, kPn (go_bad m).
Proof. intros m. unfold go_bad. apply kPn_bind; [apply kPn_set_msg | intros ?; apply kPn_set_mode]. Qed.
Lemma kPn_set_adler_check : forall v, kPn (set_adler_check v).
Proof.
  intros v. unfold set_adler_check. apply kPn_bind; [| intros ?; apply kPn_uc; intros [? ? ? ? ? ? ? ? ? ? ?]; reflexivity].
  apply kPn_us. intros s H. exact H.
Qed.
Lemma kPn_DECODE_k : forall k p' index need, kPn (DECODE_k k p' index need).
Proof.
  induction k as [|k IH]; intros p' index need; cbn [DECODE_k].
  - apply kPn_bind; [apply kPn_HOLD | intros h; apply kPn_gs].
  - apply kPn_bind; [apply kPn_HOLD | intros h]. apply kPn_bind; [apply kPn_gr | intros b]. apply kPn_bind; [apply kPn_gs | intros here].
    apply kPn_if; [apply kPn_aret|]. apply kPn_bind; [apply kPn_PULLBYTE | intros ?; apply IH].
Qed.
Lemma kPn_DECODE1 : forall p' n, kPn (DECODE1 p' n). Proof. intros. apply kPn_DECODE_k. Qed.
Lemma kPn_DECODE2 : forall p' l, kPn (DECODE2 p' l). Proof. intros. apply kPn_DECODE_k. Qed.
Lemma kPn_crc_input : forall copy, kPn (crc_input copy).
Proof.
  intros copy n0 N0 w H. split; [exact H|]. unfold crc_input. cbn [spad w_s w_c w_r cpad ic_input icset_input].
  destruct H as (A & _). rewrite arr_slice_padp by lia. reflexivity.
Qed.
Lemma kPn_CRC2 : forall v, kPn (CRC2 v). Proof. intros v. apply kPn_us. intros s H. exact H. Qed.
Lemma kPn_CRC4 : forall v, kPn (CRC4 v). Proof. intros v. apply kPn_us. intros s H. exact H. Qed.

 
Lemma RESTORE_spad : forall w, RESTORE (spad p w) = spad p (RESTORE w).
Proof. intros [s [? ? ? ? ? ? ? ? ? ? ?] r]. reflexivity. Qed.
Lemma LOAD_spad : forall w, LOAD (spad p w) = spad p (LOAD w).
Proof. intros [s [? ? ? ? ? ? ? ? ? ? ?] r]. reflexivity. Qed.
Lemma kCn_fastmod : kCn (amodify (fun w => LOAD (inflate_fast (RESTORE w)))).
Proof.
  intros n0 N0 w (A & _). split; [exact I|]. unfold amodify. cbn [fres]. rewrite RESTORE_spad, fast_spad, LOAD_spad; [reflexivity|].
  destruct w as [s [? ? ? ? ? ? ? ? ? ? ?] r]. cbn [w_r] in A. cbn. lia.
Qed.
Lemma kCn_aleave : forall {A}, kCn (@aleave A). Proof. intros A n0 N0 w H. split; [exact I| reflexivity]. Qed.

 
Create HintDb ipof_mdb discriminated.
Create HintDb ipof_pdb discriminated.
Create HintDb ipof_qdb discriminated.
Create HintDb ipof_cdb discriminated.
#[local] Hint Resolve kM_aret kM_gs kM_gr kM_us kM_areturn kM_aleave kM_PULLBYTE
  kM_NEEDBITS_k kM_NEEDBITS kM_BITS kM_HOLD kM_DROPBITS kM_INITBITS kM_BYTEBITS kM_set_mode kM_set_msg kM_go_bad
  kM_set_adler_check kM_DECODE_k kM_DECODE1 kM_DECODE2 kM_crc_input kM_CRC2 kM_CRC4 : ipof_mdb.
#[local] Hint Resolve kPn_aret kPn_gs kPn_gr kPn_areturn kPn_aleave kPn_PULLBYTE
  kPn_NEEDBITS_k kPn_NEEDBITS kPn_BITS kPn_HOLD kPn_DROPBITS kPn_INITBITS kPn_BYTEBITS kPn_set_mode kPn_set_msg kPn_go_bad
  kPn_set_adler_check kPn_DECODE_k kPn_DECODE1 kPn_DECODE2 kPn_crc_input kPn_CRC2 kPn_CRC4 : ipof_pdb.
#[local] Hint Resolve kCn_aleave : ipof_cdb.

Local Ltac cpad_eq := intros [? ? ? ? ? ? ? ? ? ? ?]; reflexivity.
Local Ltac m1 :=
  lazymatch goal with
  | |- kM _ (abind _ _) => apply kM_bind; [ | intros ? ]
  | |- kM _ (if _ then _ else _) => apply kM_if
  | |- kM _ (match ?x with _ => _ end) => destruct x
  | |- kM _ (ur _) => apply kM_ur; intros ?; cbn; lia
  | |- kM _ (uc _) => apply kM_uc; cpad_eq
  | |- kM _ (gc _) => apply kM_gc; cpad_eq
  | |- kM _ (amodify RESTORE) =>
      apply kM_amodify; [intros ?; unfold RESTORE; cbn; lia | intros [? [? ? ? ? ? ? ? ? ? ? ?] ?]; reflexivity]
  | |- kM _ (fun _ => _) => apply kM_run; intros [?s [?c0 ?c1 ?c2 ?c3 ?c4 ?c5 ?c6 ?c7 ?c8 ?c9 ?c10] ?r]; cbv beta;
                           cbn [spad cpad w_s w_c w_r ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out
                                ic_total_in ic_total_out ic_adler ic_data_type ic_msg icset_input];
                           repeat match goal with |- context [let '(_, _) := ?e in _] => destruct e end;
                           eexists; eexists; split; [reflexivity | split; [cbn; lia | intros _; reflexivity]]
  | |- kM _ _ => solve [auto 2 with ipof_mdb nocore]
  end.
Local Ltac mcrush := repeat m1.
Local Ltac p1 :=
  lazymatch goal with
  | |- kPn (abind _ _) => apply kPn_bind; [ | intros ? ]
  | |- kPn (if _ then _ else _) => apply kPn_if
  | |- kPn (match ?x with _ => _ end) => destruct x
  | |- kPn (us _) => apply kPn_us; intros ? ?; cbn;
                      first [ assumption | apply (proj2 (Z.land_nonneg _ _)); right; lia
                            | apply (proj1 (wrap32_range _)) | lia ]
  | |- kPn (ur _) => apply kPn_ur; intros ?; cbn; repeat split
  | |- kPn (uc _) => apply kPn_uc; cpad_eq
  | |- kPn (gc _) => apply kPn_gc; cpad_eq
  | |- kPn _ => solve [auto 2 with ipof_pdb nocore]
  end.
Local Ltac pcrush := repeat p1.
Local Ltac q1 :=
  lazymatch goal with
  | |- kQn (abind _ _) => first [ apply kQn_bindP; [ solve [pcrush] | intros ? ]
                                | apply kQn_bindM; [ | intros ?; solve [mcrush] ] ]
  | |- kQn (if _ then _ else _) => apply kQn_if
  | |- kQn (match ?x with _ => _ end) => destruct x
  | |- kQn _ => first [ solve [auto 2 with ipof_qdb nocore] | apply kM_kQn; solve [mcrush] ]
  end.
Local Ltac qcrush := repeat q1.
Local Ltac t1 :=
  lazymatch goal with
  | |- kTn (abind _ _) => apply kTn_bind; [ | intros ? ]
  | |- kTn (if _ then _ else _) => apply kTn_if
  | |- kTn (aret _) => apply kTn_aret
  | |- kTn (gs _) => apply kTn_gs
  | |- kTn (us _) => apply kTn_us
  end.
Local Ltac tcrush := repeat t1.
Local Ltac c1 :=
  lazymatch goal with
  | |- kCn (abind _ _) => first [ apply kCn_bindP; [ solve [pcrush] | intros ? ]
                                | apply kCn_bindT; [ solve [auto 2 with ipof_cdb nocore] | intros ?; solve [tcrush] ] ]
  | |- kCn (if _ then _ else _) => apply kCn_if
  | |- kCn (match ?x with _ => _ end) => destruct x
  | |- kCn _ => first [ solve [auto 2 with ipof_cdb nocore] | apply kQn_kCn; solve [qcrush] ]
  end.
Local Ltac ccrush := repeat c1.

 
Section Arms.
  Variable iv : ivariant.
  Variable flush : Z.

  Lemma kTn_aux : forall f, kTn (aux iv f). Proof. intros f. unfold aux. destruct (iv_aux iv); [apply kTn_us | apply kTn_aret]. Qed.
  Lemma kTn_set_back : forall v, kTn (set_back iv v). Proof. intros v. apply kTn_aux. Qed.
  Lemma kPn_aux : forall f, (forall s, is_length (f s) = is_length s) -> kPn (aux iv f).
  Proof.
    intros f Hf. unfold aux. destruct (iv_aux iv); [| apply kPn_aret]. apply kPn_us. intros s H. rewrite Hf. exact H.
  Qed.
  Lemma kPn_set_back : forall v, kPn (set_back iv v). Proof. intros v. apply kPn_aux. intros s. reflexivity. Qed.
  Lemma kPn_add_back : forall v, kPn (add_back iv v). Proof. intros v. apply kPn_aux. intros s. reflexivity. Qed.
  #[local] Hint Resolve kM_aux kM_set_back kM_add_back : ipof_mdb.
  #[local] Hint Resolve kPn_set_back kPn_add_back : ipof_pdb.
  #[local] Hint Resolve m_DONE m_LENGTH m_CHECK m_LIT m_MATCH m_DISTEXT m_DIST m_LENEXT m_TYPEDO m_TYPE m_DICT m_DICTID
    m_HCRC m_COMMENT m_NAME m_HEAD m_BAD m_MEM m_SYNC : ipof_mdb.

   
  Lemma qn_COPY : kQn arm_COPY.
  Proof.
    intros n0 N0. unfold arm_COPY. apply (HL_gs_eq p). intros w0 [s c r] [<- P]. cbv beta zeta.
    destruct P as (P1 & P2 & P3 & P5). cbn [w_s w_r] in *.
    destruct (negb (is_length s =? 0)); cbv iota; [| split; [exact P1| reflexivity]].
    unfold abind, gr, uc, ur, us, aleave. cbv beta iota zeta.
    cbn [spad cpad w_s w_c w_r wset_r wset_c wset_s ic_input icset_input ic_outbuf]. unfold Mn.
    destruct (Z.ltb_spec (ir_have r) (is_length s)) as [H1|H1];
      [ destruct (Z.ltb_spec (ir_left r) (ir_have r)) as [H2|H2]
      | destruct (Z.ltb_spec (ir_left r) (is_length s)) as [H2|H2] ];
      match goal with |- context [if ?c =? 0 then _ else _] => destruct (Z.eqb_spec c 0) end; cbn;
      (split; [lia| try (rewrite arr_blit_padp by lia); reflexivity]).
  Qed.
  #[local] Hint Resolve qn_COPY : ipof_qdb.
  Lemma qn_EXTRA : kQn arm_EXTRA.
  Proof.
    intros n0 N0. unfold arm_EXTRA. apply (HL_gs_eq p). intros w0. cbv beta.
    apply (HL_bind_kM p); [exact N0| | intros ok; mcrush].
    intros [s c r] [<- P]. destruct P as (P1 & P2 & P3 & P5). cbn [w_s w_r] in *.
    destruct (negb (Z.land (is_flags s) 1024 =? 0)); cbv iota; [| split; [exact P1| reflexivity]].
    unfold abind, gr, gs, aret, ur, us, crc_input. cbv beta iota zeta.
    cbn [spad cpad w_s w_c w_r wset_r wset_c wset_s ic_input icset_input]. unfold Mn.
    destruct (Z.ltb_spec (ir_have r) (is_length s)) as [H1|H1];
      match goal with |- context [if negb (?c =? 0) then _ else _] => destruct (Z.eqb_spec c 0) end; cbn [negb];
      try destruct (hcrc_on s); cbn;
      repeat match goal with |- context [if ?b then _ else _] => destruct b end; cbn;
      (split; [lia| try (rewrite arr_slice_padp by lia); reflexivity]).
  Qed.
  #[local] Hint Resolve qn_EXTRA : ipof_qdb.

   
  Lemma cn_LEN : kCn (arm_LEN iv).
  Proof.
    unfold arm_LEN. apply kCn_bindP; [apply kPn_gr | intros r]. apply kCn_if.
    - apply kCn_bindT; [apply kCn_fastmod | intros u]. apply kTn_bind; [apply kTn_gs | intros s].
      apply kTn_if; [apply kTn_set_back | apply kTn_aret].
    - apply kQn_kCn. apply kM_kQn. mcrush.
  Qed.
  #[local] Hint Resolve cn_LEN : ipof_cdb.
  Lemma cn_LEN_ : kCn (arm_LEN_ iv). Proof. unfold arm_LEN_. ccrush. Qed.
  #[local] Hint Resolve cn_LEN_ : ipof_cdb.
  Lemma pn_set_lens : forall i v, kPn (set_lens i v). Proof. intros. unfold set_lens. pcrush. Qed.
  #[local] Hint Resolve pn_set_lens : ipof_pdb.
  Lemma pn_lens_repeat : forall c l, kPn (lens_repeat c l).
  Proof. intros c l. unfold lens_repeat. apply kPn_us. intros s H. destruct (loopZ _ _ _) as [[? ?] ?]. exact H. Qed.
  #[local] Hint Resolve pn_lens_repeat : ipof_pdb.
  Lemma pn_codelens_body : kPn codelens_body. Proof. unfold codelens_body. pcrush. Qed.
  #[local] Hint Resolve pn_codelens_body : ipof_pdb.
  Lemma pn_codelens_while : forall k, kPn (codelens_while k).
  Proof. induction k as [|k IH]; cbn [codelens_while]; pcrush. Qed.
  #[local] Hint Resolve pn_codelens_while : ipof_pdb.
  Lemma cn_CODELENS : kCn (arm_CODELENS iv flush). Proof. unfold arm_CODELENS. ccrush. Qed.
  #[local] Hint Resolve cn_CODELENS : ipof_cdb.
  Lemma pn_lenlens_while1 : forall k, kPn (lenlens_while1 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while1]; pcrush. Qed.
  #[local] Hint Resolve pn_lenlens_while1 : ipof_pdb.
  Lemma pn_lenlens_while2 : forall k, kPn (lenlens_while2 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while2]; pcrush. Qed.
  #[local] Hint Resolve pn_lenlens_while2 : ipof_pdb.
  Lemma cn_LENLENS : kCn (arm_LENLENS iv flush). Proof. unfold arm_LENLENS. ccrush. Qed.
  #[local] Hint Resolve cn_LENLENS : ipof_cdb.
  Lemma cn_TABLE : kCn (arm_TABLE iv flush). Proof. unfold arm_TABLE. ccrush. Qed.
  #[local] Hint Resolve cn_TABLE : ipof_cdb.
  Lemma qn_COPY_ : kQn arm_COPY_. Proof. unfold arm_COPY_. qcrush. Qed.
  #[local] Hint Resolve qn_COPY_ : ipof_qdb.
  Lemma qn_STORED : kQn (arm_STORED iv flush). Proof. unfold arm_STORED. qcrush. Qed.
  #[local] Hint Resolve qn_STORED : ipof_qdb.
  Lemma qn_EXLEN : kQn arm_EXLEN. Proof. unfold arm_EXLEN. qcrush. Qed.
  #[local] Hint Resolve qn_EXLEN : ipof_qdb.
  Lemma qn_OS : kQn arm_OS. Proof. unfold arm_OS. qcrush. Qed.
  #[local] Hint Resolve qn_OS : ipof_qdb.
  Lemma qn_TIME : kQn arm_TIME. Proof. unfold arm_TIME. qcrush. Qed.
  #[local] Hint Resolve qn_TIME : ipof_qdb.
  Lemma qn_FLAGS : kQn arm_FLAGS. Proof. unfold arm_FLAGS. qcrush. Qed.
  #[local] Hint Resolve qn_FLAGS : ipof_qdb.

   
  Theorem cn_dispatch : kCn (dispatch iv flush).
  Proof. unfold dispatch. ccrush. Qed.
End Arms.

 
Theorem dispatch_spad : forall (iv : ivariant) (flush : Z) (w : iw), Pc w ->
  dispatch iv flush (spad p w) = fres p (dispatch iv flush w).
Proof. intros iv flush w H. exact (proj2 (cn_dispatch iv flush 4 ltac:(lia) w H)). Qed.
End Disp.
