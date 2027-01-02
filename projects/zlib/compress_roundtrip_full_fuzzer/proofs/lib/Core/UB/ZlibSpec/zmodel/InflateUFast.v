(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * UB.spec.zmodel.InflateUFast -- P3 of every size (pc-inflate,           ): the never-wrap fast path agrees with
    the model's on every call whose counts are below 2^32.

    [fast_agree]: from a state where avail_in is 6 .. 2^32 - 1, avail_out is at least 258 and the output count of the
    call (ir_out - avail_out) is in 0 .. 2^32 - 1 with ir_out below 2^32, InflateFastU.inflate_fast equals
    InflateFast.inflate_fast -- provided the model's own result keeps next_in + avail_in and next_out + avail_out
    (the model's call invariant gives that; this file takes it as a premise, so no table fact is needed here).
    - the entry: last, beg and end are below 2^32, so wrap32 is the identity on them;
    - each trip: the distance check reads out - beg at the trip's start, where beg <= out < end <= beg + 2^32
      ([trip_agree], via [dodist_agree] / [dolen_agree]); out never decreases ([trip_out_mono]);
    - the exit: both avail values are next + avail - the final pointer, which the premise puts in range. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.InflateFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateFastU.
Import ListNotations.
Local Open Scope Z_scope.


(** ** iterZ with an invariant: two step functions that agree on the invariant give the same loop *)
Lemma iterK_nat_ext_inv : forall {A B} (I : A -> Prop) n (f g : A -> A + B) a,
  (forall a, I a -> f a = g a) -> (forall a a', I a -> g a = inl a' -> I a') -> I a ->
  iterK_nat n f a = iterK_nat n g a.
Proof.
  intros A B I n. induction n as [|n IH]; intros f g a Hfg Hi Ha; cbn [iterK_nat]; [reflexivity|].
  rewrite (Hfg a Ha). destruct (g a) as [a'|b] eqn:E; [| reflexivity].
  apply IH; [exact Hfg | exact Hi | exact (Hi a a' Ha E)].
Qed.

Lemma iterZ_ext_inv : forall {A B} (I : A -> Prop) n (f g : A -> A + B) (d : A -> B) a,
  (forall a, I a -> f a = g a) -> (forall a a', I a -> g a = inl a' -> I a') -> I a ->
  iterZ n f d a = iterZ n g d a.
Proof.
  intros A B I n f g d a Hfg Hi Ha. rewrite !iterZ_nat.
  rewrite (iterK_nat_ext_inv I (Z.to_nat n) f g a Hfg Hi Ha). reflexivity.
Qed.

(** ** f_out through the pure fast steps *)
Lemma fout_fdrop : forall f op, f_out (fdrop f op) = f_out f. Proof. reflexivity. Qed.
Lemma fout_fpull : forall x f, f_out (fpull x f) = f_out f. Proof. reflexivity. Qed.
Lemma fout_fpull2 : forall x f, f_out (fpull2_if x f) = f_out f.
Proof. intros x f. unfold fpull2_if. destruct (f_bits f <? 15); reflexivity. Qed.

Lemma loopZ_mono : forall {A} (m : A -> Z) n (step : A -> bool * A) a,
  (forall a, m a <= m (snd (step a))) -> m a <= m (loopZ n step a).
Proof.
  intros A m n step a H. unfold loopZ. rewrite iterZ_nat. generalize (Z.to_nat n) as k. revert a.
  intros a k. revert a. induction k as [|k IH]; intros a; cbn [iterK_nat]; [lia|].
  pose proof (H a) as Ha. destruct (step a) as [c a'] eqn:E. cbn [snd] in Ha.
  destruct c; [| exact Ha].
  apply (Z.le_trans _ _ _ Ha). specialize (IH a'). destruct (iterK_nat k _ a'); exact IH.
Qed.

Lemma fout_cp1 : forall x f, f_out (cp1 x f) = f_out f + 1. Proof. reflexivity. Qed.

Lemma fout_copy_op : forall x f, f_out f <= f_out (copy_op x f).
Proof.
  intros x f. unfold copy_op. apply (loopZ_mono f_out). intros a. cbn [snd]. cbv zeta. cbn [f_out fset_op cp1 fset_from fset_out fset_ob].
  lia.
Qed.

Lemma fout_copy_while3 : forall x f, f_out f <= f_out (copy_while3 x f).
Proof.
  intros x f. unfold copy_while3. apply (loopZ_mono f_out). intros a.
  destruct (2 <? f_len a); cbn [snd]; [cbn [f_out fset_len cp1 fset_from fset_out fset_ob]; lia | lia].
Qed.

Lemma fout_copy_do3 : forall x f, f_out f <= f_out (copy_do3 x f).
Proof.
  intros x f. unfold copy_do3. apply (loopZ_mono f_out). intros a. cbn [snd]. cbv zeta.
  cbn [f_out fset_len cp1 fset_from fset_out fset_ob]. lia.
Qed.

Lemma fout_copy_tail : forall x f, f_out f <= f_out (copy_tail x f).
Proof.
  intros x f. unfold copy_tail. destruct (negb (f_len f =? 0)); [| lia]. cbv zeta.
  destruct (1 <? f_len (cp1 x f)); cbn [f_out cp1 fset_from fset_out fset_ob]; lia.
Qed.

Definition fsf (r : fstep) : ffs := match r with FCont f => f | FBreak f _ _ => f end.

Ltac fo_new P :=
  lazymatch type of P with
  | _ <= ?R => lazymatch goal with _ : _ <= R |- _ => fail | _ => pose proof P end
  end.
Ltac fo_t := repeat first
  [ progress cbn [fsf f_out fset_in fset_out fset_hold fset_bits fset_len fset_dist fset_op fset_from fset_ob] in *
  | rewrite fout_fdrop in * | rewrite fout_fpull in * | rewrite fout_fpull2 in *
  | match goal with
    | |- context [f_out (copy_op ?x ?f)] => fo_new (fout_copy_op x f)
    | _ : context [f_out (copy_op ?x ?f)] |- _ => fo_new (fout_copy_op x f)
    | |- context [f_out (copy_while3 ?x ?f)] => fo_new (fout_copy_while3 x f)
    | _ : context [f_out (copy_while3 ?x ?f)] |- _ => fo_new (fout_copy_while3 x f)
    | |- context [f_out (copy_do3 ?x ?f)] => fo_new (fout_copy_do3 x f)
    | _ : context [f_out (copy_do3 ?x ?f)] |- _ => fo_new (fout_copy_do3 x f)
    | |- context [f_out (copy_tail ?x ?f)] => fo_new (fout_copy_tail x f)
    | _ : context [f_out (copy_tail ?x ?f)] |- _ => fo_new (fout_copy_tail x f)
    end ].

(** ** the distance check: the model's wrap32 (out - beg) is out - beg when it is in range *)
Definition ORNG (x : ffx) (f : ffs) : Prop := 0 <= f_out f - x_beg x < 2 ^ 32.

Lemma orng_out : forall x f g, f_out g = f_out f -> ORNG x f -> ORNG x g.
Proof. intros x f g E H. unfold ORNG in *. rewrite E. exact H. Qed.

Ltac site_t H f0 :=
  match goal with
  | |- context [wrap32 (f_out ?F - x_beg ?X)] =>
      let E := fresh "E" in
      assert (E : f_out F = f_out f0) by (clear; repeat match goal with |- context [if ?b then _ else _] => destruct b end;
                                          reflexivity);
      rewrite (wrap32_id (f_out F - x_beg X)) by (rewrite E; unfold ORNG in H; lia); clear E
  end.

Lemma dodist_agree : forall k x s here f, ORNG x f -> InflateFastU.dodist k x s here f = dodist k x s here f.
Proof.
  induction k as [|k IH]; intros x s here f H; [reflexivity|].
  cbn [InflateFastU.dodist dodist].
  destruct (negb (Z.land (code_op here) 16 =? 0)).
  - site_t H f. reflexivity.
  - destruct (Z.land (code_op here) 64 =? 0); [| reflexivity].
    apply IH. apply (orng_out x f); [reflexivity | exact H].
Qed.

Lemma dolen_agree : forall k x s here f, ORNG x f -> InflateFastU.dolen k x s here f = dolen k x s here f.
Proof.
  induction k as [|k IH]; intros x s here f H; [reflexivity|].
  cbn [InflateFastU.dolen dolen].
  destruct (code_op here =? 0); [reflexivity|].
  destruct (negb (Z.land (code_op here) 16 =? 0)).
  - apply dodist_agree. eapply orng_out; [| exact H].
    destruct (negb (Z.land (code_op here) 15 =? 0)); fo_t; [| reflexivity].
    destruct (f_bits _ <? _); reflexivity.
  - destruct (Z.land (code_op here) 64 =? 0); [| reflexivity].
    apply IH. apply (orng_out x f); [reflexivity | exact H].
Qed.

Lemma trip_agree : forall x s f, ORNG x f -> InflateFastU.fast_trip x s f = fast_trip x s f.
Proof.
  intros x s f H. unfold InflateFastU.fast_trip, fast_trip. apply dolen_agree. eapply orng_out; [| exact H]. apply
    fout_fpull2.
Qed.

(** out never decreases along a trip *)
(** [from <= out] is kept by each step of the distance part; the search below follows the head of the state. *)
Local Definition UP (n : Z) (f : ffs) : Prop := n <= f_out f.
Local Lemma up_dist : forall n f v, UP n f -> UP n (fset_dist f v). Proof. intros n f v H. exact H. Qed.
Local Lemma up_op : forall n f v, UP n f -> UP n (fset_op f v). Proof. intros n f v H. exact H. Qed.
Local Lemma up_from : forall n f v, UP n f -> UP n (fset_from f v). Proof. intros n f v H. exact H. Qed.
Local Lemma up_len : forall n f v, UP n f -> UP n (fset_len f v). Proof. intros n f v H. exact H. Qed.
Local Lemma up_fdrop : forall n f op, UP n f -> UP n (fdrop f op). Proof. intros n f op H. exact H. Qed.
Local Lemma up_fpull : forall n x f, UP n f -> UP n (fpull x f). Proof. intros n x f H. exact H. Qed.
Local Lemma up_copy_op : forall n x f, UP n f -> UP n (copy_op x f).
Proof. intros n x f H. exact (Z.le_trans _ _ _ H (fout_copy_op x f)). Qed.
Local Lemma up_copy_while3 : forall n x f, UP n f -> UP n (copy_while3 x f).
Proof. intros n x f H. exact (Z.le_trans _ _ _ H (fout_copy_while3 x f)). Qed.
Local Lemma up_copy_do3 : forall n x f, UP n f -> UP n (copy_do3 x f).
Proof. intros n x f H. exact (Z.le_trans _ _ _ H (fout_copy_do3 x f)). Qed.
Local Lemma up_copy_tail : forall n x f, UP n f -> UP n (copy_tail x f).
Proof. intros n x f H. exact (Z.le_trans _ _ _ H (fout_copy_tail x f)). Qed.
Local Lemma up_if : forall n (b : bool) f g, UP n f -> UP n g -> UP n (if b then f else g).
Proof. intros n b f g Hf Hg. destruct b; assumption. Qed.
Local Lemma up_step_if : forall n (b : bool) r1 r2, UP n (fsf r1) -> UP n (fsf r2) -> UP n (fsf (if b then r1 else r2)).
Proof. intros n b r1 r2 H1 H2. destruct b; assumption. Qed.
Local Lemma up_cont : forall n f, UP n f -> UP n (fsf (FCont f)). Proof. intros n f H. exact H. Qed.
Local Lemma up_break : forall n f m s, UP n f -> UP n (fsf (FBreak f m s)). Proof. intros n f m s H. exact H. Qed.
Local Ltac up_go :=
  lazymatch goal with
  | |- UP _ (fsf (if _ then _ else _)) => apply up_step_if; up_go
  | |- UP _ (fsf (FCont _)) => apply up_cont; up_go
  | |- UP _ (fsf (FBreak _ _ _)) => apply up_break; up_go
  | |- UP _ (if _ then _ else _) => apply up_if; up_go
  | |- UP _ (fset_dist _ _) => apply up_dist; up_go
  | |- UP _ (fset_op _ _) => apply up_op; up_go
  | |- UP _ (fset_from _ _) => apply up_from; up_go
  | |- UP _ (fset_len _ _) => apply up_len; up_go
  | |- UP _ (fdrop _ _) => apply up_fdrop; up_go
  | |- UP _ (fpull _ _) => apply up_fpull; up_go
  | |- UP _ (copy_op _ _) => apply up_copy_op; up_go
  | |- UP _ (copy_while3 _ _) => apply up_copy_while3; up_go
  | |- UP _ (copy_do3 _ _) => apply up_copy_do3; up_go
  | |- UP _ (copy_tail _ _) => apply up_copy_tail; up_go
  | |- _ => assumption
  end.

Lemma dodist_mono : forall k x s here f, f_out f <= f_out (fsf (dodist k x s here f)).
Proof.
  induction k as [|k IH]; intros x s here f; cbn [dodist]; [cbn [fsf]; lia|].
  destruct (negb (Z.land (code_op here) 16 =? 0)).
  - cbv zeta. pose proof (Z.le_refl _ : UP (f_out f) f) as H.
    lazymatch goal with |- _ <= f_out ?g => change (UP (f_out f) g) end. up_go.
  - destruct (Z.land (code_op here) 64 =? 0); [| cbn [fsf]; fo_t; lia].
    etransitivity; [| apply IH]. fo_t. lia.
Qed.

Lemma dolen_mono : forall k x s here f, f_out f <= f_out (fsf (dolen k x s here f)).
Proof.
  induction k as [|k IH]; intros x s here f; cbn [dolen]; [cbn [fsf]; lia|].
  destruct (code_op here =? 0); [cbn [fsf]; fo_t; lia|].
  destruct (negb (Z.land (code_op here) 16 =? 0)).
  - etransitivity; [| apply dodist_mono]. fo_t.
    destruct (negb (Z.land (code_op here) 15 =? 0)); fo_t; [| lia].
    destruct (f_bits _ <? _); fo_t; lia.
  - destruct (Z.land (code_op here) 64 =? 0); [| destruct (negb (Z.land (code_op here) 32 =? 0)); cbn [fsf]; fo_t; lia].
    etransitivity; [| apply IH]. fo_t. lia.
Qed.

Lemma trip_out_mono : forall x s f, f_out f <= f_out (fsf (fast_trip x s f)).
Proof.
  intros x s f. unfold fast_trip. etransitivity; [| apply dolen_mono]. rewrite fout_fpull2. lia.
Qed.

(** ** the loop *)
Lemma fast_loop_agree : forall x s n (d : ffs -> ffs * option (Z * option Z)) f0,
  x_beg x <= f_out f0 -> f_out f0 - x_beg x < 2 ^ 32 -> x_end x - x_beg x <= 2 ^ 32 ->
  iterZ n (fun f => match InflateFastU.fast_trip x s f with
                    | FCont f' => if (f_in f' <? x_last x) && (f_out f' <? x_end x) then inl f' else inr (f', None)
                    | FBreak f' mode msg => inr (f', Some (mode, msg))
                    end) d f0
  = iterZ n (fun f => match fast_trip x s f with
                      | FCont f' => if (f_in f' <? x_last x) && (f_out f' <? x_end x) then inl f' else inr (f', None)
                      | FBreak f' mode msg => inr (f', Some (mode, msg))
                      end) d f0.
Proof.
  intros x s n d f0 H1 H2 H3.
  apply (iterZ_ext_inv (fun f => x_beg x <= f_out f /\ (f_out f = f_out f0 \/ f_out f < x_end x))).
  - intros f [A B]. cbv beta. rewrite trip_agree; [reflexivity|]. unfold ORNG. destruct B as [B|B]; lia.
  - intros f f' [A _] E. cbv beta in E. pose proof (trip_out_mono x s f) as M.
    destruct (fast_trip x s f) as [g|g md ms]; cbv iota in E; [| discriminate E].
    destruct ((f_in g <? x_last x) && (f_out g <? x_end x)) eqn:C; [| discriminate E].
    injection E as <-. apply andb_true_iff in C as [_ C]. apply Z.ltb_lt in C. cbn [fsf] in M.
    split; [lia | right; exact C].
  - split; [exact H1 | left; reflexivity].
Qed.

(** ** the call *)
Theorem fast_agree : forall w NO,
  let c := w_c w in let r := w_r w in
  6 <= ic_avail_in c < 2 ^ 32 -> 258 <= ic_avail_out c -> ic_avail_out c <= ir_out r < 2 ^ 32 ->
  0 <= ic_next_out c -> ic_next_out c + ic_avail_out c <= NO < 2 ^ 32 ->
  ic_next_in (w_c (inflate_fast w)) + ic_avail_in (w_c (inflate_fast w)) = ic_next_in c + ic_avail_in c ->
  ic_next_out (w_c (inflate_fast w)) + ic_avail_out (w_c (inflate_fast w)) = NO ->
  InflateFastU.inflate_fast w = inflate_fast w.
Proof.
  intros [s c r] NO. cbv zeta. cbn [w_c w_r]. intros Hi Ho Hr HN0 HNO Pin Pout.
  unfold InflateFastU.inflate_fast. unfold inflate_fast in Pin, Pout |- *. cbv zeta in Pin, Pout |- *.
  cbn [w_s w_c w_r] in Pin, Pout |- *.
  rewrite (wrap32_id (ic_avail_in c - 5)) in Pin, Pout |- * by lia.
  rewrite (wrap32_id (ir_out r - ic_avail_out c)) in Pin, Pout |- * by lia.
  rewrite (wrap32_id (ic_avail_out c - 257)) in Pin, Pout |- * by lia.
  rewrite fast_loop_agree by (cbn [x_beg x_end f_out]; lia).
  destruct (iterZ _ _ _ _) as [f mm].
  destruct mm as [[md [ms|]]|];
    cbn [w_c ic_next_in ic_avail_in ic_next_out ic_avail_out icset_avail_in icset_avail_out icset_next_in
         icset_next_out icset_outbuf icset_msg] in Pin, Pout;
    cbn [x_last x_end] in Pin, Pout |- *;
    match goal with |- context [icset_avail_in ?C (wrap32 ?A)] =>
      assert (WA : wrap32 A = A) by (revert Pin; clear; destruct (_ <? _); intros; lia); rewrite WA end;
    match goal with |- context [icset_avail_out ?C (wrap32 ?A)] =>
      assert (WB : wrap32 A = A)
        by (revert Pout; cbn [f_out fset_hold fset_bits fset_in];
            match goal with |- _ -> wrap32 (if (?a <? ?b) then _ else _) = _ => destruct (Z.ltb_spec a b) end; intros;
            match goal with |- wrap32 ?A' = _ => rewrite (wrap32_mod A') in Pout |- *;
              pose proof (Z.div_mod A' (2 ^ 32) ltac:(lia)); pose proof (Z.mod_pos_bound A' (2 ^ 32) ltac:(lia)) end;
            lia);
      rewrite WB end;
    reflexivity.
Qed.

(** the fast path keeps the output buffer's length *)
Lemma loopZ_inv : forall {A} (I : A -> Prop) n (step : A -> bool * A) a,
  (forall a, I a -> I (snd (step a))) -> I a -> I (loopZ n step a).
Proof.
  intros A I n step a H Ha. unfold loopZ. rewrite iterZ_nat. generalize (Z.to_nat n) as k. revert a Ha.
  intros a Ha k. revert a Ha. induction k as [|k IH]; intros a Ha; cbn [iterK_nat]; [exact Ha|].
  pose proof (H a Ha) as Hs. destruct (step a) as [c a'] eqn:E. cbn [snd] in Hs.
  destruct c; [specialize (IH a' Hs); destruct (iterK_nat k _ a'); exact IH | exact Hs].
Qed.

Definition OBL (L : Z) (f : ffs) : Prop := arr_len (f_ob f) = L.
Lemma obl_cp1 : forall L x f, OBL L f -> OBL L (cp1 x f).
Proof. intros L x f H. unfold OBL, cp1 in *. cbv zeta. cbn [f_ob fset_from fset_out fset_ob]. rewrite arr_len_set. exact H. Qed.
Lemma obl_copy_op : forall L x f, OBL L f -> OBL L (copy_op x f).
Proof.
  intros L x f H. unfold copy_op. apply loopZ_inv; [| exact H]. intros a Ha. cbn [snd]. cbv zeta.
  unfold OBL. cbn [f_ob fset_op]. apply obl_cp1. exact Ha.
Qed.
Lemma obl_set_len : forall L f v, OBL L f -> OBL L (fset_len f v). Proof. intros L f v H. exact H. Qed.
Lemma obl_copy_while3 : forall L x f, OBL L f -> OBL L (copy_while3 x f).
Proof.
  intros L x f H. unfold copy_while3. apply loopZ_inv; [| exact H]. intros a Ha.
  destruct (2 <? f_len a); cbn [snd]; [| exact Ha]. apply obl_set_len, obl_cp1, obl_cp1, obl_cp1. exact Ha.
Qed.
Lemma obl_copy_do3 : forall L x f, OBL L f -> OBL L (copy_do3 x f).
Proof.
  intros L x f H. unfold copy_do3. apply loopZ_inv; [| exact H]. intros a Ha. cbn [snd]. cbv zeta.
  apply obl_set_len, obl_cp1, obl_cp1, obl_cp1. exact Ha.
Qed.
Lemma obl_copy_tail : forall L x f, OBL L f -> OBL L (copy_tail x f).
Proof.
  intros L x f H. unfold copy_tail. destruct (negb (f_len f =? 0)); [| exact H]. cbv zeta.
  destruct (1 <? f_len (cp1 x f)); [apply obl_cp1|]; apply obl_cp1; exact H.
Qed.

Lemma obl_fdrop : forall L f op, OBL L f -> OBL L (fdrop f op). Proof. intros L f op H. exact H. Qed.
Lemma obl_fpull : forall L x f, OBL L f -> OBL L (fpull x f). Proof. intros L x f H. exact H. Qed.
Lemma obl_fpull2 : forall L x f, OBL L f -> OBL L (fpull2_if x f).
Proof. intros L x f H. unfold fpull2_if. destruct (f_bits f <? 15); exact H. Qed.
Lemma obl_set_in : forall L f v, OBL L f -> OBL L (fset_in f v). Proof. intros L f v H. exact H. Qed.
Lemma obl_set_out : forall L f v, OBL L f -> OBL L (fset_out f v). Proof. intros L f v H. exact H. Qed.
Lemma obl_set_hold : forall L f v, OBL L f -> OBL L (fset_hold f v). Proof. intros L f v H. exact H. Qed.
Lemma obl_set_bits : forall L f v, OBL L f -> OBL L (fset_bits f v). Proof. intros L f v H. exact H. Qed.
Lemma obl_set_dist : forall L f v, OBL L f -> OBL L (fset_dist f v). Proof. intros L f v H. exact H. Qed.
Lemma obl_set_op : forall L f v, OBL L f -> OBL L (fset_op f v). Proof. intros L f v H. exact H. Qed.
Lemma obl_set_from : forall L f v, OBL L f -> OBL L (fset_from f v). Proof. intros L f v H. exact H. Qed.
Lemma obl_set_ob : forall L f i v, OBL L f -> OBL L (fset_ob f (arr_set (f_ob f) i v)).
Proof. intros L f i v H. unfold OBL in *. cbn [f_ob fset_ob]. rewrite arr_len_set. exact H. Qed.

(** only the ifs at the head of the term are split: the ones inside arguments are covered by the lemmas *)
Local Lemma obl_if : forall L (b : bool) f g, OBL L f -> OBL L g -> OBL L (if b then f else g).
Proof. intros L b f g Hf Hg. destruct b; assumption. Qed.
Local Lemma obl_step_if : forall L (b : bool) r1 r2,
  OBL L (fsf r1) -> OBL L (fsf r2) -> OBL L (fsf (if b then r1 else r2)).
Proof. intros L b r1 r2 H1 H2. destruct b; assumption. Qed.
Ltac obl_f :=
  lazymatch goal with
  | |- OBL _ (copy_op _ _) => apply obl_copy_op; obl_f
  | |- OBL _ (copy_while3 _ _) => apply obl_copy_while3; obl_f
  | |- OBL _ (copy_do3 _ _) => apply obl_copy_do3; obl_f
  | |- OBL _ (copy_tail _ _) => apply obl_copy_tail; obl_f
  | |- OBL _ (cp1 _ _) => apply obl_cp1; obl_f
  | |- OBL _ (fdrop _ _) => apply obl_fdrop; obl_f
  | |- OBL _ (fpull _ _) => apply obl_fpull; obl_f
  | |- OBL _ (fpull2_if _ _) => apply obl_fpull2; obl_f
  | |- OBL _ (fset_in _ _) => apply obl_set_in; obl_f
  | |- OBL _ (fset_out _ _) => apply obl_set_out; obl_f
  | |- OBL _ (fset_hold _ _) => apply obl_set_hold; obl_f
  | |- OBL _ (fset_bits _ _) => apply obl_set_bits; obl_f
  | |- OBL _ (fset_len _ _) => apply obl_set_len; obl_f
  | |- OBL _ (fset_dist _ _) => apply obl_set_dist; obl_f
  | |- OBL _ (fset_op _ _) => apply obl_set_op; obl_f
  | |- OBL _ (fset_from _ _) => apply obl_set_from; obl_f
  | |- OBL _ (fset_ob _ _) => apply obl_set_ob; obl_f
  | |- OBL _ (if _ then _ else _) => apply obl_if; obl_f
  | |- _ => assumption
  end.
Ltac obl_go :=
  lazymatch goal with
  | |- OBL _ (fsf (if _ then _ else _)) => apply obl_step_if; obl_go
  | |- OBL _ (fsf (FCont _)) => cbn [fsf]; obl_f
  | |- OBL _ (fsf (FBreak _ _ _)) => cbn [fsf]; obl_f
  | |- _ => idtac
  end.

Lemma dodist_obl : forall k L x s here f, OBL L f -> OBL L (fsf (dodist k x s here f)).
Proof.
  induction k as [|k IH]; intros L x s here f H; cbn [dodist]; [exact H|].
  cbv zeta. destruct (negb (Z.land (code_op here) 16 =? 0)); [obl_go|].
  destruct (Z.land (code_op here) 64 =? 0); [apply IH; obl_f | obl_go].
Qed.

Lemma dolen_obl : forall k L x s here f, OBL L f -> OBL L (fsf (dolen k x s here f)).
Proof.
  induction k as [|k IH]; intros L x s here f H; cbn [dolen]; [exact H|].
  cbv zeta. destruct (code_op here =? 0); [obl_go|].
  destruct (negb (Z.land (code_op here) 16 =? 0)); [apply dodist_obl; obl_f|].
  destruct (Z.land (code_op here) 64 =? 0); [apply IH; obl_f | obl_go].
Qed.

Lemma trip_obl : forall L x s f, OBL L f -> OBL L (fsf (fast_trip x s f)).
Proof. intros L x s f H. unfold fast_trip. apply dolen_obl. apply obl_fpull2. exact H. Qed.

Lemma fast_outbuf_len : forall w, arr_len (ic_outbuf (w_c (inflate_fast w))) = arr_len (ic_outbuf (w_c w)).
Proof.
  intros [s c r]. unfold inflate_fast. cbv zeta. cbn [w_c w_s w_r].
  set (L := arr_len (ic_outbuf c)).
  match goal with |- context [iterZ ?n ?st ?d ?f0] =>
    assert (HI : OBL L (fst (iterZ n st d f0)));
    [ rewrite iterZ_nat; generalize (Z.to_nat n) as k; intros k;
      assert (H0 : OBL L f0) by (unfold OBL; reflexivity); revert H0; generalize f0;
      induction k as [|k IH]; intros g Hg; cbn [iterK_nat]; [exact Hg|];
      match goal with |- context [fast_trip ?x s g] => pose proof (trip_obl L x s g Hg) as T;
        destruct (fast_trip x s g) as [g'|g' md ms] end; cbn [fsf] in T;
      [ destruct (_ && _); [apply IH; exact T | exact T] | exact T ]
    | ] end.
  destruct (iterZ _ _ _ _) as [f mm]. cbn [fst] in HI. unfold OBL in HI.
  destruct mm as [[md [ms|]]|]; cbn [w_c ic_outbuf icset_msg icset_avail_out icset_avail_in icset_next_out icset_next_in
                                    icset_outbuf]; exact HI.
Qed.

Lemma fast_length : forall w, is_length (w_s (inflate_fast w)) = is_length (w_s w).
Proof.
  intros [s c r]. unfold inflate_fast. cbv zeta. cbn [w_s].
  destruct (iterZ _ _ _ _) as [f [[md [ms|]]|]]; reflexivity.
Qed.
Lemma fast_regs : forall w, w_r (inflate_fast w) = w_r w.
Proof.
  intros [s c r]. unfold inflate_fast. cbv zeta. cbn [w_r].
  destruct (iterZ _ _ _ _) as [f [[md [ms|]]|]]; reflexivity.
Qed.

(** the fast path never changes the input array *)
Lemma fast_input : forall w, ic_input (w_c (inflate_fast w)) = ic_input (w_c w).
Proof.
  intros [s c r]. unfold inflate_fast. cbv zeta. cbn [w_c].
  destruct (iterZ _ _ _ _) as [f [[md [ms|]]|]]; reflexivity.
Qed.
