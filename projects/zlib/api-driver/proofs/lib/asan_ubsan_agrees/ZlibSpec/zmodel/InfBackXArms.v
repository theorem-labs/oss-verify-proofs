(** * spec/zmodel/InfBackXArms — BK_EXTRA and BK_OUT: every step of inflateBack's loop keeps [bk_xinv] when it goes
    on and leaves [bk_oinv] when it stops (g-residue,           ;        's        /        pieces)

    At the DSL's in() / out(): [GS b] is [bk_finv] ([FI] at InfBackFuelInst's [pend_ib] / [PI_ib]), [XR] (the record
    part of [bk_xinv]), in()'s staged count, out()'s counters ([XO]) and in() having nothing left ([SV]); [BQ P r] is
    [GS] and [P] on a BOk, [bk_oinv] on a BOut.  Once in() has nothing left it stays so, a PULL or a helper's
    ALeave can only stop, and a ROOM moves the counters within their caps or stops with [left = wsize].  The one
    step with something left in in() is the first, at TYPE with have = bits = 0: its header leaves at once and in()
    serves. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvKit
  InflateInvTbl InfBack InfBackClinv InfBackMu InfBackX InfBackO InfBackFuelFast InfBackFuelFastB InfBackFuelBM
  InfBackFuelOps InfBackFuelRun InfBackFuelHelp InfBackFuelLen InfBackFuelTab InfBackFuelTab2 InfBackFuelArms
  InfBackFuelInst InfBackArrs1 InfBackXAm InfBackXAll InfBackXTrip InfBackXFast InfBackXHelp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen KitFacts.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Notation bstZ := (@bst ZArmsGen.ib_inst ZArmsGen.ib_outst).

Definition FIZ (b : bstZ) : Prop := FI pend_ib PI_ib b.
Definition XO (o : ZArmsGen.ib_outst) : Prop :=
  0 <= ZArmsGen.ibo_total o <= DslZlib.IB_OUT_MAX /\ 0 <= ZArmsGen.ibo_calls o <= ZArmsGen.ibo_total o
  /\ 0 <= ZArmsGen.ibo_h o < 2 ^ 64 /\ (ZArmsGen.ibo_stopped o = 0 \/ ZArmsGen.ibo_stopped o = 1).
Definition SV (i : ZArmsGen.ib_inst) : Prop := snd (ZArmsGen.ib_in i) = [].
Definition GS (b : bstZ) : Prop := FIZ b /\ XR (b_w b) /\ zlength (snd (b_i b)) < 2 ^ 31 /\ XO (b_o b) /\ SV (b_i b).
Definition BQ {A} (P : A -> bstZ -> Prop) (r : @bres ZArmsGen.ib_inst ZArmsGen.ib_outst A) : Prop :=
  match r with BOk _ x b' => GS b' /\ P x b' | BOut _ b' => bk_oinv b' end.

Lemma SV_in : forall i, SV i -> ZArmsGen.ib_in i = (i, []).
Proof.
  intros [[|] bs] H; unfold SV, ZArmsGen.ib_in in *; cbn in *; [reflexivity|].
  destruct bs; [reflexivity | discriminate H].
Qed.

Lemma GS_xinv : forall b, GS b -> bk_xinv b.
Proof.
  intros b (F & (X1 & X2 & X3 & X4 & X5 & X6 & X7) & Z & (O1 & O2 & O3 & O4) & S). unfold bk_xinv. cbv zeta.
  split; [exact X1|]. split; [exact X2|]. split; [exact X3|]. split; [exact X4|]. split; [exact Z|].
  split; [exact O1|]. split; [exact O2|]. split; [exact O3|]. split; [left; exact S|].
  split; [exact X5|]. split; [exact X6|]. split; [exact X7 | exact O4].
Qed.

Lemma IB_OUT_MAX_val : DslZlib.IB_OUT_MAX = 262144. Proof. reflexivity. Qed.

(** a stop's state: wsize, left, the counters, the window, the return code *)
Lemma oinv_mk : forall (w : iw) i o, XO o -> 0 < is_wsize (w_s w) <= 32768 -> 0 <= ir_left (w_r w) <= is_wsize (w_s w) ->
  WB (is_window (w_s w)) -> arr_len (is_window (w_s w)) = 32768 -> - 2 ^ 31 <= ir_ret (w_r w) < 2 ^ 31 ->
  bk_oinv (mkB w i o).
Proof.
  intros w i o (O1 & O2 & O3 & O4) W1 L1 WB1 WL RR. unfold bk_oinv. cbv zeta. cbn [b_w b_o]. rewrite IB_OUT_MAX_val in *.
  split; [exact W1|]. split; [exact L1|]. split; [intros _; split; assumption|]. split; [exact O3|].
  split; [exact WB1|]. split; [exact WL|]. split; [exact O4|]. split; [intros _; split; lia | exact RR].
Qed.

(** out() refused: left = wsize, the counters past their cap by at most one window *)
Lemma oinv_stop : forall (w : iw) i o, 0 < is_wsize (w_s w) <= 32768 -> ir_left (w_r w) = is_wsize (w_s w) ->
  0 <= ZArmsGen.ibo_h o < 2 ^ 64 -> WB (is_window (w_s w)) -> arr_len (is_window (w_s w)) = 32768 ->
  (ZArmsGen.ibo_stopped o = 0 \/ ZArmsGen.ibo_stopped o = 1) ->
  0 <= ZArmsGen.ibo_total o <= DslZlib.IB_OUT_MAX + 32768 -> 0 <= ZArmsGen.ibo_calls o < 2 ^ 63 ->
  - 2 ^ 31 <= ir_ret (w_r w) < 2 ^ 31 -> bk_oinv (mkB w i o).
Proof.
  intros w i o W1 L1 H1 WB1 WL SP T C RR. unfold bk_oinv. cbv zeta. cbn [b_w b_o].
  split; [exact W1|]. split; [lia|]. split; [intros Y; lia|]. split; [exact H1|]. split; [exact WB1|].
  split; [exact WL|]. split; [exact SP|]. split; [intros _; split; assumption | exact RR].
Qed.

Lemma GS_left : forall b, GS b -> 0 <= ir_left (w_r (b_w b)) <= is_wsize (w_s (b_w b)).
Proof.
  intros [[s c r] i o] (F & _). destruct F as (Fw & _). cbn [b_w w_s w_r] in *.
  destruct (IW_parts s c r Fw) as (_ & _ & _ & (W1 & W2 & W3 & W4 & W5 & W6 & W7) & _). lia.
Qed.

(** a stop built from a helper's answer, or from the state itself *)
Lemma oinv_af : forall b w' rc i, GS b -> AF (w_s (b_w b)) (w_c (b_w b)) (w_r (b_w b)) w' -> - 2 ^ 31 <= rc < 2 ^ 31 ->
  bk_oinv (mkB (set_ret w' rc) i (b_o b)) /\ bk_oinv (mkB (set_ret (null_in w') rc) i (b_o b)).
Proof.
  intros b w' rc i G (A1 & A2 & A3 & A4 & _) RR. pose proof (GS_left b G) as L.
  destruct G as (_ & (X1 & X2 & X3 & _) & _ & XOb & _).
  split; apply oinv_mk; try exact XOb; unfold set_ret, null_in, wset_r, wset_c;
    cbn [w_s w_r irset_ret irset_have irset_next ir_left ir_ret];
    rewrite ?A1, ?A2, ?A4; first [exact X1 | lia | exact X3 | exact X2 | exact RR].
Qed.

Ltac rc_tac := cbv [Z_BUF_ERROR Z_STREAM_END Z_DATA_ERROR Z_STREAM_ERROR]; lia.

(* ------------------------------------------------------------------------ *)
(** ** the combinators *)
(* ------------------------------------------------------------------------ *)

Lemma BQ_bind : forall {A B} (m : @BM ZArmsGen.ib_inst ZArmsGen.ib_outst A)
  (k : A -> @BM ZArmsGen.ib_inst ZArmsGen.ib_outst B) (P : A -> bstZ -> Prop) (Q : B -> bstZ -> Prop) b,
  BQ P (m b) -> (forall x b', GS b' -> P x b' -> BQ Q (k x b')) -> BQ Q (bbind m k b).
Proof.
  intros A B m k P Q b H K. unfold bbind. destruct (m b) as [x b'|b']; cbn [BQ] in H |- *; [| exact H].
  destruct H as (G & Px). exact (K x b' G Px).
Qed.

Lemma BQ_ret : forall {A} (a : A) (P : A -> bstZ -> Prop) b, GS b -> P a b -> BQ P (bret a b).
Proof. intros A a P b G H. unfold bret. cbn [BQ]. split; assumption. Qed.

Lemma BQ_mod : forall f (P : unit -> bstZ -> Prop) b, GS b -> IW (f (b_w b)) ->
  ir_have (w_r (f (b_w b))) <= ir_have (w_r (b_w b)) -> XR (f (b_w b)) -> P tt (bset_w b (f (b_w b))) ->
  BQ P (bmod f b).
Proof.
  intros f P b (F & X & Z & O & S) Iw Hh Xf HP. unfold bmod. cbn [BQ].
  destruct F as (Fw & Fp & Fi).
  split; [| exact HP]. unfold GS, FIZ, FI. cbn [b_w b_i b_o bset_w].
  split; [split; [exact Iw|]; split; [lia | exact Fi]|]. split; [exact Xf|]. split; [exact Z|]. split; assumption.
Qed.

Lemma BQ_leave : forall {A} rc (P : A -> bstZ -> Prop) b, GS b -> - 2 ^ 31 <= rc < 2 ^ 31 ->
  BQ P (@bleave ZArmsGen.ib_inst ZArmsGen.ib_outst A rc b).
Proof.
  intros A rc P b G RR. unfold bleave, bset_w. cbn [BQ].
  destruct (oinv_af b (b_w b) rc (b_i b) G ltac:(destruct (b_w b) as [s c r]; apply AF_refl) RR) as [O _]. exact O.
Qed.

Lemma PULLQ : forall b, GS b -> BQ (fun _ b' => b' = b) (PULL ZArmsGen.ib_in b).
Proof.
  intros b G. unfold PULL. cbv zeta. destruct (ir_have (w_r (b_w b)) =? 0).
  - pose proof G as (_ & _ & _ & _ & S). rewrite (SV_in _ S). cbn [BQ].
    destruct (oinv_af b (b_w b) Z_BUF_ERROR (b_i b) G ltac:(destruct (b_w b) as [s c r]; apply AF_refl)
                ltac:(rc_tac)) as [_ O].
    exact O.
  - cbn [BQ]. split; [exact G | reflexivity].
Qed.

(** out(): within its caps when it answers 0; past them by at most one window when it refuses *)
Lemma ib_out_spec : forall o buf, XO o -> 1 <= zlength buf <= 32768 ->
  let (o', stop) := ZArmsGen.ib_out o buf in
  0 <= ZArmsGen.ibo_h o' < 2 ^ 64 /\ (ZArmsGen.ibo_stopped o' = 0 \/ ZArmsGen.ibo_stopped o' = 1)
  /\ (stop = false -> XO o')
  /\ (stop = true -> 0 <= ZArmsGen.ibo_total o' <= DslZlib.IB_OUT_MAX + 32768 /\ 0 <= ZArmsGen.ibo_calls o' < 2 ^ 63).
Proof.
  intros o buf (O1 & O2 & O3 & O4) LB. unfold ZArmsGen.ib_out. cbv zeta.
  pose proof (KitFacts.fnv_fold_range buf (ZArmsGen.ibo_h o) O3) as HF.
  rewrite IB_OUT_MAX_val in *. change (Prelim.zlength buf) with (zlength buf).
  match goal with |- context [if ?m <? ?t then _ else _] => destruct (Z.ltb_spec m t) as [E|E] end;
    cbn [ZArmsGen.ibo_h ZArmsGen.ibo_total ZArmsGen.ibo_calls ZArmsGen.ibo_stopped].
  - split; [exact HF|]. split; [right; reflexivity|]. split; [intros X; discriminate X|].
    intros _. split; lia.
  - split; [exact HF|]. split; [exact O4|]. split; [| intros X; discriminate X].
    intros _. unfold XO. cbn [ZArmsGen.ibo_h ZArmsGen.ibo_total ZArmsGen.ibo_calls ZArmsGen.ibo_stopped].
    try rewrite IB_OUT_MAX_val. split; [lia|]. split; [lia|]. split; [exact HF | exact O4].
Qed.

Lemma ROOMQ : forall b, GS b ->
  BQ (fun _ b' => is_mode (w_s (b_w b')) = is_mode (w_s (b_w b))
                  /\ is_length (w_s (b_w b')) = is_length (w_s (b_w b)) /\ 1 <= ir_left (w_r (b_w b'))) (ROOM ZArmsGen.ib_out b).
Proof.
  intros [w i o] G. pose proof G as (F & X & Z & O & S). pose proof F as (Fw & Fp & Fi).
  pose proof (GS_left _ G) as L. cbn [b_w b_i b_o] in *.
  pose proof X as (X1 & X2 & X3 & X4 & X5 & X6 & X7).
  unfold ROOM. cbv zeta. cbn [b_w b_i b_o].
  destruct (Z.eqb_spec (ir_left (w_r w)) 0) as [L0|L0].
  - destruct (IW_room w Fw L0) as (IR & MR & W1).
    match goal with |- context [ZArmsGen.ib_out o ?l] =>
      assert (LB : 1 <= zlength l <= 32768) by (rewrite arr_slice_length; lia);
      pose proof (ib_out_spec o l O LB) as IO; destruct (ZArmsGen.ib_out o l) as [o' stop] end.
    destruct IO as (HF & SP & XO' & ST).
    destruct stop; cbn [BQ].
    + destruct (ST eq_refl) as [T C].
      apply oinv_stop; unfold set_ret, wset_r; cbn [w_s w_r iset_whave is_wsize is_window irset_left irset_put
                                                     irset_ret ir_left ir_ret];
        [exact X1 | reflexivity | exact HF | exact X3 | exact X2 | exact SP | exact T | exact C | rc_tac].
    + split.
      * unfold GS, FIZ, FI. cbn [b_w b_i b_o].
        split; [split; [exact IR|]; split; [cbn [w_r irset_left irset_put ir_have]; exact Fp | exact Fi]|].
        split; [unfold XR; cbn [w_s w_c w_r iset_whave is_wsize is_window is_last is_mode is_sane ir_next ir_have
                                irset_left irset_put];
                split; [exact X1|]; split; [exact X2|]; split; [exact X3|]; split; [exact X4|];
                split; [exact X5|]; split; [exact X6 | exact X7]|].
        split; [exact Z|]. split; [exact (XO' eq_refl) | exact S].
      * cbn [b_w w_s w_r iset_whave is_mode is_length irset_left irset_put ir_left].
        split; [reflexivity|]. split; [reflexivity | lia].
  - cbn [BQ]. split; [exact G|]. cbn [b_w]. split; [reflexivity|]. split; [reflexivity | lia].
Qed.

Lemma bwhileQ : forall fuel cond (body : @BM ZArmsGen.ib_inst ZArmsGen.ib_outst unit) (J : bstZ -> Prop) b,
  J b -> GS b -> (forall b1, J b1 -> GS b1 -> cond (b_w b1) = true -> BQ (fun _ b' => J b') (body b1)) ->
  BQ (fun _ b' => J b') (bwhile fuel cond body b).
Proof.
  intros fuel cond body J b Jb Gb HB. unfold bwhile.
  apply (iterZ_inv (fun b1 => J b1 /\ GS b1) (fun r => BQ (fun _ b' => J b') r)).
  - split; assumption.
  - intros b1 (J1 & G1). cbv beta. destruct (cond (b_w b1)) eqn:C.
    + specialize (HB b1 J1 G1 C). destruct (body b1) as [u b2|b2]; cbn [BQ] in HB |- *; [| exact HB].
      destruct HB as (G2 & J2). split; assumption.
    + cbn [BQ]. split; assumption.
  - intros b1 (J1 & G1). cbn [BQ]. split; assumption.
Qed.

(** a helper, lifted: in() has nothing left, so an ALeave stops *)
Lemma liftQ : forall {A} (a : AM A) (Q : iw -> Prop) (R : inflate_state -> A -> iw -> Prop) k (b : bstZ),
  (forall w, IW w -> XR w -> Q w ->
     hpost (fun x w' => IW w' /\ ir_have (w_r w') <= ir_have (w_r w) /\ XR w' /\ R (w_s w) x w') (a w)) ->
  (forall w, aall (AF (w_s w) (w_c w) (w_r w)) (a w)) -> (forall w, anoret (a w)) ->
  GS b -> Q (b_w b) -> BQ (fun x b' => R (w_s (b_w b)) x (b_w b')) (lift_k ZArmsGen.ib_in k a b).
Proof.
  intros A a Q R k b H HA HN G Qb. pose proof G as (F & X & Z & O & S). pose proof F as (Fw & Fp & Fi).
  assert (E : lift_k ZArmsGen.ib_in k a b =
              match a (b_w b) with
              | ARun x w' => BOk A x (bset_w b w')
              | ARet rc w' => BOut A (bset_w b (set_ret w' rc))
              | ALeave w' => BOut A (mkB (set_ret (null_in w') Z_BUF_ERROR) (b_i b) (b_o b))
              end).
  { destruct k; cbn [lift_k]; destruct (a (b_w b)); try reflexivity; rewrite (SV_in _ S); reflexivity. }
  rewrite E. pose proof (H (b_w b) Fw X Qb) as Ha. pose proof (HA (b_w b)) as Hf. pose proof (HN (b_w b)) as Hn.
  destruct (a (b_w b)) as [x w'|w'|rc w']; cbn [hpost aall anoret BQ] in Ha, Hf, Hn |- *.
  - destruct Ha as (I1 & H1 & X1 & R1). split; [| exact R1].
    unfold GS, FIZ, FI. cbn [b_w b_i b_o bset_w].
    split; [split; [exact I1|]; split; [lia | exact Fi]|]. split; [exact X1|]. split; [exact Z|]. split; assumption.
  - destruct (oinv_af b w' Z_BUF_ERROR (b_i b) G Hf ltac:(rc_tac)) as [_ O2]. exact O2.
  - destruct Hn.
Qed.

(* ------------------------------------------------------------------------ *)
(** ** [XR] through the record steps *)
(* ------------------------------------------------------------------------ *)

Lemma XR_put_byte : forall w v, XR w -> XR (put_byte w v).
Proof.
  intros [s c r] v X. pose proof X as (X1 & X2 & X3 & X4 & X5 & X6 & X7).
  destruct (put_byte_x (mkW s c r) v X2 X3) as [P1 P2].
  unfold XR. unfold put_byte in *. cbn [w_s w_c w_r is_wsize is_window iset_window is_last is_mode is_sane ir_next
                                      ir_have irset_left irset_put] in *.
  split; [exact X1|]. split; [exact P1|]. split; [exact P2|]. split; [exact X4|]. split; [exact X5|].
  split; [exact X6 | exact X7].
Qed.

Lemma XR_match_copy_trip : forall w, XR w -> XR (match_copy_trip w).
Proof.
  intros [s c r] X. pose proof X as (X1 & X2 & X3 & X4 & X5 & X6 & X7).
  destruct (match_copy_trip_x (mkW s c r) X2 X3) as [P1 P2].
  revert P1 P2. unfold XR, match_copy_trip. cbn [w_s w_c w_r] in *.
  destruct (_ <? ir_left r); cbn [w_s w_c w_r is_wsize is_window iset_window iset_length is_last is_mode is_sane
                                  ir_next ir_have irset_left irset_put].
  all: intros P1 P2; split; [exact X1|]; split; [exact P1|]; split; [exact P2|]; split; [exact X4|];
       split; [exact X5|]; split; [exact X6 | exact X7].
Qed.

Lemma XR_stored_copy : forall w, IW w -> XR w -> 0 <= is_length (w_s w) -> XR (stored_copy w).
Proof.
  intros [s c r] H X HL. pose proof X as (X1 & X2 & X3 & X4 & X5 & X6 & X7).
  destruct (IW_parts s c r H) as ((R1 & R2 & R3 & R4 & R5) & HI & _ & (W1 & W2 & W3 & W4 & W5 & W6 & W7) & _).
  cbn [w_s w_c w_r] in *.
  destruct (stored_copy_x (mkW s c r) X2 X3 R1 HI) as [P1 P2].
  revert P1 P2. unfold XR, stored_copy.
  cbn [w_s w_c w_r is_wsize is_window iset_window iset_length is_last is_mode is_sane ir_next ir_have irset_left
       irset_put irset_have irset_next].
  intros P1 P2.
  set (cp := Z.min (Z.min (is_length s) (ir_have r)) (ir_left r)) in *.
  assert (C1 : 0 <= cp <= ir_have r) by (unfold cp; lia).
  split; [exact X1|]. split; [exact P1|]. split; [exact P2|].
  split; [rewrite wrap32_id by lia; lia|]. split; [exact X5|]. split; [exact X6 | exact X7].
Qed.

Lemma XR_setTYPE : forall w, XR w -> is_mode (w_s w) <> BAD -> XR (wset_s w (iset_mode (w_s w) TYPE)).
Proof.
  intros [s c r] X NB. pose proof X as (X1 & X2 & X3 & X4 & X5 & X6 & X7). cbn [w_s] in NB.
  unfold XR, wset_s. cbn [w_s w_c w_r is_wsize is_window is_last is_mode is_sane iset_mode] in *.
  split; [exact X1|]. split; [exact X2|]. split; [exact X3|]. split; [exact X4|]. split; [exact X5|].
  split; [intros _; exact (X6 NB) | exact X7].
Qed.

Lemma XR_back_fast : forall w, IW w -> XR w -> is_mode (w_s w) = LEN -> 6 <= ir_have (w_r w) -> 258 <= ir_left (w_r w) ->
  XR (back_fast w).
Proof.
  intros [s c r] H X HM Hhv Hlf. pose proof X as (X1 & X2 & X3 & X4 & X5 & X6 & X7). cbn [w_s w_r] in *.
  unfold IW in H. cbn [w_s w_c w_r] in H. iw_open H.
  destruct (tables_ok_facts s (I7 HM)) as (LB & DB & TLx & TDx).
  assert (B8 : ir_bits r < 8) by (apply I19; rewrite HM; unfold LEN, BAD; discriminate).
  pose proof (back_fast_mu s c r ltac:(lia) Hlf I4 I16 I18 ltac:(lia) I14 I15 I12 ltac:(lia) I3 I5 ltac:(lia)
                ltac:(lia) TLx TDx) as BF.
  cbv zeta in BF. destruct BF as (M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8 & M9 & M10 & M11 & M12 & M13 & M14 & M15).
  pose proof (back_fast_x (mkW s c r) X2 X3) as BX. cbv zeta in BX. cbn [w_s w_c] in BX.
  destruct BX as (B1 & B2 & B3 & B4).
  set (w' := back_fast (mkW s c r)) in *. clearbody w'.
  unfold XR. rewrite M11, M13, M10, M4, B3.
  split; [exact X1|]. split; [exact B1|]. split; [exact B2|]. split; [exact X4|]. split; [exact X5|].
  split; [| exact X7].
  intros NB. destruct B4 as [E|E]; [rewrite E; apply X6; rewrite HM; unfold LEN, BAD; discriminate | contradiction].
Qed.

(** one unfolding of [lift_k] whose helper leaves while in() still holds bytes: in() serves, the helper reruns *)
Lemma lift_k_leave2 : forall {A} k (a : AM A) w (o : ZArmsGen.ib_outst) y ys, a w = ALeave w ->
  lift_k ZArmsGen.ib_in (S k) a (mkB w (false, y :: ys) o) =
  lift_k ZArmsGen.ib_in k a (mkB (refill w (y :: ys)) (true, y :: ys) o).
Proof. intros A k a w o y ys E. cbn [lift_k b_w b_i b_o]. rewrite E. reflexivity. Qed.

(** TYPE's header from the entry: no bits, no input, last = 0: it leaves at once *)
Lemma type_leave : forall w, is_last (w_s w) = 0 -> ir_bits (w_r w) = 0 -> ir_have (w_r w) = 0 ->
  back_type_am w = ALeave w.
Proof.
  intros [s c r] Hl Hb Hh. cbn [w_s w_r] in *. unfold back_type_am.
  rewrite abind_gs. cbv beta. rewrite Hl. cbn [negb Z.eqb].
  rewrite abind_run. unfold NEEDBITS. cbn [NEEDBITS_k]. rewrite abind_gr. cbv beta. rewrite Hb.
  cbn [Z.ltb Z.compare]. rewrite abind_run. unfold PULLBYTE. cbn [w_r]. rewrite Hh. reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(** ** the arms *)
(* ------------------------------------------------------------------------ *)

Lemma TYPEQ_SV : forall b : bstZ, GS b -> is_mode (w_s (b_w b)) = TYPE ->
  BQ (fun _ _ => True) (bseq (lift ZArmsGen.ib_in back_type_am) (bret true) b).
Proof.
  intros b G HM. unfold bseq, lift.
  apply (BQ_bind _ _ (fun _ _ => True)).
  - apply (liftQ back_type_am (fun w => is_mode (w_s w) = TYPE) (fun _ _ _ => True) 64 b); [| | apply type_nr | exact G | exact HM].
    + intros w Iw Xw Qw. eapply hpost_mono; [exact (type_q w Iw Xw Qw)|]. intros x w' (A1 & A2 & A3).
      split; [exact A1|]. split; [exact A2|]. split; [exact A3 | exact I].
    + intros [s c r]. apply type_af.
  - intros x b' G' _. apply BQ_ret; [exact G' | exact I].
Qed.

(** the first step, with in() still holding its bytes *)
Lemma TYPEQ_first : forall (w : iw) bs o, FIZ (mkB w (false, bs) o) -> XR w -> zlength bs < 2 ^ 31 -> XO o ->
  bs <> [] -> is_mode (w_s w) = TYPE -> ir_have (w_r w) = 0 -> ir_bits (w_r w) = 0 -> is_last (w_s w) = 0 ->
  BQ (fun _ _ => True) (bseq (lift ZArmsGen.ib_in back_type_am) (bret true) (mkB w (false, bs) o)).
Proof.
  intros w bs o F X Z O NE HM Hh Hb Hl. destruct bs as [|y ys]; [contradiction|].
  assert (EI : ZArmsGen.ib_in (false, y :: ys) = ((true, y :: ys), y :: ys)) by reflexivity.
  assert (G1 : GS (mkB (refill w (y :: ys)) (true, y :: ys) o)).
  { pose proof (refill_FI ZArmsGen.ib_in pend_ib PI_ib HIN_ib (mkB w (false, y :: ys) o) F) as RF.
    cbn [b_w b_i b_o] in RF. rewrite EI in RF. cbn [fst snd] in RF. destruct (RF ltac:(discriminate)) as [F1 _].
    pose proof X as (X1 & X2 & X3 & X4 & X5 & X6 & X7).
    unfold GS. split; [exact F1|]. cbn [b_w b_i b_o fst snd].
    split; [| split; [exact Z|]; split; [exact O | reflexivity]].
    unfold XR, refill, wset_r, wset_c. cbn [w_s w_c w_r ic_input icset_input ir_next ir_have irset_have irset_next].
    split; [exact X1|]. split; [exact X2|]. split; [exact X3|]. split; [rewrite arr_len_of_list; lia|].
    split; [exact X5|]. split; [exact X6 | exact X7]. }
  unfold bseq, lift. apply (BQ_bind _ _ (fun _ _ => True)).
  - rewrite (lift_k_leave2 63 back_type_am w o y ys (type_leave w Hl Hb Hh)).
    apply (liftQ back_type_am (fun w => is_mode (w_s w) = TYPE) (fun _ _ _ => True) 63 _); [| | apply type_nr | exact G1 |].
    + intros w' Iw Xw Qw. eapply hpost_mono; [exact (type_q w' Iw Xw Qw)|]. intros x w'' (A1 & A2 & A3).
      split; [exact A1|]. split; [exact A2|]. split; [exact A3 | exact I].
    + intros [s c r]. apply type_af.
    + cbn [b_w]. rewrite w_s_refill. exact HM.
  - intros x b' G' _. apply BQ_ret; [exact G' | exact I].
Qed.

