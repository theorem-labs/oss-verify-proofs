(** * spec/zmodel/InfBackFuelHelp — BK_FUEL's input helpers, one run each (g-residue,           ;        's BK_FUEL)

    [IW] (InfBackFuelBM) split into the registers' input side ([RB], InfBackFuelRun), the input bytes ([INP]), the
    state's tables ([IWS]) and the window / output fields ([IWW], which no helper touches).  Each helper's run is
    driven symbolically with the registers destructed: [nbR] reads a [NEEDBITS] through [NEEDBITS_runb] (the bits it
    pulls are taken from [have]: [tcons]), [drop1] reads a [DROPBITS] through [drop_acc].  This file: the shared
    kit, TYPE's and STORED's headers and go_bad. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvKit
  InflateInvRun InfBack InfBackArrs1 InfBackFuelRun InfBackFuelBM.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

(** an answer's record, when it runs on *)
Definition hpost {A} (Q : A -> iw -> Prop) (a : ares A) : Prop :=
  match a with ARun x w => Q x w | _ => True end.

Definition INP (NI : Z) (c : icall) : Prop := forall i, 0 <= i < NI -> 0 <= arr_get (ic_input c) i < 256.

Definition IWS (s : inflate_state) : Prop :=
  (is_mode s = TYPE \/ is_mode s = STORED \/ is_mode s = TABLE \/ is_mode s = LEN \/ is_mode s = DONE
   \/ is_mode s = BAD)
  /\ (is_mode s = LEN -> tables_ok s = true)
  /\ arr_len (is_lens s) = 320 /\ arr_len (is_work s) = 288 /\ arr_len (is_codes s) = 1444
  /\ ARRB (is_lens s) (is_work s) (is_codes s)
  /\ (is_mode s = LEN -> tables_rep s).

Definition IWW (s : inflate_state) (r : iregs) : Prop :=
  is_sane s <> 0 /\ 0 < is_wsize s < 2 ^ 32 /\ 0 <= is_whave s <= is_wsize s /\ 0 <= is_wnext s <= is_wsize s
  /\ 0 <= ir_put r /\ 0 <= ir_left r /\ ir_put r + ir_left r = is_wsize s.

Lemma IW_parts : forall s c r, IW (mkW s c r) ->
  RB (ir_next r + ir_have r) r /\ INP (ir_next r + ir_have r) c /\ IWS s /\ IWW s r
  /\ (is_mode s <> BAD -> ir_bits r < 8).
Proof.
  intros s c r H. unfold IW in H. cbn [w_s w_c w_r] in H.
  destruct H as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8 & I9 & I10 & I11 & I12 & I13 & I14 & I15 & I16 & I17 & I18
                 & I19 & I20).
  split; [unfold RB; lia|]. split; [exact I5|].
  split; [unfold IWS; split; [exact I6|]; split; [exact I7|]; split; [exact I8|]; split; [exact I9|];
          split; [exact I10|]; split; [exact I11 | exact I20]|].
  split; [unfold IWW; lia | exact I19].
Qed.

Lemma IW_mk : forall NI s c r, RB NI r -> INP NI c -> IWS s -> IWW s r -> (is_mode s <> BAD -> ir_bits r < 8) ->
  IW (mkW s c r).
Proof.
  intros NI s c r HR HI HS HW HB. destruct HR as (R1 & R2 & R3 & R4 & R5).
  destruct HS as (S1 & S2 & S3 & S4 & S5 & S6 & S7). destruct HW as (W1 & W2 & W3 & W4 & W5 & W6 & W7).
  unfold IW. cbn [w_s w_c w_r].
  split; [lia|]. split; [lia|]. split; [exact R5|]. split; [lia|]. split; [intros j Hj; apply HI; lia|].
  split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|]. split; [exact S5|].
  split; [exact S6|]. split; [exact W1|]. split; [exact W2|]. split; [exact W3|]. split; [exact W4|].
  split; [exact W5|]. split; [exact W6|]. split; [exact W7|]. split; [exact HB | exact S7].
Qed.

Lemma muw_mk : forall s c r, muw (mkW s c r) = 2 * (8 * ir_have r + ir_bits r) + modet (is_mode s).
Proof. reflexivity. Qed.

Lemma modet_DONE : modet DONE = 0. Proof. reflexivity. Qed.
Lemma modet_BAD : modet BAD = 0. Proof. reflexivity. Qed.
Lemma modet_TYPE : modet TYPE = 1. Proof. reflexivity. Qed.
Lemma modet_STORED : modet STORED = 1. Proof. reflexivity. Qed.
Lemma modet_TABLE : modet TABLE = 1. Proof. reflexivity. Qed.
Lemma modet_LEN : modet LEN = 1. Proof. reflexivity. Qed.

(** a state with the same tables and a mode other than LEN *)
Lemma IWS_nolen : forall s s', IWS s -> is_lens s' = is_lens s -> is_work s' = is_work s -> is_codes s' = is_codes s ->
  (is_mode s' = TYPE \/ is_mode s' = STORED \/ is_mode s' = TABLE \/ is_mode s' = DONE \/ is_mode s' = BAD) -> IWS s'.
Proof.
  intros s s' HS El Ew Ec Hm. destruct HS as (_ & _ & A1 & A2 & A3 & AR & _).
  assert (NL : is_mode s' <> LEN) by (unfold TYPE, STORED, TABLE, DONE, BAD, LEN in *; lia).
  unfold IWS. rewrite El, Ew, Ec.
  split; [destruct Hm as [E|[E|[E|[E|E]]]]; [left | right; left | right; right; left
                                            | right; right; right; right; left | right; right; right; right; right];
          exact E|].
  split; [intros E; contradiction|]. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [exact AR | intros E; contradiction].
Qed.

(** the fixed tables at LEN *)
Lemma IWS_fixed : forall s s', IWS s -> is_lens s' = is_lens s -> is_work s' = is_work s -> is_codes s' = is_codes s ->
  is_mode s' = LEN -> is_lencode s' = CLenfix -> is_lenbits s' = 9 -> is_distcode s' = CDistfix -> is_distbits s' = 5 ->
  IWS s'.
Proof.
  intros s s' HS El Ew Ec Hm Hlc Hlb Hdc Hdb. destruct HS as (_ & _ & A1 & A2 & A3 & AR & _).
  unfold IWS. rewrite El, Ew, Ec.
  split; [right; right; right; left; exact Hm|].
  split; [intros _; unfold tables_ok; rewrite Hlc, Hdc, Hlb, Hdb; reflexivity|].
  split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact AR|].
  intros _. unfold tables_rep. rewrite Hlc, Hdc, Hlb, Hdb. split; [exact lenfix_rep | exact distfix_rep].
Qed.

Lemma land7_small : forall b, 0 <= b < 8 -> Z.land b 7 = b.
Proof.
  intros b Hb. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. apply Z.mod_small. change (2 ^ 3) with 8. lia.
Qed.

(** ** tactics *)

Ltac rb_tac := unfold RB; cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret]; lia.

(** one [NEEDBITS n] on a destructed register record, through [NEEDBITS_runb]; the new record is destructed *)
Ltac nbR NI HI :=
  match goal with |- context [NEEDBITS ?n (mkW ?s ?c ?r)] =>
    let K := fresh "K" in
    pose proof (NEEDBITS_runb NI n s c r ltac:(rb_tac) ltac:(lia) HI) as K;
    destruct (NEEDBITS n (mkW s c r)) as [[] ?w|?w|?rc ?w];
    [ let r' := fresh "r" in let HR := fresh "HR" in let S5 := fresh "S5" in let TC := fresh "TC" in
      let B1 := fresh "Bn" in let B2 := fresh "Bc" in let Hv := fresh "Hv" in let Hp := fresh "Hp" in
      let B3 := fresh "Bg" in
      destruct K as (r' & -> & HR & S5 & TC & B1 & B2 & Hv & Hp & B3);
      destruct r' as [?nx ?hv ?pt ?lf ?hd ?bt ?ri ?ro ?rt];
      unfold RB, same5, tcons in HR, S5, TC;
      cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret] in HR, S5, TC, B1, B2, Hv, Hp, B3;
      destruct HR as (?HR1 & ?HR2 & ?HR3 & ?HR4 & ?HR5)
    | exact I
    | destruct K ]
  end.

(** one [wrap32 (b - n)] of a [DROPBITS], through [drop_acc] on the hold bound of [b] *)
Ltac drop1 :=
  match goal with
  | |- context [wrap32 (?b - ?n)] =>
    match goal with H : 0 <= ?h < 2 ^ b |- _ =>
      let EW := fresh "EW" in let RG := fresh "RG" in
      destruct (drop_acc h b n ltac:(lia) ltac:(lia) H) as [EW RG]; rewrite EW
    end
  end.

Ltac mode_tac := unfold TYPE, STORED, TABLE, LEN, DONE, BAD; lia.

(* ------------------------------------------------------------------------ *)
(** ** TYPE's header *)
(* ------------------------------------------------------------------------ *)

Lemma type_fuel : forall w, IW w -> is_mode (w_s w) = TYPE ->
  hpost (fun (_ : unit) w' => IW w' /\ ir_have (w_r w') <= ir_have (w_r w) /\ muw w' < muw w) (back_type_am w).
Proof.
  intros [s c r] H HM. destruct (IW_parts s c r H) as (HR & HI & HS & HW & HB). clear H.
  cbn [w_s w_r] in HM |- *. rewrite muw_mk, HM, modet_TYPE.
  assert (B8 : ir_bits r < 8) by (apply HB; rewrite HM; mode_tac). clear HB.
  set (NI := ir_next r + ir_have r) in *. clearbody NI.
  destruct r as [nx0 hv0 pt0 lf0 hd0 bt0 ri0 ro0 rt0].
  unfold RB in HR. cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret] in HR, B8 |- *.
  destruct HR as (HR01 & HR02 & HR03 & HR04 & HR05).
  dst s. cbn [is_mode] in HM. subst f_mode.
  unfold back_type_am. wred.
  destruct (f_last =? 0) eqn:EL; cbn [negb]; wred.
  - nbR NI HI. wred.
    repeat (match goal with |- context [if ?b then _ else _] => destruct b end; wred).
    all: drop1; drop1; cbn [hpost]; rewrite muw_mk; cbn [is_mode ir_have ir_bits].
    all: split; [apply (IW_mk NI); [rb_tac | exact HI | | unfold IWW in *; cbn in *; lia
                                     | cbn [ir_bits]; intros _; lia] | split; [lia|]].
    + apply (IWS_nolen _ _ HS); try reflexivity. cbn. right; left; reflexivity.
    + rewrite modet_STORED. lia.
    + apply (IWS_fixed _ _ HS); reflexivity.
    + rewrite modet_LEN. lia.
    + apply (IWS_nolen _ _ HS); try reflexivity. cbn. right; right; left; reflexivity.
    + rewrite modet_TABLE. lia.
    + apply (IWS_nolen _ _ HS); try reflexivity. cbn. right; right; right; right; reflexivity.
    + rewrite modet_BAD. lia.
  - rewrite land7_small by lia. drop1. cbn [hpost]. rewrite muw_mk. cbn [is_mode ir_have ir_bits].
    split; [apply (IW_mk NI); [rb_tac | exact HI | | unfold IWW in *; cbn in *; lia
                               | cbn [ir_bits]; intros _; lia] | split; [lia|]].
    + apply (IWS_nolen _ _ HS); try reflexivity. cbn. right; right; right; left; reflexivity.
    + rewrite modet_DONE. lia.
Qed.

(* ------------------------------------------------------------------------ *)
(** ** go_bad, and STORED's header *)
(* ------------------------------------------------------------------------ *)

Lemma modet_ge0 : forall m, 0 <= modet m.
Proof. intros m. unfold modet. destruct (_ || _); lia. Qed.

Lemma go_bad_fuel : forall m w, IW w ->
  hpost (fun (_ : unit) w' => IW w' /\ ir_have (w_r w') = ir_have (w_r w) /\ muw w' <= muw w
                              /\ is_mode (w_s w') = BAD) (go_bad m w).
Proof.
  intros m [s c r] H. destruct (IW_parts s c r H) as (HR & HI & HS & HW & HB).
  unfold go_bad, set_msg, set_mode, abind, uc, us. cbn [hpost w_s w_c w_r]. unfold wset_s, wset_c.
  cbn [w_s w_c w_r].
  rewrite !muw_mk. replace (modet (is_mode (iset_mode s BAD))) with 0 by reflexivity.
  pose proof (modet_ge0 (is_mode s)).
  split; [| split; [reflexivity | split; [lia | reflexivity]]].
  apply (IW_mk (ir_next r + ir_have r)); [exact HR | exact HI | | exact HW | cbn; intros X; contradiction X; reflexivity].
  apply (IWS_nolen _ _ HS); try reflexivity. cbn. right; right; right; right; reflexivity.
Qed.

Lemma land_65535 : forall x, 0 <= Z.land x 65535 <= 65535.
Proof.
  intros x. change (Z.land x 65535) with (Z.land x (Z.ones 16)). rewrite Z.land_ones by lia.
  pose proof (Z.mod_pos_bound x (2 ^ 16) ltac:(lia)). change (2 ^ 16) with 65536 in *. lia.
Qed.

Lemma stored_fuel : forall w, IW w -> is_mode (w_s w) = STORED ->
  hpost (fun (ok : bool) w' => IW w' /\ ir_have (w_r w') <= ir_have (w_r w) /\ muw w' < muw w
         /\ (ok = true -> is_mode (w_s w') = STORED /\ 0 <= is_length (w_s w') <= 65535)
         /\ (ok = false -> is_mode (w_s w') = BAD)) (back_stored_am w).
Proof.
  intros [s c r] H HM. destruct (IW_parts s c r H) as (HR & HI & HS & HW & HB). clear H.
  cbn [w_s w_r] in HM |- *. rewrite muw_mk, HM, modet_STORED.
  assert (B8 : ir_bits r < 8) by (apply HB; rewrite HM; mode_tac). clear HB.
  set (NI := ir_next r + ir_have r) in *. clearbody NI.
  destruct r as [nx0 hv0 pt0 lf0 hd0 bt0 ri0 ro0 rt0].
  unfold RB in HR. cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret] in HR, B8 |- *.
  destruct HR as (HR01 & HR02 & HR03 & HR04 & HR05).
  dst s. cbn [is_mode] in HM. subst f_mode.
  unfold back_stored_am. wred. rewrite land7_small by lia. drop1.
  nbR NI HI. wred.
  destruct (negb _); wred; cbn [hpost]; rewrite muw_mk; cbn [is_mode is_length ir_have ir_bits].
  - split; [apply (IW_mk NI); [rb_tac | exact HI | | unfold IWW in *; cbn in *; lia
                               | cbn; intros X; contradiction X; reflexivity] |].
    + apply (IWS_nolen _ _ HS); try reflexivity. cbn. right; right; right; right; reflexivity.
    + rewrite modet_BAD. split; [lia|]. split; [lia|]. split; [intros X; discriminate X | intros _; reflexivity].
  - change (2 ^ 0) with 1.
    split; [apply (IW_mk NI); [rb_tac | exact HI | | unfold IWW in *; cbn in *; lia | cbn; intros _; lia] |].
    + apply (IWS_nolen _ _ HS); try reflexivity. cbn. right; left; reflexivity.
    + rewrite modet_STORED. split; [lia|]. split; [lia|].
      split; [intros _; split; [reflexivity | apply land_65535] | intros X; discriminate X].
Qed.
