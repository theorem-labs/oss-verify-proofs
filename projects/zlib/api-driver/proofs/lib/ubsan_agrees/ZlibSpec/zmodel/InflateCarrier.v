(* pc-inflate            (the OI_D carrier, ruled B'' by                     and       ): the per-API model lemmas that
   keep an inflate stream's carrier, CAR (its definition: InflateCarDef.v,                    ). Each reads
   `<api>_m .. = (s', ..) -> CAR s -> CAR s'`; a creating call (inflateInit2_) gives CAR of its fresh state. *)
From Stdlib Require Import ZArith Lia Bool List.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inflate InflateApi2 GzHeader
  InflateInv InflateInvCall InflateInvW InflateInvC InflateInvApi InflateLeave InflateSync InflateCarDef HarnessFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_InflateCarrier () := KReplay.lz_vm "##P:I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<InflateState=i!s3%_state00I47Corelib7Numbers7BinNums1Z00C!tMf=!tM&CarDef4LXSw!tC,4Init5Logic2or!t]/!s@-3and00C!sA8not!st9eq!u5i!v\07is_wrapK!vT?1C56Stdlib6ZArith6BinInt1Z3lor!sa@2!sD=8positive!sKI3!tS<4land!sD>not!t/G!u\=2le!w?t8is_wbits!xAxmod!u%u4HEAD!s|t3B!s{v4SYNC!wzxflags!{Y@!zg=3opp!sC=pow!z@>t!uDt;is_havedic!t'u6LENEXT!{Cxback!yHuDIS!t}u5FLAGS!s}t9iset!#7^14Init9Datatypes4list02I4!yh&9micromega:ZM!s1';!y}%!ta$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!spK2!v2<3nat!sEC1!u|N1!wDB1I!sFA!w876VarMap1!x&9!sD,!sb75Tauto8GFormula08I!vQC7!sQ'0C!su;5eKind!u@=uni!t\?4kind!vt8!t|36!sJF4K!uHL1!yg>5PExpr!{+F3Op2!spG!xx>!v>$!uvG5!sJF3!t6<6option02!x7<8B!sl&C!{H@CZ!sT$Checker_soundK!#Eg:!{H>bool00K!sFA1!tZA=!tZ0C!{v<4find!#Gu76eq_!sB;8!sB%_r!#<e;>pow_pos_nonneg!#Hf74True00!sj<:pow!sf&!~M@!y9G7!tP85False!#3TA3!{RI3!{RE6!sIE7!#AW=N!},K5".
Local Open Scope Z_scope.

(* the drift check (                   , mandatory): InflateCarDef spells UIc / UR out (lia-neutral imports); CAR is
   still UIc's carrier by conversion, so a change to InflateInvCall.UR or InflateInvC.UIc fails here at build time *)
Lemma CAR_UIc : forall s, CAR s <-> UIc (iset_head s 0) /\ WCL s /\ is_wbits s <= 15 /\ WLOW s /\ LXSw s.
Proof. intros s. split; intros H; exact H. Qed.

(** CAR v3: off SYNC the carrier's LXSw is LXSm (= J6U/FlInf6u.LXS4's text), the inflate lift's entry fact *)
Lemma lxsw_lxsm : forall s, LXSw s -> is_mode s = SYNC \/ LXSm s.
Proof.
  intros s (Hw & Hb & Hf & Hd & Hk & HF). destruct (Z.eq_dec (is_mode s) SYNC) as [E|E]; [left; exact E| right].
  unfold LXSm. refine (conj Hw (conj _ (conj E (conj _ (conj Hd (conj Hk HF)))))).
  - destruct Hb as [(H0 & [H|[H|H]])|H]; [left; split; [exact H0| left; exact H] | left; split; [exact H0| right; exact H]
                                        | exfalso; exact (E H) | right; exact H].
  - destruct Hf as [H|[(H0 & [H|[H|H]])|[H|H]]];
      [left; exact H | right; left; split; [exact H0| left; exact H] | right; left; split; [exact H0| right; exact H]
      | exfalso; exact (E H) | right; right; left; exact H | right; right; right; exact H].
Qed.
Lemma car_lxs : forall s, CAR s -> is_mode s = SYNC \/ LXSm s.
Proof. intros s (_ & _ & _ & _ & L). exact (lxsw_lxsm s L). Qed.

Lemma SRNGq_sane : forall s, SRNGq s -> is_sane s = 1.
Proof. intros s H. unfold SRNGq in H. tauto. Qed.
Lemma iset_sane_eta : forall s, iset_sane s (is_sane s) = s.
Proof. intros []. reflexivity. Qed.

(** ** what the carrier gives inflateSync's set-16 statement (stmt-s16: WCL, and the drain's bits < 40) *)
Lemma car_wcl_bits : forall s, CAR s -> WCL s /\ is_bits s < 40.
Proof. intros s ((_ & _ & B39 & _) & W & _). split; [exact W| cbn in B39; lia]. Qed.

(** ** what the carrier gives inflateGetDictionary (GD_WHAVE32): whave <= wsize <= 2 ^ wbits <= 2 ^ 15 *)
Lemma car_whave : forall s, CAR s -> 0 <= is_whave s <= 32768.
Proof.
  intros s ((R & SI & _ & _) & _ & Wb & _). destruct R as (SR & _ & WS). destruct SI as (W1 & _).
  change (is_whave (iset_head s 0)) with (is_whave s) in W1. change (is_wsize (iset_head s 0)) with (is_wsize s) in W1.
  assert (Hb : is_wbits s = 0 \/ 8 <= is_wbits s <= 23)
    by (unfold SRNGq in SR; change (is_wbits (iset_head s 0)) with (is_wbits s) in SR; tauto).
  assert (P : 2 ^ is_wbits s <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  change (2 ^ 15) with 32768 in P.
  cbn in WS. destruct (is_window_blk s); destruct WS as (_ & WS); [destruct WS as [WS|WS]|]; rewrite WS in W1; lia.
Qed.

(** ** the read-only calls: the state is unchanged *)
Lemma car_same : forall s, CAR s -> CAR s.
Proof. intros s C. exact C. Qed.

(** ** inflateGetHeader: only the header pointer, which the carrier erases *)
Lemma car_getheader : forall s hid h s' rc h', inflateGetHeader_m s hid h = (s', rc, h') -> CAR s -> CAR s'.
Proof.
  intros s hid h s' rc h' E C. unfold inflateGetHeader_m in E.
  destruct (inflateStateCheck s); [injection E as <- _ _; exact C|].
  destruct (Z.land (is_wrap s) 2 =? 0); injection E as <- _ _; exact C.
Qed.

(** ** inflateUndermine (issued build): [sane = 1], which UIc's SRNGq already says *)
Lemma car_undermine : forall s sv s' rc, inflateUndermine_m s sv = (s', rc) -> CAR s -> CAR s'.
Proof.
  intros s sv s' rc E C. unfold inflateUndermine_m in E.
  destruct (inflateStateCheck s); injection E as <- _; [exact C|].
  assert (Hs : is_sane s = 1) by (exact (SRNGq_sane _ (proj1 (proj1 (proj1 C))))).
  rewrite <- Hs, iset_sane_eta. exact C.
Qed.

(** ** a new bit buffer (inflatePrime): UR's buffer clause, the rest kept *)
Lemma car_hb : forall s h b, CAR s -> 0 <= h < 2 ^ b -> 0 <= b <= 39 -> CAR (iset_bits (iset_hold s h) b).
Proof.
  intros s h b ((R & SI & B39 & CK) & W & Wb & L) Hh Hb.
  unfold CAR. change (iset_head (iset_bits (iset_hold s h) b) 0) with (iset_bits (iset_hold (iset_head s 0) h) b).
  destruct R as (SR & _ & WS).
  assert (H64 : 2 ^ b <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia).
  split; [| split; [exact W| split; [exact Wb| exact L]]].
  unfold CUIc, CUR.
  refine (conj (conj _ (conj _ _)) (conj _ (conj _ _))).
  - apply SRNGq_restore; [exact SR| lia| lia].
  - cbn [is_bits is_hold iset_bits iset_hold]. lia.
  - exact WS.
  - apply sinv_restore. exact SI.
  - cbn [is_bits iset_bits]. lia.
  - apply cks_restore. exact CK.
Qed.

Lemma prime_range : forall hold k n v, 0 <= k -> 0 <= n -> 0 <= hold < 2 ^ k ->
  0 <= hold + Z.shiftl (Z.land v (Z.ones n)) k < 2 ^ (k + n).
Proof.
  intros hold k n v Hk Hn Hh. rewrite Z.land_ones, Z.shiftl_mul_pow2, Z.pow_add_r by lia.
  pose proof (Z.mod_pos_bound v (2 ^ n) ltac:(apply Z.pow_pos_nonneg; lia)) as M.
  pose proof (Z.pow_pos_nonneg 2 k ltac:(lia)) as Pk. nia.
Qed.

(** ** inflatePrime *)
Lemma car_prime : forall s bits value s' rc, inflatePrime_m s bits value = (s', rc) -> CAR s -> CAR s'.
Proof.
  intros s bits value s' rc E C. unfold inflatePrime_m in E.
  destruct (inflateStateCheck s); [injection E as <- _; exact C|].
  destruct (bits =? 0); [injection E as <- _; exact C|].
  destruct (bits <? 0) eqn:Bn; [injection E as <- _; apply car_hb; [exact C| cbn; lia| lia]|].
  destruct ((16 <? bits) || (32 <? is_bits s + bits)) eqn:B; injection E as <- _; [exact C|].
  apply Z.ltb_ge in Bn. apply Bool.orb_false_iff in B as [B1 B2]. apply Z.ltb_ge in B1, B2.
  pose proof C as ((R & _) & _). destruct R as (_ & (Hb & Hh) & _).
  change (is_bits (iset_head s 0)) with (is_bits s) in Hb, Hh. change (is_hold (iset_head s 0)) with (is_hold s) in Hh.
  apply car_hb; [exact C| apply prime_range; lia| lia].
Qed.

(** ** inflateValidate: wrap's bit 2 set or cleared; the low two bits stay, so WLOW keeps wrap nonzero (F1) *)
Lemma wrap4_facts : forall w, 0 <= w < 16 ->
  0 <= Z.lor w 4 < 16 /\ 0 <= Z.land w (Z.lnot 4) < 16 /\ Z.lor w 4 <> 0
  /\ Z.land (Z.lor w 4) 3 = Z.land w 3 /\ Z.land (Z.land w (Z.lnot 4)) 3 = Z.land w 3.
Proof.
  intros w Hw.
  assert (E : w = 0 \/ w = 1 \/ w = 2 \/ w = 3 \/ w = 4 \/ w = 5 \/ w = 6 \/ w = 7 \/ w = 8 \/ w = 9 \/ w = 10
              \/ w = 11 \/ w = 12 \/ w = 13 \/ w = 14 \/ w = 15) by lia.
  repeat destruct E as [-> | E]; try subst w;
    repeat split; first [apply Z.leb_le; reflexivity | apply Z.ltb_lt; reflexivity | apply Z.eqb_neq; reflexivity].
Qed.

Lemma SRNGq_wrap : forall s w, SRNGq s -> 0 <= w < 16 -> SRNGq (iset_wrap s w).
Proof.
  intros s w H Hw. destruct s. unfold SRNGq in *. cbn in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat match goal with |- _ /\ _ => split end; first [assumption | lia].
Qed.

Lemma car_wrap : forall s w, CAR s -> 0 <= w < 16 -> (is_wbits s = 0 -> w <> 0) ->
  (Z.land w 3 = 0 -> w = 0) -> LXSw (iset_wrap s w) -> CAR (iset_wrap s w).
Proof.
  intros s w ((R & SI & B39 & CK) & W & Wb & L) Hw Hnz Hlow HLX.
  unfold CAR. change (iset_head (iset_wrap s w) 0) with (iset_wrap (iset_head s 0) w).
  destruct R as (SR & BH & WS).
  refine (conj (conj (conj _ (conj BH WS)) (conj SI (conj B39 _))) (conj _ (conj Wb (conj Hlow HLX)))).
  - exact (SRNGq_wrap _ _ SR Hw).
  - unfold cks, ck_adl. intros _ _ _. exact I.
  - unfold WCL in *. cbn [is_wbits is_wrap is_mode is_window_blk iset_wrap] in *. intros H0.
    destruct (W H0) as (_ & M & B). split; [exact (Hnz H0)| split; assumption].
Qed.

(** ** the reset family: a computed record; sinv / cks from InflateInvApi's resetkeep_ok / reset_ok *)
(* lia splits every disjunction / implication in its context (SRNGq has many): the constant goals run on a cleared one *)
Ltac clear_all := repeat match goal with H : _ |- _ => clear H end.
(** CAR v3: LXSw's wrap clause, the only part of LXSw a reset keeps (it re-sets mode, flags, havedict and back) *)
Definition LXWR (s : inflate_state) : Prop :=
  ((is_wrap s = 5 \/ is_wrap s = 1) \/ (is_wrap s = 0 /\ 8 <= is_wbits s)) \/ (is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7).
(** a freshly reset state (mode HEAD, flags -1, havedict 0) has LXSw from its wrap clause *)
Lemma lxsw_reset : forall t, is_mode t = HEAD -> is_flags t = -1 -> is_havedict t = 0 -> LXWR t ->
  (is_wbits t = 0 \/ 8 <= is_wbits t <= 23) -> LXSw t.
Proof.
  intros t Hm Hf Hd Hw Hb. unfold LXSw. rewrite Hm, Hf, Hd.
  refine (conj Hw (conj _ (conj _ (conj (or_introl eq_refl) (conj (conj _ _) _))))).
  - destruct Hb as [H|H]; [left; split; [exact H| left; reflexivity]| right; exact H].
  - right; left. split; [reflexivity| left; reflexivity].
  - intros E. exfalso. unfold HEAD, LENEXT in E. lia.
  - intros E. exfalso. unfold HEAD, DIST in E. lia.
  - intros E. exfalso. unfold HEAD, FLAGS in E. lia.
Qed.
Lemma iset_head_eta : forall s, iset_head s (is_head s) = s.
Proof. intros []. reflexivity. Qed.

(* Es : <the computed record> = s'. The record has head 0, so iset_head s' 0 = s' (eta); then sinv / cks come as given
   (SI' / CK', no conversion through sinv) and every other conjunct is read off the record. *)
Ltac car_lit Es SR WS W Wb L SI' CK' :=
  unfold CAR;
  lazymatch type of Es with _ = ?S =>
    replace (iset_head S 0) with S
      by (assert (Hh : is_head S = 0) by (rewrite <- Es; reflexivity);
          rewrite <- Hh; first [apply iset_head_eta | symmetry; apply iset_head_eta]) end;
  unfold CUIc, CUR;
  refine (conj (conj (conj _ (conj _ _)) (conj SI' (conj _ CK'))) (conj _ (conj _ _)));
  rewrite <- Es;
  [ unfold SRNGq in SR |- *; cbn in SR |- *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    repeat match goal with |- _ /\ _ => split end;
    first [assumption | clear_all; unfold HEAD, SYNC; lia]
  | cbn; clear_all; lia
  | cbn in WS |- *; first [exact WS | match type of WS with context [is_window_blk ?x] => destruct (is_window_blk x) end;
    [destruct WS as (WS1 & _); split; [exact WS1| left; reflexivity]| split; [exact (proj1 WS)| reflexivity]]]
  | cbn; clear_all; lia
  | unfold WCL in *; cbn in W |- *; intros H0; destruct (W H0) as (Wa & _ & Wc); split; [exact Wa| split; [left; reflexivity| exact Wc]]
  | cbn; exact Wb
  | split; [unfold WLOW in *; cbn in L |- *; exact (proj1 L)|];
    apply lxsw_reset; [reflexivity| reflexivity| reflexivity| unfold LXWR; cbn; exact (proj1 (proj2 L))|];
    cbn; unfold SRNGq in SR; cbn in SR; tauto ].

Lemma car_resetkeep : forall s z s' z' rc, inflateResetKeep_m s z = (s', z', rc) -> CAR s -> CAR s'.
Proof.
  intros s z s' z' rc E C. unfold inflateResetKeep_m in E. pose proof E as E0.
  unfold inflateResetKeep in E. destruct (inflateStateCheck s) eqn:SC; [injection E as <- _ _; exact C|].
  destruct C as ((R & SI & B39 & CK) & W & Wb & L). destruct R as (SR & _ & WS).
  destruct SI as (W1 & W2 & (A1 & A2 & A3) & _).
  unfold auxp in E. cbn in E. injection E as Es _ Erc. subst rc.
  destruct (resetkeep_ok ivar_ref _ z s' z' Z_OK E0 eq_refl W1 W2 A1 A2 A3) as (SI' & _ & CK').
  car_lit Es SR WS W Wb L SI' CK'.
Qed.

(* What inflateReset needs of its input to give a carrier: it re-sets mode, last, havedict, flags, dmax, total, head,
   the bit buffer, the window sizes, the code pointers, next, sane and back, and sinv / cks come fresh (reset_ok). So the
   input needs only the ranges of the fields it KEEPS (RFLD), the window's shape, the arrays' lengths and the carrier's
   wrap / wbits clauses. inflateReset2 hands it a state whose window may just have been freed (wsize not yet 0), and
   inflateInit2_ a fresh one (junk sane, window sizes). *)
Definition WSH0 (s : inflate_state) : Prop :=
  match is_window_blk s with Some _ => arr_len (is_window s) = 2 ^ is_wbits s | None => arr_len (is_window s) = 0 end.
Definition RFLD0 (s : inflate_state) : Prop :=
  0 <= is_check s < 2 ^ 64
  /\ 0 <= is_length s < 2 ^ 32 /\ 0 <= is_offset s < 2 ^ 32 /\ 0 <= is_extra s < 2 ^ 32
  /\ 0 <= is_lenbits s < 2 ^ 32 /\ 0 <= is_distbits s < 2 ^ 32
  /\ 0 <= is_ncode s < 2 ^ 32 /\ 0 <= is_nlen s < 2 ^ 32 /\ 0 <= is_ndist s < 2 ^ 32 /\ 0 <= is_have s < 2 ^ 32
  /\ ARRB (is_lens s) (is_work s) (is_codes s) /\ 0 <= is_was s < 2 ^ 32
  /\ (forall i, 0 <= i < arr_len (is_window s) -> 0 <= arr_get (is_window s) i < 256).
Definition RFLD (s : inflate_state) : Prop :=
  0 <= is_wrap s < 16 /\ (is_wbits s = 0 \/ 8 <= is_wbits s <= 23) /\ RFLD0 s
  /\ (is_window_blk s <> None -> arr_len (is_window s) = 2 ^ is_wbits s).
Definition RPRE (s : inflate_state) : Prop :=
  RFLD s /\ WSH0 s /\ (arr_len (is_lens s) = 320 /\ arr_len (is_work s) = 288 /\ arr_len (is_codes s) = 1444)
  /\ (is_wbits s = 0 -> is_wrap s <> 0 /\ is_window_blk s = None) /\ is_wbits s <= 15 /\ WLOW s /\ LXWR s.

Lemma rfld_of_srngq : forall s, SRNGq (iset_head s 0) -> RFLD s.
Proof.
  intros s H. unfold SRNGq, RFLD, RFLD0 in *. cbn in H.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat match goal with |- _ /\ _ => split end; assumption.
Qed.

Lemma rpre_of_car : forall s, CAR s -> RPRE s.
Proof.
  intros s ((R & SI & _ & _) & W & Wb & L & LX). destruct R as (SR & _ & WS). destruct SI as (_ & _ & A & _).
  refine (conj (rfld_of_srngq s SR) (conj _ (conj A (conj _ (conj Wb (conj L (proj1 LX))))))).
  - unfold WSH0. cbn in WS. destruct (is_window_blk s); [exact (proj1 WS)| exact (proj1 WS)].
  - intros H0. destruct (W H0) as (Wa & _ & Wc). split; assumption.
Qed.

Lemma car_reset_pre : forall iv s z s' z' rc, iv_aux iv = true -> inflateReset iv s z = (s', z', rc) ->
  inflateStateCheck s = false -> RPRE s -> CAR s'.
Proof.
  intros iv s z s' z' rc Haux E SC (RF & WS & (A1 & A2 & A3) & W & Wb & L & LXR). pose proof E as E0.
  unfold inflateReset in E. rewrite SC in E. unfold inflateResetKeep in E.
  replace (inflateStateCheck (iset_wnext (iset_whave (iset_wsize s 0) 0) 0)) with false in E by (rewrite <- SC; reflexivity).
  unfold auxp in E. rewrite Haux in E. cbn in E. injection E as Es _ Erc. subst rc.
  destruct (reset_ok iv _ z s' z' Z_OK E0 eq_refl A1 A2 A3) as (SI' & _ & CK').
  unfold CAR.
  replace (iset_head s' 0) with s'
    by (assert (Hh : is_head s' = 0) by (rewrite <- Es; reflexivity); rewrite <- Hh; symmetry; apply iset_head_eta).
  unfold CUIc, CUR.
  refine (conj (conj (conj _ (conj _ _)) (conj SI' (conj _ CK'))) (conj _ (conj _ _))); rewrite <- Es.
  - unfold SRNGq, RFLD, RFLD0 in *. cbn.
    repeat match goal with H : _ /\ _ |- _ => destruct H end.
    repeat match goal with |- _ /\ _ => split end.
    all: first [assumption | clear_all; unfold HEAD, SYNC; lia].
  - cbn. clear_all. lia.
  - unfold WSH0 in WS. cbn. destruct (is_window_blk s); split; first [exact WS | left; reflexivity | reflexivity].
  - cbn. clear_all. lia.
  - unfold WCL. cbn. intros H0. destruct (W H0) as (Wa & Wc). split; [exact Wa| split; [left; reflexivity| exact Wc]].
  - cbn. exact Wb.
  - split; [unfold WLOW in *; cbn; exact L|].
    apply lxsw_reset; [reflexivity| reflexivity| reflexivity| unfold LXWR in *; cbn; exact LXR|].
    cbn. unfold RFLD in RF. tauto.
Qed.

Lemma car_reset : forall s z s' z' rc, inflateReset_m s z = (s', z', rc) -> CAR s -> CAR s'.
Proof.
  intros s z s' z' rc E C. unfold inflateReset_m in E.
  destruct (inflateStateCheck s) eqn:SC.
  - unfold inflateReset in E. rewrite SC in E. injection E as <- _ _. exact C.
  - exact (car_reset_pre ivar_ref s z s' z' rc eq_refl E SC (rpre_of_car s C)).
Qed.

(** ** inflateReset2: wrap / wbits from windowBits, the window freed on a size change, then inflateReset *)
Ltac cbs := cbn [is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave
  is_wnext is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits
  is_distbits is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk
  iset_mode iset_last iset_wrap iset_havedict iset_flags iset_dmax iset_check iset_total iset_head iset_wbits iset_wsize
  iset_whave iset_wnext iset_window iset_window_blk iset_hold iset_bits iset_length iset_offset iset_extra iset_lencode
  iset_distcode iset_lenbits iset_distbits iset_ncode iset_nlen iset_ndist iset_have iset_next iset_lens iset_work
  iset_codes iset_sane iset_back iset_was iset_self_blk
  is_reqwrap is_reqbits iset_reqwrap iset_reqbits].   (*                          zlib 1.4's two fields *)

Lemma SRNGq_r2 : forall t w b, SRNGq t -> 0 <= w < 16 -> (b = 0 \/ 8 <= b <= 23) ->
  (is_window_blk t <> None -> arr_len (is_window t) = 2 ^ b) -> SRNGq (iset_wbits (iset_wrap t w) b).
Proof.
  intros t w b H Hw Hb Hwin. unfold SRNGq in *. cbs.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat match goal with |- _ /\ _ => split end; first [assumption | lia].
Qed.

Lemma SRNGq_free : forall t, SRNGq t -> SRNGq (iset_window (iset_window_blk t None) (arr_make 0 0)).
Proof.
  intros t H. unfold SRNGq in *. cbs. rewrite !arr_len_make.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat match goal with |- _ /\ _ => split end;
    first [assumption | intros i Hi; exfalso; clear - Hi; lia | intros HN; exfalso; apply HN; reflexivity].
Qed.

(* windowBits' decode: the accepted cases *)
Lemma r2_wrap_ok : forall wb, 0 <= wb -> (wb <? 48) = true ->
  negb (Z.land wb 15 =? 0) && ((Z.land wb 15 <? 8) || (15 <? Z.land wb 15)) = false ->
  0 <= Z.shiftr wb 4 + 5 < 16 /\ (Z.land (Z.shiftr wb 4 + 5) 3 = 0 -> Z.shiftr wb 4 + 5 = 0) /\ Z.shiftr wb 4 + 5 <> 0
  /\ (Z.land wb 15 = 0 \/ 8 <= Z.land wb 15 <= 15).
Proof.
  intros wb H0 H48 Hok. apply Z.ltb_lt in H48.
  rewrite Z.shiftr_div_pow2 by lia. change (Z.land wb 15) with (Z.land wb (Z.ones 4)) in *. rewrite Z.land_ones in * by lia.
  change (2 ^ 4) with 16 in *.
  assert (Hq : 0 <= wb / 16 < 3) by (split; [apply Z.div_pos| apply Z.div_lt_upper_bound]; lia).
  assert (Hm : 0 <= wb mod 16 < 16) by (apply Z.mod_pos_bound; lia).
  split; [lia|]. split; [| split; [lia|]].
  - assert (E : wb / 16 = 0 \/ wb / 16 = 1 \/ wb / 16 = 2) by lia.
    destruct E as [E|[E|E]]; rewrite E; intros X; cbv in X; discriminate X.
  - destruct (Z.eqb_spec (wb mod 16) 0) as [E|E]; [left; exact E| right].
    replace (wb mod 16 =? 0) with false in Hok by (symmetry; apply Z.eqb_neq; exact E).
    cbn [negb andb] in Hok. apply Bool.orb_false_iff in Hok as [A B]. apply Z.ltb_ge in A, B. lia.
Qed.

(* inflateReset2 at any variant whose reset re-sets dmax / sane / back (iv_aux): a refusal leaves the state, the accepted
   path ends in a carrier. The premise is field-wise, so it serves inflateInit2_'s fresh state too. *)
Lemma rfld0_free : forall s, RFLD0 s -> RFLD0 (iset_window (iset_window_blk s None) (arr_make 0 0)).
Proof.
  intros s H. unfold RFLD0 in *. cbs. rewrite arr_len_make.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat match goal with |- _ /\ _ => split end; first [assumption | intros i Hi; exfalso; clear - Hi; lia].
Qed.

Lemma car_reset2_gen : forall iv St (hooks : zhooks St) s z wb st s' z' rc st', iv_aux iv = true ->
  inflateReset2 iv hooks s z wb st = MRet ((s', z', rc), st') -> inflateStateCheck s = false ->
  RFLD0 s -> WSH0 s -> (arr_len (is_lens s) = 320 /\ arr_len (is_work s) = 288 /\ arr_len (is_codes s) = 1444) ->
  (is_wbits s = 0 -> is_window_blk s = None) ->
  (s' = s /\ rc <> Z_OK) \/ CAR s'.
Proof.
  intros iv St hooks s z wb st s' z' rc st' Haux E SC RF0 WS A WZ. unfold inflateReset2 in E. rewrite SC in E.
  assert (Rf : forall z1 st1, sret (s, z1, Z_STREAM_ERROR) st1 = MRet ((s', z', rc), st') -> (s' = s /\ rc <> Z_OK) \/ CAR s').
  { intros z1 st1 E1. unfold sret in E1. injection E1 as <- _ <- _. left. split; [reflexivity| unfold Z_STREAM_ERROR, Z_OK; lia]. }
  assert (D : forall wrap b,
     0 <= wrap < 16 -> (Z.land wrap 3 = 0 -> wrap = 0) -> (b = 0 -> wrap <> 0) -> (b = 0 \/ 8 <= b <= 15) ->
     ((wrap = 5 \/ wrap = 6 \/ wrap = 7) \/ (wrap = 0 /\ 8 <= b)) ->   (* CAR v3: LXSw's wrap clause *)
     (do s1 <- match is_window_blk s with
               | Some bk => if negb (is_wbits s =? b)
                            then (zfree hooks bk ;; sret (iset_window (iset_window_blk s None) (arr_make 0 0)))
                            else sret s
               | None => sret s
               end ;
      (*                          zlib 1.4 inflateReset2 also sets reqwrap / reqbits (inflate.c l.176-177) *)
      let s2 := iset_reqwrap (iset_wrap s1 wrap) wrap in let s3 := iset_reqbits (iset_wbits s2 b) b in
      sret (inflateReset iv s3 z))%sm st
       = MRet ((s', z', rc), st') -> CAR s').
  { intros wrap b Hw Hlow Hnz Hb Hlx E2. unfold sbind in E2.
    assert (K : forall s1 st1, (s1 = s \/ s1 = iset_window (iset_window_blk s None) (arr_make 0 0)) ->
              (is_window_blk s1 <> None -> is_wbits s = b) ->
              sret (inflateReset iv (iset_reqbits (iset_wbits (iset_reqwrap (iset_wrap s1 wrap) wrap) b) b) z) st1
              = MRet ((s', z', rc), st') -> CAR s').
    { intros s1 st1 Hs1 Hkeep E3. unfold sret in E3. injection E3 as E3 _.
      assert (SC1 : inflateStateCheck (iset_reqbits (iset_wbits (iset_reqwrap (iset_wrap s1 wrap) wrap) b) b) = false)
        by (destruct Hs1 as [->| ->]; exact SC).
      apply (car_reset_pre iv _ z s' z' rc Haux ltac:(rewrite <- E3; reflexivity) SC1).
      assert (R1 : RFLD0 s1) by (destruct Hs1 as [->| ->]; [exact RF0| exact (rfld0_free s RF0)]).
      assert (WS1 : WSH0 s1).
      { unfold WSH0 in *. destruct Hs1 as [->| ->]; [exact WS| cbs; rewrite arr_len_make; reflexivity]. }
      assert (Wq : is_wbits s1 = is_wbits s) by (destruct Hs1 as [->| ->]; reflexivity).
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
      - unfold RFLD. cbs. split; [exact Hw|]. split; [lia|]. split; [exact R1|].
        intros Hn. unfold WSH0 in WS1. destruct (is_window_blk s1) eqn:EB; [| exfalso; apply Hn; reflexivity].
        rewrite WS1, Wq, (Hkeep ltac:(discriminate)). reflexivity.
      - unfold WSH0 in *. cbs. destruct (is_window_blk s1) eqn:EB; [| exact WS1].
        rewrite WS1, Wq, (Hkeep ltac:(discriminate)). reflexivity.
      - destruct Hs1 as [->| ->]; cbs; exact A.
      - cbs. intros H0. split; [exact (Hnz H0)|].
        destruct (is_window_blk s1) eqn:EB; [exfalso| reflexivity].
        assert (Hz : is_wbits s = 0) by (rewrite (Hkeep ltac:(discriminate)); exact H0).
        destruct Hs1 as [->| ->]; [rewrite (WZ Hz) in EB; discriminate EB| discriminate EB].
      - cbs. lia.
      - unfold WLOW. cbs. exact Hlow.
      - unfold LXWR. cbs. lia. }
    destruct (is_window_blk s) as [bk|] eqn:EB.
    - destruct (negb (is_wbits s =? b)) eqn:NB.
      + unfold sbind in E2. destruct (zfree hooks bk st) as [[u st1]| | |] eqn:EZ; cbn in E2; try discriminate E2.
        apply (K _ st1 (or_intror eq_refl)); [cbs; intros X; exfalso; apply X; reflexivity| exact E2].
      + apply (K s st (or_introl eq_refl)); [| exact E2].
        intros _. apply Bool.negb_false_iff, Z.eqb_eq in NB. exact NB.
    - apply (K s st (or_introl eq_refl)); [intros X; exfalso; apply X; exact EB| exact E2]. }
  destruct (wb <? 0) eqn:Bn.
  - cbn in E. destruct (wb <? -15) eqn:B15; [exact (Rf _ _ E)|].
    destruct (negb (- wb =? 0) && ((- wb <? 8) || (15 <? - wb))) eqn:Bok; [exact (Rf _ _ E)|].
    apply Z.ltb_lt in Bn. apply Z.ltb_ge in B15. right.
    apply (D 0 (- wb)); [lia| intros _; reflexivity| intros X; lia| | right; split; [reflexivity| lia] | exact E].
    replace (- wb =? 0) with false in Bok by (symmetry; apply Z.eqb_neq; lia).
    cbn [negb andb] in Bok. apply Bool.orb_false_iff in Bok as [B1 B2]. apply Z.ltb_ge in B1, B2. right. lia.
  - apply Z.ltb_ge in Bn. destruct (wb <? 48) eqn:B48.
    + cbn in E. destruct (negb (Z.land wb 15 =? 0) && ((Z.land wb 15 <? 8) || (15 <? Z.land wb 15))) eqn:Bok;
        [exact (Rf _ _ E)|].
      destruct (r2_wrap_ok wb Bn B48 Bok) as (Hw & Hlow & Hnz & Hb). right.
      apply (D (Z.shiftr wb 4 + 5) (Z.land wb 15) Hw Hlow (fun _ => Hnz)); [lia| | exact E].
      left. apply Z.ltb_lt in B48. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 4) with 16.
      assert (0 <= wb / 16 < 3) by (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]). lia.
    + cbn in E. destruct (negb (wb =? 0) && ((wb <? 8) || (15 <? wb))) eqn:Bok; [exact (Rf _ _ E)|].
      exfalso. apply Z.ltb_ge in B48. replace (wb =? 0) with false in Bok by (symmetry; apply Z.eqb_neq; lia).
      cbn [negb andb] in Bok. apply Bool.orb_false_iff in Bok as [B1 B2].
      apply Z.ltb_ge in B2. lia.
Qed.

Lemma car_reset2 : forall St (hooks : zhooks St) s z wb st s' z' rc st',
  inflateReset2_m hooks s z wb st = MRet ((s', z', rc), st') -> CAR s -> CAR s'.
Proof.
  intros St hooks s z wb st s' z' rc st' E C. unfold inflateReset2_m in E.
  destruct (inflateStateCheck s) eqn:SC; [unfold inflateReset2 in E; rewrite SC in E; unfold sret in E; injection E as <- _ _ _; exact C|].
  destruct (rpre_of_car s C) as ((_ & _ & RF0 & _) & WS & A & W & _).
  destruct (car_reset2_gen ivar_ref St hooks s z wb st s' z' rc st' eq_refl E SC RF0 WS A (fun H0 => proj2 (W H0)))
    as [[-> _]| Hc]; [exact C| exact Hc].
Qed.

(** ** inflateInit2_: a fresh state block (oracle junk), its window field cleared, mode HEAD, then inflateReset2 *)
Lemma car_u16 : forall g b i, 0 <= init_u16 g b i < 2 ^ 16.
Proof. intros. unfold init_u16. pose proof (wrap8_range (g (b + 2 * i))). pose proof (wrap8_range (g (b + 2 * i + 1))). lia. Qed.
Lemma car_u32 : forall g b i, 0 <= init_u32 g b i < 2 ^ 32.
Proof. intros. unfold init_u32. pose proof (car_u16 g b (2 * i)). pose proof (car_u16 g b (2 * i + 1)). lia. Qed.
Lemma car_u64 : forall g b i, 0 <= init_u64 g b i < 2 ^ 64.
Proof. intros. unfold init_u64. pose proof (car_u32 g b (2 * i)). pose proof (car_u32 g b (2 * i + 1)). lia. Qed.

Lemma car_init2 : forall iv St (hooks : zhooks St) zc wb st s' r st', iv_aux iv = true ->
  inflateInit2_m iv hooks zc wb st = MRet ((Some s', r), st') -> CAR s'.
Proof.
  intros iv St hooks zc wb st s' r st' Haux E. unfold inflateInit2_m, sbind in E.
  destruct (zalloc hooks 1 SIZEOF_inflate_state st) as [[[[b g]|] st1]| | |] eqn:EA;
    cbn [mbind fst snd sbind] in E; try discriminate E.
  lazymatch type of E with context [inflateReset2 iv hooks ?s0 ?z0 wb st1] => set (S0 := s0) in E; set (Z0 := z0) in E end.
  destruct (inflateReset2 iv hooks S0 Z0 wb st1) as [[[[s2 z2] ret] st2]| | |] eqn:ER;
    cbn [mbind fst snd sbind] in E; try discriminate E.
  destruct (negb (ret =? Z_OK)) eqn:NR.
  { unfold sbind in E. destruct (zfree hooks b st2) as [[u st3]| | |]; cbn [mbind fst snd sbind sret] in E;
      try discriminate E. }
  unfold sret in E. injection E as <- _ _.
  assert (RF0 : RFLD0 S0).
  { subst S0. unfold RFLD0, ARRB, is_of_oracle. cbs. rewrite ?arr_len_make.
    repeat match goal with |- _ /\ _ => split end.
    all: first [ apply car_u32 | apply car_u64 | intros i Hi; exfalso; clear - Hi; lia
               | intros i Hi; unfold iarr_u16_of, iarr_u32_of; rewrite arr_get_init; first [apply car_u16 | apply car_u32] ]. }
  assert (WS0 : WSH0 S0) by (subst S0; unfold WSH0; cbs; apply arr_len_make).
  assert (A0 : arr_len (is_lens S0) = 320 /\ arr_len (is_work S0) = 288 /\ arr_len (is_codes S0) = 1444)
    by (subst S0; unfold is_of_oracle; cbs; unfold iarr_u16_of, iarr_u32_of; rewrite !arr_len_init; repeat split).
  assert (WZ0 : is_wbits S0 = 0 -> is_window_blk S0 = None) by (subst S0; cbs; reflexivity).
  assert (SC0 : inflateStateCheck S0 = false) by (subst S0; reflexivity).
  destruct (car_reset2_gen iv St hooks S0 Z0 wb st1 s2 z2 ret st2 Haux ER SC0 RF0 WS0 A0 WZ0) as [[_ Hne]| Hc];
    [| exact Hc].
  exfalso. apply Bool.negb_false_iff, Z.eqb_eq in NR. exact (Hne NR).
Qed.

(** CAR v3: inflateValidate's wrap bit 2 keeps LXSw (1 <-> 5, 2 <-> 6, 3 <-> 7; 0 only cleared) *)
Lemma lxsw_wrap4 : forall s w, LXSw s ->
  ((is_wrap s <> 0 /\ w = Z.lor (is_wrap s) 4) \/ w = Z.land (is_wrap s) (Z.lnot 4)) -> LXSw (iset_wrap s w).
Proof.
  ltac2:(KReplay.run1z (kr_t_InflateCarrier ()) [] "#9B#p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g0000g001QS1!s-$oS11f1O1g003FS12g003`S13g004;S14g004TS15Q!sU$4nS16f2!sU$6GS17O3O1Q!sD$f!s:$eS18Q!sI+7BS19g007`S1:Q1:g008ES1;O1O1S1<O1S1=O2O3O2!sj-8jS1>!sj,9HQ1=O1S1?!sP%f1Q11f!tE$3Q12!s%'5Q10Q16f4O1Q!tB$9fS1@Q1:Q!t='AO1S1BO3!sR3!sG%!tR$!sB37O3S1Cg00:KS1D!sR$:Q!u-%EO1S1Fg00:gS1Gf4O1O2S1HO2O!t^7!tV/IO3!sH8@!sH+J!sH::!sK/KO1S1L!uE7@!sM/MO1S1NO3O2O2O2S1O!u^&!ud/G!ud+!tE+g00<AS1Pf4!wK$=ZS1Q!td0!s@'?0S1R!tT,!s='@ES1S!tD%S1T!tB&HQ1D!t<+!tw+AO1!ty%U!tr%!tm'!tU&A[S1V!to1!t<+V!t<&C5S1W!x6&S1XQ!t@%!sP%XQ1C!s{&O!s+$Dg00CSg00D0Q1I!tW-M!tU%YO1S1ZO2S1[O1S1\!t5&O2g00DMS1]!s7&Q1[!u#%!u,8DiS1^!u,-!u#%^f!z27!v\4FFS1_O!s@%DQ17g00G^S1`f5!y}%a!s=$!s5$!y/'!s%%E!vj'bO1S1cO2O2pB1000!t03I7S1d!t0&!st6b!sl%e!sg,O!xh4JMS1f!zh2!si$I!s;7J!s;7!z}0!s8$!zh+!tD'!v{'1g00KdS1gf5f4O2O1f0!~\66O1Q!~B16O!~B=6!wd+DQ1FQ1Gf6O1!t?'!s|3!uL36!uL76!uL46!uL0!}387O!}32Q1P!s;%Q!s;7!||0!s8$!|w+h!t-&!uE'7O1O2!}'&!sP$!|q6Q1V!tP13!s>2!|g,iQ!t0%!sK%i!u[,!sf'!t$3!s@&!vY37!vY77!vY47!vY0!uO'\!tg&O2Q!}A%!sM$!}A<Q1^!uU-!s80!}<=!sE$!}7/Q1`f8!}2%j!|<&8O1Q!|p9!sd$!|k'!sU0!|^:!sW$!|Y38!vX&S1k!s>5JO3S1l!s>5!v^08!v^+S1mO!|b4p-0!#4Y$M?S1ng00M_S1og00NKS1pg00O7S1q!sI%O`S1r!s1%PI!t,$!y+&2S1sg00PjS1t!sF%QSS1uQ!s%4g00R2S1v!#3_$wO1S1xO1S1yO1S1zO1S1{O1S1|O2S1}O3S1~Q!sx$Q1wO2S20O3g00RQS21O2S22Q1nQ1oQ!s/+1pQ!tz$Q!s^,{O2S23O3Q!sY%4!sY3!s/?4!s/5g00S=S25Q1o!yK$!s$4g00S]S26!sG$g00T=S27Q10f!#91$T[S28Q10!sB$U9S29g00U]S2:!s;'VHS2;g00VgS2<Q2<g00WGS2=g00WgS2>Q!sQ&Q2;Q!sG$Q2=Q!s=Pg00XKS2?!sB;oS2@!x4%YZS2A!ve$;O2S2Bg00Z=S2Cg00ZdS2D!sA$BO2S2EO4g00[GS2FO7S2GQ!t,9Q!t$$Q2BQ2CQ!sf&!}7&2S2HO4Q!sf%IO7g00[gS2J!sm9!t+L7O2S2K!t#+Lg00\KS2M!sf7f3O6O7O7!vm<!tDLIO2S2N!tD+O!sxeJO2S2P!sx+Q!sxeLO2S2R!sx&!s^NNO2S2S!s^&O7S2TO7O7!ww$\oS2UQ2<O1!tm<L!s@<I!s@<!v]=!u}=GQ!tf'!s$$8g00]Q!sQ,=O2S2Vg00^3f0f2g00^eg00_?S2Wg00__S2X!#7C$!s6$`?f0f2O2Q2XO3dg00`k!yt%f1O3O4S2Yi204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123i244__p!s4%4!#79$Q1!#@f/f0!#@a,f0!#:V-S2Z!#:V'f!{Y$3S2[f1O!#@P-f0!#<p0f0!#<k0f0!#9-,f0!#<a,S2\!sn/!#M#%2]!s90!t\'!s;0IO3S2^!s90JO3S2_!s90B!s\2!tT,!#:W'2`!#=m+!#:]$pB1123!s+$4f0!#@z+9!#>Q$6f9O1f2O3i257__arith!w?$5!#;t47!#<a6!uF0!#<i$!#<W5!u1$m!tj,!sH09!t'79O!vK7!s@+I!s;7J!s;7B!s;7!#>7/9O!#EJ0!#AH+!x<-9!yl/9!#GJ7f9!x`&a!w,,:!#7W$b!yy19!yy29!yy29!xK/9!yy0cO!#G:6:!va5P!s;%Q!s;7!#G:/!s8$!#G:&2d!t-%2b!#G-%!sD$!#G-9!tD03!s>2!#G-'2eQ!s|%!t#%eQ2a!t2&c!#E{/:!#E{,!sh$!#E{?!tJ,!s80!#E{<!sE$!#E{2!#<>%f!#EL%;O!#E{:!sd$!#E{%!sU1!#E{9!sW$!#E{-f:!xc2:!xc2:!xc/:!#OB;O2f!tf+6!u}+g00aJS2g!s=&!th$0!{,,!#5O$2[!zW,<!up%h!vz$!#4g$!yl4<O!yl6!s;$Q!s;7!yl0!s8$!yl+i!x`&h!yl&!sD$!yl&S2j!yo3!tG'S2k!yr3!sA$!yr,lQ2iO2S2m!yu'lQ2[!t;&\!yu0<!yu-!sk$!yu$S2n!yx;!ut,!s80!#9E-o!y{3!sH$!y{3=!w1%p!yL&=O!y{;!sd$!y{'!sU0!y{0S2q!sZ2fO3S2r!xW$^!s+$_Q!#8X$S2s!yT3i261zpB0126f9Q17f0O6!y?,!uw,7!#Up/7!uo1t!ul-7!wq&u!ys,!|e&vO!#8907!#7^27!#7Z27!#7A/7!#5P/w!zb8;!zb7;!zb7;!zb4;!zb0x!yM&v!zb&;O!#5P<!tD03!s>2!z\,yQ!s|%!t#%yQ2u!t2&w!zY0;!zY-;O!#5PB;!zV4;O!#5P?;!zS7!~^&z!y|&<!zS<;!zS/!sU0!#5P9;!zP&Q2w!z:3Q!#4O'!sg$0!v]'4Q2[O1S2{!sl%f<Q18f0Q1=O2S2|O!#ig+<Q1>f0Q1?O2S2}O3O2!{0/1O6!sx-uO1S2~!s_&;Q18!up$=O2S30!sy-;Q1>!s@$?O2S3!v_&!wl%!sc'<Q!sX0<Q31!vl&!#>b0=!#>b-=!#>b8=!|<%32!|<,>!wQ$3!zE$!ss0!#8}/=!#8}1=!#8}-=!|8/34!|88>!|87>!|87>!|84>!|8/35!t-%3!ye%!t$&!#7t&36!zo1V!tG+S37!|>3>!|>038Q35O2S39!sN&38Q3!{h&34Q!|A/>!|A->!|A+S3:!|D;>!|D4>!|D1S3;Q!|G2>!|G7?!wt%<!{p&?!|G<>!|G-!sU1!#7t03=!sZ2fO3S3>!xX,>!xx2>!xx2>!xx/>!#>w=S3?f0!{@0=!{@+!s;->!s;$Q!{F5?!{F/?!{F9?!xY&@!{F,@!vP%AO!{F0?!uL2?!uL2?!uL/?!{F0B!{F8@!{F7@!{F7@!{F4@!{F0!#og%3A!{F&@!{F0D!yq1V!tG+S3E!{F3@!{F1FQ3CO2S3G!{F'FQ3@!t;&BQ!{F/@!{F-@!{F-HO!{F:@!{F4@!{F3IQ!{F2@!{F7A!wt%J!zo&A!{F<@!{F/!sU0!{F2K!sZ2!{F$L!xX,@!xx2@!xx2@!xx/@!{F@Mf0!{-,A!{-$g00afS3NQ10Q3!#V-$!{?'!#G<4D!us%OO!#G<=D!y~7D!y~7D!y~4D!y~0P!xi&O!y~&D!y~0Q!y~3!tG'S3R!y~3D!y~1SQ3PO2S3T!y~'S!#G<:D!y~-D!y~-U!y~;D!y~4D!y~3V!y~3D!y~7E!w1%W!yO&E!y~<D!y~/!sU0!y~2X!sZ2!y~$YQ!#G%4S3Zi271wpB0127S3[g00bDQ1IQ1ZO2S3\!v/$7Q1IO2!u#'Z!vE&7!vA$!sx%!s+%S3]!sK'IO2S3^g00blS3_g00cH!s|%f1O3pB0000i282Ha!tH$8S3`Q3^Q3_!sf'!t$/!sF$ap-0Q!#jc%Q!#jJ+clS3b!#`/%!#jC$Q29!#`m6g00d!#g?VKQ2CQ!#g4+3cO6Q!#c7'!#g982O6O8Q2VQ2Y!#`i$!#`]$!#`T$!#`>+2ug00dn!u]%f1!ue-4f!}Q-!z1,!#B3-!s4$!z%/d!y~-!#B8&e!~,,F!yz%fO!#KN0!#B91!s7$J!s73L!tC0!#9t,g!~t8F!}S+h!~b0FO!$#Z-@!s+'@!s8-YO1O1S3i!$#s$!$#y%3j!s,%k!#3Z1!sv'@!$$U,!s|'!si%S3l!sj'm!s/'n!#43-!si-@Q!sJ,o!#4E&p!#4E%!#X5$!uQ&!~o$S3q!~p3V!up-r!#4E2F!#4E0sQ!t&%!t,%sQ3e!t8&g!#4B/F!#4B,F!#4B,t!#4B:F!#4B3F!#4B2u!#4B2!vf4!s/$!vY,v!s/'w!#4f1G!yj%x!#47%G!#4f'S3y!#4i2!xk-@Q!sy,z!#4{%!sj0e!sj%{!#4[&!ty7!y''|O3S3}Q3g!#502f4O2!#f=$i296__sat!}>%9i2:!s6%!}H%:!|y,!|S%!|E/C!uY%~!w2$!{V:CO!#;L5!s;$Q!s;7!#;L/!s8$!#;L&40!xs&~!z,&CO!#;L,41!z,3!tG'S42!z,3C!z,043Q40O2S44!sN&43!z0;C!z0-C!z0,45!z0;C!z04C!z0246!z03!sH$!#;L2!#?W$47!xx&DO!#;L:!sd$!#;L%!sU1!#;L048!sZ2fO3S49!yB6efBf0O6i2;1HpB012;i2<3Hn!#[c$<f1f0O2n200100001012!s/$00!sS%f0O!$?q&=!#Ro$!#BB%!#bX9!#Iv%!#B3&!#Gm'!#G[$!#G9-!#@9,!#Fn0!#F@$3KQ3L!#=l64:!#=g$Q3\Q3]Q3`Q3ap-0!s%+!tf$!s%2!$%D1r!s+$s!$%J&uQ1|O1S4;O2S4<O3S4=!sA'vO2S4>!$%e&4?!sqFuQ4;O1S4@O1S4AO2S4BO3S4CQ!sn-D!sn<23O3S4E!sv-v!yR%F!sc+G!sc4!sR%zO2S4H!sq,4FO3S4I!s^+J!s^34F!sS->O3S4K!sS+L!sS&!ui+!u&+!tN+!sJ?D!s\=!sSO!w-;4@O2S4MO3S4N!vv/O!s^B1uQ4AO1S4PO2S4QO3S4R!sf/S!sf4~Q!w@-T!up3!sN0!sm,U!sN'!t^=4HO3S4V!t+/W!sS4!u&%yO2S4XQ!x8-Y!t-'!s/>!wc+!t[4!t7+!snH!s\+S!s/=T!t:=O!tL=!yp>!sA>!{+5=Q!$4?+4Z!sE4CQ4<!sE+[!sv<!xB54=Q4X!s`+\!t#6!tF-]!t#4!wG+O!s`70!s`+^!s`4!vI+!sA5!#3?34R!sr/_!sN'!zhAH!sW+`!sv4NQ1}!sE+a!sm'!yIP!up+!t+'!snZ!xk+!uM5!#7/34N!u~/b!t>4!x,'!wo6!yI'!y3?!zOF!#61~!#61M!}g6!x{4!~rc!#3b~!#3b~!#3bJ!sw,!#36E!sS,!~bF!~1+!#4N/!#8R+c!si4!~k5!sJ5!|7>!z/5!~2b!snb!ty4!#4x-!v#-d!sN'!~Q4!~;+!~Z/!s`-e!tf4!wg>!xWG!#7f6!#=1%xO2S4f!tI+g!sk=!v^+!#7h6!si-h!sN'!x0=!un0!s`,i!sN'!xFY!v$+!u;5L!s/4J!sJ4g!sn4!sS+!u@+!uR+D!sJ4!tyG!uN+!u`+?!sn4!t^G!u35[!sS=!sJ+]!sJ4!sA+!}G+^!sJX!vG5!}}+!vGb!}Y+?!sej!tp+!}U+!ty5!se+!}?+b!sn4!vt>!wdP!sS5D!t:4L!sJF!sA5D!sSj!xK5!#:x'!uE5!wdP!se+U!sej!tp5!s/5O!sn=O!t$=!w@>!x0P!y2>Z!sS4!yz5\!sA4!}g>!}^~!}^=`!sej!tp>!s\+!}LG!vP+!w@P!}L~!}L~!}L~!}L~!}L~!}L;!$`<=!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$p!#~{,eKS4jQ10Q!s+%!$jS$4O2f2!s2&6O2O4f1!sF05O2f3Q!$#[%O4O4S4k!$#bA!$#IA!$ie$KO2S4l!$#T/!$#O+!s}:!$$_9!$kwe!$%LGE!$fHH!sS%H!$f=+4m!u1<!$&088O6S4n!t5B!$gQ$FO2g00eiS4oQ2B!$'=&4p!$k'\!u5%!$jx&!sj_P!sjfR!w:O!$jQ+!w>%qO7!yKS!sT:L!wq;9O6S4r!t6=4p!$lfC4o!x;'UO2!yL-s!u4U!}-F!%3x%2S4t!$1a04u!v3S!t<?!t+&!uN%!$zb&!t9+v!u8_:!u8+w!t2,3k!t,+!t&X!sr0n!sr-!s[Lo!x'-O7S4xO7S4y!vrR4vQ4n!yd>q!zF;:O6S4z!{a'!yNv<O2S4{!#7V1!v;@{!#5^3|!tf<!s=:9!x7bw!x7-!#9R&!$:tX4o!v#'AO2S4}!{1+~!t]B}!~>-c!y9/8!uUez!uUL!tuPe!tu0O7S50!tze|!~],51!t}+4qO8!y2$52!zx'!wnB!#=lO!#<h<3cQ!#;k%!#8to4xO7Q4sO7S53!s{R!#6~<!#3LV3cO7!#32:;O6S54!w6&!w?'O8!$BcA3i2=4__x!s4%=i2>4__x3!s4$>i2?4__x4!s4$?i2@4__x5!s4$@i2A4__x6!s4$A!$CW$i2B4__p!sr%Bi2C4__p!sr%Ci2D4__p!sr%D!$1>B5Q10f5!$8#$55!$3E,tQ13f!$5F$Ff1O2S56!$3N$!$g5/2]f8!s6%56Q1Df!$@?'57!$7c0f3!t2&8!$93-f3!$9-,59!sT,2Q!$B_/f2Q!$B%+f2Q!$Aj'5:O2S5;!sz&59f!tE&2wf9O!$9:5f4!tU&<!s6,!$93,5=Q!$93,f2Q!$?l/f6O2S5>Q1Df6!$8|5f2Q!$?H&!sK+!$8r05?!sP,|O3S5@!$f&6!wJ1Q!$lN&f!uf$A!wK6!sz'!$>U/f3!va23!va/3!va-!$Zt%5AQ1Df2!$>A+5C!t1&5<!t704!wz/DQ5BO2S5!$Yx&5DQ2uO2f;!uC055!z$,!w5'S5FO2S5G!w803!w827O2S5HQ1Df7!w873!w8,!sK'!w82I!sP,!w8$J!w86!$Lz'!%'=0=!s+$>!s+$?!s+$@!s+$A!$ML$!s+$B!s+$C!s+$D!$`r%!$mz0B!$@q,B!$@q+5KO2Q5K!we+Q1P!sE$!$K>3!s;$!$Je/!s8$!x+&!y4$6!t#%`!s,%^!s,%!t<&!sU%1GfBO1f7f6O<!$E}$!$Es$!$Ei2!z01Q1G!$eL%5L!z5;!sJ&!$Ei4!s;$Q!s;7!$Ei/!s8$!$Ei&5M!zI&L!$Ei%!sD$!zN+N!tJ'!sc%V!tG+S5O!tb1!sA&!ze,PQ5MO2S5Q!ze'P!$rr:?!wv-?!wv-RO!#3U5Q1^!ut-!s80!#3\-SQ1!$Ei0!sH$!$Ei2!$f,$5T!$E:%@O!$Ei:!sd$!$Ei%!sU1!{c2U!sZ2fO3S5V!{h6ef>f0O6!$E7+!$EU,211000!s'$i2E3Hww!yL$Ei2F2LX!s2$Fi2G1E!sd$G!$Eu$!v>+6!%+M0!s@5I!s;7J!s;7B!s;7!%2o/!s8$!%2o1!sW-;!tX<;!tX7;!tX7;!tX7;!tX4;O!%Rm8!$kN,;!$lC-;!yG/!yA+f;!{E&WQ!%+_%!sd/!$f:/;!$f:1;!$f:-;!$Y>-5X!{^&!%++&!%'r$!%'P-5W!}>&XQ!%',0!%&W$2qQ!%%'$!t+%<!tY2<!tY2<!tY/<!%0-I!%'y/!$z]+=O!$LT:!#5e%!$LT&!$uc&!$uQ$!$u/-!$LT-!$td/!$t6$3=Q3>!$LT5!{D$6!wo,!%'E:!sD%!$^z/!s9'!~q/Y!xS+!sF,!xY$Z!#6z+!%->$5[O!{/1!sU'!zn1!s<'J!s<8L!t\5!y$-!$k68=O!#7}5!s;$Q!s;7!#7}/!s8$!#7}']!ye&!$l_$!t$&!%'h9!tD03!s>2!#7w+^Q!s|%!t#%^Q5Z!t2&!$k,0=!#7t,!sh$!%'h?!tJ,!s80!}P2!u]3!#7n2!%#=$5!$h'$!s5$!#7n9!sd$!#7n&!sU0!%'h9!sW$fO3Q5\!#Dd3!|1+!sg$!%'h&!%'`'>Q!%'V/>Q!%'L/!{<,!%'Q/5ZO1S5`!sZ&=Q18!yU,=O2S5a!sy-=Q1>!sE,?O2S5bO!%'[+!sm+>Q!s]0>Q5bO3Q3M!#At$!sM+?!sM+!s;-@!s;$Q!},4fA!#6K-A!#6K8A!|p&c!|p,B!wq%dO!#6Z/A!#5#1A!#5#1A!#5#-A!|X0e!|X8BO!|X6!s;$Q!s;7!|X0!s8$!|X+f!v/&d!|X&!sD$!#AW'g!{71V!tG+S5h!|^3!sA$!|^,iQ5fO2S5j!wu'iQ5!%F1%5eQ5K!|A;!uQ,!s80!#5A-kQ!|D2!sH$!|D3!$d&$5l!{m&CO!|D;!sd$!|D'!sU0!#A41m!sZ2fO3S5n!x5,B!xU2B!xU2B!xU/B!${E>5of0!zc,C!zc%!$_|$5a!tQ$!zo'!#:N+!$p&$!${10!$o%6!y83F!y84F!y80pO2Q3qO2S5q!t#&!$m5'3sQ5pO2S5!s7-!#;T-!$lV/!$l$9_O3Q!$k69dO3Q!$je+S5s!sF2!wF$t!$aw65u!$aw$S5v!$az:!$a}>!$0}5!$RF4!$&V&!$C2'20!$Z_,5w!sE34E!$Vj,5x!sE4N!$Tc,5y!sE31~!$D7,5z!sE&!s/,y!te<4E!$S=,5{!sN'!$3='!$@E'!$,1'e!sr3!sSP!$Le/!ug,|!sE4=!tf/}!u?'}!t94T!s/4!$4>&!vd+!s/+!$4Y+!$GI<!wa+!wj6V!w+/~!t>N!s8,!t>5!s\4!xD,!$cB4PO1O2S60O3S61!v@-6!%k&&!$Bw+!$2N'!vI5!$:y'!we+U!tJ34=!$Mi,63!sN'!vV'!yh+!z'>!s8+!|?H!sA4!$M6-!$]$+6!%mQ&!z'6!$:o'!z''!x1523Q!$iZ+65!sE&!v\?!vJ+T!sr31}!sr/6!sN'!$<&'!v{4!z|,!z=YH!t>/7!sE4R!#3%,68!t#'!vEF!u~+!woP!tx,!{$+!y'O!#3r+!t^+!#3rF!sSO!#3\'!#3F4!sA5!#3FO!~-?!x/4!#30O!y1?!s\5!z[+!~TF!u`,!zW4!~>Y!w[,!#;WN!~>6C!~>/9!tt<!$UM+!~>4!$C2'!#9U/!{t,:!s{N!$C~+^!s\O!sSP!#;x=!$W^'!$[F3!#>K-!$n7+6;!sE&!x3+!#=r-!$tB+6<!sE4=!#:m,6=!t='!#4JN!tj+!tT5!t>+!t$G!s/6!vAPb!tLN!x{P!zMP!$G\+!{e=!#645!|g=!#5z+!ur+O!t^4G!sJN!#AvF!#Ada!#5D'!#A<a!u<,!$K@'!u&5!wR+!ur'!#4x5!#?~=!#?lE!#?DF!#<-+!#>t<!#>^+!#>L`!#>6'!#=fG!#=TO!#=BF!#=0=!#<v=!#<dE!#<Rj!#<@b!#G\=!#;t=!#;b=!#;PE!#;$O!#:XG!sJ5i!s\=!sSP!#:FE!#8HO!#9J>!#98a!ty5!s/5T!t:<!s/5!tL,!wI>!#8lE!#@qX!#K=+~!#S?,6>!s{'!#:tN!&<@'!{L,c!seF!uI5!sebd!se4!yu=!#=q+!#?Q`!z/5!#Af/!#AG+?!t>i!wh,!s/'!um,!uvG!|v5e!s/3!tg>!#A5~!#A52!#E//!#HJ+@!sN'!#JDN!#:=5!#KXN!#:O+!w%>S!s\3!sSP!#PkF!#B;4!#]3s!#\u~!#\u%61!#[Q-A!s`'!#Q%3!sW0!#K>+B!sN'!uz+!#33=!$nd3!#\W~!#\W%!#\A=!sA,!zW4!#\'+!v0=!ur5!#[mF!sA,!#DGW!#[A=!sA,!~?+!#[A~!#[AD!#4y3!}06!#L`=!sea!}x>!sn+!#[e~!#[e~!#[e$!#=54!#[n4!#Mt<!#9M+!#Fo'!zj5!#N7=!#\1~!#\1$!#;c+!tg5!%Fy3!|8,!}:+!%3V'!yM5!%;O3!#:|+<!#e]-C!sN'!#;U&!#<{4!%D{5!~-G!}P+!u[O!uR,!#<\a!#:|{!|&Y!#3fY!#@2'!xO5!#T}F!w@+!#m,E!w@+!#BQ+!wv4!#UIb!uEO!#8$k!#5|{!#@vX!#D6X!tU,w!sJ3!v>H!{Q5!ur4!#X45~!tC3!tL,!#7e<!|SH!uN+!{l>!sA4!y%+!u{6!%2'4!yz+!#50'!#3b'!u{+!%5:4!|8+!|J'!z|+!u{G!#93+!yh+!#5B'!#L\'!#LJ'!{H+!u<O!xx6!#DRE!xx5!#]k=!xxb!{~,!xxO!{Z,!xxG6!tU4!vb+!xB+!w@4!xB,!#;<'!xx+!#;v'!w@5!#<T&!z=5!u{H!#lJ'!#R;'!#?Q'!zX5!u<O!~rb!w@Y!t1,!t^+!|J+!vY5!#F_4!seb!#4v~!#4v$!z|Q!sA5!#5o`!#Ps5!#F_'!#4R4!#GF4!#Xt'!yz+!vt+!#474!#GF3!#74O!#<}F!sA5!#7j=!#Qc+!xx4!sA+!#7j4!#QZ+!v>4!#R8'!#7jX!#Q~+!}:5!sA'!#7j4!#QZ+!u<5!sA'!#7ja!#<+X!}1,!#[R'!}$5d!sSX!#9J~!#9J$!#?DP!}LF!~EP!z'P!t$,!}p+!yV5!vb+!#6zO`!s\3!}$H!#f6&!#8u5!#H_'!~{5!#dh&!#k2+!s\G:!sS=!s\=!#4v5!sea!#5T+!#6M'!#Ly'!{,=!#jP'!#3+O!#CU+!#=v3!#k@+!#jb4!swa!uN6!uWF!s/,!t:5!tC=!#=[>!xxF!#j^+!z4O!#vC'!zsHL!sJF!yh>!sSb!%SR4!wR5!uE4!yqY!sS6!seP!yM>!u&5!y;>!t$5!w@>J!sJE!#FIO!#F7F!se,!zs+?!sAF!#E53!#:g5!#D{r!#DiX!#DW5O!tC3!}y,!w-+!#>o<!#CUF!#T/O!#SuF!#Scj!#SQF!#BSO!#BAF!y_6!#L:4!sJG!#Au3!#LC5!#Acr!#AQX!#KeG!#KJF!}p>!#@sF!#8lO!#9S<!s\H:!sSN!#iG4!sSH!#98F!w7+_!s\3!#@=s!#9\a!#@=G!uN>!t$F!#gU4!x0HJ!s\O!yD'!#::O!#Nk=!{Z>!#Y]G!vP5b!sSX!#;&F!#Y9~!#Y9~!#Y99!#Y04!}1+!#;r<!vk+!v+,!#Xm~!#XmC!#gC=!#Xm=!#iY=!$a+'!#iYs!#Xm=!u<?!#Xm~!#XmM!|S>_!sSX!#=vF!#Xm~!#Xm~!#Xm/!}$>!$h1+!}$F!$%35!#Xmu!%wm1S6DO3!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$fS6E!&8o&Q!&7~a!&7s%!'yX'6F!&7vY4n!s@;!%w:~!%w:Cr!&#JAH!&&:/!&'JqH!&7;eH!&7;eH!&7;NH!&7;66GQ!&-fD!&,@<!&$Y<!&#|,6G!&#|%6H!tD'I!&$#p!v[XE!v-$!&?+IE!&0L1Q54!w{[E!ySfE!ySfE!ySOE!yS8J!yJ=!~{r!&&Y8<O6S6K!tZ%L!z|{J!z|'M!um'N!&'dD!&'\$!&'T$!&'L$!&'D$!&'<-!&'4$!&'+$!&&|$i2H4__p!&'p$H!%RND5F!&&t%!%V0&2]Q5:O2Q57O2S6!+I/$2Q!&&C$!&%M&f8!%dL,!&%M0!&$~$5?Q5@!%b25S6P!t8'!%hN-B!%iS/B!%[3/6Qf;O!sS2!%hv0!%Y\1!s7$L!su0!%_5+6R!tu&!&#p05Ef<!sF%S!sD$G!s+$IQ5JQ6R!u;5T!s9%!s++!%}v[!s+$Hf!'it'!u$%VfH!%_1/6U!uB-7O3S6V!u<%6RQ1!%hi,H!%hi,!sh$!%y_$6W!wc'6V!%c/+!sS$S6XO2Q6WQ6U!wX&!%m]$5ZQ6X!s\$!%l8$6!sv%`!s,%^!s,%!t3&P!s,%!sx$f;f:O=!%~N>6Q!tW3!'UT$6Y!t=$!wf'!v-0!sJ$!%cu4E!%]c6E!%]c3E!%]c-6!zu&6Y!%cu%!sD$!%cu&6[!tJ'!wO'!tG'S6\!wj3E!wj1]Q6ZO2S6!+12$3Q6]Q!wm:E!wm-E!wm-_O!|V-!tS,^!ut-!s80!|3/`Q!%_A1!sH$!%d@2!'Rc$6!+Q,&FO!%d@:!sd$!%d@%!sU1!%d@06b!sZ2fO3S6c!|C6efD!%~N+!s+$!'E,N?!%lA%!%d/$b!t@$!%d/3!%k;%!%d/&!%i2'!%hx$!%hV-!%c%,!%hV0!%h$$5mQ5n!%b466d!%b4$!%b1P!#H`O!#H3D!#A0~!#A0KH!#A0NH!#A076G!#>9V6LQ!#D2+e!#<4z!#<+M!#:p-5Yf;!#62'!#9[&!#9I4!#;^6f!#9Iy3S!%zg-!'fK$!s3$ZQ3OO2S6gQ3UQ3S!u8+Q6g!#8E,DO1!'Pl'!'f^%!'gD%!'e0%GfD!&7m%!#8E?!#9M'!#8E'!'ms$6!&,[$!%~n9AO!#8E5!s;$Q!s;7!#8E/!s8$!#8E'!+3<%6!+3<&!sD$!#8E'!+3<3!tG'S6!+3<3!sA$!#8E+lQ6iO2S6!&-j&6l!%~w:A!#8E,!sk$!#8E%!+3<;!ut,!s80!#8E-!+3<3!sH$!#8E2!%z2$6!+2e&BO!#8E:!sd$!#8E&!sU0!#8E1q!sZ2fO3S6r!{?6ef@!&7mF!&7f$!&7`$!sR$!&7[4<O!&5g5!s;$J!s;7B!s;7!&5g/!s8$!&5g/!sU-=!t<7=!t<7=!t<7=!t<4=!t<0Q!'|m$!sC'>!t<'!&&Q'?O1Q10Q!'Wn%6f=Q1I!&2>:I!#Gd/I!y81s!y5-I!{:&tQ!&At%!sj0!ud1I!u`3I!uG0I!#G{/!&@F%!&AE'!&A3$!&@i-6t!}7&uQ!&@F0!&?p$5UQ5VQ6u!yU3!v/,@O!&,Z6@!&,Z0@!&,Z0!vS$!&,U/6tO1S6v!sU&?Q18!uA$=O2S6w!so-?Q1>!s@$?O2S6xO!&,K+!sc+@Q!sX0@Q6xO3Q5o!&,K$!sM+A!sM+!s;-B!s;$!x:5fC!&,K-C!&,K8C!x4&yQ!'z;%!sd/!&#e/C!&#e1C!&#e-C!x00z!t0%!'y`'!'yN$!'y+-6y!u;&zQ!'xa0!'x3$3XQ3Y!t9,D!tY2D!tY2D!tY/D!&%@>6{f0!vX,E!vX%!#D7$6w!y%$!vd'!#D7'!#L%%!'}K9HO!#9K5!s;$Q!s;7!#9K/!s8$!#9K'|!v0&X!#9K%!sD$!#9K'}Q!#7v/V!tG+S6~!tb&6UQ6|O2S70!s7,!#Er,!#Nw$O!#8i5!u:,!s80!~W-7!'jL$!u23!#8i2IO1O2S7!'zz$!s5$!#8i9!sd$!#8i%!sU1!#8i07!t@3fO3S74!&@M:7S75!#Gt=!#BW;!$58%!$FZ&!$f@+!$6g'!$7E&!%S[+!'_='XO3!%Fm,7!$?7'J!s/Fh!$6v3!$8V'!%K34!$ze'!$;\'!$<1'D!sA4!$JV'\!sS<!'\O423!&,I,7!%DN'!$ec3!%:y+V!&#9,7!$r#'!vU4!s/+!sJ+!s/G!t5,QQ4N!t5+!$QL'h!sN4MQ1~!sN+:!tT4!'4v4G!si4BQ4=!si+;!sE4<Q4E!sE+!$`['!vz5!$=K&!tT+!yP,}Q4V!si+!%8J'!vR4!y`+!tT+!t>>!sA,\!s/3!%eb5!':F3!sJ,Z!s/3!$@L+!se>!$@y3!vO,N!%\k,7!$l<'!|y4!s/>!sr,f!z]/!t]'!s/+!$Dn+!%C,4!|S+!%vt4!$C?'!%rr3!~&,!s\=!%@k+!}U5!t$+]!sJ3!wl,W!s83!||5!|ft!$Jq+!$T|'!$E^4!|:=!uW,!$IB4!{f4!x4+!$F<5!{P4!t$P!{P~!{PO!x#,=!t136!}f5?!sJ3!s/5!{?6!z=+!yV+!v>>!s/+!$PP3!wI>!$Q[5!$Kj&!u<5!{~,!t$O!~[>!{?>!$Ll+;!se3!$xj+!seG!sS=!#=IP!#=7=!zj>!sA=!#<U'!~<l!}y>!u&G!u35!tg>6!snO!}LG!}1O!#;h+?!s/E!ui,W!se3!tp,!s/5!$U6'!wd~!wd'!y_G!z|>!z=P!w@a!#50=!w[Q!tC=!s/6!v>+!~N>!~W5!ty=!#5#5!t$O!#3}F!sJH!yz+!#9AW!#<++{!s/E!#>#+!#9JX!wR5!s\+!#8ZF!wd5!sS'!#9nF!wv6!tLa!#:1X!sJ,!#A~3!#:1F!#Cg4!#Cy~!#Cy&!#GB4!#Q%=!#4@4!yD+!#Al'!y;5!{6+!v5+!$ar'!#4d=!t$G!sA+!#Cy~!#CyL!yM>!uN+!#LGF!$pl+!#L$F!}p5!#L14!{u=!w7,!snF!#LC=!}^,!#3G4\!s/<!{H~!{H+!ur4!#LLP!{Z4!#4I5!#5xF!wR+!#4v&!#LpF!{~5!tLc!#M3~!#M3M!wI+!~i=!sA,!#^pj!sA+!zX+!#4dF!sSO!#^Z+!#Z^'!#MEE!s\+!s/>!#<}G!~r+!#9n'!#N>E!sSP!#]D/!#Yj+!%E1&!}}G!}tP!#`c'!#`D>!um+!{:F!{15!{$>!zw>!#6?4!u{+!s/>!#7n>!xO5W!sAE!#b_/!wV,!%Yf'!wV~!wV<!sA,!wV~!wV&!$z['!#\5F!#3OG!#8kF!#8Y'!~D+!#]-E!sSP!~V,!u&F!uW,!ty+!u{'!#8}+!%Ac4S!s\4!ui+i!t^3!tp,!u&+!u<'!uN+!u&,!s\P!z=O!uW5!sA+!#H1+!uW=!zX+!{,+!z=,!ty4!sA,!{,+!~m5!s\5!sA+!{6'!~vG!#=u4!wI,!#Co4!#3K'!#Cf4!#30&7A!sJF!w@s!~W,!w@~!w@O!#<FE!#Xu4!%TS4!}p,G!tL<!v}5!w@,!}L=!xT+!#8p+!s\O!~{b!#B@+!z'5!~{5!#At'!z=+!#AG'!v+5!sA+!z'+7!s\X!zaY!zjF!#35>!s/5!#5x=!#Jt'!#=M4D!s/4!yD4!#I<'!#NO5!uE=!sS+!#PA+T!tLi!}L6!}UF!}^H!}gF!s/+!#S+F!#S>5!|\+!xK5!#6;4!#Sb'!%ec3!x9,^!se3!#7O5!xo>!sn=!sJ+!$&x4!#Sk+\!sw4\!sS3!t$+!|8~!|8+!~`+!|/>!#3+4!w-+!~WG!vG+`!t$4!#4d4!w@+W!t$N!{H~!{HO!t1+!s/G!uE,!#:C3!sJ+!#:C+!u&+!#:L4!~rF!yq5!zs5!#4IF!{~5!#<Y4!#<b=!#4I4!tLb!seG!#3P=!{l,!tUG!#a?3!t^+!#odF!vGH!xKG!xT5!u3>!~i5!tU=!t^6!t$O!vbG!%Lp5!ty>!#5Ti!#>K>O!t^4!v}4!#BJ>!s\=!#4@G!#3}N!yzQ!ui+W!sA4W!s/4!w[4!w@~!w@+!wIG!wRG!w[G!wd~!wd&!#I'b!#Hq=!zX>!#TJE!y;5!#:$4!#4IF!#:1Y!sw+!#:$=!~i5!#8H<!#O@F!$<B5!t$F!#8u+!yq=!#9AF!#8u+!sn=!#9A4!$4_'!#Cy~!#Cy&!#5fF!#M&=!z'=!#KJ4!#]\F!vt,!t$O!#Cy~!#CyM!|n5!#L14!u{+!#LCb!v>+!#KJ3!#L1>!s\=!#x75!#Kw=!s/5!~&+!$F2&!z|~!z|'!#\~5!#]/<!vb+!#iY+!#35'!#6%4!sA'!$MZ+=!t$3!tp,=!t:4W!t$N!z|~!z|O!#:UF!#5o5!#5f<!#P]5O!sA4!#cq4!u&5!zO4!#hWG!zX-!%hN27BO3!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$2S7C!%cFq!-[Y'7D!%cF~!%cF~!%cFXN!%cFI4z!u;<!t->g00fP!s-%g3!t>%g00gV!,ts$3S7EO2Q4oQ4t!%DSG4tg00h4Q7!%E&&O7S7!w|$GO!%b8\!+^S$S7!%D`&7!%Gb~!%GbJR!%GbNR!%Gb26K!%`<ZR!%aleR!%aleR!%alNR!%al67!%al~!%al0!uW:!%b'8=O6S7K!tN;7JQ7!u:+!{5X!#4e:!t\9>O6S7L!{W+7!%bd%!vb'M!%MS~2Hi2I4__p!%D%$Ii2J4__p7!s4$J!%2DK5Q!+`0$IO3S7N!%c0'!%bu<!%?N%f9!%5<&\f3O2Q1]f3!+H8'S7O!%6T+!%c6&f:!sA%P!sJ'!-62'!%A]-L!%BI/L!%6p0Rf<O!sS2!%B20L!%B22L!%B2/L!%=$-7S!tn&!%c/2Q12f!u&$7S!uZ,4!uZ%4!%Js&7TO!%90,!%Q2&f>Q7S!%<O37U!%Q1p!s+$I!s+$J!%Fc+PfJO1!+cx$7V!%:6,V!s>$!%Mg+7W!v,-7O3S7!+Us%7X!%PJ+J!%:T$YO2Q7!%De+Q6uQ7W!ww&!%Fw$6tQ7!%b7%uO2Q16!t<%`!s,%^!s,%!tQ&!tp%!t+%f;f:O?!%R/>7R!tc3!-+<$7Z!t=$!x,'!%?b1GO!%?b5!s;$Q!s;7!%?b/!s8$!%?b&7!%>d%7!%SX$!t$&!%?b&7\Q!%?b1!tG'S7]!tb1!sA&!wF,^Q7[O2S7!-mG$3Q7^Q!wI+!z0,!s_&O!%R/&!sk$!z:&`O!%@D9!ut,!s80!|R/aQ!%@D1!sH$!%@D2!%i2$7!-h#$!%hc%!%@D7!sd$!%@D&!sU0!%@D1c!sZ2fO3S7d!|=6efF!%cN]A!%JD$!%F=%xQ3[!%A3V!#GIO!#FtD!#AK~!#AKKN!#AKNN!#AKlN!#AKeN!#AKeN!#AKNN!#AK7e!#AK~!#AKE!#A0=e!#A0y!#@m-e!#@m0f!%gB~2!-5=$I!#@]P7NQ!#?=-6sf<!#:8'!#>$>6uQ!#=g;!%Y&4S7g!#=g~Q3}Q!+TW$!%Zr'tQ3fO2S7hQ3}!#<|/3s!#<|+7h!#<t,FO1!%sX'!-BA%!-C#%!+TH%GfF!%g}%!#<t?!#=|'!-?H%!vj'!->&'!-=p$!-=N-!%\x,!-='0!-<U$48Q49!vt6!-;%%!#7x+!%cO[>O!%a|5!s;$B!s;7!%a|/!s8$!%a|+!sS/?!s}7?!s}7?!s}4?!s}-!+c~%!sA'@!s}'!%_p'AO1Q10Q!%ub%6f?Q1J!%by:J!#GV/J!#>&0iQ1!sA/7O3S7jQ6!+s]0!sA$!#Gm0J!u^3J!uE0J!#Gm/k!x\&!%lQ&!%l?$!%ku-7j!#@l%kQ!%kR0!%j|$6qQ6rQ7k!y#3!v/,BO!%by6B!%by0B!%by0!vS$!%by/7jO1S7l!sU&AQ18!uA$=O2S7m!so-AQ1>!s@$?O2S7nO!%by+!sc+BQ!sX0BQ7nO3Q6{!%by$!sM+C!sM+!s;-D!s;$!x:5fE!%by-E!%by8E!x4&oQ!-S/1fE!%aF1E!%aF1E!%aF-E!x00!-PR%!+as1!+ah-7o!u;&p!+ah75sQ5t!t9,F!tY2F!tY2F!tY/F!%by>7qf0!vX,G!vX%!#Cb$7m!y%$!vd'!%by'!#KT%!%by9JO!#J=5!s;$Q!s;7!#J=/!s8$!#J='r!v0&!&-e&!sD$!#J='s!tJ'!sc%V!tG+S7!vG%3Q7WQ7rO2S7u!s7,!-a/9J!#I~,!so$!#I~%v!wQ/!t<,^!u]-!s80!~z/!,/$$!uU3!#I~2K!#I~$!-R[&KO!#I~:!sd$!#I~&!sU0!#I~1y!sZ2fO3S7z!%cD={!%cD~!sA/!$3'E!%'1X!$2D+!$1x'D!sA4!$9['\!sS<!sA+!%be=!$9m+!u`4!$9-+!$:]N!%b94!%a{F!$pB+!%`7N!s\,!%a9==!t$W!$9R5{!s\<!wd,!sJ+!$^B4x!seF!$:]3!%`{X!s/5!%`e~!%`eV!{,,!%`e=!s/4!z|~!z|'!%;?Y!vb'!%9_G!v>'!wd+!$Es+!z|56!t$W!z|~!z|O!x#,!%`ei!s/5!%Ax5!v>>!s/+!{Z+!{?4!y_6!{6+!wI+!%`e~!%`eL!yV,!%`eW!$R`5!z==!#;3G!|/5!w-+!zj>!sA=!%`e~!%`e~!%`e~!%`e~!%`e~!%`e~!%`e~!%`e~!%`e~!%`e~!%`e~!%`eo!#9AP!%U'4!#9JO!wR5!s\+!#8ZF!wd5!%,~'!#9nE!wv6!tLa!%`e~!%`e~!%`e~!%`e/!sJ+!yD+!#Al'!y;5!sA+!v5+!%TzF!t$P!#Kw~!#Kw~!#Kw9!%`e~!%`e~!%`e~!%`e~!%`e~!%`e~!%`e~!%`e~!%`e~!%`ejZ!sSW!%`e~!%`e~!%`eK!%`O~!%`OD!%[w~!%[w2!v55!wv,!%`O~!%`O:!%`9~!%`9~!%`9~!%`9~!%`9~!%`9~!%`9~!%`9~!%`9?!%[w~!%[wW!%`9~!%`9~!%`9~!%`9~!%`9~!%`9~!%`9x!%RSG!sw+!%&]O!#@s'!v+5!#AH3!%`9~!%`9~!%`9~!%`9~!%`9~!%`9~!%`9~!%`9~!%`9Q!#Rj5!#S,'!%;@O!%<o'!|8~!|8'!%`9~!%`9_!t$O!{H~!{HO!t1+!s/G!uE,!#:C3!sJ+!%`9~!%`9~!%`9~!%`9-!#3++!se=!#3P=!{u6!tU>!#`k3!t^+!%Y=P!vG>!xKG!xT5!vb>!~i5!tU=!t^6!t$O!x9G!%`9~!%`9~!%`9~!%`9~!%`9~!%`9~!%`9~!%`9~!%`9~!%`9X!#:1~!#:1E!sw+!#:$=!~i5!#8H<!#O@F!#B\+!t$O!#9A~!#9AD!%`9~!%`9~!%`9~!%`9~!%`9k!#LC~!#LC3!v>+!#KJ3!#L1>!s\=!#Kwk!%`9~!%`9~!%`9n!t$P!z|~!z|O!#:UF!#5o5!#5f<!#\ZO!z4,!u&5!zO4!#;3+\Q!%_]lS7|!s1,}O3!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$=S7~!%_cq!1;D'80!%_c~!%_c~!%_cXP!%_c2!%]^'!%\{'81!%BV~!%BVIS!%BVNS!%BVlS!%BVeS!%BVeS!%BVNS!%BV682!%BV~!%BV_82!%BV~!%BV$82!%BV/83!%BV~!%BVX!%1V$5Q1JO3S84!%\5E7jO2Q!%[m'!%[['8!/D},!%/7+N!%;'/N!%///86!%[[1N!%:l2N!%:l2N!%:l/N!%5b-8!/D:%!%DY<87!%DY<87!%4p388!%DY~!%0Z+L!%[B&89!%24,V!s>$!%Vz+8:!ul-7O3S8;!u;%8;!%Y]+LO1O2S8<O2S8=Q89!%=1'Q7kQ8:!wa&!%?C$7jQ!sO%>O2Q!%>I$6!tB%`!s,%^!s,%!tW&!tv%!t2%!%[HD86!ti3!'p[$8?!wB$87!%817IO!%815!s;$Q!s;7!%81/!s8$!%81&8!0x<%8?!%81%!sD$!%81&8AQ!%811!tG'S8B!tb1!sA&!wL,CQ8@O2S8D!sN&8CQ!wO+!+I_$!%8H&I!%8H,!sk$!%8H$8EO!%8H9!ut,!s80!|?/FQ!%8H1!sH$!%8H2!%a8$8G!%7q%JO!%8H:!sd$!%8H%!sU1!%8H08H!sZ2fO3S8I!|C6efH!%[H]C!%Bk$!%>d%nQ!-yV?!#5$;!#C-O!#BYD!#?p~!#?pKP!#?pNP!#?plP!#?peP!#?peP!#?pNP!#?p7J!#?p~!#?p`J!#?p~!#?p%!%u708K!#?p~!#?pX84Q!#?&-7if<!#:8'!%rJ?k!#=m<!%QQ4S8L!#=m~!#=m+H!#=m'MQ!+-<$!%SS'jQ6XO2S8NQ8M!#=9/!+V$'7iQ8N!#=-,HO!+UxG!%[ZC!#>9'!+Ui%!%UY'!+TK&!+T9$!+So-!%UY-!+SL/!+Rv$6bQ6c!w-6!+QJ/!%[Z_@O!%ZF5!s;$!%ZF/!s8$!%ZF&!sQ/A!sf7A!sf4A!sf+!+9_%!s?'B!sf'!%W{'CO1Q10Q3Z!u$$6fAQ1B!%[+0!+Z$'!%_b&!+Yq%!%_b>!+Ww+!%_b=!+UR3!td,DO!%Ya6D!%Ya0D!%Ya0!u0$!+=\0VO1S8O!#=$'18Q1B!%Ya$8P!so-CQ1>!s@$?O2S8QO!%Ya+!sc+DQ!sX0DQ8QO3Q7q!%Ya$!sM+E!sM+!s;-F!s;$!vo,!x&'fG!%Ya-G!%Ya8G!#CS%R!+:L&!sd/!%X-/G!%X-1G!%X--G!#J}/!%zS%!+9q'!+9_$!+9T-8!xS&8S!+9T1!+8~$73Q74!t9,H!tY2H!tY2H!tY/H!%Ya>8Tf0!vX,I!vX%!#A{$8P!y%$!vd'!%Ya'8<O!%Ya=LO!#HV5!s;$Q!s;7!#HV/!s8$!#HV'U!v0&!1G~$!t$&!/Oq9!tD03Q8:Q!se%!s4'!%YX9L!#H6,!si$!/OZ?!t3,!s80!y\2!uF3!#H02M!#H0$!+e?$!s5$!#H09!sd$!#H0&!sU0!/OZ9!sW$fO3!%YL;!/Ah{!s8'!,P>+!$,-'!,MSE!s8,!$-#&!$rg4!$0X+e!sA4!sSO!,\_G!$+b'!$^6'!$S_'!$/V4!sA5w!s/F!-aqW!s/G!-a@+0Q4C!'Xm&8!$Gx';!s/3!$\l+!sA4!$35+!s/'!$b#+!$Bn'!xOO!ycP!s/+!,\Q'!sw,y!sA=!,WP'!$4R&!-dJ/!-mz'8X!sN'^!s/3!sW0!+<`'8Y!sW4!$:f'!0Sz4\!sA<!y5H!$yo'!$:B'i!s/3!sA5!zv,!}j~!}j<!$=~+!$>w'!$HC4G!sSW!}j~!}j~!}jN!yh,!$gT'!$F~4!$Jt4!vG+!$Jk4!~M'!}T~!}T+!#6}&!-0<'!s/,!sA4!vk+!$B-+!#7@&!$O6'!s/,!sA4!$=~+!}:5!$Qy'!$zz4!sSP!$Fl'b!s/3!'hH+R!~v/Z!sN3!wM+!-6C=!sA5!zAG!-{_5!t$F!s/G!$IR+!}G5!$H+'!|i+!u`5!#8o'!$F$'!zA'!xOP!ycP!-7E+!#54O!#4zF!ur+!}>+!#4q4!sJF!#4VF!#4Dj!#42b!u<+!$G&'!#4%3!|E,!zF+!#3x4!#3f=!#3TE!vt,!}5+!vk+!{l+!/=Ji!}$H!$Id'!tg=!/=J~!/=J~!/=J9!z4~!z4>!z'=!yzu!#8L<!uW+!/=J~!/=J~!/=J0!x9G!/=J~!/=J~!/=JT!#@/~!#@/3!{6+!#?cF!sS+G!sej!#@S<!#@=~!#@=~!#@=1!%\G4!#@F=!-[33!vk,!#@XF!sS+!#@a~!#@a2!#O%~!#O%;_!t14!s/+d!s84!sSO!#O%~!#O%~!#O%K!-,:+[!s/3!-_D+!sA+^!t:3!s/,c!tU4!#YW~!#YWg!#YA=!#Y'~!#Y'~!#Y'~!#Y'/!#473!#4v5!#KJ=!sea!#YO~!#YO~!#YOL!#<54!#YX4!#L^<!#8c'!#Yj=!#Ly>!}p~!}p&!#;&+!tg5!ui+!#MW4!#M3'!%`j4!yM+!#8,'!v++!/;vW!xoG!/;v~!/;v&!}p>!{l~!{lW!#3PY!#D<4!#SQO!#Ac4!#ScE!#AZ5!#Suj!uEO!/;v~!/;v%!xx~!xxs!t:5!#3PG!sA+!#Uy'!ur=!sA6!-Ii<!s/6!#7|E!sA,!uN+!ur>!sA4!/;v~!/;vV!s/5!{~,!yh+!#5B'!|\'!#Jc+!/;v~!/;v~!/;v/!xx~!xx>6!tC3!vb,!xB+!w@4!xB,!/;vr!xx>!#QD+!#|^3!zX6!u<O!xxb!w@Y!#E}5!|J+!vY5b!sS4!seb!z|~!z|Xx!s/N!swG!zO,!u{+!#FI'!#4R4^!sS4!#Wt'!yz+!vt+!y_4!vG+!#G9+!xxP!#<}E!sA6!#Od4!~3+!#QhE!xx,!#QD=!sA+!#Qz&!u3,!}pG!#Qh<!sA5!#86+!#QD<!sA5!}p~!}p>!t$+!#[=4!s/+_!sSX!}L~!}L~!}LN!#[==!sA+2!s\4!#[=3!s/,!za'!}$~!}$'!#f\4!#c2F!/;v4!#d=>!sA4!#ik5!{u+!#:p4!#4v4!sea!%K-4!#j@4!s/,!#=v'!#6%&!zOG!#ibG!#i}W!swG!#8u+!#F-3!#<55!%s~E!x0,!#@44b!sS=!#jRF!#j@N!/;v~!/;v~!/;v]!#9w5!#=['!w[4!#wZG!se>!tp5!s/5?!sn==!t$=!w@>J!sJE!#;WO!#;EF!#E>5?!sAF!#:gF!#:Ur!#:CX!#DW5!#DN'!#D34!w-+!vP>!#9SE!/;v~!/;v2!{~>!#Sc4!/;v~!/;v~!/;v9!z4~!z4t!#Ke4!#KJE!zFc!#@a~!#@aD!#?qF!sSO!#@=~!#@=~!#@=U!#@4F!#:^<!vG5!#?q~!#?q%!#3>O!sA5!#Y]k!#Xm=!sSP!#Y9~!#Y9~!#Y9]!#Y0=!#;r<!#Xv4!#Nk~!#Nk%!#Xm~!#Xm~!#Xm~!#Xm~!#Xm+!$gs>!s/+9!sSW!}$~!}$~!}$N!$g]F!$h;+!$g]<!%t85!}$[!/;B~!/;B~!/;B~!/;B~!/;B~!/;B~!/;B~!/;B~!/;B~!/;B~!/;B~!/;B~!/;B~!/;B~!/;B~!/;B~!/;B~!/;B~!/;B~!/;B~!/;B~!/;B~!/;B~!/;B~!/;B~!/;B~!/;B~!/;B~!/;B~!/;B~!/;B~!/;B~!s$~!s$jS8[!%v=q!%X\&S8\!%v=~!%v=~!%v=XE!%v=2!so:6J!/8K-!//F'8]!//c+N!-rC~!-rCF!%F2$5Q1BO3S8^!+KLF!%M>'!//C<!/,-58_Q!/,1~!/,1$NO!%gS/`!/$4:N!%F2,N!%F2'S8a!uC'!/'J-!sS$S8bO2S8cQ8aQ8`!%IE%6QQ8c!%Pl'6!sq%`!s,%^!s,%!t-&P!s,%!ss$!/+vV!'yC$8!-~C$!/+v9KO!%JT5!s;$Q!s;7!%JT/!s8$!%JT'!1ju%8!1im&!sD$!%JT9!tD03!s>2!wQ,fQ!s|%!t#%f!w_;K!w_-KO!%JkB!tJ,!s80!%Jk<!sE$!%Jk2!%qk%g!%J<%LO!%Jk:!sd$!%Jk&!sU0!%Jk9!sW$fO3!/+a7J!%ko]E!%Ty$!%Pr%QQ!-bF?Q1!s%4!#8ZO!#8,D!#5$-!/$E~!/$EG8^Q8_Q!/#Z{7W!-{J-!++v$!s3$ZQ!+Tb$v!+TV,!}~'7!/7g-!+TVK!/#_L!+TG%!/#P&!+S%'!+Ro$!+RM-!u2/!+R&/!+QT$7cQ7d!-{17F!%b+iBO!%a/2!s8$N!%]W'!s='C!sO4C!sO&!+8<%!s='D!sO'!%_p'EO1Q10Q!1oN%6S8hfCQ1L!%aY0!+X3'!%ea&!%\O&!%ea=!+V&+!%ea=S!%aY<FO!%aY6F!%aY0F!%aY/S8i!u3%!+<?0XO1S8j!~m+18Q1L!%a\%k!sr-EQ1>!s@$?O2S8l!%a\-!sc'FQ!sX0FQ8lO3Q8T!%a\%!sM'G!sM+!s;-H!s;$!vr,!x-'f!-}M-fI!%a\8!-}H%8m!|,'!sd/!%`%/!-}F1f!-}E-f!-}D/8n!wh&!+8T&!+8B$!+87-8m!u;&nQ!+7l0!+7>$7yQ7z!t9,!+C#1f!+B~1f!+B}-fJ!%a\?of0!vX,K!vX%!#7h%!4N{$!vd'!%a\+!4FN$!%a\9NO!#>-5!s;$Q!s;7!#>-/!s8$!#>-'!+?l%8!4Ec&!sD$!#>-9!tD03Q8`Q8!3h{+8`!%a\-!#B,$!sk5^!sk-!s80!#=O<!sE$!#=O2O!#=O$q!#<x%OO!#=O:!sd$!#=O&!sU0!#=O9!sW$!%a<>S8r!+;b~!+;b~!+;b~!+;b~!+;bf!$+h'!+:`F!$%b'!#{%+!$01&!u<5!&qj'!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;bk!#:1j!#Cy~!#Cy&!+;bX!#G]4!#Al'!y;5!{6+!#E5'!$Ci'!#4d=!t$G!sA+!#Kw~!#Kw~!#Kw9!+;b~!+;b~!sA$!#LC~!#LCV!ur4!#LLP!{Z4!#4I5!#5xF!wR+!#4v&!#LpF!{~5!tLc!#M3~!#M3M!wI+!~i=!sA,!#\Z{!#3bG!sSO!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b0!'ni~!'ni1!~{6!#3+F!+;b~!+;b%W!t$N!{H~!{HO!t1+!s/G!uE,!#:C3!sJ+!#:C+!u&+!#:L4!~rF!yq,!zs4!#::5!#:C=!{~4!#m|5!#<b<!#4I4!tLb!#3++!se=!#3P=!{u6!tU>!#`k3!#fe'!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;b~!+;bs4WQ!+6\~!+6\~!+6\~!+6\~!+6\~!+6\~!+6\~!+6\~!+6\~!+6\~!+6\~!+6\~!+6\~!+6\~!+6\~!+6\~!+6\~!+6\~!+6\~!+6\~!+6\~!+6\~!+6\~!+6\~!+6\~!+6\~!+6\~!+6\~O3S8s!%?Eq!'n'&S8t!%?E~!%?E~!%?EXR!+6\Eu!-J9+M!+-R~!+-RaLO3S8v!+-RFX!+-R8wQ!-`P~!-`P-P!'mE'x!$zX,V!s>$!%:f,yQ!-`B6!3nU$8zO2S8{Q8x!%+s'Q7SQ8y!$~V%7RQ8{!%-$'6!t%%`!s,%^!s,%!t>&!t]%!t#%!-`=V!'^^%|O2!-`=<MO!%#e5!s;$Q!s;7!%#e/!s8$!%#e'}!%#e%|!%#e%!sD$!+'s'~!$~{0V!tG+S9!%CF3M!w3091Q8}O2S9!%$,&91!-`=:M!%>v,!sk$!%CW$9!%'S%!%$P4!ut,!s80!+'s,9!6/p$!ul3!%$S2!%DL$95!%#|%NO!%$S:!sd$!%$S%!sU1!+'s096!sZ2fO3S97!-`=7L!%?&]G!%2G$!%-@%lQ!->+X!#8EO!#7pD!#5/-!-X3~!-X3Y8vQ8wQ!-W&~f0Q!+9=$8:!-W&-8<O2Q89!#3^0:!~^3!'ml%!#3f&LO!+8[G!-W/L!+8L%!-W/&!+7-'!+6t$!+6R-!-W/,!+6/0!+5Y$8HQ8I!-W/7H!%?M^!|E%!%>P%N!%>P2!%>D$N!%>D0!+;/'!%>D%!+:x&!%>D=!+8~,!%>D<!+6Y4!%>D0!%=l$N!%=l08;O1S9!5nX%!%=l%N!%=l$99!%=l3N!%=l$9:!%=l,!sc+FQ!sX0FQ9:!%=l,!sM+G!sM+!s;-H!s;$Q8of0!s;,K!s;%!#35$99Q!%5W~!%5W~!%5W~!%5W~!%5W2!$cx>!ur5!s/+!#kD'!$cB4!uN5!#jo'!$m2E!#og+!t$P!#nn4{!s\=D!sJ4!$3`4x!seF!#oy3!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W@!s/+!#9JO!wR5e!s/3!#8Z>!wd53!s\4!%5WX!tLX!%5W~!%5W~!%5WU!$\X'!#KwX!sS+!#BwF!wRF!x0,!t$P!#Kw~!#Kw~!#Kw9d!s/4!%5WF!vP5!w@4!wI5!w76!sn=!%5W~!%5W~!%5W$!s/+!#LLO!{Z4!#4I5!#5xF!wR+T!s/3!#4IF!$AX4!tLZ!#M3~!#M3M!wI+!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5WK!#JQ4!#5T4!#5]=!#Hq3!#7s5!xx>!#J?3!tLb!}L6!}UF!}^H!}gF!s/+!#RjY!|\+!xK5!#6;4!#S?4!#6%4!#RF3!#7O5!xo>!sn=!$h^~!$h^z!|8?!|/5!w-5!#>TE!w-5!{c?e!t$W!{H~!{HO!t1+!s/G!uE,!#:C3!sJ+!%5Wt!#['4!#::4!wdG!s/'!#m|5!#<b=!#4I3!tLb!#3++!se=!#3P=!{u6!tU>!#`k3!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W~!%5W?!#KwY!vb5!#4R=!vt4!#3GF!t$J!-Ed+!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$?S9;!%6'q!,|[&S9<!%6'~!%6'~!%6'XS!%6'D9=!,|t+!-=W~!-=WbNO3S9>!%6'E8;!%6'79?Q!-;9~f0Q!%5q$8y!$|1+;Q8zO2S9@Q8x!${z'Q87!%5K+86Q9@!$}/'!%5Kl!$~7'!%5<%!$~7&!%3v'!%3d$!%3B-!$~7,!%2w0!%2I$96Q97!-5j7!%0u`9:!$|f+:!%0uY!#37O!~bE!{y/!-,`~!-,`Y9>Q9?Q!-+W~!%0u-7jO2Q8>Q89!{$1:!z$,8=!{$-!%0ej!-CM+!%0e$!-+:&!%0e=!-+:,!%0e<!-+:6!%0e]!sR;!srC!sFn1!sFU!w,,1!%>4'6Q1gf9f8O2S9AO1S9!3e1/9B!'E}7!s>$7O3S9C!%B>'Q!se%DO2S9!wM$!t3,9!3eX29!3eX29!3eX/9!3eX/9F!tH&!tN/D!%C,3!tN&G!%C119G!%C,-9G!%C%+9H!#5?%EQ1D!sx$!'Cd8!t#&I!'Zp49I!%Bw-JQ!sx%!s{%JQ9!8CQ%9!-F_$DQ1\Q9IO2Q1]!s`$!'Zd>!tB&K!%Bm-9K!'D;;9G!%Bb3Q1gf:f9O2S9LO1S9MO2S9N!u`$M!%Bk69G!%Bg+!sM+!'D869G!'D4$!yY/!t1%O!xT3O!xT3O!xT0O!'J8=eQ11!u{$ei2K3Hwv!}8$Ki2L2_!#6=$Li2M2H!8<6$M!#9r&1!{\%0!#9r-2!#:@&!6`l$!}|%7i2N1s!s1$No").
Qed.

Lemma car_validate : forall s check s' rc, inflateValidate_m s check = (s', rc) -> CAR s -> CAR s'.
Proof.
  intros s check s' rc E C. unfold inflateValidate_m in E.
  destruct (inflateStateCheck s); [injection E as <- _; exact C|].
  pose proof C as ((R & _) & _ & _ & L & LX). pose proof (proj1 R) as SR.
  assert (Hw : 0 <= is_wrap s < 16) by (unfold SRNGq in SR; change (is_wrap (iset_head s 0)) with (is_wrap s) in SR; tauto).
  destruct (wrap4_facts (is_wrap s) Hw) as (R1 & R2 & N1 & L1 & L2).
  destruct (negb (check =? 0) && negb (is_wrap s =? 0)) eqn:B; injection E as <- _.
  - apply Bool.andb_true_iff in B as [_ B]. apply Bool.negb_true_iff, Z.eqb_neq in B.
    apply car_wrap; [exact C| exact R1| intros _; exact N1| |].
    + rewrite L1. intros H0. exfalso. exact (B (L H0)).
    + apply lxsw_wrap4; [exact LX| left; split; [exact B| reflexivity]].
  - apply car_wrap; [exact C| exact R2| | |].
    + intros H0 Z0. destruct C as (_ & W & _). destruct (W H0) as (Hn & _). apply Hn. apply L.
      rewrite <- L2, Z0. reflexivity.
    + rewrite L2. intros H0. rewrite (L H0). reflexivity.
    + apply lxsw_wrap4; [exact LX| right; reflexivity].
Qed.

(** ** inflateSync: the search moves the state to SYNC (bit buffer drained, have = the match count); a full match resets
   it (flags kept), with a never-seen window size made 15 (iv_16), into TYPE *)
(* the SRNGq setters, as in InflateSyncPost (a baseline red, so not imported) *)
Ltac srng_set := intros; match goal with H : SRNGq ?s |- _ => ds s; unfold SRNGq in *;
    cbn -[Z.pow Z.le Z.lt arr_get arr_len ARRB] in *;
    repeat match goal with K : _ /\ _ |- _ => destruct K end;
    repeat match goal with |- _ /\ _ => split end; first [assumption | lia] end.
Lemma SRNGq_mode_q : forall s m, SRNGq s -> HEAD <= m <= SYNC -> SRNGq (iset_mode s m). Proof. srng_set. Qed.
Lemma SRNGq_have_q : forall s v, SRNGq s -> 0 <= v < 2 ^ 32 -> SRNGq (iset_have s v). Proof. srng_set. Qed.
Lemma SRNGq_flags_q : forall s v, SRNGq s -> - 2 ^ 31 <= v < 2 ^ 31 -> SRNGq (iset_flags s v). Proof. srng_set. Qed.

(* sinv in a mode where none of its mode clauses applies *)
Lemma sinv_quiet : forall t, (is_mode t = SYNC \/ is_mode t = TYPE) ->
  0 <= is_whave t <= is_wsize t -> 0 <= is_wnext t <= is_wsize t ->
  (arr_len (is_lens t) = 320 /\ arr_len (is_work t) = 288 /\ arr_len (is_codes t) = 1444) -> sinv t.
Proof.
  intros t Hm W1 W2 A. unfold sinv. cbv zeta.
  destruct Hm as [Hm|Hm]; rewrite Hm; refine (conj W1 (conj W2 (conj A _)));
    repeat match goal with |- _ /\ _ => split end;
    intros X; cbv in X; first [discriminate X | destruct X as [X|X]; discriminate X].
Qed.

Lemma car_of : forall t, SRNGq (iset_head t 0) -> 0 <= is_bits t < 64 -> 0 <= is_hold t < 2 ^ is_bits t ->
  match is_window_blk t with
  | Some _ => arr_len (is_window t) = 2 ^ is_wbits t /\ (is_wsize t = 0 \/ is_wsize t = 2 ^ is_wbits t)
  | None => arr_len (is_window t) = 0 /\ is_wsize t = 0
  end ->
  sinv t -> is_bits t <= 39 -> WCL t -> is_wbits t <= 15 -> WLOW t -> LXSw t -> CAR t.
Proof.
  intros t SR B H WS SI B39 W Wb L LX. unfold CAR, CUIc, CUR.
  refine (conj (conj (conj SR (conj (conj B H) WS)) (conj SI (conj B39 _))) (conj W (conj Wb (conj L LX)))).
  unfold cks, ck_adl. intros. exact I.
Qed.

(* the search's first half (InflateSync.v, verbatim), named so the proof can hold it as one state *)
Definition sync_pre (s : inflate_state) : inflate_state :=
  if negb (Z.eqb (is_mode s) SYNC) then
    let s := iset_mode s SYNC in
    let k := Z.land (is_bits s) 7 in
    let s := iset_hold s (Z.shiftr (is_hold s) k) in
    let s := iset_bits s (is_bits s - k) in
    let '(s, buf) := sync_drain (S (Z.to_nat (Z.shiftr (is_bits s) 3))) s [] in
    let s := iset_have s 0 in
    let '(got, _) := syncsearch (is_have s) buf in
    iset_have s got
  else s.

Definition inflateSync_alt (iv : ivariant) (s : inflate_state) (zc : ZCall) : inflate_state * ZRet :=
  let z := zc_strm zc in
  let input := zc_input zc in
  if inflateStateCheck s then (s, mkZRet 0 [] z Z_STREAM_ERROR)
  else if Z.eqb (zlength input) 0 && Z.ltb (is_bits s) 8 then (s, mkZRet 0 [] z Z_BUF_ERROR)
  else
    let s := sync_pre s in
    let '(got, len) := syncsearch (is_have s) input in
    let s := iset_have s got in
    let z := zs_set_total_in (wrap64 (zs_total_in z + len)) z in
    if negb (Z.eqb (is_have s) 4) then (s, mkZRet len [] z Z_DATA_ERROR)
    else
      let s := if Z.eqb (is_flags s) (-1) then iset_wrap s 0
               else iset_wrap s (Z.land (is_wrap s) (Z.lnot 4)) in
      let flags := is_flags s in
      let in_ := zs_total_in z in
      let out := zs_total_out z in
      let '(s, z, _) := inflateReset iv s z in
      let z := zs_set_total_in in_ (zs_set_total_out out z) in
      let s := iset_flags s flags in
      let s := if iv_16 iv then (if Z.eqb (is_wbits s) 0 then iset_wbits s 15 else s) else s in
      let s := iset_mode s TYPE in
      (s, mkZRet len [] z Z_OK).

Lemma inflateSync_alt_eq : forall iv s zc, inflateSync_m iv s zc = inflateSync_alt iv s zc.
Proof. reflexivity. Qed.

Lemma drain_shape : forall f t acc, 0 <= is_bits t -> 0 <= is_hold t < 2 ^ is_bits t ->
  exists h b, fst (sync_drain f t acc) = iset_bits (iset_hold t h) b /\ 0 <= h < 2 ^ b /\ 0 <= b <= is_bits t.
Proof.
  induction f as [|f IH]; intros t acc Hb Hh; cbn [sync_drain fst].
  - exists (is_hold t), (is_bits t). split; [ds t; reflexivity| split; [exact Hh| lia]].
  - destruct (Z.leb_spec 8 (is_bits t)) as [L|L].
    + set (t1 := iset_bits (iset_hold t (Z.shiftr (is_hold t) 8)) (is_bits t - 8)).
      assert (Eb : is_bits t1 = is_bits t - 8) by reflexivity.
      assert (Eh : is_hold t1 = Z.shiftr (is_hold t) 8) by reflexivity.
      assert (Hh1 : 0 <= is_hold t1 < 2 ^ is_bits t1).
      { rewrite Eb, Eh, Z.shiftr_div_pow2 by lia. split; [apply Z.div_pos; lia|].
        apply Z.div_lt_upper_bound; [lia|]. rewrite <- Z.pow_add_r by lia.
        replace (8 + (is_bits t - 8)) with (is_bits t) by lia. lia. }
      destruct (IH t1 (acc ++ [Z.land (is_hold t) 255]) ltac:(lia) Hh1) as (h & b & Ed & Hhb & Hbb).
      exists h, b. split; [| split; [exact Hhb| lia]]. exact Ed.
    + exists (is_hold t), (is_bits t). split; [ds t; reflexivity| split; [exact Hh| lia]].
Qed.

Lemma syncsearch_loop_got : forall buf got next, 0 <= got ->
  0 <= fst (syncsearch_loop buf got next) <= Z.max got 4.
Proof.
  induction buf as [|b rest IH]; intros got next Hg; cbn [syncsearch_loop fst]; [lia|].
  destruct (Z.ltb_spec got 4) as [L|L]; [| cbn [fst]; lia].
  match goal with |- context [syncsearch_loop rest ?G (next + 1)] => set (g := G) end.
  assert (Hg' : 0 <= g <= 4) by (subst g; destruct (b =? _); [lia|]; destruct (negb (b =? 0)); lia).
  pose proof (IH g (next + 1) ltac:(lia)). lia.
Qed.

(** CAR v3: a move to SYNC keeps LXSw (SYNC is in both relaxed clauses; bk_ok / FLAGS say nothing at SYNC) *)
Lemma lxsw_mode_sync : forall t, LXSw t -> LXSw (iset_mode t SYNC).
Proof.
  intros t (Hw & Hb & Hf & Hd & _ & _). unfold LXSw. cbs.
  refine (conj Hw (conj _ (conj _ (conj Hd (conj (conj _ _) _))))).
  - destruct Hb as [(H0 & _)|H]; [left; split; [exact H0| right; right; reflexivity]| right; exact H].
  - destruct Hf as [H|[(H0 & _)|H]]; [left; exact H| right; left; split; [exact H0| right; right; reflexivity]| right; right; exact H].
  - intros E. exfalso. unfold SYNC, LENEXT in E. lia.
  - intros E. exfalso. unfold SYNC, DIST in E. lia.
  - intros E. exfalso. unfold SYNC, FLAGS in E. lia.
Qed.

Lemma car_mode_sync : forall t, CAR t -> CAR (iset_mode t SYNC).
Proof.
  intros t ((R & SI & B39 & _) & W & Wb & L & LX). destruct R as (SR & (B & H) & WS).
  pose proof SI as (W1 & W2 & A & _).
  apply car_of; cbs.
  - change (iset_head (iset_mode t SYNC) 0) with (iset_mode (iset_head t 0) SYNC).
    apply SRNGq_mode_q; [exact SR| unfold HEAD, SYNC; lia].
  - exact B.
  - exact H.
  - exact WS.
  - apply sinv_quiet; cbs; [left; reflexivity| exact W1| exact W2| exact A].
  - exact B39.
  - unfold WCL in *. cbs. intros H0. destruct (W H0) as (Wa & _ & Wc). split; [exact Wa| split; [right; unfold BAD, SYNC; lia| exact Wc]].
  - exact Wb.
  - exact L.
  - exact (lxsw_mode_sync t LX).
Qed.

Lemma car_have_sync : forall t v, CAR t -> is_mode t = SYNC -> 0 <= v < 2 ^ 32 -> CAR (iset_have t v).
Proof.
  intros t v ((R & SI & B39 & _) & W & Wb & L & LX) Hm Hv. destruct R as (SR & (B & H) & WS).
  pose proof SI as (W1 & W2 & A & _).
  apply car_of; cbs.
  - change (iset_head (iset_have t v) 0) with (iset_have (iset_head t 0) v). apply SRNGq_have_q; [exact SR| exact Hv].
  - exact B.
  - exact H.
  - exact WS.
  - apply sinv_quiet; cbs; [left; exact Hm| exact W1| exact W2| exact A].
  - exact B39.
  - exact W.
  - exact Wb.
  - exact L.
  - exact LX.
Qed.

Lemma car_sync_pre : forall s, CAR s -> CAR (sync_pre s) /\ is_mode (sync_pre s) = SYNC.
Proof.
  intros s C. unfold sync_pre. destruct (negb (is_mode s =? SYNC)) eqn:NS.
  2: { apply Bool.negb_false_iff, Z.eqb_eq in NS. split; [exact C| exact NS]. }
  cbv zeta.
  pose proof (car_mode_sync s C) as C1.
  pose proof C1 as ((R1 & _ & B39 & _) & _). destruct R1 as (_ & (B & H) & _).
  cbn in B, H, B39.
  set (k := Z.land (is_bits s) 7).
  assert (Hk : 0 <= k <= 7 /\ k <= is_bits s).
  { subst k. replace (Z.land (is_bits s) 7) with (is_bits s mod 8)
      by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    pose proof (Z.mod_pos_bound (is_bits s) 8 ltac:(lia)). split; [lia| apply Z.mod_le; lia]. }
  assert (Hh2 : 0 <= Z.shiftr (is_hold s) k < 2 ^ (is_bits s - k)).
  { rewrite Z.shiftr_div_pow2 by lia. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; [lia|]. rewrite <- Z.pow_add_r by lia. replace (k + (is_bits s - k)) with (is_bits s) by lia. lia. }
  pose proof (car_hb (iset_mode s SYNC) (Z.shiftr (is_hold s) k) (is_bits s - k) C1 Hh2 ltac:(lia)) as C2.
  match goal with |- context [sync_drain ?f ?t []] =>
    pose proof (drain_shape f t [] ltac:(cbs; lia) ltac:(cbs; exact Hh2)) as (h & b & Ed & Hhb & Hbb);
    destruct (sync_drain f t []) as [d buf] eqn:ED end.
  cbn [fst] in Ed. subst d. cbs. cbn [is_bits iset_bits iset_hold iset_mode is_hold is_mode] in Hbb.
  pose proof (car_hb _ h b C2 Hhb ltac:(lia)) as C3.
  match goal with |- context [syncsearch ?h0 buf] =>
    pose proof (syncsearch_loop_got buf h0 0 ltac:(cbs; lia)) as G;
    unfold syncsearch; destruct (syncsearch_loop buf h0 0) as [g1 n1] eqn:ES end.
  cbn [fst] in G. split; [| reflexivity].
  apply car_have_sync; [| reflexivity| lia].
  match goal with |- CAR (iset_have ?t 0) =>
    assert (Ht : is_have t < 2 ^ 32 -> True) by (intros; exact I) end.
  apply car_have_sync; [exact C3| reflexivity| lia].
Qed.

Lemma reset_wbits_comm : forall iv t z w, inflateReset iv (iset_wbits t w) z =
  let '(a, b, c) := inflateReset iv t z in (iset_wbits a w, b, c).
Proof.
  intros iv t z w. unfold inflateReset, inflateResetKeep, auxp. cbv zeta.
  change (inflateStateCheck (iset_wbits t w)) with (inflateStateCheck t).
  change (inflateStateCheck (iset_wnext (iset_whave (iset_wsize (iset_wbits t w) 0) 0) 0)) with (inflateStateCheck t).
  change (inflateStateCheck (iset_wnext (iset_whave (iset_wsize t 0) 0) 0)) with (inflateStateCheck t).
  destruct (inflateStateCheck t); [reflexivity|].
  destruct (iv_aux iv); reflexivity.
Qed.

Lemma reset_wbits : forall iv t z a b c, inflateReset iv t z = (a, b, c) -> is_wbits a = is_wbits t.
Proof.
  intros iv t z a b c E. unfold inflateReset, inflateResetKeep, auxp in E. cbv zeta in E.
  change (inflateStateCheck (iset_wnext (iset_whave (iset_wsize t 0) 0) 0)) with (inflateStateCheck t) in E.
  destruct (inflateStateCheck t); [injection E as <- _ _; reflexivity|].
  destruct (iv_aux iv); injection E as <- _ _; reflexivity.
Qed.
Lemma reset_wrap : forall iv t z a b c, inflateReset iv t z = (a, b, c) -> is_wrap a = is_wrap t.
Proof.
  intros iv t z a b c E. unfold inflateReset, inflateResetKeep, auxp in E. cbv zeta in E.
  change (inflateStateCheck (iset_wnext (iset_whave (iset_wsize t 0) 0) 0)) with (inflateStateCheck t) in E.
  destruct (inflateStateCheck t); [injection E as <- _ _; reflexivity|].
  destruct (iv_aux iv); injection E as <- _ _; reflexivity.
Qed.

Lemma rpre_wrap : forall t w, RPRE t -> 0 <= w < 16 -> (is_wbits t = 0 -> w <> 0) -> (Z.land w 3 = 0 -> w = 0) ->
  LXWR (iset_wrap t w) -> RPRE (iset_wrap t w).
Proof.
  intros t w ((Rw & Rb & R0 & Rs) & WS & A & W0 & Wb & L) Hw Hnz Hlow HX.
  refine (conj (conj Hw (conj Rb (conj R0 Rs))) (conj WS (conj A (conj _ (conj Wb (conj Hlow HX)))))).
  cbs. intros H0. split; [exact (Hnz H0)| exact (proj2 (W0 H0))].
Qed.

Lemma rpre_wbits15 : forall t, RPRE t -> is_window_blk t = None -> RPRE (iset_wbits t 15).
Proof.
  intros t ((Rw & Rb & R0 & Rs) & WS & A & W0 & Wb & L) Hn.
  refine (conj (conj Rw (conj _ (conj R0 _))) (conj _ (conj A (conj _ (conj _ _))))).
  - cbs. right. lia.
  - cbs. rewrite Hn. intros X. exfalso. apply X. reflexivity.
  - unfold WSH0 in *. cbs. rewrite Hn in *. exact WS.
  - cbs. intros X. discriminate X.
  - cbs. lia.
  - split; [exact (proj1 L)|]. destruct L as (_ & L). unfold LXWR in *. cbs. lia.
Qed.

(** CAR v3: the state a full sync match leaves (mode TYPE, flags f) has LXSw from its wrap / wbits / flags facts *)
Lemma lxsw_type : forall t f, (is_havedict t = 0 \/ is_havedict t = 1) -> 8 <= is_wbits t <= 23 -> LXWR t ->
  (f = 0 \/ (f = -1 /\ is_wrap t = 0)
   \/ ((is_wrap t = 2 \/ is_wrap t = 3 \/ is_wrap t = 6 \/ is_wrap t = 7) /\ - 2 ^ 31 <= f < 2 ^ 31)) ->
  LXSw (iset_mode (iset_flags t f) TYPE).
Proof.
  intros t f Hd Hb Hw Hf. unfold LXSw. cbs.
  refine (conj Hw (conj (or_intror Hb) (conj _ (conj Hd (conj (conj _ _) _))))).
  - destruct Hf as [H|[H|H]]; [left; exact H| right; right; left; exact H| right; right; right; exact H].
  - intros E. exfalso. unfold TYPE, LENEXT in E. lia.
  - intros E. exfalso. unfold TYPE, DIST in E. lia.
  - intros E. exfalso. unfold TYPE, FLAGS in E. lia.
Qed.

Lemma car_type : forall t f, CAR t -> - 2 ^ 31 <= f < 2 ^ 31 -> is_wbits t <> 0 ->
  LXSw (iset_mode (iset_flags t f) TYPE) -> CAR (iset_mode (iset_flags t f) TYPE).
Proof.
  intros t f ((R & SI & B39 & _) & W & Wb & L & _) Hf Hnz HLX. destruct R as (SR & (B & H) & WS).
  pose proof SI as (W1 & W2 & A & _).
  apply car_of; cbs.
  - change (iset_head (iset_mode (iset_flags t f) TYPE) 0) with (iset_mode (iset_flags (iset_head t 0) f) TYPE).
    apply SRNGq_mode_q; [apply SRNGq_flags_q; [exact SR| exact Hf]| unfold HEAD, TYPE, SYNC; lia].
  - exact B.
  - exact H.
  - exact WS.
  - apply sinv_quiet; cbs; [right; reflexivity| exact W1| exact W2| exact A].
  - exact B39.
  - unfold WCL. cbs. intros H0. exfalso. exact (Hnz H0).
  - exact Wb.
  - exact L.
  - exact HLX.
Qed.

Lemma car_sync : forall iv s zc s' r, iv_aux iv = true -> iv_16 iv = true ->
  inflateSync_m iv s zc = (s', r) -> CAR s -> CAR s'.
Proof.
  intros iv s zc s' r Haux H16 E C. rewrite inflateSync_alt_eq in E. unfold inflateSync_alt in E.
  destruct (inflateStateCheck s) eqn:SC; [injection E as <- _; exact C|].
  destruct (Z.eqb (zlength (zc_input zc)) 0 && Z.ltb (is_bits s) 8); [injection E as <- _; exact C|].
  destruct (car_sync_pre s C) as [C1 M1].
  assert (SC1 : inflateStateCheck (sync_pre s) = false) by (unfold inflateStateCheck; rewrite M1; reflexivity).
  set (S1 := sync_pre s) in *. clearbody S1.
  assert (Hh1 : 0 <= is_have S1 < 2 ^ 32).
  { destruct C1 as ((R & _) & _). destruct R as (SR & _). unfold SRNGq in SR. cbn in SR. tauto. }
  unfold syncsearch in E.
  pose proof (syncsearch_loop_got (zc_input zc) (is_have S1) 0 ltac:(lia)) as G.
  destruct (syncsearch_loop (zc_input zc) (is_have S1) 0) as [g2 len] eqn:ES. cbn [fst] in G.
  pose proof (car_have_sync S1 g2 C1 M1 ltac:(lia)) as C2.
  destruct (negb (is_have (iset_have S1 g2) =? 4)) eqn:N4; [injection E as <- _; exact C2|].
  assert (SC2 : inflateStateCheck (iset_have S1 g2) = false) by exact SC1.
  set (S2 := iset_have S1 g2) in *. clearbody S2.
  assert (Hf2 : - 2 ^ 31 <= is_flags S2 < 2 ^ 31).
  { destruct C2 as ((R & _) & _). destruct R as (SR & _). unfold SRNGq in SR. cbn in SR. tauto. }
  destruct (rpre_of_car S2 C2) as ((Rw & Rb & R0 & Rs) & WS & A & W0 & Wb & L & _).
  pose proof (rpre_of_car S2 C2) as RP2.
  (* CAR v3: S2's wrap / wbits / flags clauses, for the reset state's LXSw *)
  pose proof C2 as (_ & _ & _ & _ & (Hw2 & Hb2 & Hf2' & _)).
  (* the wrap that the full match leaves, and its facts *)
  set (w := if is_flags S2 =? -1 then 0 else Z.land (is_wrap S2) (Z.lnot 4)).
  assert (Ew : (if is_flags S2 =? -1 then iset_wrap S2 0 else iset_wrap S2 (Z.land (is_wrap S2) (Z.lnot 4))) = iset_wrap S2 w)
    by (subst w; destruct (is_flags S2 =? -1); reflexivity).
  rewrite Ew in E.
  destruct (wrap4_facts (is_wrap S2) Rw) as (_ & Rl & _ & _ & L2).
  assert (Hw : 0 <= w < 16) by (subst w; destruct (is_flags S2 =? -1); lia).
  assert (Hlow : Z.land w 3 = 0 -> w = 0).
  { subst w. destruct (is_flags S2 =? -1); [intros _; reflexivity|].
    rewrite L2. intros H0. rewrite (L H0). reflexivity. }
  replace (is_flags (iset_wrap S2 w)) with (is_flags S2) in E by reflexivity.
  (* CAR v3: the facts of the new wrap w, by cases on the flags test *)
  assert (Hwf : (is_flags S2 = -1 /\ w = 0) \/ (is_flags S2 <> -1 /\ w = Z.land (is_wrap S2) (Z.lnot 4))).
  { subst w. destruct (Z.eqb_spec (is_flags S2) (-1)); [left| right]; split; auto. }
  assert (Hwx : forall b, 8 <= b -> LXWR (iset_wbits (iset_wrap S2 w) b)).
  { intros b Hb8. unfold LXWR. cbs. destruct Hwf as [(_ & ->)|(_ & Ew4)]; [left; right; split; [reflexivity| exact Hb8]|].
    rewrite Ew4. clear - Hw2 Hb8.
    destruct Hw2 as [[[E7|E7]|[E7 _]]|[E7|[E7|[E7|E7]]]]; rewrite E7;
      match goal with |- context [Z.land ?a (Z.lnot ?c)] =>
        let v := eval vm_compute in (Z.land a (Z.lnot c)) in change (Z.land a (Z.lnot c)) with v end; lia. }
  assert (Hfx : forall t, is_wrap t = w ->
            is_flags S2 = 0 \/ (is_flags S2 = -1 /\ is_wrap t = 0)
            \/ ((is_wrap t = 2 \/ is_wrap t = 3 \/ is_wrap t = 6 \/ is_wrap t = 7) /\ - 2 ^ 31 <= is_flags S2 < 2 ^ 31)).
  { intros t Et. rewrite Et. destruct Hwf as [(F1 & ->)|(F1 & Ew4)]; [right; left; split; [exact F1| reflexivity]|].
    destruct Hf2' as [H0|[(H0 & _)|[(H0 & _)|(Hg & Hr)]]]; [left; exact H0| exfalso; exact (F1 H0)| exfalso; exact (F1 H0)|].
    right; right. split; [| exact Hr]. rewrite Ew4. clear - Hg.
    destruct Hg as [G|[G|[G|G]]]; rewrite G;
      match goal with |- context [Z.land ?a (Z.lnot ?c)] =>
        let v := eval vm_compute in (Z.land a (Z.lnot c)) in change (Z.land a (Z.lnot c)) with v end; lia. }
  destruct (inflateReset iv (iset_wrap S2 w) _) as [[s4 z4] rc4] eqn:ER.
  rewrite H16 in E. injection E as <- _.
  pose proof (reset_wbits iv _ _ _ _ _ ER) as Ewb. cbn in Ewb.
  pose proof (reset_wrap iv _ _ _ _ _ ER) as Ewr. cbn in Ewr.
  destruct (Z.eqb_spec (is_wbits S2) 0) as [Z0|Z0].
  - (* wbits 0: the reset runs as on wbits 15, and iv_16 sets 15 *)
    match goal with |- context [if ?c then _ else _] => replace c with true by (cbs; rewrite Ewb, Z0; reflexivity) end.
    cbv beta iota.
    assert (WN : is_window_blk S2 = None) by exact (proj2 (W0 Z0)).
    assert (RP3 : RPRE (iset_wbits (iset_wrap S2 w) 15)).
    { change (iset_wbits (iset_wrap S2 w) 15) with (iset_wrap (iset_wbits S2 15) w).
      apply rpre_wrap; [exact (rpre_wbits15 S2 RP2 WN)| exact Hw| cbs; intros X; discriminate X| exact Hlow|].
      change (iset_wrap (iset_wbits S2 15) w) with (iset_wbits (iset_wrap S2 w) 15). apply Hwx. lia. }
    pose proof (reset_wbits_comm iv (iset_wrap S2 w) (zs_set_total_in (wrap64 (zs_total_in (zc_strm zc) + len)) (zc_strm zc)) 15) as EC.
    rewrite ER in EC. cbn zeta in EC.
    pose proof (car_reset_pre iv _ _ _ _ _ Haux EC ltac:(exact SC2) RP3) as C4.
    change (iset_mode (iset_wbits (iset_flags s4 (is_flags S2)) 15) TYPE)
      with (iset_mode (iset_flags (iset_wbits s4 15) (is_flags S2)) TYPE).
    apply car_type; [exact C4| exact Hf2| cbs; discriminate|].
    pose proof C4 as (_ & _ & _ & _ & (Hw4 & _ & _ & Hd4 & _)).
    apply lxsw_type; [exact Hd4| cbs; lia| unfold LXWR in *; cbs; exact Hw4| apply Hfx; cbs; exact Ewr].
  - match goal with |- context [if ?c then _ else _] =>
      replace c with false by (cbs; rewrite Ewb; symmetry; apply Z.eqb_neq; exact Z0) end.
    cbv beta iota.
    assert (Hb8 : 8 <= is_wbits S2 <= 23) by (destruct Hb2 as [(H0 & _)|H0]; [exfalso; exact (Z0 H0)| exact H0]).
    assert (RP3 : RPRE (iset_wrap S2 w)).
    { apply rpre_wrap; [exact RP2| exact Hw| intros X; exfalso; exact (Z0 X)| exact Hlow|].
      pose proof (Hwx (is_wbits S2) ltac:(lia)) as X. unfold LXWR in *. cbs. exact X. }
    pose proof (car_reset_pre iv _ _ _ _ _ Haux ER ltac:(exact SC2) RP3) as C4.
    apply car_type; [exact C4| exact Hf2| rewrite Ewb; exact Z0|].
    pose proof C4 as (_ & _ & _ & _ & (Hw4 & _ & _ & Hd4 & _)).
    apply lxsw_type; [exact Hd4| rewrite Ewb; exact Hb8| exact Hw4| apply Hfx; exact Ewr].
Qed.

(** ** inflateCopy: the copy is the source with its state block (and its window block, if any) replaced *)
Lemma car_self_blk : forall s b, CAR s -> CAR (iset_self_blk s b).
Proof. intros s b C. exact C. Qed.

Lemma car_blk_some : forall s w0 w1, CAR s -> is_window_blk s = Some w0 -> CAR (iset_window_blk s (Some w1)).
Proof.
  intros s w0 w1 ((R & SI & B39 & _) & W & Wb & L) EW. destruct R as (SR & (B & H) & WS).
  apply car_of; cbs.
  - change (iset_head (iset_window_blk s (Some w1)) 0) with (iset_window_blk (iset_head s 0) (Some w1)).
    unfold SRNGq in SR |- *. cbs. cbn in SR. rewrite EW in SR.
    repeat match goal with K : _ /\ _ |- _ => destruct K end.
    repeat match goal with |- _ /\ _ => split end;
      first [assumption | intros _; match goal with K : Some _ <> None -> ?P |- ?P => apply K; discriminate end].
  - exact B.
  - exact H.
  - cbn in WS. rewrite EW in WS. exact WS.
  - exact SI.
  - exact B39.
  - unfold WCL in *. cbs. intros H0. destruct (W H0) as (_ & _ & WN). rewrite EW in WN. discriminate WN.
  - exact Wb.
  - exact (proj1 L).
  - exact (proj2 L).
Qed.

Lemma car_copy : forall St (hooks : zhooks St) s st s' rc st',
  inflateCopy_m hooks s st = MRet ((Some s', rc), st') -> CAR s -> CAR s'.
Proof.
  intros St hooks s st s' rc st' E C. unfold inflateCopy_m in E.
  destruct (inflateStateCheck s); [unfold sret in E; discriminate E|].
  unfold sbind in E.
  destruct (zalloc hooks 1 SIZEOF_inflate_state st) as [[[[b g]|] st1]| | |]; cbn [mbind fst snd sbind] in E;
    try discriminate E.
  destruct (is_window_blk s) as [wb0|] eqn:EW.
  - unfold sbind in E.
    destruct (zalloc hooks (shl32 1 (is_wbits s)) 1 st1) as [[[[wb g2]|] st2]| | |]; cbn [mbind fst snd sbind] in E;
      try discriminate E.
    + unfold sret in E. injection E as <- _ _.
      apply (car_blk_some _ wb0 wb (car_self_blk s b C)). exact EW.
    + unfold sbind in E. destruct (zfree hooks b st2) as [[u st3]| | |]; cbn [mbind fst snd sbind sret] in E;
        discriminate E.
  - unfold sret in E. injection E as <- _ _. exact (car_self_blk s b C).
Qed.

(** ** inflateSetDictionary: the dictionary goes through updatewindow (a window allocated on first use), havedict := 1;
   a failed allocation leaves MEM *)
Lemma car_shl32 : forall w, 0 <= w <= 23 -> shl32 1 w = 2 ^ w.
Proof.
  intros w Hw. unfold shl32. rewrite Z.shiftl_1_l. apply wrap32_id.
  split; [apply Z.pow_nonneg; lia|]. apply Z.pow_lt_mono_r; lia.
Qed.

Ltac sr_get SR := clear - SR; unfold SRNGq in SR; cbn in SR; tauto.

(* InflateHmBridge's sbind_ret / updatewindow_ret, restated so this file does not import the bridge *)
Lemma car_sbind_ret : forall {St A B} (m : SM St A) (k : A -> SM St B) st a st',
  m st = MRet (a, st') -> sbind m k st = k a st'.
Proof. intros St A B m k st a st' H. unfold sbind. rewrite H. reflexivity. Qed.

Lemma car_uw_ret : forall {St} (hooks : zhooks St) s src e cp st x st',
  updatewindow hooks s src e cp st = MRet (x, st') ->
  exists a, x = match is_window_blk s with
                | Some _ => Some (uw_core s src e cp)
                | None => match a with
                          | Some (b, g) => Some (uw_core (uw_fresh s b g) src e cp)
                          | None => None
                          end
                end.
Proof.
  intros St hooks s src e cp st x st' H. destruct (is_window_blk s) as [b0|] eqn:W.
  - assert (E : updatewindow hooks s src e cp st = MRet (Some (uw_core s src e cp), st)).
    { unfold updatewindow. rewrite W. rewrite (car_sbind_ret _ _ st (Some s) st) by reflexivity. apply uw_core_run. }
    rewrite E in H. injection H as <- _. exists None. reflexivity.
  - destruct (zalloc hooks (shl32 1 (is_wbits s)) 1 st) as [[a st1]| bs k | code | k] eqn:Z.
    + exists a.
      assert (E : updatewindow hooks s src e cp st
                  = MRet (match a with Some (b, g) => Some (uw_core (uw_fresh s b g) src e cp) | None => None end, st1)).
      { unfold updatewindow. rewrite W.
        rewrite (car_sbind_ret _ _ st (match a with Some (b, g) => Some (uw_fresh s b g) | None => None end) st1).
        - destruct a as [[b g]|]; [apply uw_core_run| reflexivity].
        - unfold sbind. rewrite Z. reflexivity. }
      rewrite E in H. injection H as <- _. reflexivity.
    + exfalso. unfold updatewindow, sbind in H. rewrite W in H. cbn beta in H. rewrite Z in H. cbn [mbind] in H. discriminate H.
    + exfalso. unfold updatewindow, sbind in H. rewrite W in H. cbn beta in H. rewrite Z in H. cbn [mbind] in H. discriminate H.
    + exfalso. unfold updatewindow, sbind in H. rewrite W in H. cbn beta in H. rewrite Z in H. cbn [mbind] in H. discriminate H.
Qed.

Lemma car_uw : forall s src e c, CAR s -> is_window_blk s <> None -> 0 <= c < 2 ^ 32 ->
  (forall i, 0 <= i < c -> 0 <= arr_get src (e - c + i) < 256) -> CAR (uw_core s src e c).
Proof.
  intros s src e c C Hn Hc Hsrc.
  pose proof C as ((R & SI & B39 & _) & W & Wb & L). destruct R as (SR & (B & H) & WS).
  assert (Hwb : is_wbits s = 0 \/ 8 <= is_wbits s <= 23) by sr_get SR.
  assert (Hwh : 0 <= is_whave s < 2 ^ 32) by sr_get SR.
  assert (Hwn : 0 <= is_wnext s < 2 ^ 32) by sr_get SR.
  assert (I1 : is_wsize s <> 0 -> is_wnext s <= is_wsize s /\ is_whave s <= is_wsize s) by sr_get SR.
  assert (I2 : is_wsize s <> 0 -> is_whave s < is_wsize s -> is_wnext s = is_whave s) by sr_get SR.
  assert (Hby : forall i, 0 <= i < arr_len (is_window s) -> 0 <= arr_get (is_window s) i < 256) by sr_get SR.
  cbn in WS. destruct (is_window_blk s) as [bk|] eqn:EB; [| exfalso; apply Hn; reflexivity].
  destruct WS as (WL & WZ).
  assert (WZ' : is_wsize s = 0 \/ is_wsize s = arr_len (is_window s)) by (rewrite WL; exact WZ).
  pose proof (uw_core_wfacts s src e c ltac:(lia) WL WZ' Hwh Hwn I1 I2 Hc) as WF.
  pose proof (uw_core_bytes s src e c ltac:(lia) WL WZ' Hwh Hwn I1 Hc Hby Hsrc) as BY.
  cbv zeta in WF. destruct (uw_core_shape s src e c) as (ws & wh & wn & w & EQ). rewrite EQ in WF, BY |- *.
  cbn [is_wsize is_whave is_wnext is_window iset_whave iset_wnext iset_window iset_wsize] in WF, BY.
  destruct WF as (F1 & F2 & F3 & F4 & F5).
  assert (P23 : 2 ^ is_wbits s < 2 ^ 32) by (apply Z.pow_lt_mono_r; lia).
  apply car_of; cbs.
  - change (iset_head (iset_whave (iset_wnext (iset_window (iset_wsize s ws) w) wn) wh) 0)
      with (iset_whave (iset_wnext (iset_window (iset_wsize (iset_head s 0) ws) w) wn) wh).
    apply SRNGq_wset; cbs; [exact SR| lia| lia| lia| exact BY| lia| | intros _; lia].
    intros _ X. apply F4. lia.
  - exact B.
  - exact H.
  - rewrite EB. split; [lia| right; lia].
  - apply (sinv_core (iset_head s 0)); [reflexivity| cbs; lia| cbs; lia| exact SI].
  - exact B39.
  - unfold WCL in *. cbs. intros H0. destruct (W H0) as (_ & _ & WN). rewrite EB in WN. discriminate WN.
  - exact Wb.
  - exact (proj1 L).
  - exact (proj2 L).
Qed.

Lemma car_fresh : forall s b g, CAR s -> is_window_blk s = None -> is_wbits s <> 0 -> CAR (uw_fresh s b g).
Proof.
  intros s b g C EN Hnz. unfold uw_fresh.
  pose proof C as ((R & SI & B39 & _) & W & Wb & L). destruct R as (SR & (B & H) & WS).
  assert (Hwb : is_wbits s = 0 \/ 8 <= is_wbits s <= 23) by sr_get SR.
  cbn in WS. rewrite EN in WS. destruct WS as (_ & WZ).
  assert (AL : arr_len (iarr_u8_of g 0 (shl32 1 (is_wbits s))) = 2 ^ is_wbits s)
    by (unfold iarr_u8_of; rewrite arr_len_init; apply car_shl32; lia).
  pose proof SI as (W1 & W2 & _).
  apply car_of; cbs.
  - change (iset_head (iset_window (iset_window_blk s (Some b)) (iarr_u8_of g 0 (shl32 1 (is_wbits s)))) 0)
      with (iset_window (iset_window_blk (iset_head s 0) (Some b)) (iarr_u8_of g 0 (shl32 1 (is_wbits s)))).
    apply SRNGq_wblk; [exact SR| | exact AL].
    intros i Hi. unfold iarr_u8_of. rewrite arr_get_init. unfold init_u8. apply wrap8_range.
  - exact B.
  - exact H.
  - split; [exact AL| left; exact WZ].
  - apply (sinv_core (iset_head s 0)); [reflexivity| exact W1| exact W2| exact SI].
  - exact B39.
  - unfold WCL. cbs. intros H0. exfalso. exact (Hnz H0).
  - exact Wb.
  - exact (proj1 L).
  - exact (proj2 L).
Qed.

(** CAR v3: a mode change keeps LXSw when the old mode is past the header (or the stream is raw) and the new mode is
    none of LXSw's mode-guarded ones *)
Lemma lxsw_to_mode : forall t m, LXSw t -> m <> LENEXT -> m <> DIST -> m <> FLAGS ->
  ((is_mode t <> HEAD /\ is_mode t <> BAD /\ is_mode t <> SYNC) \/ is_wrap t = 0) -> LXSw (iset_mode t m).
Proof.
  intros t m (Hw & Hb & Hf & Hd & _ & _) N1 N2 N3 Hm. unfold LXSw. cbs.
  refine (conj Hw (conj _ (conj _ (conj Hd (conj (conj _ _) _))))).
  - destruct Hb as [(H0 & Hmm)|H]; [| right; exact H]. exfalso.
    destruct Hm as [(M1 & M2 & M3)|Z0]; [destruct Hmm as [X|[X|X]]; [exact (M1 X)| exact (M2 X)| exact (M3 X)]|].
    destruct Hw as [[[X|X]|(_ & X)]|[X|[X|[X|X]]]]; first [rewrite Z0 in X; discriminate X | lia].
  - destruct Hf as [H|[(H0 & Hmm)|H]]; [left; exact H| | right; right; exact H].
    destruct Hm as [(M1 & M2 & M3)|Z0]; [exfalso; destruct Hmm as [X|[X|X]]; [exact (M1 X)| exact (M2 X)| exact (M3 X)]|].
    right; right; left. split; [exact H0| exact Z0].
  - intros E. exfalso. exact (N1 E).
  - intros E. exfalso. exact (N2 E).
  - intros E. exfalso. exact (N3 E).
Qed.

Lemma car_havedict : forall t v, CAR t -> - 2 ^ 31 <= v < 2 ^ 31 -> v = 0 \/ v = 1 -> CAR (iset_havedict t v).
Proof.
  intros t v ((R & SI & B39 & _) & W & Wb & L) Hv Hv01. destruct R as (SR & (B & H) & WS).
  pose proof SI as (W1 & W2 & _).
  apply car_of; cbs.
  - change (iset_head (iset_havedict t v) 0) with (iset_havedict (iset_head t 0) v). srng_set.
  - exact B.
  - exact H.
  - exact WS.
  - apply (sinv_core (iset_head t 0)); [reflexivity| exact W1| exact W2| exact SI].
  - exact B39.
  - exact W.
  - exact Wb.
  - exact (proj1 L).
  - destruct L as (_ & Hw & Hb & Hf & _ & Hk & HF). unfold LXSw. cbs.
    exact (conj Hw (conj Hb (conj Hf (conj Hv01 (conj Hk HF))))).
Qed.

Lemma car_mem : forall t, CAR t -> ((is_mode t <> HEAD /\ is_mode t <> BAD /\ is_mode t <> SYNC) \/ is_wrap t = 0) ->
  CAR (iset_mode t MEM).
Proof.
  intros t ((R & SI & B39 & _) & W & Wb & L) Hmw. destruct R as (SR & (B & H) & WS).
  apply car_of; cbs.
  - change (iset_head (iset_mode t MEM) 0) with (iset_mode (iset_head t 0) MEM).
    apply SRNGq_mode_q; [exact SR| unfold HEAD, MEM, SYNC; lia].
  - exact B.
  - exact H.
  - exact WS.
  - exact (sinv_mem (iset_head t 0) SI).
  - exact B39.
  - unfold WCL in *. cbs. intros H0. destruct (W H0) as (Wa & _ & Wc). split; [exact Wa| split; [right; unfold BAD, MEM; lia| exact Wc]].
  - exact Wb.
  - exact (proj1 L).
  - apply lxsw_to_mode; [exact (proj2 L)| unfold MEM, LENEXT; lia| unfold MEM, DIST; lia| unfold MEM, FLAGS; lia| exact Hmw].
Qed.

Lemma car_setdict : forall St (hooks : zhooks St) s zc d st s' r st',
  Forall (fun x => 0 <= x < 256) d -> zlength d < 2 ^ 32 ->
  inflateSetDictionary_m hooks s zc d st = MRet ((s', r), st') -> CAR s -> CAR s'.
Proof.
  intros St hooks s zc d st s' r st' HB HL E C. unfold inflateSetDictionary_m in E.
  destruct (inflateStateCheck s); [unfold sret in E; injection E as <- _ _; exact C|].
  destruct (negb (is_wrap s =? 0) && negb (is_mode s =? DICT)) eqn:G; [unfold sret in E; injection E as <- _ _; exact C|].
  match type of E with context [if ?bad then sret (s, _) else _] =>
    destruct bad; [unfold sret in E; injection E as <- _ _; exact C|] end.
  assert (Hnz : is_wbits s <> 0).
  { intros H0. destruct C as (_ & W & _). destruct (W H0) as (Hw & Hm & _).
    apply Bool.andb_false_iff in G as [G|G]; apply Bool.negb_false_iff, Z.eqb_eq in G; [exact (Hw G)|].
    rewrite G in Hm. unfold DICT, HEAD, BAD in Hm. lia. }
  assert (Hsrc : forall i, 0 <= i < zlength d -> 0 <= arr_get (arr_of_list d) (zlength d - zlength d + i) < 256).
  { intros i Hi. replace (zlength d - zlength d + i) with i by lia. rewrite Forall_forall in HB. apply HB.
    apply arr_get_of_list_In. exact Hi. }
  assert (Hc : 0 <= zlength d < 2 ^ 32) by (pose proof (zlength_nonneg d); lia).
  unfold sbind in E.
  destruct (updatewindow hooks s (arr_of_list d) (zlength d) (zlength d) st) as [[x st1]| | |] eqn:EU;
    cbn [mbind fst snd] in E; try discriminate E.
  destruct (car_uw_ret hooks s _ _ _ st x st1 EU) as (a & Ex). subst x.
  destruct (is_window_blk s) as [bk|] eqn:EB.
  - unfold sret in E. injection E as <- _ _. apply car_havedict; [| lia| right; reflexivity].
    apply car_uw; [exact C| rewrite EB; discriminate| exact Hc| exact Hsrc].
  - destruct a as [[b g]|].
    + unfold sret in E. injection E as <- _ _. apply car_havedict; [| lia| right; reflexivity].
      apply car_uw; [exact (car_fresh s b g C EB Hnz)| unfold uw_fresh; cbs; discriminate| exact Hc| exact Hsrc].
    + unfold sret in E. injection E as <- _ _. apply (car_mem s C).
      (* the guard: a raw stream, or mode DICT *)
      apply Bool.andb_false_iff in G as [G|G]; apply Bool.negb_false_iff, Z.eqb_eq in G; [right; exact G| left].
      rewrite G. unfold DICT, HEAD, BAD, SYNC. lia.
Qed.
(* LIA_LEAK firewall (              ): InflateInvKit, loaded above, sets zify's division flag to false; every loader
   of this file gets back the value the arms run with *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
