(* pc-inflate            (the OI_D carrier, ruled B'' by                     and       ): the per-API model lemmas that
   keep an inflate stream's carrier, CAR (its definition: InflateCarDef.v,                    ). Each reads
   `<api>_m .. = (s', ..) -> CAR s -> CAR s'`; a creating call (inflateInit2_) gives CAR of its fresh state. *)
From Stdlib Require Import ZArith Lia Bool List.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inflate InflateApi2 GzHeader
  InflateInv InflateInvCall InflateInvW InflateInvC InflateInvApi InflateLeave InflateSync InflateCarDef HarnessFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_InflateCarrier () := KReplay.lz_vm "##Q,I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<InflateState=i!s3%_state00C47Corelib4Init5Logic3notI!s?72eq00!s@,7Numbers7BinNums1Z00K!sD?1!s|83and!s}/!t?/or!syB2!sD=8positive!sKI3!sKG1C56Stdlib6ZArith6BinInt1Z2leC!wyx8is_wbits!t,y7is_mod!u3~flags!x3@3!vt<3opp!sC=pow!wV>t!uIy;is_havedict!wY}back!t+}wrap!t+l=!t+&CarDef4LXS!w\=3lor!sC<4land!sD>no!w7z4HEAD!t%y3B!t${4SYNC!t%y6LENEXT!u-zDIS!t%z5FLAGS!t&y9iset!|G$K!#:H09Datatypes4list02I4!{$&9micromega:ZM!s1';!{=%!tf$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!spK2!v2<3nat!sEC1!u|N1!wDB!#?I2!sF3!w876VarMap1!x&9!sD,!sb75Tauto8GFormula08I!vQC7!sQ'0C!su;5eKind!u@=uni!t\?4kind!vt8!t|36!sJF4K!uHL1!yg>5PExpr!{+F3Op2!spG!xx>!v>$!uvG5!sJF3!t6<6option02!x7<8B!sl&C!{H@CZ!sT$Checker_soundK!#G67eq!{H?bool!#GV-!sF81!tZA=!tZ0C!{v<4find!#J]76eq_!sB;8!sB%_!#>C<>pow_pos_nonneg!#J574True00!sj<:pow!sf&!~M@3!sD@1!ziI3!ziE6!sIE7!#GG=N!|DK!{5G7!vp85False00".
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
  ltac2:(KReplay.run1z (kr_t_InflateCarrier ()) [] "#9q1p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2g0000S10g001VS11g001oS12g002IS13g002gS14Q14O3S15O1S16g003ES17g003`S18Q!s%&2Q!sW$4:S19g004XS1:Q1:g005=S1;O1O1S1<O1S1=Q!sH$5bS1>Q1:Q!sC'?O1S1@O3!sr%Q!sN$!sC%3O2S1AQ17!sA-!ta$Bg006GS1C!sQ$:Q!t/%DO1S1Eg006cS1Ff1O1O2S1GO2O2!ty+!t,'!tM,HO3!sD4>!sD+I!sD6:!sG/JO1S1K!u43>!sI/LO1S1MO3O2O2O2S1NO2!uJ$8!uP-!t}$!uT$!vt/8BS1O!s@%!tF%!tI%:!t/':!s2->Q1L!t>%P!s,%QO1!s$,S1R!s,%S!uG0!t',!st+!t1/!si$S1T!sj'U!s/'V!ug,!si0>Q!sJ,W!uh%S1X!uf&GQ1C!u`+!sV+?!sV'Y!v>%!v9'!uy&9`S1Z!v;1!vS+!s>$g00;?S1[!yI&S1\Q!t@%!sP%\Q1B!s{&N!s+$Cg00;]g00<:Q1H!tW$PO1S1]O2S1^O1S1_!t$&O2g00<WS1`!s7&Q1^!tr%!tx8=3S1a!tx-!tr%a!ue+!{8&!s\$7!wG>!s/%!w:+b!s/'cO3!u7%Q14g00>US1df2!{K%e!s=$!s5$!yA-:Q1D!sd'fO1S1gO2O2pB1000!tO5!tI%!t=+h!t=&!t%6f!sH%i!st,O2!uG8!z2&jO3Q1N!sP'!s$'i203HnzpB1120i211s!s1$1Q10!vx'!#3i+Q14Q!#3'-4!vq/S1k!sX$5!ty$EQ1Ff0!v6%lO!~[14Q!~N24Q!~A24Q!~+/4Q!}o/m!}o80!}o3Q1O!s;%S!s;7!|I0!s8$!|7+n!t-&l!|7&!sD$!{}&S1o!z-/Q1Z!tG+S1p!{~3!sA$!{y,qQ1nO2S1r!sN'qQ15!t;&m!yk'_!s_&O2Q!{X%0!{X+S1s!{[7Q1a!ut-!s80!wc/t!{Y3!sH$!{5/Q1d!#7U&u!z,&!y\$!zn8!sd$!z\'!sU0!zO0S1v!sZ2jO3S1wQ1m!zH3S1x!sQ%g00@3S1y!}|+S1z!zJ-!y|4!}4&{!v7%!y592!y572!y572!y542!y50|!t-&{!y5&2!y50}!y53!tG'S1~!y532!y5020Q1|O2S21!sN&20!y5;2!y5-2!y5,22!y5;2!y542!y5223!y532!y573!w1$24!x^&3!y5<2!y5-!sU1!y5125!sZ2jO3S26!y56i221EpB1122i232LX!s2$3!#4\?!uW%!#4a/!s9'!ur/!uo/!sF'4O3S28Q!#4j3!sF'!#4o0!s<'I!s<8K!tM5!#4~+29!wv&!#3`'!#3N$!#3+,28!sI%29Q!~a2!~3%vQ1wQ29!|_42:!tE'y!#;F0S2;!vM7@!vH0@!vC1<!vC-@!v>&=Q!}+'!sj/!v91@!v43@!v/0@!v&0>!uN&!|U+!|C$!{y/2=!v&&>Q!{V1!{$%25Q26Q2>!v&5?!yR%!yL32:Q!v'/!xz%28!uO'!wd+!t`>!wd,!t`>!wd6@!t`9!w_6H!w_0H!w_1!#Hi-H!w_&B!zw5H!w_3H!w_3H!w_0H!w_0C!zcE!#Cg%2C!zc?C!u}5D!zc2HO3S2E!u}7K!u}0K!u}1F!u}-K!u}&G!z^5K!u}3K!u}3K!u}0K!u}0H!x|EG!u}&H!x|?H!u}5I!z^:DQ!v'/!x\%2B!z^+C!t`E!w_,!t`>!w_6J!z^LI!w_0I!w_1K!w_-I!w_&L!z^5I!w_3I!w_3I!w_0I!w_0M!z^EL!ul&M!z^?M!u}5N!z^2IO3S2O!u}7M!u}0M!u}1P!u}-M!u}&Q!z^5M!u}3M!u}3M!u}0M!u}0R!x|EQ!u}&R!x|?R!u}5S!z^:NQ!v'/!x\%2L!z^+M!t`E!w_,!t`>!w_6T!z^B!#:Q$2=!z&'!#9T'!y;>!#9T+!y;>!#9T5U!y;2@O3S2VQ!#9l;UQ2VQ!#8PC!#5'$2G!u8+H!u8E!#4-+!u8>!#4-5W!u82KO3S2XQ!#4F;WQ2XQ!#3&C!{]%2Q!u8+R!u8E!z`,!u8>!z`6Y!u82MO3S2ZQ!zx<YQ2ZQ!y\<3g00AQS2[!ss%!tl%1!t1,!#Gz&O!s:&f1g00BmS2\!sD+=O2O3O2!sF-CJS2]!sF&g00ChQ1=O1S2^!sP%f1Q2[!#GM$!#3d4yf4O!#FJ0!s8&!#3l+!s]$!sB04O3S2_!#MB+4!#I7$`O!#3|0!sT&!#4$0!s;&I!s;7K!tT4!#44,a!tX&!#NA0!t^,b!sv-Of4!v%$DFS2c!t80!s@'EaS2d!t=,!s='G;S2e!tB%S2f!yI&`!#NS%!t:$Y!sB%g!t\,!sh%Z!tY-h!tt1!sA&!#NS+iQ!t&%!#4[$iQ2_!t8&a!s\$!#NP&4!#NP,!sh$!#NP%j!z~0!tP+a!tP+!s82!#9#-!#RF$7!un3HVS2lO!#NU05!xD%m!#M~%5O!#NU&S2n!#NX2!sl%J3S2o!sl%!s]1i!s]%p!|m'!s_3KNS2q!y$25!yR75!yR75!yR45!yR0!~31Q2[g00LjS2rf5f4O2O1f0!{~66O!{~36O!{~=6!wA+!{{'6O1!wl'!s|3!uL36!uL76!uL46!uL0!{u87O!#W857O1Q!{m4!s;$!{h0!s8$!{c+s!t-&!uE'7!zK%C!t4+!#fR5Q1Z!tP17!s>2!{i,tQ!t0%!{i%t!u[,!sf'!t$3!s@&!vY37!vY77!vY47!vY0!|t07!|t-!sM$!#g/;Q1a!uU-!s80!y+27!vt2!|i38!|i%!#]x&8O!#X@:!sd$!|a'!sU0!#ex9!sW$!|Y38!vX&S2v!s>5IO3S2w!s>5!v^08!v^+S2xO!|b4p-!#:z%NJS2yg00NjS2zg00OVS2{g00PBS2|!sI%PkS2}!s1%QT!t,$!y+&2S2~g00R5S3!st&R^S31Q!s%4g00S=S32O1O1S33O1S34O1S35O1S36O1S37O1S38O2S39O3S3:Q!sx$Q33O2S3;O3g00S\S3<O2S3=Q2yQ2zQ!s/+2{Q!tz$Q!s^,7O2S3>O3Q!sY%?!sY3!s/??!s/5g00THS3@Q2z!yK$!s$4g00ThS3A!sG$g00UHS3BQ13f!#nw$UfS3CQ13!sB$VDS3Dg00VhS3E!s;'WSS3Fg00X2S3GQ3Gg00XRS3Hg00Y2S3IQ!sQ&Q3FQ!sG$Q3HQ!s=Pg00YVS3J!sB:Z:S3K!x4%ZeS3L!xW$;O2S3Mg00[HS3Ng00[oS3O!sA$@O2S3PO4g00\RS3QO7S3RQ!t,9Q!t$$Q3MQ3NQ!sf&!}7&2S3SO4Q!sf%TO7g00]2S3U!sm9!t+L4O2S3V!t#+Wg00]VS3X!sf7f3O6O7O7!vm<!tDLHO2S3Y!tD+Z!sxeIO2S3[!sx+\!sxeKO2S3]!sx&!s^NMO2S3^!s^&O7S3_O7O7!ww$^:S3`Q3GO1!tm<W!s@<T!s@<!v]=!u}=RQ!tf'!s$$8g00^\!sQ,!wg$ag00_>f0f2g00`0g00`JS3bg00`jS3c!#7C$!s6$aJf0f2O2Q3cO3dg00b6!yt%f1O3O4S3di244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127i284__p!s4%8!#79$Q1!#@f/f0!#@a,f0!#DI/3e!#:V'f0!#FG$3ff1O!#@P-f0!#<p0f0!#<k0f0!#9-,f0!#I6-3g!sn/!#GP%3h!s90!t\'!s;0HO3S3i!s90IO3S3j!s90@!s\2!tT,!#:W'3k!#=m+!#:]$pB1127!s+$8f0!#@z+9!#>Q$yf9O1f2O3i297__arith!w?$9!#;t44!#<a6!uF/!#<i$!#<W6@O3Q!#<C$!s$%!sH09!t'79O!vK7!s@+H!s;7I!s;7@!s;7!#>7/9O!#EJ0!#AH+!yl-9!yl/9!#GJ7f9!x`&l!w,,:!#7W$m!yy19!yy29!yy29!xK/9!yy0nO!#G:6:!va5O!s;$!#G:3:!#G:3:!#G:-3o!t-%3!#LJ$!t$&!#G-9!tD07!s>2!#G-'3pQ!s|%!sK$3pQ3l!t2&n!#E{/:!#E{,!sh$!#E{?!tJ,!s80!#E{<:!#E{6!#<>%q!#EL%;O!#E{::!#E{,!sU1!#E{9:!#E{2f:!xc2:!xc2:!xc/:!#OB;O2f!tf+y!u}+g00bUS3r!s=&!th$3!{,,!#5O$3f!zW,<!up%s!vz$3g!yl8<!yl7<!yl7<!yl4<!yl0t!x`&s!yl&<!yl-S3u!yo3!tG'S3v!yr3<!yr1wQ3tO2S3x!yu'wQ3!#Wz%3g!yu0<!yu-<!yu+S3y!yx;<!yx4<!yx1S3z!y{3<!y{7=!w1%!$%-$!s5$!y{:<!y{/!sU0!#~:03|!sZ2qO3S3}!xW$i!s+$jQ!#8X$S3~!yT3i2:1zpB012:f9Q14f0O6!y?,!$+S4!|1%4!sh$!$+S:;!y?7;!y?7;!y?4;!y?/4!wj$7Q4!#:H$!t$&!#4,9!tD07!s>2!y9+42Q!s|%!sK$42!$+J:;!y6-;O!#4,B;!y34;O!#4,?;!y07!};%4!#YH$!s5$!y0:;!y0-!sU1!#4,9;!#4,'!$+>3Q!#3+'!sg$!v]+1Q3fO1S44!sl%f<Q2\f0Q1=O2S45O!#ef+<Q2]f0Q2^O2S46O3O2!ye/1O6!sx'6!sW&;Q2\!uh$!sq$7!sq-;Q2]Q14!sr&8!s@%!sc1<Q!sX0<Q48O!#50,!w['f=!#=7-=!#=78!$Gg%49!{E,>!wI%:O!#=7/=!#7R1=!#7R1=!#7R-=!#=7-4;!|08>!|07>!|07>!|04>!|00<!|0&:!|0&>!|0-S4=!zg1Z!tG+S4>!|63>!|61?Q4<O2S4@!|9'?Q4!$'K%4;Q!|9/>!|9->!|9+S4A!|<;>!|<4>!|<1S4BQ!|?2>!|?7?!wt%C!{h&?!|?<>!|?/!sU0!#6I04D!sZ2qO3S4E!xX,>!xx2>!xx2>!xx/>!#=L=S4Ff0!{@0=!{@+!s;->!s;$Q!{F5?!{F/?!{F9?!xY&G!{F,@!vP%HO!{F0?!uL2?!uL2?!uL/?!{F0I!{F8@!{F7@!{F7@!{F4@!{F0J!z1&H!{F&@!{F0K!yq1Z!tG+S4L!{F3@!{F1MQ4JO2S4N!{F'MQ4!#xB%4IQ!{F/@!{F-@!{F-OO!{F:@!{F4@!{F3!$$T$7!ul2!{F3A!wt%Q!zo&A!{F<@!{F/!sU0!{F2R!sZ2!{F$S!xX,!$9,1f!$9+1f!$9'-f@!{F@Tf0!{-,A!{-$g00c1S4UQ13Q47!tV$!#Ei<D!us%VO!#Ei=D!y~7D!y~7D!y~4D!y~0W!xi&V!y~&D!y~0X!y~3!tG'S4Y!y~3D!y~1ZQ4WO2S4[!y~'Z!#Ei:D!y~-D!y~-\!y~;D!y~4D!y~3]!y~3D!y~7E!w1%^!yO&E!y~<D!y~/!sU0!y~2_!sZ2!y~$`Q!#EV4S4ai2;1wpB012;S4bfQfCf1!uc,8Q!$^3%B!y1,C!t~%c!v3%!$\08C!y17C!y17C!y14C!y10d!y1&c!y1&C!y10e!y13!tG'S4f!y13C!y11gQ4dO2S4!#|'&4g!$Z=3!y1&C!y1-C!y1-i!y1;C!y14C!y13j!y13C!y17!}<&k!xZ&D!y1<C!y1/!sU0!y12l!sZ2!y1$m!$Xa5efBf0O6i2<1H!y5$<!s+$0f1f0O2n200100001012!s/$00!sL%!$R>$2!#<B%8O3Q!#3x%8!tE$!#3x3!#;T%!#3i&!#9K'!#99$!#8o-!}o-!#8L0!#7v$4RQ4S!{J8n!{E%fLf?f3f4O!#=h-!#My3!#@d%oO!#My=?!{D7?!{D7?!{D4?!{D0p!u8&o!{D&?!{D0qQ!{D2!tG'S4r!{D3?!{D1sQ4pO2S4t!v^'s!#N&:?!{D-?!{D-uO!{D:?!{D4?!{D3vQ!{D2?!{D7!#AE%w!zm&@!{D<?!{D/!sU0!{D2x!sZ2!{D$y!#N65ef>f0O6!zq,!{7-211000!s'$i2=3HwwpB212=!s+$3!sY$2!{L%!v3+y!#^/0!s@5H!s;7I!s;7@!s;7!#dQ/!s8$!#dQ1!sW-;!tX<;!tX7;!tX7;!tX7;!tX4;O!$+O8!#GP,;!#GP-;!#GP8;!{:&zQ!#^A%!sd/!#AG/;!#AG1;!#AG-;!#GA/{!#33%!#]f&!#]T$!#]2-4z!}3&{Q!#\g0!#\9$3|Q!#Ze$!t+%<!tY2<!tY2<!tY/<!#ahI!#][/!#Ub+=O!#ah9!#Ry%!#6''!#Pp&!#P^$!#P<-!#6'-!#Oq/!#OC$4DQ4E!#6'5!#V;%!wo+!#]#0!$Un+!#6+&!#_5$4|!t+$!$U}'!#6+0!uD$!#6+2=!#6+6=!#6+3=!#6+/}!u9&|!#6+%!t$$!#]#9!tD07!s>2!#5~+~Q!s|%!vV%~!$\T/!#5{,=!#5{,!sh$!#]#?!tJ,!s80!#]#<=!#5u6!#X\$5!#_d$!s5$!#5u9=!#5u,!sU1!#]#9=!#5r%!$Z/5!zC,>O!#]#,!#\w'>Q!#\m/>Q!#\c/!yN,!#\h,1Q28O1S5!#>U+2\!sN'!#\u$5!$DP-=Q2]!sE+2^O2S53O!#\z+!sm+>Q!s]0>Q53O3Q!#Lg$!sM-?!sM+!s;-@!s;$Q!#4]4A!#4]-A!#4]8A!#4]$54!{m,B!wq%5O!#4l/A!#391A!#391A!#39-A!#4l-56!|X8B!|X7B!|X7B!|X4B!|X/57!v/&!#A/$!t$&!#?^&58!{71Z!tG+S59!|^3B!|^05:Q57O2S5;!wu':Q54!t;&6Q!|a/B!|a-B!|a+S5<!|d;B!|d4B!|d1S5!#5f$7!ul2!|g3!#L/$5>!|8&C!|g<B!|g/!sU0!#?^05?!sZ2qO3S5@!xX,B!xx2B!xx2B!xx/B!#U/>5Af0!{-,C!{-%!#H0$5!tQ%!#9'3!zd+F!un%BO2!#U&<F!yy7F!yy7F!yy4F!yy0!$_z%5!#PH$!t$&!yy+D!yy3!tG'S5E!yy3F!yy1FQ5CO2S5G!yy'F!#U&:F!yy-F!yy-H!yy;F!yy4F!yy3I!yy3F!yy7G!w1%J!yJ&G!yy<F!yy/!sU0!yy2K!sZ2!yy$L!#L^65M!#T}%5NfQfEf7f!#kk/!$[W+!y-'!#W#$5O!v0$!$[f'!y-1E!y-7E!y-7E!y-4E!y-0P!y-&O!y-&E!y-0Q!y-3!tG'S5R!y-3E!y-1SQ5PO2S5T!y-'S!$]`/!y--E!y--E!y--U!y-;E!y-4E!y-3V!y-3E!y-7!}9&W!xW&F!y-<E!y-/!sU0!y-2X!sZ2!y-$Y!$`,5efD!#La+!#TzS?!#<M%!#3p$3!t@$!#3p3!#;G%!#3a&!#9>'!#9+$!#8b-!}g-!#8?0!#7i$5?Q5@!{B8Z!#Tz'A!#Tz2!#Et4!#f@$5[O!#Et=A!{?7A!{?7A!{?4A!{?0\!u8&[!{?&A!{?0]Q!{?2!tG'S5^!{?3A!{?1_Q5\O2S5`!v^'_!#E}:A!{?-A!{?-aO!{?:A!{?4A!{?3bQ!{?2A!{?7!#A8%!#`4$!s5$!{?:A!{?/!sU0!{?2d!sZ2!{?$e!#F15ef@!#TzF!#TsE<O!#S#5!s;$I!s;7@!s;7!#S#/!s8$!#S#/!sU-=!t<7=!t<7=!t<7=!t<4=!t<0Q!#u:$!sC'>!t<'!#IW'?O1Q13Q!#^]%:f=Q1H!#OV1!$vf&!#^M%!$vf&!#]/'!#\u$!#\S-!$vf,!#\00!#[Z$4xQ4y!$vf5!td,@O!#K=6@!#K=0@!#K=0!u0$!#K80BO1S5f!sU&?Q2\Q1H!#K3%g!so-?Q2]Q1H!#K-%hO!#K-,!sc'@Q!sX0@Q5hO3Q5A!#K-%!sM'A!sM+!s;-B!s;$!vo,!x-'fC!#K--C!#K-8C!~}&iQ!#q=%!sd/!#D}/C!#D}1C!#D}-C!#Jw/j!wT&!#pb&!#pP$!#p--5i!u;&jQ!#oc0!#o5$4_Q4`!t9,D!tY2D!tY2D!tY/D!#FX?kf0!vX,E!vX%!#9f%g!y%$!#9f3!#87'H!#4+$!$pl$!#FX9HO!#875H!#876H!#873H!#87/!#g;%5!%@j&!t$$!#87'nQ!#871!tG'S5o!tb1!sA&!#87+pQ5mO2S5q!sN&5p!#FX:H!#87,!sk$!#87%r!ww/!tS,a!ut-!s80!#87-sQ!#871H!#876I!w1%t!#7`%IO!#87:H!#87-!sU0!#871u!sZ2qO3S5v!#]3:;S5wfQfG!#FU3!$xt'!y''!#HR%x!v,$!$y''!y'1G!y'7G!y'7G!y'4G!y'0y!y'&x!y'&G!y'0z!y'3!tG'S5{!y'3G!y'1|Q5yO2S5}!y''|!$z}/!y'-G!y'-G!y'-~!y';G!y'4G!y'260!y'3G!y'7!}6%61!xT&H!y'<G!y'-!sU1!y'162!sZ2qO3S63!$}J5efF!#FU]A!#7t$!#3m%hQ4bfLfC!#E03!#;N'!#{;$!#;N'!#yu&!#yc$!#yA-!#;N-!#xv/!#xH$4lQ4m!#;N5!#vt%!#@Ze>O!#?/5!s;$@!s;7!#?//!s8$!#?/+!sS/?!s}7?!s}7?!s}4?!s}-!#`7%!sA'@!s}'!#>F'AO1!wZ$!#Ig$:f?Q1I!#@+1!%04&!#IW&!%04%!#H9'!#H#$!#G]/!%04+!#G:0!#Fd$5dQ5e!%045!td,BO!#@+6B!#@+0B!#@+0!u0$!#@+0LO1S6!sd'AQ2\Q1I!#@+$6!so/AQ2]Q1I!#@+$66!#@+,!sc+BQ!sX0BQ66O3Q5k!#@+$!sM+C!sM+!s;-D!s;$!vo,!x+'fE!#@+-E!#@+8E!#4m$67Q!#\?%!sd/!#>Q/E!#>Q1E!#>Q-E!#@+-6!#LD%!#[d'!#[R$!#[0-6!#c@%68Q!#Ze0!#Z7$5KQ5L!t9,F!tY2F!tY2F!tY/F!#@+>69f0!vX,G!vX%!#3=$65!y%$!#@+<J!#5t$!#qr01!#:#0JO!#:#5J!#:#6J!#:#3J!#:#-6!$F2%6!$E&&!t$$!#:#&6<Q!#8R/Z!tG+S6=!tb1!sA&!#:#'6>Q6;O2S6?!sN&6>!#@+:J!#:#,!sk$!#:#$6@!ww/!tS,a!ut-!s80!#:#-!$3M$7!ul2!#:#2K!w1%!#bR$!s5$!#:#9J!#:#-!sU0!#:#1C!sZ2qO3S6D!#@+<6EfQfI!#@+3!%7h'!y''!#A~$6F!v,$!%7w'!y'1I!y'7I!y'7I!y'4I!y'0!#>o%6F!y'&I!y'0H!y'3!tG'S6I!y'3I!y'1JQ6GO2S6K!y''J!%9q/!y'-I!y'-I!y'-L!y';I!y'4I!y'3M!y'3I!y'7!}6&N!xT&J!y'<I!y'/!sU0!y'2O!sZ2!y'$P!%<>5efH!#@+]C!#7t$!#3m%6Q5NfLfE!#@+3!#;N'!#f@%!#;N&!#dz&!#dh$!#dF/!#;N,!#c{/!#cM$5XQ5Y!#;N5!#ay/!#@+_@O!#>p5!s;$!#>p/!s8$!#>p&!sQ/A!sf7A!sf4A!sf+!#T_%!s?'B!sf'!#=p'CO!#X\$a!#=L%AQ1@!#?V1!#jW&!#D4&!#jH%!#D4>!#hN+!#D4=>!#?V<DO!#?V6D!#?V0D!#?V0!u0$!#?V0=O1S6Q!yl+2\Q1@!#?V%R!so-CQ2]Q1@!#?V%S!#?V-!sc'DQ!sX0DQ6SO3Q69!#?V%!sM'E!sM+!s;-F!s;$!vo,!x&'fG!#?V-G!#?V8G!#4?%TQ5!%RS0fG!#={1G!#={1G!#={-G!#?V/U!{\&!#Tb&!#TP$!#T--6T!u;&UQ!#Sc0!#S5$5uQ5!%3j+f!%[e1f!%[d1f!%[c-fH!#?V?Vf0!vX,I!vX%!~g&R!y%$!#?V<L!#5F$WO!#?V=LO!#9Q5L!#9Q6L!#9Q3L!#9Q/!%{Y%6!#nc$!t$&!$0c9!tD07!s>2!#9K+YQ6!%{=+6Y!#?M:L!#9H,!sh$!$0c?!tJ,!s80!$0c<L!#9B6M!vz%Z!#8k%MO!#9B:L!#9B-!sU0!$0c9L!#9?%!#?A;fQfK!#wsD!#A8%!#M%%!#ws8K!xk7K!xk7K!xk4K!xk0!#oZ%6!#oZ&K!xk>K!xk:K!xk1]Q!s|%!xk%]!#wj:K!xk-K!xkDK!xk4K!xkAK!xk7!|g&!$SA&L!xk<K!xk/!sU0!xk:K!xk'!#w^6J!#?%]E!#7G$!#3@%SQ5wfLfG!#v9;!#^l&!#v&%!#]N'!#]<$!#\r/!#t0+!#\O0!#[y$62Q6!$8n6!#ZM/!#?%_BO!#>+2!s8$M!#:T'!s='C!sO4C!sO&!#S-%!s='D!sO'!#<m'EO!#W'$!$&0$:S6_fCQ1K!#>V1!#bX&!#B^&!#bI%!#B^>!#`O+!#B^=H!#>V<FO!#>V6F!#>V0F!#>V/S6`!u3%!#>Y0GO1S6a!yD+2\Q1K!#>Y%b!sr-EQ2]Q1K!#>Y%c!#>Y-!sc'FQ!sX0FQ6cO3Q6V!#>Y%!sM'G!sM+!s;-H!s;$!vr,!x-'f!%j3-fI!#>Y8!%j-%6dQ6!$rY1!%j,1f!%j+1f!%j'-f!%j&/6e!tp&!#S7&!#R}$!#R[-6!$\I%6eQ!#R80!#Qb$6CQ6D!t9,J!tY2J!tY2J!tY/J!#>Y?ff0!vX,K!vX%!~?&b!y+$!#>Y<N!#4p$gO!#>Y=NO!#8l5N!#8l6N!#8l3N!#8l/h!v-&g!#8l%!t$$!#8l9!tD07!s>2!#8l+iQ!s|%!wK%i!#>Y:N!#8l,!sh$!#8l?!tJ,!s80!#8l<N!#8l6O!vz%j!#8=%OO!#8l:N!#8l-!sU0!#8l9N!#>YBS6kfQfM!#ozD!#@M%!%j#1!xn1M!xn7M!xn7M!xn4M!xn0!#v#%6!#v#&M!xn-S6!#v#3!tG'S6!#v#3M!xt1pQ6mO2S6!#Hw&6p!#oz:M!xw-M!xw+S6!#v#;M!xz4M!xz1S6!#v#3M!x}7!|y&!#uP&N!x}<M!x}/!sU0!#Vt1u!sZ2qO3S6v!#oz7L!#>q]G!#7_$!#3X%cQ6EfLfI!#oz;!#]Y&!#oz%!#\;'!#\%$!#[_/!#oz+!#[<0!#Zf$6OQ6P!#oz7H!#>q^!vQ%!#=t%M!#=t2!#=h$M!#=h1!#`<&!#=h&!#`,%!#=h>!#^3+!#=h=R!#=h@!#=8$M!#=81QO1S6w!wc&!#=8$M!#=8%x!#=83M!#=8%y!#=8-!sc'FQ!sX0FQ6y!#=8-w!xo,x!#=8'!s;'H!s;$Q!#9s$!s;'K!s;%!yA&xQ6kfO!#455!vm'6!%tm0!~`+!~N%!~+0!vm,!}a1!}3%6uQ6v!#_U7!{_by!uD,yQ6EfJ!{_6!#_U&!{_'M!{_E!#_U+!{_>M!{_p!sR;!srC!sFn1!sFU!w,,!#7:+yQ2rf9f8O2S6zO1S6{!#DB,Q6{!#DC7!s>$4O3S6|!#;D'Q!se%}O2S6~O!#DW-!sT$!$<9/6{!#{,16{!#Jc-6{!#D[-70O!#9>'!tN+}!#<33!tN%7!#<727!#<3/7!#</,7!y='~Q1C!sx$!#As8!t#&3!#Aw47!%h=+3S74Q7!ul'7Q74Q6!&Gm%7!w>%CQ1_Q7!vd$`!s`$!#Ak>!tB&5!#;s-75!#Ak;7!#;h4Q2rf:f9O2S76O1S77O2S78Q1CQ77!#;q67!#;m+!sM,!#Ah67!#Ad%!yY/!t1%!%Sr1Q7!%Ss1!s7$!xT,79!#HV=eQ2[!u{$ei2>3Hwv!}8$>i2?2_!${8$?i2@2H!%%S$@!#46&1!{\%0!#46-2!#4\&=!s+$!}|%;!s+$1i2AElxsw_wrap4_subproof1!#D$$A!&&b'g00cOQ1HQ1]O2S7:Q1`!w,$HO2!w8']!xH%14!xH$!uF%!s+%S7;!sK'HO2S7<g00d7S7=g00dS!s|%f1O3pB0000i2B2H!#jF$BS7>Q7<Q7=!sf'!t$/!sF$?p-0!s%5!w]$!s%1!%nL12}!s+$~!%nR&!%os$8O1S7@O1S7AO2S7BO3S7C!sI'4O2S7D!%nu&7E!%oPE!|u$F!sY+G!sP37CQ!sE-H!sx=!su%6O2S7I!u27!&R~$7JO3S7K!sw+L!sn&!s/>!v/A7AO1S7MO1S7NO2S7OO3S7PQ!u|-Q!uI639!sE+R!t>'H!sN4P!uq/S!sN'R!tfB7MO2S7TO3S7U!tV/V!s^C@O2S7WO3S7XQ3;!s^+Y!tf4X!tf/Z!sE4U!sE/[!u,'!sm'!tV57X!vp'5O2S7\!sb+]!sY'!t2'!st,]!sk33>Q!xE-^!sE4:Q!t#-_!sm'_!v2<7IO3S7`!v#/a!s\'!zc'!wy+!s/,a!s/N!xW/!t5-b!sN'!yO5UQ7J!sN+c!tK4S!s/3!xY6>O3S7d!sn/e!t56!t]-f!sE4C!sd/g!tB'!wj4!sW,`!sW/h!sv6!t=-i!sE4X!sd/j!t4'!wJ4!x16\O3!sb/k!sY'!uI'!u3>!tu+!zC,!z147d!u//l!sr=!s/+l!uS6!%}}+7m!sN'm!t96!z}-n!t9Fn!s/3!x-0!sr,o!sN'!#7S3!s/P!zt5!z^,!yw'!w>6!w++!xe'!xO,k!s\E!|#0!uI,p!sN'!#3p&!#4&+!#4z4U!wG/q!s`4]!s/=!#3K3!#3#s!v4,!wc'!~SG!w6,!um+!{NF!x8,!|q=!wZ,!t$O!vY6!|:O!{|5!{fY!}v6X!#;e-r!tG3!}30!#:o+s!tK4Z!u%4!s/G!{=+!z&+!vj>!s/+!xJ+!|?5!wu5!wH+!{]43:!#5o-t!sN'!uR5k!t>X!#3[<!|%>!#CZ47C!}S/u!s{3!}/,!|~>_!sSF!u[+!#D<E!}/6!wZ+!{j>!sA>!#@:&!#3<k!~y>!u&G!tp5!tg>k!snO!~LG!~1P!tL'!yH,D!#D4-v!sN'!s/>e!tt4k!s84!s/4!t>,\!t>/w!sN'!x8~!x8'!z3G!{P>!ziP!wlb!#60=!t^+!wqG!tC>!s/5!v>+!wR>!s/+!ur+!ty>!u&5!t$PG!sJj!yz+!#<;'!#:W3!#:Akc!s/4!#:JO!wR5g!s/4!#9D=!ur5j!s/4!#:X=!wv5!tLb!#:s`!#:]k!#EM~!#EM$!#54+P!#>d-x!sN'!#IX4!t5+!#4V=!sS+!#DaF!whGk!t$X!#Ec~!#EcM!#N5jx!s/4!#N>=!~-5!#NG4!|3>k!snO!#NCE!#N,~!#N,W!ur5!#N6O!{Z5!#4_4!#66F!vb+t!s/4!#4_Fk!tLj!|8~!|8O!wI'!#L&/I!#4D'y!sN'!v05!sA+!#IMF!|E+!#ef3!#eP4!zn,!uR+!uI5m!sSX!#J''!#=l'!#N[F^!s/F!#=QF!zw+!{^+!#OTF!sSO!x4,9!#G`-z!sN'!~;G!#:jXOQ7C!t>+{!sE4BQ3:!sE+|!tB4!xr+!sA+!{|G!{s5!{j>!{a=!#7%5z!s/F!#8X=!x{5h!sAE!vK,W!x&/}!sN'!x&s!wl+!wV~!wVO!#40/!#\#+~!sN'!#@:F!#49F!#9kF!x8+!#3-'!#A3F!sSP!#3@'!u&G!uW+!ty+!u{+!v5+!vG+!u3+S!s\4!ui+E!t^4!tp+!u&+!u<+!uN+^!s\X!zSP!uW5!sA+!{g+!zS+!uW5!sA+!{C+!zS+!ty5!sA+!{C+!#3'4!s\5!sA+!{L+!#34F!#>u4!wI+!#Do4!#3a'!#Df4!#3F'}!sJF!w@~!w@~!w@N!#=0F!#Z34!#>%'!#>;'!zj+e!tL=!v}5!w@+!}L>!xT+z!s\X!~{Gy!sw=y!sw4!#BC'!x05!sA+!z=+!w-+!v+5!#B^4^!s\X!zaY!zjG!s/+!#5f4!s/5!#5x=!#K}4!#5T4!yD>!#JE4!#7s4!xx>!#Kk4!tLbl!seF!}U5!}^G!}gG!s/'!#T>Y!w[+!#U7'!#6;=!#Tk4!#6%4!#Sr4!#7O4!xo>!sn>!#T>4!{Z+!#Tk'!#T>=!sS+!#Tt'!|8~!|8F!|/5!w-5!#>TF!w-5!{c>g!t$X!{H~!{HN!t1,!s/GZ!s/4s!sJ4!#:C'!ty+!#:L4!~rG!yq+!zs5!#::4!wdG!s/+!#<Y4!#<b=!#4I4!tLa!#3++!se=!#3P>!{u5!tU>_!sn4!#hO'!#pzF!vGG!xKG!xT5!vb>!u<5!tU>!t^5!t$P!x9Gw!sSO!#5Tj!#59F!#3t=!#4d=!s\>!#4@F!#3}O!yzP!ui+h!sA4h!s/4!w[5!w@~!w@'!wIG!wRG!w[G!wd~!wd'!#U$a!#Tn=!yz>!#TJF!#:1~!#:1D!sn+!#:$4!$6l'!~i5!#8H4!$5B'!#O@FY!t$W!#9A~!#9AN!#Cy~!#CyV!tp+!wI+!z'>!xT+!wI+!#CyE!vt,!t$P!#Cy~!#CyL!#LC~!#LC&!$I?'!v>+!v++!|S+!#L14i!s\F!#Kw~!#Kw~!#KwT!vb5!yz>!vt5!#4IF!t$P!z|~!z|N!#:UF!#5o5!#5f=!#\ZO!z4+!u&5!zO5!#;3']!s\=!zX-!'Ry1S80!'S+6!s$WS81!sKE!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~O3S82Q!'q%+e7S83Q13Q!s+%!'q5$4O2f2!s2&6O2O4f1!sF05O2f3g00eUS84Q13O1O4O4S85Q!'qf%Q3D!'k7U!'pL$JO2S86Q3NQ!'jW'S87Q!'jJ'!t$:!'ob9!'nz88O6S88!s[<I!t1PW!'muX!ud%!+kL%2S89!'mM,SO2!'n&'!t&V!sr0V!sr-!s[LW!s[+O7O7S8:O7Q!'seW!su%EO2g00f3S8;Q3M!xD+<!'pXC8;!si'Y!t`-S8=O7S8>!x/S!wVF>!wV+?!v,$!'ud'8@!y-S!w3@?!w3-!%=@%!uV'S8AQ8:O7S8B!tAS!{T99O6S8C!uuB^!ue0!x]>!t29:O6S8D!v&Wg00fZ!s-%g=!tY$Yg00g`Q1PO1O3S8EO2Q8;Q8?!{,I?g00h>Q8E!yE-FO7S8G!{3%!yKv<O2S8H!v_0!tsB!sS%S!tq-I!tf<!s=:!#6`U!~A0c!~v-!#6Z&!~@WV!}[$!v#%?O2S8J!{-+K!t]BJ!~>-g!#3x-8!uUeh!uUL!tuPi!tu0O7S8L!{y;;O6S8M!xL%N!#6G&O!w3DI!s=g!wx@[!vE$P!zhH!sS&!zh,!ud;<O6S8P!++>Z!t4%!++3&!sj_[!sjf]!v9O!+'d+!xP%Q!#3i<!#:PS!#9k<!#8j=!wf9=O6S8R!th<QQ8F!u:'!sK<!#4R;8L!}g<!t\9>O6S8S!{r+8QO8!tL'O7S8TO8O8Q3aQ3dpB2124!s+$5!s+$!%Xg$7i2C4__x!%L~$Ci2D4__x!%MY$Di2E4__x4!s4$Ei2F4__x5!s4$Fi2G4__x!sl%G!s+$8i2H4__p!sr%Hi2I4__p!sr%Ii2J4__p!sr%Ji2K4__p!sr%Ki2L4__p!sr%Li2M4__p7!s4$M!%LmJ12Q13f5Q1MO3S8UQ17f7!%VS+!++h-2!+v-0f2!+v%,f2!+u|+8V!%T3%CQ1Ef1O2S8WQ1Cf!%kK&S8XO2S8Y!%U0-f!%VC$S8Z!%VF-f!%VE-8[Q8VO2S8\!sI%f8!%`=&f!&sT+f!%VE$f!%VD+S8]!%VG4f!,5p%8^!s6,!%k1,8_!%VC-f2!+ub0f6O2S8`Q1Cf6!%V/5f2!+uS'!sK+!%jp08af:!ti%b!tr'c!tl'8Q2Kf<!%`n,!v,/2!%Zz0f3!wX23!wX/3!wX-d!wX/!s8$eQ1Cf2!%o}+8f!t;&8!&w}/f4!wH/gQ8dO2S8hQ18f=Q!%b9$!wA+4!wA%4!%oS&8!&>y/!ts+!%ZY$S8j!s6,!wA'S8kO2S8l!wD03!wD27O2S8mQ1Cf!%ZM6f3!wD,!sK'!wD2nf>!+b168o!%WA-!+3z,C!s+$D!s+$!+y{$F!s+$G!+4@$!s+$H!s+$!+^m$!+^U$K!s+$L!s+$M!&'u+O!+RS$jO3S8p!u[+Q1Z!s>%!w2,!+i'$S8r!w,$L!%b+'!+UF%8sO2S8tQ8p!%h^'S8uQ2RQ8q!y_'!%iv&!sR%v!%iy%S8wQ!+T&&!+UN%a!s,%!tR&!tq&!t8$f3f4O?pB2129i2N6__sat!%\%$Ni2O!s6%1!s6$OpB012!#4r$!#4j$1O1i2P!%\57!+;D$P!+_q+7:Q7;Q7>Q!%ZWL!#VF+Q!#UPD!#TpD!#AQ~!#AQK^!#AQN^!#AQ2!#A6\^!#A6e^!#A6e^!#A6N^!#A67x!#A6~!#A6E!#@s=x!#@sy!#@X-x!#@X0y!#@XD!s+$C!s+$D!s+$E!s+$F!s+$!#@0%!s+$!%h,$I!s+$J!s+$K!s+$L!s+$!#?XK8UQ!#;6/P!#;6$!%wD%!#:#1!#9b-RQ!#9I0!#8w$!#7v$!+m%48z!#7v~Q!#7d$8!+nq$S8{Q8vQ!#7#'!#6aZ!#6W$!#6M>Q!#6M7!%u7$Q!+qR+!#6MU!$+D%!$,|&!$-6+!$1E'H!sA4!$BpF!%$1X!$-Z'!$-6'[!sA4!sS+]!sS=!sA+!$/A'!$5D4!$5_'!u`4!s/,!$6sO!$kq'!ur+!$xY=!s/+!$6s&!$zO+TQ7X!$wW&8|!sE4WQ7d!sE+!$nv'!uz5h!tT3!%$]/`!si+!$u@'!u~5!$7K&!tT+!t>>!sA,!$6R4l!tt=[!sJ4!$6I4n!seF!$7]4!%`{~!%`{~!s/$!%9H~!%9Hz!%`O~!%`O~!%`O~!%`Oc!%L`}!%_{~!%_{:!%_e~!%_eV!%_O~!%_O~!%_O~!%_O~!%_O~!%_Or!%_9|!%^{~!%^{~!%^{~!%^{~!%^{~!%^{~!%^{~!%^{x!#9JX!wR5!s\+!#8ZF!ur5!sS+!#9nF!wv5!tLb!%^{~!%^{~!%^{S!#GB5!#OU=!#4@4!yD+!#Ac'!#3t=!wR+!%Rd=k!t$O!sA+!#Kw~!#Kw~!#Kw9!%+p'!#L$F!}p5!#KS4!{u>k!snO!%^e~!%^e~!s/$!#LLX!{Z5!#4I4!#5xF!vb+!#4v&!#LpG!{~5!tLb!|8~!|8O!wI+!%^O~!%^O~!%^O~!%^O~!%^Oa!%^9|!%Y5~!%Y5V!v56!wv+!%]e~!%]e:!%]O~!%]O~!%]OT!%]9~!%]9~!%]9~!%]9~!%]9~!%]9~!%]9~!%]9~!%]9~!%]9~!%]9~!%]9~!%]9~!%]9~!%]9~!%]9~!%]9~!%]9~!%]9+!#JH'!#<t4[!s/4!yD5!#Hh'!#>x4!uE>!sS'!#J6+t!tLjl!seF!}U5!}^G!}gG!s/'!#RjY!w[+!%7tO!%]9=f!se4!#7O4!xo>!sn>!#Rj4!{Z+!%8@~!%8@_!~{5!#3+F!w-+!~WG!vG+!#4dF!%8@F!t$5!{H~!{HN!t1,!s/GZ!s/4!%]9~!%]9%!zs5!#::4!#:C=!{~5!#<Y4!#<b=!#4I4!tLa!#3++!se=!#3P>!{u5!tU>_!sn4!%]9~!%]9~!%]9~!%]9~!%]9~!%]9~!%]9~!%]9~!%]9~!%]9~!%]9~!%]9~!%]9~!%]9~!%]9~!%]9~!%]9~!%]9~!%]9~!%]9~!%]9~!%]9~!%]9~!%]9~!%]9~!%]9~!%]9?!#\~4!#]/=!vb+!#]8&!$Kj+!xT4!sA+!$LZ+~!t$4G!sA4!t:+h!t$H!%X-+S9!%Y+k!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$RS91!%$iM!%D'@6!$|@/S92!%W0Y!%Vm<!%>T~!%>T+!tJ:!%O}B]!uu$!%O},!%M]'!%FR'93!%+#~!%+#IY!%+#NY!%+#lY!%+#eY!%+#eY!%+#NY!%+#694!%+#~!%+#_94!%+#~!%+#$94!%+#/95!%+#~!%+#X!%=F'KO3S96!%DY'!%CQ'!%CD$!%C#-GO2Q!%B_'!%@}'97!%+m,A!%+m$C!%+mCC!%+m=!/$P498!%+m~!%+m,BO2S99!tp$B!%<Y$9:Q8p!+/F'S9;Q2H!%=,,!+54&!sR%<!+5$%S9=!%,JzRD!%,J59!sF$R!%,I_!#;,O!#:XD!#7o~!#7oK]!#7oN]!#7ol]!#7oe]!#7oe]!#7oN]!#7o7>!#7o~!#7o`>!#7o~!#7o%>!#7o0?!#7o~!#7oX96Q!#7%/Ff<!+B6,!#7%=H!#7%=!/,,49@!#7%~!#7%,GO2S9AQ9<Q!#6j'!#6L|S!#6L6!we%S!/1U+!#6L<!wV6!#h6%!$6^'y!s/4!sA4!%7i+;!'4D,9B!sN'n!sN37C!'>~,9C!sN'~!s/3!sA6!#q5'!$Uw4!s/+g!s84!sSP!#ne'!#o14!sA5!#xp'!$VU4n!sA<!v9+!s/>!vK,`!'5A,9D!t>W!s/G!x3,!+&9&7!+HM$9EQ7U!tN+F!sU&!#o7+!vV+c!sA<!#nk+!#p9'j!s83!xuQ!z]O!zf57P!++,,9G!t53!s/,!sA5!{;+]!s{3!'{;'9EO3S9H!w|/I!s\'f!s/3!se+9H!'v?,9J!sW4!zf+q!tP3!s/,!sA4!z#G!vs+!v=/!}U-K!sN'E!s/3!sA6!{~+!wgO!#304!~rZ!#z>'!#{7'!#~'4e!sSX!~r~!~rN!~\}!y~,!$Kl'!$'>4!$/44!vG+!$/'4!#zY&!~6~!~65U!~6/L!sE4X!{>/M!tT'!s/+L!s84!zW+_!t96!sr-N!sN'r!s/3!sA5!$'8+!~:5!ve+!$_|4!sSP!$$2'i!s/3!~C0!#3v+O!sW4!x7+!$2e'!$%n4!sA4!#:wPd!#5y-P!t>W!s/H!$-j'!~G5!$,D'!{A+!uv5!$7s'!xJ+!{A+!xeO!yt6M!sAE!#64O!#5zG!ur+!~>+!#5D4!sJG!#5VF!#5Dj!#52a!u<+!$/l'!#5%4!|[+!ur+!$Ov4!v}>!#4TE!t$,!yz+!vk'!|&53>!+;K,FO3S9Q!|8+!%#44!~z+t!sn49Q!s`-!$4D'!ud+!$?~3!}xQI!t+/T!sr'!u_>!v=5!{>t!{5>!{+~!{+~!{+3!z{>!zrt!#9Z<!x|6J!x|/U!siF!sJ>E!s\<!sSQ!#89<!tL,!#80=!xOG!snF!$R-+!s/>!ty5!s/5t!t:=r!tL=!#>h=!sA>!#:4'!#:XO!}t+!#>R'!#ASX!{L+!#A/F!sS+e!sej!#Aw<!#Aa~!#Aa2!#AK}!%Bm4!#AT=!sS+!z=+!vk+!#AfF!sS+!#Ao~!#Ao2!#Q7~!#Q7;b!t14!s/+x!s84!sSP!#Q7~!#Q7~!#Q7J!#XV-!+TA+9V!sE37UQ7W!sE+W!tf'W!sm6!+/_+9X!sN3!~u,m!s/4c!s83!#Qy~!#Qy%!#\sa!#\O=!#\9~!#\9;!#[{~!#[{r!#4y4!#5`4!#Lv=!seb!#\G~!#\G~!#\GK!#<w4!#\P4!#NV=!#9M'!#\b=!#Nq<!}p~!}p'!#;l+!tg5!ui+!#G[3!#NI+!%Gz4!uE+!#8o'!#O=37W!#H9-!v9+!|`+!#<{4!$_a3!y,H!um+!u[P!uR+!~-a!|&~!|&X!#3fY!#E<4!#U_E!w@6!|E5!#UM3!w@,!#BZ4!#UI`!#U3+!uEP!#@h4!xx~!xx~!xxi!t:4!#3fG!sA+!uN+!ur>!sA4!u&,!uWF!#8:G!sA+!uN+!ur>!sA4!y%+!tC,!#;R'!yV+!yh+!yz+!#>|'!{H+!v++!{l+!{~+!|8+!|J'!z|+!u{H!#S='!vk+!|J+!|\+!#Kc'!wd+!u<O!xx~!xx~!xxsS!tC4!vb+!xB+!w@5!xB+!~N5!#;v'!w@5!#<T&!z=5!xxH!xB+!#<>'!#<P'!zX5!u<O!xxc!w@X!#F;5!|J+!vY5i!sS4!seb!z|~!z|Xn!s/O!swG!uW+!u{+!#F_'!#4R4f!sS4!z4+!yz+!vt+!y_5Y!sS4!xxP!#<}E!sA6!#Oz4!~3+!#Q~E!u3,!#QZ=!sA+!#R8'~!tC4!xo>!#Q~<!sA6!vb+!#QZ=!sA5!}p~!}p=!se+!#[h4!s/+b!sSX!}L~!}L~!}LM!#[r+!#[S3!s/,V!sw4!#[S3!s/,!zj+!}$~!}$'!#g\4!#d2E!sA+!#jt+!#e=<!sA6!#jk4!{u+!~&=!sS,!seb!%2T3!#k@5!s/+!#=v'!#jP&!zOH!#jbF!#j}X!swG!}$+!#F-3!#<55!%[LF!x9+!#@44i!sS<!xxG!#k@O!sA,!#uo&!w7,!y%+!xx4!#vD+!sJ=!sA6E!sSi!tL,!w[+!wR4!uE5!yq?!wd+!w[5!#xZF!se>!tp5!s/5Z!sn=r!t$=!w@>L!sJF!#;WO!#;EF!#E>4Z!sAF!#:gE!#:Ut!#:CX!#DW4!#DN'!#D34!w-+!vP>!#9SE!#T/O!#SuF!#Scj!#SQG!yz~!yz'!#L:4!sJG!z4~!z4~!z4&!#Ke4!#KJF!zFa!#@a~!#@aE!#?qF!sSP!#@=~!#@=~!#@=T!#@4F!#:^=!#?z4!#?q~!#?q$!#3>P!sA5!#Y]j!#Xm=!sSP!#Y9~!#Y9~!#Y9]!#Y0=!#;r=!#Xv4!#Nk~!#Nk%!#Xm~!#Xm~!#Xm~!#Xm~!#Xm+!$k\=!$l:=!sSG!}$~!}$~!}$M!$kMF!$l'+!$kM<!%\`4!}$~R!+6t39ZO3!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$fS9[!%bnq!%M6&S9\!%bn~!%bn~!%bnXP!%bn2!%Q`Q!t'F!%Oj`P!%OjeP!%OjNP!%Oj7]Q8D!%N#v!z[A!+0O-j!+:/+9^!%N\+]!%N\$S9!1+`%S9`!%Vt~!%VtIS!%VtNS!%Vt3M!xX[S!z0fS!z0fS!z0OS!z08a!%Vt~!%Vt-8P!t?%b!{>o!za/a!za'c!uR'd!%VB~2K!%QXD!%fy'@O3S9e!%fyF!/-~'f9!%V1/_!s+$a!+$a+jO3S9f!1^X69g!%WK,7f;!/'i,!%WK3f<!sY%h!%W>-!'~R+!t3$i!1pY69j!%WLpf!1Pt$!%W@$!/zN85!-r<,5O!-r<'9!0{6$9!u3$28!%gG%mQ9k!%gd,!/5P&!sC%n!/5D%S9o!%X>Q=!%X>JT!%X>6!z,%T!%X>Y!#?uO!#?HD!#7h~!#7hKP!#7hNP!#7h79]!#4qV9bQ!#:j+p!#3/~!#3/F9eQ!}l0<!}l%>!}l/!}Z29i!~Z8q!}M~!/<J+!}&'rQ9n!|w&!|Y}U!|Y7!w]%U!1ov+!'wb~!'wb~!'wb~!'wb~!'wbf!%_e<!uN5!sA,!sS+!#r{'!u<4!sA+!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vxl!#A~4!#:1X!#Cy~!#Cy%!'vxX!sJ+!yD+!#Ac'!y;5!sA+!v5+!$?5'!u<5y!t$X!#Kw~!#Kw~!#Kw9!'vx~!'vx~!se1!#LC~!#LCM!ur5!#LLO!#<t4!#4I4!#5xF!vb+!#4v&!#LpG!s/+k!tLj!|8~!|8O!wI+!~iG!#\Z|!#3bF!sSP!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!s/'!'vx~!'vx~!t$1!|8~!|8'!~{5!#3+F!'vx~!'vx%!t$P!{H~!{HN!t1,!s/GZ!s/4s!sJ4!#:C'!ty+!#:L4!~rG!yq5!zs+!#::4!#:C=!{~5!#<Y4!#<b=!#4I4!tLa!#3++!se=!#3P>!{u5!tU>_!sn4!t^+!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vx~!'vxr8}Q!'vI~!'vI~!'vI~!'vI~!'vI~!'vI~!'vI~!'vI~!'vI~!'vI~!'vI~!'vI~!'vI~!'vI~!'vI~!'vI~!'vI~!'vI~!'vI~!'vI~!'vI~!'vI~!'vI~!'vI~!'vI~!'vI~!'vI~!'vI~O3S9s!%:Yq!3;^'9t!%:Y~!%:Y~!%:YX[!%:Y2!'vI5u!,sO+T!'n?~!'n?aIO3S9v!%-DFL!'n?8wQ!-'u~!']3$8rQ!-'#%!-,C%S9xQ2M!%+:,KQ8t!-1a%S9y!']GzV!$zT6!-8P$V!$zT_!}QP!||E!z;/!,zU~!,zUY9vQ9wQ!,yL~!,yL$!,yA$!yA+!y-}W!y-7!->f$WQ!3y4'!%$\~!#Yl,!#f}F!$K$F!$Ci4!#Z8'!#\{'[!sA4!sS+]!sS=!sA+!%$\~!%$\h!u{'!%#ZF!#]t+!%$\E!wv+!%$\~!%$\~!%$\T!#s'5!%$\~!%$\V!sJ+!%$\=h!s84!z|~!z|'!$[6X!vb+!$YVF!uN'!wv,!vt+!#3t=!t$O!z|~!z|P!tL+!$nAj!{?5!$ao4!v>>!s/+!wv+!{?5!wI5!vt+!wI+!%$\~!%$\L!se,!%$\Xh!sSF!#;3O!#:y=!zj>!sA>!%$\~!%$\~!%$\~!%$\~!%$\~!%$\~!%$\~!%$\~!%$\~!%$\~!%$\~!%$\ok!sS4!s/>!$tz4!#9JO!wR5!s\+!#8ZF!ur5!sS+!#9nF!ui5!tLb!%$\~!%$\~!%$\~!%$\-!#G]4!#Ac'!#3t=!v5+!$tq=k!t$O!sA+!#Kw~!#Kwg!uN+!#L1G!%$\~!%$\~!%$\~!%$\~!%$\~!%$\~!%$\~!%$\~!%$\~!%$\jh!sSX!%$\~!%$\~!%$\~!%$\m!uW+!z|G!zs5!zj>!za>!#6%4!%$\~!%$\~!%$\~!%$\~!%$\~!%$\~!%$\~!%$\~!%$\~!%$\X!uW>!%$\~!%$\~!%$\~!%$\~!%$\~!%$\~!%$\~!%$\~!%$\6!~{>!%$\4!|J>!%$\~!%$\~!%$\~!%$\~!%$\~!%$\~!%$\~!%$\~!%$\~!%$\4!sJ+!$[cFh!s84V!t$4!|8~!|8'!%$\~!%$\_h!t$O!{H~!{HN!t1,!s/GZ!s/4!%$\~!%$\~!%$\~!%$\?!seG!#3P>_!tUO_!sn4!t^+!$y`O!vG>!xKG!xT5!u3>!u<5!tU>!t^5!t$P!vbG!%$\~!%$\~!%$\~!%$\~!%$\~!%$\~!%$\~!%$\~!%$\~!%$\X!y;5!#:$4!#4IF!#:1X!sn+!#:$=!~i5!#8H=!#O@FY!t$W!#8u+!yq=!#9AG_!snE!#9A5!%$\~!%$\~!%$\~!%$\~!%$\j!|n5!#L15k!s84!#LCX!v>+!#KJ4!#L1=!s\>!#wc4!#Kw=!s/5!sS+!,xV~!,xV~!,xV~!,xV9!sA&!z|~!z|O!#:UE!#5o5!#5f=!%^8O!~N>!zO5!#;3,8!%+d~!%+d~!%+d~!%+d~!%+d~!%+d~!%+d~!%+d~!%+d~!%+d~!%+d~!%+d~!%+d~!%+d~!%+d~!%+d~!%+d~!%+d~!%+d~!%+d~!%+d~!%+d~!%+d~!%+d~!%+d~!%+d~!%+d~!%+d~!s$tS9z!%,\q!5C6'9{!%,\~!%,\~!%,\XY!%,\E|!'4z+!,tu~!,tubHO3S9}!%,\FB!%,\8~Q!,sl~!,sl$99Q!,sV%!,u:%S:0Q2C!%,\,AQ9:!,v@%S:1!%#TzX!%#T6!sF%X!%#T_!}QP!||E!z;/!,kA~!,kAZ}Q9~Q!,j8~!,j8$!,j,$!yA+!y-}Y!y-7!sL%YQ!6/J'!,j,z!#_M&!'yH4!+-+P!#Z:'!#`''!#`F'!#c:4e!sSX!'|&=!se+t!s/4!#Zy'!#[i4!sA+!#rX4!s/'!'|i5!,$DX!+H<4!s\4!+U_+!+vt4!uW5!$\C4!#l:4!uN'!x9H!sA+!yMG!sA4!+,`+!x95!#eP'!z'4!+DF+!ur>!u`+!ur'!+DO+!#e>'!u{5!#o[4!xKG!+E,'!+,i'!uEG!v5+!vYO!}$Z!sA+l!t^4!|SG!sSP!+-+E!s8,!}$P!{~=!}$c!x]=!s\6!yq+!}$G!u`+!}$k!w-+!#7ON!yV,L!t^=!$F%3!vk,!+VO'N!seO!+WQ'f!s\N!sSQ!#8Z=!~{+t!t^4!#xv'!wI+!#{F'!#}/'!~`P!t$j!s/6!uWO!$mn5!tL=!x9Q!yMO!#od+!#>xN!#>fG!ur+H!t^4e!sJO!#>BF!#>0j!#=v`!u<,!#r='!u&5!wR+!ur+!$=q4!#8c=!#=@E!#=-O!#<tG!#<bi!#<PG!#<>N!#<+G!#;E=!sA>!#;NF!#;<j!#;&a!#:p=!#:^<!}y?!#::E!#:$O!#9nG!sJ5E!s\<!sSQ!#9\F!#9Jj!#98a!ty5!s/5t!t:=r!tL=!#8Q=!#8lE!#?qX!$-A'!#:^O!$&B+c!s/4!se>!u35!sebx!se4!#=d=!|n+!#@=sP!t$i!$2v5x!s/4!u`>!ui5g!s/4!tg>!#@a~!#@a1!,eCP!zs5!#6V&!#XmY!vk>S!s\4!sSP!#NkF!#AQ4!#Xm~!#Xmq!,/i&!#Nk4!,do/!3/Y':2!sN'!ud+!~I>!#Br'!#O%O!#Y'{!sA,!#<#4!#Y''!v0=!ur5!#Y'G!sA+!#CGW!#Y'=!sA,!uE+!#Y'~!#Y'D!#4M4!|r5!#K<=!seb!#cQF!#YO~!#YO~!s/$!#<K4!#YX4!#Lt=j!s/4!zj5!#M7<!#Ys~!#Ys%!#;7+!tg5f!s\3!w7,!}:+!%4;4!uE+!#U}'!}p+!xx+!#:k'!#<94!$Kd4!xoG!uW+!uEP!u<+!#<0`!#:P}!{lX!#3PY!w[+!x95!#SgF!#ioX!#Ag'!wv5!#T3a!uEP!#7ji!#5f}!#@JW!#CbYn!sw3!#3kP!{Q5!ur5!|/4!+rL=!#7O>!vYG!uN+!{l>!sA4!,dY~!,dYV!u{6!y%+!vk+!|J+!|\+!|n'!,dY~!,dY~!,dY0!u{?!xxP!~W+!xxGS!tU4!vb+!xB+!w@5!xB+!~N5!#;`'!w@5!#<>&!,dY=!u{?!xB+!#<>'!#<P'!zX5!u<O!~rc!w@X!t1,!t^+!|J+!vY5!#FI4!seb!#4v~!#4v%!z|P!sA5!#5oa!uN5!#FI'!#4R4!#G04!u3+!yz+!vt+!y_5!#G04!#74N!#<}F!sA5!#7j=9!#HM4c!sA3!#7j4!#QD+!v>4!,]o+!#7jX!#Qh'!vY5!sA'!#7j4!#QD+!u<5!,2j~!,2jD!}1+!vb+!}$5x!sSX!#9J~!#9J%!|SP!}LG!~EP!z'O!t$,!}p+!yV5!vb+!#6zOy!s\3!yDH!#j%'!#8u4!#?;'!tp4!,Jv5!s\G!,Jv=!s\=!#4v5!seb!#5#'!zX+!#;{'!{,=!,KB=!yV?!#ME'!#=v4!,Jd=!swb!uN5!uWF!s/,!t:5!tC>!#=[=!xxF!#j2+!z4O!,dY~!,dY~!,dYT!xxQw!s/F!se>!yM>!yV5!y;>!t$5!w@>L!sJF!#FIO!#F7F!se+!zs+Z!sAF!#E54!#:g3!#D{t!#DiX!#DW4H!tC4!}y+!w-+!#>o=!#CUE!,dY~!,dY2!vk?!#Sc3!,dY~!,dY~!,dY:!#LC3!#Act!#AQX!#KeF!#KJF!}p>!#@sE!#8lO!#9S=!s\H!,dY~!,dY$!#98F!w7,b!s\3!#@=t!#9\a!#@=F!uN=!t$H!#gU3!x0HL!s\O!sS+!#::O!#Nk=!{Z>!#Y]F!vP5i!sSX!#;&E!#Y9~!#Y9~!#Y9:!#Y04!}^+!#;r=!vk+!v++!#Xm~!#XmC!#gC=!#Xm=!#iY=9!#iY|!#Xm<!u<?!#Xm~!#XmM!|S>b!sSX!#=vE!#Xm~!#Xm~!#Xm0!}$>!$ds+!}$G!#~V4!#XmQ!,c}~!,c}~!,c}~!,c}~!,c}~!,c}~!,c}~!,c}~!,c}~!,c}~!,c}~!,c}~!,c}~!,c}~!,c}~!,c}~!,c}~!,c}~!,c}~!,c}~!,c}~!,c}~!,c}~!,c}~!,c}~!,c}~!,c}~!,c}~!,c}~!,c}~!,c}~!,c}~!s$~!s$jS:3!%Ilq!7hC':4!%Il~!%Il~!%IlXS!%Il2!,KS:a!,a--!,Wg':5!%Bs+!,Wr~!,WrG8k!%IiF!,Th'!,We99f!,VK6:6Q!,VNu9lQ!,U]27Q9m!,X]%S:7!,KwzZ!%Cc6!2T&$Z!%CcY!}JP!|uE!yp/p!yp~!ypK:6Q!,Qpu!,QU-!x\}[!x\7!2J9$[Q10Q1xQ1z!x\;!v,6!#ZI%!#^u'[!#[927!#qe4!sS=!sJ?[!t1=!sSP!#]j'!#e;3!$~I5!#ud4!#pcE!snk!ty6!s/5t!t:=H!tL=!wv>!x9F!#ai'!/UN+!x]>!&%8'q!sS3!sJ,!tp+!#vx4!sA>!tp+!$cW4!t$+!#g~4!x9Y!sna!ty>!w7,!$e74!vY=!wIG!}L~!}L~!}L~!}L~!}L~!}LL!sw'!}LH!tL+!}LPc!t$4!sJG!}^G!uW+!}^b!sna!ty6!$LM4!}g5g!t:4!v}=!wmG!se,V!sJ<!ui,!u&+!$rQ'!v}>!$%a'!v}Y!tg=!sJ+!sS,!$'/4V!sn3!sS,!v}+!u<+[!sJ4!x0G!uN+!u`+Z!sn4!t^G!u34!wv,H!sw=q!sJ3!sA,!{~+f!sJW!vG6!za+!vGb!|8+Z!sej!tp+!|J+!ty4!se,!|J+!$#94!vt>!wdP!zF5[!t:3!x96[!t^=!#:p=!sSX!xK6!#9A'!uE5!wdP!vP+G!sej!tp5!s/5H!sn=H!t$=!w@>!x0P!y2>m!sS4!yz5!&X34!}g>!}^~!}^=y!sej!tp=!s\,!}LG!vP+!w@P!}L~!}L~!}L~!}L~!}L~!}L;!8R2=!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$p!#p@q!3[V+!#p=W!-<g~!-<g%V!-<gNV!-<g1S:!#r-<8Q8<!#p:$!te]!-Mp`V!-MpeV!-MpNV!-Mp6:9O!-X5S!sT:WQ8CO7Q8=!sxT!#v'nAQ88!tO=:9!-Way!-OI,:9!-OI%::!t6'!-F?n!{;=!xmG!3mI':;!{h'!xq?!#{>~!#{>CAQ:;!-Ge%!tw%!vn&!#sP{!#sGAj!-Fy+1!#zE%8!6bo$!7{Z03hf8O2Q8!9^W&!#z`2Q8[f!6~1%1m!#z`<!8FX5!tN1Q15Q8e!tO0!1'e6!s>$gQ15O2f;!t9-!-Hq,!t95!#u|j!8>Q%mQ9kO2Q9k!t^$!3RL/!9S,2!s;$!9S,/!s8$!3WU%Q15!#v`Q<!#v`J\C!#v`5!sE$\Q10Q16!#v\1!#GO&!#='+!4#U$!#=0Ag00he!~89;O6!#32+!3bz82O6!{cB!8g\$5g00iI!x-%f1!x6-8f!6:/-!847&!91n&!84$/!90]4!wt54!wt44!wt-S:<O2Q!907,!9/}'2iQ!sB$!s4+!83-,!9/C0!9-m7!3[=$!9-B7!3[%$!9,~9Q!9c39f3O2!y>:0!y8'o").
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
