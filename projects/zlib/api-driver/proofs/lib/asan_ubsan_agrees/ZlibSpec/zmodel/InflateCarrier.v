(* pc-inflate            (the OI_D carrier, ruled B'' by                     and       ): the per-API model lemmas that
   keep an inflate stream's carrier, CAR (its definition: InflateCarDef.v,                    ). Each reads
   `<api>_m .. = (s', ..) -> CAR s -> CAR s'`; a creating call (inflateInit2_) gives CAR of its fresh state. *)
From Stdlib Require Import ZArith Lia Bool List.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inflate InflateApi2 GzHeader
  InflateInv InflateInvCall InflateInvW InflateInvC InflateInvApi InflateLeave InflateSync InflateCarDef HarnessFacts.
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
  intros s w LX Hww. pose proof LX as (Hw & _).
  assert (Hwv : is_wrap s = 0 \/ is_wrap s = 1 \/ is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 5 \/ is_wrap s = 6
                \/ is_wrap s = 7) by lia.
  unfold LXSw in LX |- *. cbn [is_wrap is_wbits is_mode is_flags is_havedict is_back iset_wrap].
  destruct Hwv as [E|[E|[E|[E|[E|[E|E]]]]]]; rewrite E in LX, Hww;
    destruct Hww as [(Hnz & ->)| ->];
    repeat match goal with
           | |- context [Z.lor ?a ?b] => let v := eval vm_compute in (Z.lor a b) in change (Z.lor a b) with v
           | |- context [Z.land ?a (Z.lnot ?b)] =>
               let v := eval vm_compute in (Z.land a (Z.lnot b)) in change (Z.land a (Z.lnot b)) with v
           end;
    unfold HEAD, BAD, SYNC, LENEXT, DIST, FLAGS in *.
  (*     (      ): the closing lia of the 14 cases (7 wrap values x 2 cases of Hww), one sentence per case; abstract: each
     certificate is kernel-checked in its own sentence instead of all 14 at the Qed *)
  1: abstract lia.
  1: abstract lia.
  1: abstract lia.
  1: abstract lia.
  1: abstract lia.
  1: abstract lia.
  1: abstract lia.
  1: abstract lia.
  1: abstract lia.
  1: abstract lia.
  1: abstract lia.
  1: abstract lia.
  1: abstract lia.
  1: abstract lia.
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
