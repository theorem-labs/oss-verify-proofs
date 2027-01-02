(* pc-inflate            (INFL_CONSUMED's named facts, routed by                    ): InflateInvCall.UI, the never-primed
   invariant, through one inflate call (the dsl's inflate_hm under any hooks) with 0 <= zr_consumed; and inflateInit2_'s
   fresh state is UI. car_inflate's proof (InflateCarInflate) with UI in place of CAR: InflateHmBridge relates inflate_hm
   to the plain inflate_p (up to is_length in dead modes) or gives the denied window grant (mode MEM, after the leave's
   total / check update); InflateCall.inflate_p_post keeps UI on the plain side and bounds zr_consumed (IPOST). *)
From Stdlib Require Import ZArith Lia Bool List.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inflate InflateArms HarnessFacts
  InflateInv InflateInvCall InflateInvW InflateInvC InflateInvApi InflateLeave InflateCarDef InflateCarrier.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateIeq InflateHead InflateHmBridge InflateCall
  InflateCarInflate FillWinModel.
(* the proofs below run with zify's division flag false, as InflateCarInflate's; Local, so no loader sees it *)
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Open Scope Z_scope.

(** a dead mode's length is free in u32 *)
Lemma ui_set_length : forall p l, UI p -> InflateIeq.live_length p = false -> 0 <= l < 2 ^ 32 -> UI (iset_length p l).
Proof.
  intros p l ((SR & BH & WS) & SI & BS & CK) HL Hl.
  refine (conj (conj _ (conj BH WS)) (conj _ (conj BS CK))).
  - apply InflateCarInflate.SRNGq_length_q; [exact SR| exact Hl].
  - destruct SI as (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & S10 & S11 & S12 & S13).
    unfold InflateIeq.live_length in HL. cbv zeta in HL.
    refine (conj S1 (conj S2 (conj S3 (conj S4 (conj S5 (conj S6 (conj _ (conj _ (conj _ (conj _ (conj _ (conj S12 S13))))))))))));
      cbs; intros HM; exfalso; first [rewrite HM in HL | destruct HM as [HM|HM]; rewrite HM in HL]; cbv in HL; discriminate HL.
Qed.

(** the header side against the plain side: equal up to is_length, which is free only in a dead mode *)
Lemma ui_brel : forall hs ps, UI ps -> iset_length hs 0 = iset_length ps 0 ->
  (InflateIeq.live_length ps = true -> is_length hs = is_length ps) ->
  (is_length hs = is_length ps \/ 0 <= is_length hs < 2 ^ 32) -> UI hs.
Proof.
  intros hs ps U B1 B2 B3.
  assert (Eh : hs = iset_length ps (is_length hs)).
  { rewrite <- (InflateCarInflate.iset_length_eta hs) at 1.
    change (iset_length hs (is_length hs)) with (iset_length (iset_length hs 0) (is_length hs)).
    rewrite B1. reflexivity. }
  destruct (InflateIeq.live_length ps) eqn:HL.
  - rewrite Eh, (B2 eq_refl), InflateCarInflate.iset_length_eta. exact U.
  - destruct B3 as [B3|B3].
    + rewrite Eh, B3, InflateCarInflate.iset_length_eta. exact U.
    + rewrite Eh. exact (ui_set_length ps _ U HL B3).
Qed.

(** the denied window grant: mode MEM after the leave's total / check update *)
Lemma ui_mem_tc : forall S tt v, UI (iset_mode S MEM) -> 0 <= tt < 2 ^ 64 -> 0 <= v < 2 ^ 64 ->
  UI (iset_mode (iset_check (iset_total S tt) v) MEM).
Proof.
  intros S tt v ((SR & BH & WS) & SI & BS & CK) Ht Hv.
  pose proof SI as (W1 & W2 & _).
  refine (conj (conj _ (conj BH WS)) (conj _ (conj _ _))).
  - change (iset_mode (iset_check (iset_total S tt) v) MEM) with (iset_check (iset_total (iset_mode S MEM) tt) v).
    apply InflateCarInflate.SRNGq_check_q; [apply InflateCarInflate.SRNGq_total_q; [exact SR| exact Ht]| exact Hv].
  - apply (sinv_core (iset_mode S MEM)); [reflexivity| exact W1| exact W2| exact SI].
  - right. unfold PEND. cbs. exact I.
  - unfold cks. intros _ _ _. exact I.
Qed.

(** the leave's pre-state (total / check update) of the denied grant keeps UI *)
Lemma ui_lvpre : forall iv flush s zc wp, UIc (iset_head s 0) -> zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
  WCL s -> inf_loop iv flush (InflateHmBridge.went s zc) = (SLeave, wp) ->
  UI (iset_mode (w_s (RESTORE wp)) MEM) -> UI (iset_mode (fst (InflateHmBridge.lv_pre wp)) MEM).
Proof.
  intros iv flush s zc wp U ZC N4 WC EL C.
  pose proof (InflateCarInflate.exit_outb iv flush s zc U ZC N4 WC) as X. rewrite EL in X. cbv zeta in X. cbn [snd] in X.
  destruct X as (OB & P0 & L0 & O0 & N0).
  unfold InflateHmBridge.lv_pre. cbv zeta.
  destruct wp as [s1 c1 r1]. cbn [w_s w_c w_r] in OB, P0, L0, O0, N0 |- *. unfold RESTORE in C |- *. cbv zeta in C |- *.
  cbn [w_s w_c w_r] in C |- *.
  set (S := iset_bits (iset_hold s1 (ir_hold r1)) (ir_bits r1)) in *.
  assert (Eo : wrap32 (ir_out r1 - ic_avail_out (icset_avail_out (icset_next_out c1 (ir_put r1)) (ir_left r1)))
               = ir_out r1 - ir_left r1) by (cbn; apply wrap32_id; lia).
  match goal with |- context [if ?b then _ else _] => destruct b end; cbv beta iota delta [fst snd].
  - apply ui_mem_tc; [exact C| apply wrap64_range|].
    apply UPDATE_CHECK_range. apply Forall_forall. intros b Hb.
    revert Hb. rewrite ?Eo. cbn. intros Hb.
    match type of Hb with In b (arr_slice ?a ?o ?n) => apply (FillWinModel.arr_slice_In a o n b); [| exact Hb] end.
    intros i Hi. apply OB. rewrite (wrap32_id (ir_out r1 - ir_left r1)) in Hi by lia. lia.
  - match goal with |- UI (iset_mode (iset_total S ?t) MEM) =>
      replace (iset_total S t) with (iset_check (iset_total S t) (is_check S)) by (clearbody S; destruct S; reflexivity) end.
    apply ui_mem_tc; [exact C| apply wrap64_range|].
    destruct C as ((SR & _) & _). unfold SRNGq in SR. cbn in SR. tauto.
Qed.

(** the leave's pre-call keeps next_in, so the denied grant's zr_consumed is the plain leave's *)
Lemma lv_pre_next_in : forall w, ic_next_in (snd (InflateHmBridge.lv_pre w)) = ic_next_in (w_c (RESTORE w)).
Proof.
  intros w. unfold InflateHmBridge.lv_pre. cbv zeta.
  match goal with |- context [match (if ?b then _ else _) with pair _ _ => _ end] => destruct b end;
    cbv beta iota delta [fst snd]; reflexivity.
Qed.

(** ** UI and 0 <= zr_consumed through inflate_hm, under any hooks *)
Theorem ui_inflate : forall iv {St} (hooks : zhooks St) s zc flush hd st x st',
  zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
  InflateHead.inflate_hm iv hooks s zc flush hd st = MRet (x, st') -> CAR s -> UI s ->
  UI (fst (fst x)) /\ 0 <= zr_consumed (snd (fst x)).
Proof.
  intros iv St hooks s zc flush hd st x st' ZC N4 E C U.
  pose proof C as (Uc & WC & Wb & L).
  pose proof (InflateCall.inflate_p_post iv None s zc flush U ZC WC) as P0.
  destruct (inflateStateCheck s) eqn:Hc.
  { unfold InflateHead.inflate_hm in E. rewrite Hc in E. unfold sret in E. injection E as <- _.
    unfold inflate_p in P0. rewrite Hc in P0. cbn [fst snd] in P0 |- *.
    destruct P0 as (_ & _ & (C0 & _) & _). split; [exact U| exact C0]. }
  clear P0.
  destruct (InflateHmBridge.inflate_hm_bridge iv hooks s zc flush hd st x st' Uc ZC N4 WC E)
    as (ans & [B | (wh & wp & EL & SRl & D)]).
  - pose proof (InflateCall.inflate_p_post iv ans s zc flush U ZC WC) as P.
    destruct (inflate_p iv ans s zc flush) as [[ps pz] a]. cbn [fst snd] in B, P |- *.
    destruct P as (UP & _ & (C0 & _) & _). destruct B as (B1 & B2 & B3 & B4). cbn [fst snd] in B1, B2, B3, B4.
    split; [exact (ui_brel _ _ UP B1 B2 B3)| rewrite B4; exact C0].
  - destruct D as (_ & Dx & Dp).
    pose proof (InflateCall.inflate_p_post iv ans s zc flush U ZC WC) as P.
    pose proof (InflateCarInflate.inflate_p_leave iv ans s zc flush wp Hc EL) as LV. rewrite Dp in LV.
    destruct (inflate_p iv ans s zc flush) as [p a]. cbn [fst] in LV. subst p. cbn [fst snd] in P.
    destruct P as (UP & _ & (C0 & _) & _).
    pose proof (ui_lvpre iv flush s zc wp Uc ZC N4 WC EL UP) as UL.
    destruct (InflateHmBridge.srel_dead wh wp SRl) as (l & -> & Hl).
    rewrite Dx. cbn [fst snd]. rewrite InflateHmBridge.lv_pre_len. cbn [fst snd].
    split.
    + rewrite InflateCarInflate.mode_length.
      destruct Hl as [Hl| Hl].
      * rewrite Hl.
        replace (is_length (w_s wp)) with (is_length (iset_mode (fst (InflateHmBridge.lv_pre wp)) MEM)).
        -- rewrite InflateCarInflate.iset_length_eta. exact UL.
        -- destruct (InflateHmBridge.lv_pre_fields wp) as (_ & _ & _ & _ & E5 & _). cbn [is_length iset_mode]. rewrite E5.
           destruct wp. reflexivity.
      * apply ui_set_length; [exact UL| reflexivity| exact Hl].
    + unfold zret_of_icall in C0 |- *. cbn [zr_consumed] in C0 |- *. rewrite lv_pre_next_in. exact C0.
Qed.
(** ** inflateInit2_: a fresh state block (oracle junk) with no window, then inflateReset2; the reset holds no bits
    and clears head, so the carrier (car_init2) gives UR and InflateInvApi.reset_ok the rest *)
Lemma resetkeep_hb : forall iv s z s' z' rc, inflateResetKeep iv s z = (s', z', rc) -> rc = Z_OK ->
  is_head s' = 0 /\ is_bits s' = 0.
Proof.
  intros iv s z s' z' rc E Hrc. unfold inflateResetKeep in E.
  destruct (inflateStateCheck s); [injection E; intros; subst; discriminate|].
  unfold auxp in E. destruct (iv_aux iv); cbv beta iota in E; injection E as <- _ _; cbs; split; reflexivity.
Qed.

Lemma reset_hb : forall iv s z s' z' rc, inflateReset iv s z = (s', z', rc) -> rc = Z_OK ->
  is_head s' = 0 /\ is_bits s' = 0.
Proof.
  intros iv s z s' z' rc E Hrc. unfold inflateReset in E.
  destruct (inflateStateCheck s); [injection E; intros; subst; discriminate|].
  exact (resetkeep_hb iv _ z s' z' rc E Hrc).
Qed.

(** inflateReset2 from a state with no window block: Z_OK only through inflateReset of the rewrapped state (zlib 1.4,
                             reset2 also stores reqwrap = wrap and reqbits = wbits, inflate.c l.176-177) *)
Lemma reset2_ok_shape : forall iv St (hooks : zhooks St) s z wb st s' z' st',
  inflateReset2 iv hooks s z wb st = MRet ((s', z', Z_OK), st') -> is_window_blk s = None ->
  exists wrap wb',
    inflateReset iv (iset_reqbits (iset_wbits (iset_reqwrap (iset_wrap s wrap) wrap) wb') wb') z = (s', z', Z_OK).
Proof.
  intros iv St hooks s z wb st s' z' st' E WB. unfold inflateReset2 in E.
  destruct (inflateStateCheck s); [unfold sret in E; injection E; intros; discriminate|].
  match type of E with context [match ?t with pair _ _ => _ end] => destruct t as [[bad wrap] wb'] end.
  cbv beta iota in E.
  destruct bad; [unfold sret in E; injection E; intros; discriminate|].
  match type of E with context [if ?c then sret _ else _] => destruct c end;
    [unfold sret in E; injection E; intros; discriminate|].
  rewrite WB in E. unfold sbind, sret in E. cbn [mbind] in E. injection E as E _.
  exists wrap, wb'. exact E.
Qed.

Theorem ui_init2 : forall iv {St} (hooks : zhooks St) zc wb st s' r st', iv_aux iv = true ->
  inflateInit2_m iv hooks zc wb st = MRet ((Some s', r), st') -> UI s'.
Proof.
  intros iv St hooks zc wb st s' r st' Haux E.
  pose proof (car_init2 iv St hooks zc wb st s' r st' Haux E) as C.
  unfold inflateInit2_m, sbind in E.
  destruct (zalloc hooks 1 SIZEOF_inflate_state st) as [[[[b g]|] st1]| | |] eqn:EA;
    cbn [mbind fst snd sbind] in E; try discriminate E.
  lazymatch type of E with context [inflateReset2 iv hooks ?s0 ?z0 wb st1] => set (S0 := s0) in E; set (Z0 := z0) in E end.
  destruct (inflateReset2 iv hooks S0 Z0 wb st1) as [[[[s2 z2] ret] st2]| | |] eqn:ER;
    cbn [mbind fst snd sbind] in E; try discriminate E.
  destruct (negb (ret =? Z_OK)) eqn:NR.
  { unfold sbind in E. destruct (zfree hooks b st2) as [[u st3]| | |]; cbn [mbind fst snd sbind sret] in E;
      try discriminate E. }
  unfold sret in E. injection E as <- _ _.
  apply Bool.negb_false_iff, Z.eqb_eq in NR. subst ret.
  destruct (reset2_ok_shape iv St hooks S0 Z0 wb st1 s2 z2 st2 ER eq_refl) as (wrap & wb' & E3).
  pose proof (is_of_oracle_lens (iv_lay iv) g b) as (A1 & A2 & A3).
  destruct (reset_ok iv _ Z0 s2 z2 Z_OK E3 eq_refl A1 A2 A3) as (SI & BS & CK).
  destruct (reset_hb iv _ Z0 s2 z2 Z_OK E3 eq_refl) as (Hh & _).
  destruct C as (Uc & _).
  replace (iset_head s2 0) with s2 in Uc by (rewrite <- Hh; destruct s2; reflexivity).
  destruct Uc as (UR0 & _).
  exact (conj UR0 (conj SI (conj BS CK))).
Qed.

(* LIA_LEAK firewall (as InflateCarInflate's,               ): InflateCall and InflateInvKit, loaded above, set zify's
   division flag to false; every loader of this file gets back the value the arms run with *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
