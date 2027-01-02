(*                         (P2 of the deflateCopy plan;          's          ): the boundary fact of DeflPend
   (no hash-inserted position among the last [insert] positions before strstart) through fill_window, BESIDE the
   spine: every lemma here is new, DeflInvFw's own proofs are not edited. The spine's fill_window_insert_hash /
   fw_insert_hash give [exists Ins', hc_inv Ins' ..] at bound strstart and forget where the new positions are; these
   keep the sharp bound with it.
   - [fill_window_insert_pend], [fw_insert_pend]: the insert loop puts position strstart - insert in and lowers
     insert by one, so the inserted set stays below strstart - insert. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz Deflate
  DeflateInvHash DeflateInvKeep OverlayFBS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import AdlerModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflInvTally DeflInvFw.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** the insert loop: DeflInvFw.fill_window_insert_hash with the sharp bound kept *)
Lemma fill_window_insert_pend : forall f s str Ins,
  hc_inv Ins (ds_strstart s) (ds_w_size s) (ds_head s) (ds_prev s) (ds_hash_size s) ->
  (forall p, Ins p -> p < str) ->
  str = ds_strstart s - ds_insert s -> 0 <= str -> 0 <= ds_insert s -> ds_strstart s <= 65536 ->
  arr_len (ds_prev s) = ds_w_size s -> arr_len (ds_head s) = ds_hash_size s -> 0 < ds_w_size s ->
  0 < ds_hash_size s ->
  ds_hash_mask s = ds_hash_size s - 1 -> ds_w_mask s = ds_w_size s - 1 ->
  (exists k, 0 <= k /\ ds_w_size s = 2 ^ k) ->
  exists Ins',
    hc_inv Ins' (ds_strstart s) (ds_w_size s) (ds_head (fill_window_insert f s str))
      (ds_prev (fill_window_insert f s str)) (ds_hash_size s)
    /\ (forall p, Ins' p -> p < ds_strstart s - ds_insert (fill_window_insert f s str)).
Proof.
  induction f as [|f IH]; intros s str Ins HC HB Estr Hstr Hins Hss Lp Lh Hws Hhs Hhm Hwm Hpow.
  - exists Ins. split; [exact HC|]. cbn [fill_window_insert]. intros p Hp. pose proof (HB p Hp). lia.
  - rewrite fill_window_insert_step'. destruct (Z.eqb_spec (ds_insert s) 0) as [Z0|Z0]; cbn [negb].
    + exists Ins. split; [exact HC|]. intros p Hp. pose proof (HB p Hp). lia.
    + cbv zeta.
      destruct (fwi_step_fields s str)
        as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17).
      set (h := update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1)))) in *.
      assert (Hh : 0 <= h < ds_hash_size s).
      { subst h.
        pose proof (update_hash_lt s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1)))
                      ltac:(rewrite Hhm, Lh; lia)) as HU.
        rewrite Lh in HU. exact HU. }
      assert (Hland : Z.land str (ds_w_mask s) = str mod ds_w_size s).
      { destruct Hpow as (k & Hk & Ek). rewrite Hwm, Ek.
        replace (2 ^ k - 1) with (Z.ones k) by (unfold Z.ones; rewrite Z.shiftl_1_l; lia).
        apply Z.land_ones. exact Hk. }
      assert (HC1 : hc_inv (fun q => Ins q \/ q = str) (ds_strstart s) (ds_w_size s) (ds_head (fwi_step s str))
                      (ds_prev (fwi_step s str)) (ds_hash_size s)).
      { rewrite E3, E4, Hland. apply (hc_inv_insert Ins (ds_strstart s)); try assumption; try lia;
          try (rewrite wrap16_id by lia; reflexivity); try (rewrite Lp; apply Z.mod_pos_bound; exact Hws);
          rewrite ?Lh; lia. }
      assert (HB1 : forall p, Ins p \/ p = str -> p < str + 1)
        by (intros p [Hp|Hp]; [pose proof (HB p Hp); lia| lia]).
      destruct (_ <? MIN_MATCH).
      * eexists. split; [exact HC1|]. intros p Hp. pose proof (HB1 p Hp). rewrite E2. lia.
      * rewrite <- E5, <- E12, <- E13 in HC1.
        destruct (IH (fwi_step s str) (str + 1) _ HC1 HB1) as (Ins' & HC' & HB');
          rewrite ?E2, ?E3, ?E4, ?E5, ?E12, ?E13, ?E14, ?E15, ?arr_len_set; try assumption; try lia.
        exists Ins'. rewrite E5, E12, E13 in HC'. split; [exact HC'|]. rewrite E5 in HB'. exact HB'.
Qed.

(** fill_window's insert step (DeflInvFw.fw_insert_hash with the sharp bound kept) *)
Lemma fw_insert_pend : forall s Ins,
  hc_inv Ins (ds_strstart s) (ds_w_size s) (ds_head s) (ds_prev s) (ds_hash_size s) ->
  (forall p, Ins p -> p < ds_strstart s - ds_insert s) ->
  0 <= ds_insert s <= ds_strstart s -> ds_strstart s <= 65536 ->
  arr_len (ds_prev s) = ds_w_size s -> arr_len (ds_head s) = ds_hash_size s -> 0 < ds_w_size s ->
  0 < ds_hash_size s ->
  ds_hash_mask s = ds_hash_size s - 1 -> ds_w_mask s = ds_w_size s - 1 ->
  (exists k, 0 <= k /\ ds_w_size s = 2 ^ k) ->
  exists Ins',
    hc_inv Ins' (ds_strstart s) (ds_w_size s) (ds_head (fw_insert s)) (ds_prev (fw_insert s)) (ds_hash_size s)
    /\ (forall p, Ins' p -> p < ds_strstart s - ds_insert (fw_insert s)).
Proof.
  intros s Ins HC HB Hins Hss Lp Lh Hws Hhs Hhm Hwm Hpow. unfold fw_insert.
  destruct (MIN_MATCH <=? ds_lookahead s + ds_insert s); [| exists Ins; split; [exact HC| exact HB]].
  set (s2 := set_ins_h (set_ins_h s _) _).
  replace (Z.to_nat (ds_insert s2)) with (Z.to_nat (ds_insert s)) by (subst s2; dsr; reflexivity).
  destruct (fill_window_insert_pend (Z.to_nat (ds_insert s)) s2 (ds_strstart s - ds_insert s) Ins)
    as (Ins' & HC' & HB'); try (subst s2; dsr; first [exact HC | exact HB | assumption | lia]).
  exists Ins'. subst s2. dsr in HC'. dsr in HB'. split; [exact HC'| exact HB'].
Qed.

(** ** the boundary fact, level-free: what fill_window keeps *)
Definition PHx (s : deflate_state) : Prop :=
  exists Ins, hc_inv Ins (ds_strstart s) (ds_w_size s) (ds_head s) (ds_prev s) (ds_hash_size s)
              /\ (forall p, Ins p -> p < ds_strstart s - ds_insert s).

(** the slide: positions move down with strstart; insert is capped at the new strstart, and then no inserted
    position is left in the window at all *)
Lemma fw_slide_pend : forall ws hs s more,
  fw_wf ws hs s -> ws <= ds_strstart s -> PHx s -> PHx (fw_slide s ws more).
Proof.
  intros ws hs s more HW Sl (Ins & HC & HB).
  pose proof (wf_ws _ _ _ HW) as Vws. pose proof (wf_hs _ _ _ HW) as Vhs. pose proof (wf_wsr _ _ _ HW) as Lws.
  pose proof (wf_hsr _ _ _ HW) as Lhs. pose proof (wf_hl _ _ _ HW) as Vhl. pose proof (wf_pl _ _ _ HW) as Vpl.
  pose proof (fw_slide_fields s ws more) as SF. cbv zeta in SF.
  destruct SF as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13).
  unfold PHx. rewrite F1, F7, F8, F9, F11, F12, Vws, Vhs. rewrite Vws, Vhs in HC.
  exists (fun p => Ins (p + ws) /\ 0 < p). split.
  - apply (hc_inv_slide Ins (ds_strstart s) ws (ds_head s) (ds_prev s) hs HC); try lia.
    + intros j Hj. apply (wf_hb _ _ _ HW). exact Hj.
    + intros j Hj. apply (wf_pb _ _ _ HW). exact Hj.
  - intros p (Hp & Hp0). pose proof (HB (p + ws) Hp) as B.
    destruct (ds_strstart s - ws <? ds_insert s) eqn:E; [apply Z.ltb_lt in E| apply Z.ltb_ge in E]; lia.
Qed.

(** the read and the insert step (DeflInvFw.fw_tail_facts' hash chain, with the sharp bound) *)
Lemma fw_tail_pend : forall ws hs s1 more,
  fw_wf ws hs s1 -> more = 2 * ws - ds_lookahead s1 - ds_strstart s1 -> 0 < more ->
  cs_avail_in (ds_strm s1) <> 0 -> 0 <= ds_hash_mask s1 < 2 ^ 16 -> 0 <= ds_ins_h s1 < 2 ^ 16 ->
  (exists k, 0 <= k /\ ws = 2 ^ k) ->
  PHx s1 ->
  let '(s2, n) := read_buf s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) more in
  PHx (fw_insert (set_lookahead s2 (ds_lookahead s2 + n))).
Proof.
  intros ws hs s1 more HW1 Hmore Hpos Hai Hhm Hih POW (Ins & HC & HB).
  pose proof (wf_wsr _ _ _ HW1) as Lws. pose proof (wf_sl _ _ _ HW1) as Vsl. pose proof (wf_look _ _ _ HW1) as Vlook.
  pose proof (wf_ws _ _ _ HW1) as Vws. pose proof (wf_ins _ _ _ HW1) as Vins. pose proof (wf_hs _ _ _ HW1) as Vhs.
  pose proof (wf_hsr _ _ _ HW1) as Lhs.
  pose proof (wf_hl _ _ _ HW1) as Vhl. pose proof (wf_pl _ _ _ HW1) as Vpl. pose proof (wf_hmask _ _ _ HW1) as Vhm.
  pose proof (wf_wmask _ _ _ HW1) as Vwm.
  destruct (read_buf_wf ws hs s1 (ds_strstart s1 + ds_lookahead s1) more HW1 eq_refl ltac:(lia) ltac:(lia))
    as (HW2 & HC2 & HL2 & HS2 & HI2 & _ & Hhm2 & Hwm2 & Hih2 & Hn & Hpos2 & HA2).
  pose proof (read_buf_fields s1 (ds_strstart s1 + ds_lookahead s1) more) as RF.
  destruct (read_buf s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) more) as [s2 n]. cbn [fst snd] in *.
  destruct RF as (_ & RA & RN & RT & RI & _ & _ & _ & _ & _ & RAD0 & _ & RAD2 & _ & RZ & RS & RB & RM & RL & RH & RIH
                  & RINS & RHD & RPV & RW).
  set (s3 := set_lookahead s2 (ds_lookahead s2 + n)).
  assert (HW3 : fw_wf ws hs s3) by (subst s3; destruct HW2; constructor; dsr; try assumption; lia).
  destruct (fw_insert_facts s3 ltac:(subst s3; dsr; lia) ltac:(subst s3; dsr; lia) ltac:(subst s3; dsr; lia)
              ltac:(subst s3; dsr; intros i Hi; apply (wf_wb _ _ _ HW2); rewrite <- (wf_wl _ _ _ HW2); exact Hi))
    as [R4 I4].
  remember (fw_insert s3) as s4 eqn:Es4.
  pose proof R4 as [Z4 S4 L4 B4 M4 W4 WI4 ST4 WS4 HS4' WM4 HM4 HSH4 HL4' PL4 IN4].
  unfold PHx. rewrite S4, WS4, HS4'.
  pose proof (wf_ws _ _ _ HW3) as Y1. pose proof (wf_hs _ _ _ HW3) as Y2. pose proof (wf_pl _ _ _ HW3) as Y3.
  pose proof (wf_hl _ _ _ HW3) as Y4.
  pose proof (wf_hmask _ _ _ HW3) as Y5. pose proof (wf_wmask _ _ _ HW3) as Y6. pose proof (wf_ins _ _ _ HW3) as Y7.
  pose proof (wf_sl _ _ _ HW3) as Y8. pose proof (wf_look _ _ _ HW3) as Y9.
  assert (ES3 : ds_strstart s3 = ds_strstart s1) by (subst s3; dsr; exact RS).
  assert (EI3 : ds_insert s3 = ds_insert s1) by (subst s3; dsr; first [exact RINS | symmetry; exact RINS]).
  assert (X1 : hc_inv Ins (ds_strstart s3) (ds_w_size s3) (ds_head s3) (ds_prev s3) (ds_hash_size s3)).
  { rewrite Y1, Y2, ES3. replace (ds_head s3) with (ds_head s1) by (subst s3; dsr; symmetry; exact RHD).
    replace (ds_prev s3) with (ds_prev s1) by (subst s3; dsr; symmetry; exact RPV). rewrite <- Vws, <- Vhs. exact HC. }
  assert (HB3 : forall p, Ins p -> p < ds_strstart s3 - ds_insert s3) by (rewrite ES3, EI3; exact HB).
  destruct (fw_insert_pend s3 Ins X1 HB3 Y7) as (Ins' & HC' & HB');
    try (rewrite ?Y1, ?Y2, ?Y3, ?Y4, ?Y5, ?Y6; first [reflexivity | exact POW | lia]).
  exists Ins'. rewrite Es4. split; [exact HC'| exact HB'].
Qed.

(** one pass of fill_window's loop (DeflInvFw.fw_body_facts' cases) *)
Lemma fw_body_pend : forall ws hs s,
  fw_wf ws hs s -> ds_lookahead s < MIN_LOOKAHEAD -> 0 <= ds_hash_mask s < 2 ^ 16 -> 0 <= ds_ins_h s < 2 ^ 16 ->
  (exists k, 0 <= k /\ ws = 2 ^ k) ->
  PHx s ->
  let '(s', brk) := fill_window_body s ws in PHx s'.
Proof.
  intros ws hs s HW Hlook Hhm Hih POW P.
  rewrite fill_window_body_eq.
  pose proof (wf_wsr _ _ _ HW) as Lws. pose proof (wf_sl _ _ _ HW) as Vsl. pose proof (wf_look _ _ _ HW) as Vlook.
  pose proof (wf_ws _ _ _ HW) as Vws. pose proof (wf_wsz _ _ _ HW) as Vwsz. pose proof (wf_ins _ _ _ HW) as Vins.
  pose proof (wf_hs _ _ _ HW) as Vhs. pose proof (wf_hsr _ _ _ HW) as Lhs. pose proof (wf_hl _ _ _ HW) as Vhl.
  pose proof (wf_pl _ _ _ HW) as Vpl.
  unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *.
  assert (Hmore : fw_more s = 2 * ws - ds_lookahead s - ds_strstart s).
  { unfold fw_more. rewrite Vwsz. rewrite wrap32_id by lia. lia. }
  destruct (Z.leb_spec (ws + (ds_w_size s - (258 + 3 + 1))) (ds_strstart s)) as [Sl|Ns]; cbv beta iota.
  - (* the window slides first *)
    destruct (fw_slide_wf ws hs s (fw_more s) HW ltac:(lia) Hmore) as (HW1 & HC1 & HL1 & HS1).
    pose proof (fw_slide_pend ws hs s (fw_more s) HW ltac:(lia) P) as P1.
    pose proof (fw_slide_fields s ws (fw_more s)) as SF. cbv zeta in SF.
    destruct SF as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13).
    remember (fw_slide s ws (fw_more s)) as s1 eqn:Es1.
    assert (HM1 : 0 <= ds_hash_mask s1 < 2 ^ 16).
    { rewrite (fw_hash_mask s s1 ltac:(rewrite Es1; apply fwz_fw_slide)). exact Hhm. }
    assert (IH1 : 0 <= ds_ins_h s1 < 2 ^ 16) by (rewrite F6; exact Hih).
    assert (Hm1 : wrap32 (fw_more s + ws) = 2 * ws - ds_lookahead s1 - ds_strstart s1).
    { rewrite Hmore, HL1, HS1. rewrite wrap32_id by lia. lia. }
    rewrite Hm1.
    destruct (Z.eqb_spec (cs_avail_in (ds_strm s1)) 0) as [A0|A0].
    + exact P1.
    + pose proof (fw_tail_pend ws hs s1 (2 * ws - ds_lookahead s1 - ds_strstart s1) HW1 eq_refl
                    ltac:(rewrite HL1, HS1; lia) A0 HM1 IH1 POW P1) as TF.
      destruct (read_buf s1 (RB_window (ds_strstart s1 + ds_lookahead s1))
                  (2 * ws - ds_lookahead s1 - ds_strstart s1)) as [s2 n].
      exact TF.
  - destruct (Z.eqb_spec (cs_avail_in (ds_strm s)) 0) as [A0|A0].
    + exact P.
    + pose proof (fw_tail_pend ws hs s (fw_more s) HW Hmore ltac:(lia) A0 Hhm Hih POW P) as TF.
      destruct (read_buf s (RB_window (ds_strstart s + ds_lookahead s)) (fw_more s)) as [s2 n].
      exact TF.
Qed.

Lemma fw_loop_pend : forall ws hs f s,
  fw_wf ws hs s -> ds_lookahead s < MIN_LOOKAHEAD -> 0 <= ds_hash_mask s < 2 ^ 16 -> 0 <= ds_ins_h s < 2 ^ 16 ->
  (exists k, 0 <= k /\ ws = 2 ^ k) ->
  MIN_LOOKAHEAD - ds_lookahead s < Z.of_nat f ->
  PHx s -> PHx (fill_window_loop f s ws).
Proof.
  intros ws hs f. induction f as [|f IH]; intros s HW Hlook Hhm Hih POW Hfuel P.
  { exact P. }
  cbn [fill_window_loop].
  pose proof (fw_body_facts ws hs s HW Hlook Hhm Hih POW) as BF.
  pose proof (fw_body_pend ws hs s HW Hlook Hhm Hih POW P) as BP.
  destruct (fill_window_body s ws) as [s1 brk]. destruct BF as (HW1 & T1 & W1 & HM1 & IH1 & ST1 & Bt & Bf).
  destruct brk; [exact BP|].
  specialize (Bf eq_refl).
  destruct (Z.ltb_spec (ds_lookahead s1) MIN_LOOKAHEAD) as [L|L]; [| cbn [andb]; exact BP].
  destruct (Z.eqb_spec (cs_avail_in (ds_strm s1)) 0) as [A|A]; cbn [andb negb]; [exact BP|].
  exact (IH s1 HW1 L HM1 IH1 POW ltac:(rewrite Nat2Z.inj_succ in Hfuel; lia) BP).
Qed.

(** fill_window keeps the boundary fact (its last step touches only the window and high_water) *)
Theorem fill_window_pend : forall ws hs s,
  fw_wf ws hs s -> ds_lookahead s < MIN_LOOKAHEAD -> 0 <= ds_hash_mask s < 2 ^ 16 -> 0 <= ds_ins_h s < 2 ^ 16 ->
  (exists k, 0 <= k /\ ws = 2 ^ k) ->
  PHx s -> PHx (fill_window s).
Proof.
  intros ws hs s HW Hlook Hhm Hih POW P. unfold fill_window. cbv zeta. rewrite (wf_ws _ _ _ HW).
  assert (Hfuel : MIN_LOOKAHEAD - ds_lookahead s < Z.of_nat 263)
    by (pose proof (wf_look _ _ _ HW); unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; lia).
  destruct (fw_loop_facts ws hs 263%nat s HW Hlook Hhm Hih POW Hfuel) as (HW1 & _).
  pose proof (fw_loop_pend ws hs 263%nat s HW Hlook Hhm Hih POW Hfuel P) as P1.
  set (s1 := fill_window_loop 263 s ws) in *.
  destruct (fw_high_facts ws hs s1 HW1) as (_ & _ & _ & E1 & _ & _ & _ & _ & E2 & E3 & E4 & _ & _ & E5 & E6).
  unfold PHx in *. destruct P1 as (Ins & HC & HB). exists Ins. rewrite E1, E2, E3, E4, E5, E6.
  split; [exact HC| exact HB].
Qed.
