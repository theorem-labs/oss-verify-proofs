(*                   (zlib 1.4; the row "the boundary fact across deflate() at a level <> 0", part 1): the hash
   set with its THREE bounds, and fill_window.
   The team     's finding (board       ): the sharp bound alone (`Ins p -> p < strstart - insert`) is not kept by
   deflate(): deflate_fast / deflate_slow end with `insert := min(strstart, MIN_MATCH - 1)`. The inductive fact has
   one more bound: every hashed position has its three bytes inside the window's data,
   `Ins p -> p + MIN_MATCH <= strstart + lookahead` (each INSERT_STRING runs with lookahead >= MIN_MATCH).
   - [KX Ins X B E s]: hc_inv at the bound X, every hashed position below B and with p + MIN_MATCH <= E. The three
     bounds are explicit because the loops pass through states in which strstart, insert and lookahead are in the
     middle of an update; [KH Ins s] is KX at the state's own values; [PH3 s := exists Ins, KH Ins s].
   - fill_window keeps PH3: the lead's spec/zmodel/DeflPendFw (the two-bound fact PHx through fill_window), read
     again with the third bound: the slide moves both sides down by w_size; the read only grows lookahead; the
     insert loop puts position strstart - insert in while lookahead + insert >= MIN_MATCH, which is the bound.
   Model-level, image free. A LEAF over the model; nothing that exists is edited. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz Deflate
  DeflateInvHash DeflateInvKeep OverlayFBS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import AdlerModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflInvTally DeflInvFw.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* ===================================================================== *)
(** ** the hash set with its three bounds *)

Definition KX (Ins : Z -> Prop) (X B E : Z) (s : deflate_state) : Prop :=
  hc_inv Ins X (ds_w_size s) (ds_head s) (ds_prev s) (ds_hash_size s)
  /\ (forall p, Ins p -> p < B)
  /\ (forall p, Ins p -> p + MIN_MATCH <= E).

Definition KH (Ins : Z -> Prop) (s : deflate_state) : Prop :=
  KX Ins (ds_strstart s) (ds_strstart s - ds_insert s) (ds_strstart s + ds_lookahead s) s.

Definition PH3 (s : deflate_state) : Prop := exists Ins, KH Ins s.

(** larger bounds *)
Lemma KX_mono : forall Ins X B E X' B' E' s, KX Ins X B E s -> X <= X' -> B <= B' -> E <= E' -> KX Ins X' B' E' s.
Proof.
  intros Ins X B E X' B' E' s (HC & HB & HE) LX LB LE. split; [| split].
  - exact (hc_inv_str_le _ _ _ _ _ _ _ HC LX).
  - intros p Hp. pose proof (HB p Hp). lia.
  - intros p Hp. pose proof (HE p Hp). lia.
Qed.

(** the frame: KX reads the two sizes and the two arrays *)
Definition khk (s : deflate_state) := (ds_w_size s, ds_hash_size s, ds_head s, ds_prev s).

Lemma KX_by : forall Ins X B E s t, KX Ins X B E s -> khk t = khk s -> KX Ins X B E t.
Proof.
  intros Ins X B E s t H K. unfold khk in K. injection K as K1 K2 K3 K4.
  unfold KX. rewrite K1, K2, K3, K4. exact H.
Qed.

(** an empty hash *)
Lemma KX_empty : forall X B E s, (forall h, 0 <= h < ds_hash_size s -> arr_get (ds_head s) h = 0) ->
  KX (fun _ : Z => False) X B E s.
Proof.
  intros X B E s Z0. split; [apply hc_inv_empty; exact Z0 | split; intros p []].
Qed.

(* ===================================================================== *)
(** ** fill_window's insert loop (DeflPendFw.fill_window_insert_pend with the third bound) *)
Lemma fill_window_insert_ph3 : forall f s str Ins,
  hc_inv Ins (ds_strstart s) (ds_w_size s) (ds_head s) (ds_prev s) (ds_hash_size s) ->
  (forall p, Ins p -> p < str) ->
  (forall p, Ins p -> p + MIN_MATCH <= ds_strstart s + ds_lookahead s) ->
  (ds_insert s <> 0 -> MIN_MATCH <= ds_lookahead s + ds_insert s) ->
  str = ds_strstart s - ds_insert s -> 0 <= str -> 0 <= ds_insert s -> ds_strstart s <= 65536 ->
  arr_len (ds_prev s) = ds_w_size s -> arr_len (ds_head s) = ds_hash_size s -> 0 < ds_w_size s ->
  0 < ds_hash_size s ->
  ds_hash_mask s = ds_hash_size s - 1 -> ds_w_mask s = ds_w_size s - 1 ->
  (exists k, 0 <= k /\ ds_w_size s = 2 ^ k) ->
  exists Ins',
    hc_inv Ins' (ds_strstart s) (ds_w_size s) (ds_head (fill_window_insert f s str))
      (ds_prev (fill_window_insert f s str)) (ds_hash_size s)
    /\ (forall p, Ins' p -> p < ds_strstart s - ds_insert (fill_window_insert f s str))
    /\ (forall p, Ins' p -> p + MIN_MATCH <= ds_strstart s + ds_lookahead s).
Proof.
  induction f as [|f IH]; intros s str Ins HC HB HE HG Estr Hstr Hins Hss Lp Lh Hws Hhs Hhm Hwm Hpow.
  - exists Ins. split; [exact HC|]. cbn [fill_window_insert].
    split; [intros p Hp; pose proof (HB p Hp); lia | exact HE].
  - rewrite fill_window_insert_step'. destruct (Z.eqb_spec (ds_insert s) 0) as [Z0|Z0]; cbn [negb].
    + exists Ins. split; [exact HC|]. split; [intros p Hp; pose proof (HB p Hp); lia | exact HE].
    + cbv zeta. specialize (HG Z0).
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
      (* the new position has its three bytes: lookahead + insert >= MIN_MATCH at this step *)
      assert (HE1 : forall p, Ins p \/ p = str -> p + MIN_MATCH <= ds_strstart s + ds_lookahead s)
        by (intros p [Hp|Hp]; [exact (HE p Hp) | lia]).
      destruct (Z.ltb_spec (ds_lookahead (fwi_step s str) + ds_insert (fwi_step s str)) MIN_MATCH) as [L|L].
      * exists (fun q => Ins q \/ q = str). split; [exact HC1|].
        split; [intros p Hp; pose proof (HB1 p Hp); rewrite E2; lia | exact HE1].
      * rewrite E2, E6 in L.
        assert (HC1' : hc_inv (fun q => Ins q \/ q = str) (ds_strstart (fwi_step s str)) (ds_w_size (fwi_step s str))
                         (ds_head (fwi_step s str)) (ds_prev (fwi_step s str)) (ds_hash_size (fwi_step s str)))
          by (rewrite E5, E12, E13; exact HC1).
        assert (G1 : forall p, Ins p \/ p = str ->
                     p + MIN_MATCH <= ds_strstart (fwi_step s str) + ds_lookahead (fwi_step s str))
          by (rewrite E5, E6; exact HE1).
        assert (G2 : ds_insert (fwi_step s str) <> 0 ->
                     MIN_MATCH <= ds_lookahead (fwi_step s str) + ds_insert (fwi_step s str))
          by (rewrite E2, E6; intros _; exact L).
        assert (G3 : str + 1 = ds_strstart (fwi_step s str) - ds_insert (fwi_step s str)) by (rewrite E5, E2; lia).
        assert (G4 : 0 <= str + 1) by lia.
        assert (G5 : 0 <= ds_insert (fwi_step s str)) by (rewrite E2; lia).
        assert (G6 : ds_strstart (fwi_step s str) <= 65536) by (rewrite E5; exact Hss).
        assert (G7 : arr_len (ds_prev (fwi_step s str)) = ds_w_size (fwi_step s str))
          by (rewrite E3, E12, arr_len_set; exact Lp).
        assert (G8 : arr_len (ds_head (fwi_step s str)) = ds_hash_size (fwi_step s str))
          by (rewrite E4, E13, arr_len_set; exact Lh).
        assert (G9 : 0 < ds_w_size (fwi_step s str)) by (rewrite E12; exact Hws).
        assert (G10 : 0 < ds_hash_size (fwi_step s str)) by (rewrite E13; exact Hhs).
        assert (G11 : ds_hash_mask (fwi_step s str) = ds_hash_size (fwi_step s str) - 1)
          by (rewrite E15, E13; exact Hhm).
        assert (G12 : ds_w_mask (fwi_step s str) = ds_w_size (fwi_step s str) - 1) by (rewrite E14, E12; exact Hwm).
        assert (G13 : exists k, 0 <= k /\ ds_w_size (fwi_step s str) = 2 ^ k) by (rewrite E12; exact Hpow).
        destruct (IH (fwi_step s str) (str + 1) _ HC1' HB1 G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 G12 G13)
          as (Ins' & HC' & HB' & HE').
        exists Ins'. rewrite E5, E12, E13 in HC'. rewrite E5 in HB'. rewrite E5, E6 in HE'.
        split; [exact HC' | split; [exact HB' | exact HE']].
Qed.

(** fill_window's insert step *)
Lemma fw_insert_ph3 : forall s Ins,
  hc_inv Ins (ds_strstart s) (ds_w_size s) (ds_head s) (ds_prev s) (ds_hash_size s) ->
  (forall p, Ins p -> p < ds_strstart s - ds_insert s) ->
  (forall p, Ins p -> p + MIN_MATCH <= ds_strstart s + ds_lookahead s) ->
  0 <= ds_insert s <= ds_strstart s -> ds_strstart s <= 65536 ->
  arr_len (ds_prev s) = ds_w_size s -> arr_len (ds_head s) = ds_hash_size s -> 0 < ds_w_size s ->
  0 < ds_hash_size s ->
  ds_hash_mask s = ds_hash_size s - 1 -> ds_w_mask s = ds_w_size s - 1 ->
  (exists k, 0 <= k /\ ds_w_size s = 2 ^ k) ->
  exists Ins',
    hc_inv Ins' (ds_strstart s) (ds_w_size s) (ds_head (fw_insert s)) (ds_prev (fw_insert s)) (ds_hash_size s)
    /\ (forall p, Ins' p -> p < ds_strstart s - ds_insert (fw_insert s))
    /\ (forall p, Ins' p -> p + MIN_MATCH <= ds_strstart s + ds_lookahead s).
Proof.
  intros s Ins HC HB HE Hins Hss Lp Lh Hws Hhs Hhm Hwm Hpow. unfold fw_insert.
  destruct (Z.leb_spec MIN_MATCH (ds_lookahead s + ds_insert s)) as [G|G];
    [| exists Ins; split; [exact HC| split; [exact HB | exact HE]]].
  set (s2 := set_ins_h (set_ins_h s _) _).
  replace (Z.to_nat (ds_insert s2)) with (Z.to_nat (ds_insert s)) by (subst s2; dsr; reflexivity).
  destruct (fill_window_insert_ph3 (Z.to_nat (ds_insert s)) s2 (ds_strstart s - ds_insert s) Ins)
    as (Ins' & HC' & HB' & HE'); try (subst s2; dsr; first [exact HC | exact HB | exact HE | assumption | lia]).
  exists Ins'. subst s2. dsr in HC'. dsr in HB'. dsr in HE'. split; [exact HC'| split; [exact HB' | exact HE']].
Qed.

(* ===================================================================== *)
(** ** the slide, the read, one pass, the loop, fill_window *)

(** the slide: positions and both sides of the three bounds move down by w_size *)
Lemma fw_slide_ph3 : forall ws hs s more,
  fw_wf ws hs s -> ws <= ds_strstart s -> PH3 s -> PH3 (fw_slide s ws more).
Proof.
  intros ws hs s more HW Sl (Ins & HC & HB & HE).
  pose proof (wf_ws _ _ _ HW) as Vws. pose proof (wf_hs _ _ _ HW) as Vhs. pose proof (wf_wsr _ _ _ HW) as Lws.
  pose proof (wf_hsr _ _ _ HW) as Lhs. pose proof (wf_hl _ _ _ HW) as Vhl. pose proof (wf_pl _ _ _ HW) as Vpl.
  pose proof (fw_slide_fields s ws more) as SF. cbv zeta in SF.
  destruct SF as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13).
  unfold PH3, KH, KX. rewrite F1, F4, F7, F8, F9, F11, F12, Vws, Vhs. rewrite Vws, Vhs in HC.
  exists (fun p => Ins (p + ws) /\ 0 < p). split; [| split].
  - apply (hc_inv_slide Ins (ds_strstart s) ws (ds_head s) (ds_prev s) hs HC); try lia.
    + intros j Hj. apply (wf_hb _ _ _ HW). exact Hj.
    + intros j Hj. apply (wf_pb _ _ _ HW). exact Hj.
  - intros p (Hp & Hp0). pose proof (HB (p + ws) Hp) as B.
    destruct (ds_strstart s - ws <? ds_insert s) eqn:E; [apply Z.ltb_lt in E| apply Z.ltb_ge in E]; lia.
  - intros p (Hp & Hp0). pose proof (HE (p + ws) Hp) as B. lia.
Qed.

(** the read and the insert step *)
Lemma fw_tail_ph3 : forall ws hs s1 more,
  fw_wf ws hs s1 -> more = 2 * ws - ds_lookahead s1 - ds_strstart s1 -> 0 < more ->
  cs_avail_in (ds_strm s1) <> 0 -> 0 <= ds_hash_mask s1 < 2 ^ 16 -> 0 <= ds_ins_h s1 < 2 ^ 16 ->
  (exists k, 0 <= k /\ ws = 2 ^ k) ->
  PH3 s1 ->
  let '(s2, n) := read_buf s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) more in
  PH3 (fw_insert (set_lookahead s2 (ds_lookahead s2 + n))).
Proof.
  intros ws hs s1 more HW1 Hmore Hpos Hai Hhm Hih POW (Ins & HC & HB & HE).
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
  unfold PH3, KH, KX. rewrite S4, L4, WS4, HS4'.
  pose proof (wf_ws _ _ _ HW3) as Y1. pose proof (wf_hs _ _ _ HW3) as Y2. pose proof (wf_pl _ _ _ HW3) as Y3.
  pose proof (wf_hl _ _ _ HW3) as Y4.
  pose proof (wf_hmask _ _ _ HW3) as Y5. pose proof (wf_wmask _ _ _ HW3) as Y6. pose proof (wf_ins _ _ _ HW3) as Y7.
  pose proof (wf_sl _ _ _ HW3) as Y8. pose proof (wf_look _ _ _ HW3) as Y9.
  assert (ES3 : ds_strstart s3 = ds_strstart s1) by (subst s3; dsr; exact RS).
  assert (EI3 : ds_insert s3 = ds_insert s1) by (subst s3; dsr; first [exact RINS | symmetry; exact RINS]).
  assert (EL3 : ds_lookahead s3 = ds_lookahead s1 + n) by (subst s3; dsr; rewrite RL; reflexivity).
  assert (X1 : hc_inv Ins (ds_strstart s3) (ds_w_size s3) (ds_head s3) (ds_prev s3) (ds_hash_size s3)).
  { rewrite Y1, Y2, ES3. replace (ds_head s3) with (ds_head s1) by (subst s3; dsr; symmetry; exact RHD).
    replace (ds_prev s3) with (ds_prev s1) by (subst s3; dsr; symmetry; exact RPV). rewrite <- Vws, <- Vhs. exact HC. }
  assert (HB3 : forall p, Ins p -> p < ds_strstart s3 - ds_insert s3) by (rewrite ES3, EI3; exact HB).
  (* the read only grows lookahead *)
  assert (HE3 : forall p, Ins p -> p + MIN_MATCH <= ds_strstart s3 + ds_lookahead s3).
  { intros p Hp. pose proof (HE p Hp). rewrite ES3, EL3. lia. }
  destruct (fw_insert_ph3 s3 Ins X1 HB3 HE3 Y7) as (Ins' & HC' & HB' & HE');
    try (rewrite ?Y1, ?Y2, ?Y3, ?Y4, ?Y5, ?Y6; first [reflexivity | exact POW | lia]).
  exists Ins'. rewrite Es4. split; [exact HC'| split; [exact HB' | exact HE']].
Qed.

(** one pass of fill_window's loop *)
Lemma fw_body_ph3 : forall ws hs s,
  fw_wf ws hs s -> ds_lookahead s < MIN_LOOKAHEAD -> 0 <= ds_hash_mask s < 2 ^ 16 -> 0 <= ds_ins_h s < 2 ^ 16 ->
  (exists k, 0 <= k /\ ws = 2 ^ k) ->
  PH3 s ->
  let '(s', brk) := fill_window_body s ws in PH3 s'.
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
    pose proof (fw_slide_ph3 ws hs s (fw_more s) HW ltac:(lia) P) as P1.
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
    + pose proof (fw_tail_ph3 ws hs s1 (2 * ws - ds_lookahead s1 - ds_strstart s1) HW1 eq_refl
                    ltac:(rewrite HL1, HS1; lia) A0 HM1 IH1 POW P1) as TF.
      destruct (read_buf s1 (RB_window (ds_strstart s1 + ds_lookahead s1))
                  (2 * ws - ds_lookahead s1 - ds_strstart s1)) as [s2 n].
      exact TF.
  - destruct (Z.eqb_spec (cs_avail_in (ds_strm s)) 0) as [A0|A0].
    + exact P.
    + pose proof (fw_tail_ph3 ws hs s (fw_more s) HW Hmore ltac:(lia) A0 Hhm Hih POW P) as TF.
      destruct (read_buf s (RB_window (ds_strstart s + ds_lookahead s)) (fw_more s)) as [s2 n].
      exact TF.
Qed.

Lemma fw_loop_ph3 : forall ws hs f s,
  fw_wf ws hs s -> ds_lookahead s < MIN_LOOKAHEAD -> 0 <= ds_hash_mask s < 2 ^ 16 -> 0 <= ds_ins_h s < 2 ^ 16 ->
  (exists k, 0 <= k /\ ws = 2 ^ k) ->
  MIN_LOOKAHEAD - ds_lookahead s < Z.of_nat f ->
  PH3 s -> PH3 (fill_window_loop f s ws).
Proof.
  intros ws hs f. induction f as [|f IH]; intros s HW Hlook Hhm Hih POW Hfuel P.
  { exact P. }
  cbn [fill_window_loop].
  pose proof (fw_body_facts ws hs s HW Hlook Hhm Hih POW) as BF.
  pose proof (fw_body_ph3 ws hs s HW Hlook Hhm Hih POW P) as BP.
  destruct (fill_window_body s ws) as [s1 brk]. destruct BF as (HW1 & T1 & W1 & HM1 & IH1 & ST1 & Bt & Bf).
  destruct brk; [exact BP|].
  specialize (Bf eq_refl).
  destruct (Z.ltb_spec (ds_lookahead s1) MIN_LOOKAHEAD) as [L|L]; [| cbn [andb]; exact BP].
  destruct (Z.eqb_spec (cs_avail_in (ds_strm s1)) 0) as [A|A]; cbn [andb negb]; [exact BP|].
  exact (IH s1 HW1 L HM1 IH1 POW ltac:(rewrite Nat2Z.inj_succ in Hfuel; lia) BP).
Qed.

(** fill_window keeps the three-bound fact (its last step touches only the window and high_water) *)
Theorem fill_window_ph3 : forall ws hs s,
  fw_wf ws hs s -> ds_lookahead s < MIN_LOOKAHEAD -> 0 <= ds_hash_mask s < 2 ^ 16 -> 0 <= ds_ins_h s < 2 ^ 16 ->
  (exists k, 0 <= k /\ ws = 2 ^ k) ->
  PH3 s -> PH3 (fill_window s).
Proof.
  intros ws hs s HW Hlook Hhm Hih POW P. unfold fill_window. cbv zeta. rewrite (wf_ws _ _ _ HW).
  assert (Hfuel : MIN_LOOKAHEAD - ds_lookahead s < Z.of_nat 263)
    by (pose proof (wf_look _ _ _ HW); unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; lia).
  destruct (fw_loop_facts ws hs 263%nat s HW Hlook Hhm Hih POW Hfuel) as (HW1 & _).
  pose proof (fw_loop_ph3 ws hs 263%nat s HW Hlook Hhm Hih POW Hfuel P) as P1.
  set (s1 := fill_window_loop 263 s ws) in *.
  destruct (fw_high_facts ws hs s1 HW1) as (_ & _ & _ & E1 & EL & _ & _ & _ & E2 & E3 & E4 & _ & _ & E5 & E6).
  unfold PH3, KH, KX in *. destruct P1 as (Ins & HC & HB & HE). exists Ins. rewrite E1, EL, E2, E3, E4, E5, E6.
  split; [exact HC| split; [exact HB | exact HE]].
Qed.
