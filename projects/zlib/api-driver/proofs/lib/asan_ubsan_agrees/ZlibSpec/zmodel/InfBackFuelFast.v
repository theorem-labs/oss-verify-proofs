(** * spec/zmodel/InfBackFuelFast — inflateBack's fast loop uses input bits (g-residue,           ;        's BK_FUEL)

    [bk_loop]: inflate_fast_bk's loop, from a record [i o h b ..] with room (i + 6 <= NI, o + 258 <= NO), ends with
    the hold / bits bounds, [o <= out <= NO], [i <= in <= NI], at least one input bit used
    ([8 * in - bits >= 8 * i - b + 1]) and a BAD / TYPE mode if it breaks.  InflateInvFastC's [loop_spec] proves
    this of inflate's loop; InfBackFast's [fast_trip_rel] carries it over, with a zero window and a zero output
    buffer standing in for inflateBack's (they only change the bytes copied). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms InfBack ModelRel InflateGarbBase InflateInv InflateInvDec
  InflateInvKit InflateInvFastA InflateInvFastB InflateInvFastC InfBackFast InfBackArrs1.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Lemma fE_fields : forall a b, fE a = fE b ->
  f_in b = f_in a /\ f_out b = f_out a /\ f_hold b = f_hold a /\ f_bits b = f_bits a.
Proof. intros a b E. rewrite (fE_eq_ob a b E). cbn. repeat split; reflexivity. Qed.

Section BkLoop.
  Variables (x : ffx) (s : inflate_state) (NI NO : Z).
  Hypothesis NO32 : 0 <= NO < 2 ^ 32.
  Hypothesis Xinb : forall i, 0 <= i < NI -> 0 <= arr_get (x_input x) i < 256.
  Hypothesis Xbeg : x_beg x = 0.
  Hypothesis Xsane : x_sane x <> 0.
  Hypothesis Xwh : 0 <= x_whave x <= x_wsize x.
  Hypothesis Xwn : 0 <= x_wnext x <= x_wsize x.
  Hypothesis Xws32 : x_wsize x < 2 ^ 32.
  Hypothesis Xlmask : x_lmask x = Z.ones (is_lenbits s).
  Hypothesis Xdmask : x_dmask x = Z.ones (is_distbits s).
  Variables extL extD : Z.
  Hypothesis TL : tab_ok LENS (fun i => code_at s (is_lencode s) i) (is_lenbits s) extL = true.
  Hypothesis TD : tab_ok DISTS (fun i => code_at s (is_distcode s) i) (is_distbits s) extD = true.
  Hypothesis Xlast : x_last x = NI - 5.
  Hypothesis Xend : x_end x = NO - 257.

  Local Notation x0 := (xwin x (arr_make (x_wsize x) 0)).

  Lemma bk_loop : forall N i o h b l d op fr ob, 0 < N ->
    0 <= b < 64 -> 0 <= h < 2 ^ b -> 0 <= i -> i + 6 <= NI -> 0 <= o -> o + 258 <= NO ->
    let r := iterZ N (fun f => match fast_trip_bk x s f with
                               | FCont f' => if (f_in f' <? x_last x) && (f_out f' <? x_end x) then inl f'
                                             else inr (f', None)
                               | FBreak f' mode msg => inr (f', Some (mode, msg))
                               end) (fun f => (f, None)) (mkF i o h b l d op fr ob) in
    FB (fst r) /\ o <= f_out (fst r) <= NO /\ i <= f_in (fst r) <= NI
    /\ 8 * f_in (fst r) - f_bits (fst r) >= 8 * i - b + 1
    /\ match snd r with None => True | Some (md, _) => md = BAD \/ md = TYPE end.
  Proof.
    intros N i o h b l d op fr ob HN Hb Hh Hi Hi6 Ho Ho258. cbv zeta.
    assert (Xwinb0 : forall j, 0 <= j < arr_len (x_window x0) -> 0 <= arr_get (x_window x0) j < 256).
    { intros j _. cbn [x_window xwin]. rewrite arr_get_make. lia. }
    assert (Xwlen0 : x_wsize x0 <> 0 -> arr_len (x_window x0) = x_wsize x0).
    { intros _. cbn [x_window x_wsize xwin]. apply arr_len_make. }
    assert (OB0 : obytes NO (arr_make NO 0)).
    { split; [apply arr_len_make | intros j _; rewrite arr_get_make; lia]. }
    destruct (loop_spec x0 s NI NO NO32 Xinb Xwinb0 Xbeg Xsane Xwh Xwn Xwlen0 Xws32 Xlmask Xdmask extL extD TL TD
                Xlast Xend (pred (Z.to_nat N)) i o h b l d op fr (arr_make NO 0) Hb Hh OB0 Hi Hi6 Ho Ho258)
      as (h1 & _ & _ & L1 & _ & LP).
    rewrite iterZ_nat. replace (Z.to_nat N) with (S (pred (Z.to_nat N))) by lia.
    set (bks := fun f => match fast_trip_bk x s f with
                         | FCont f' => if (f_in f' <? x_last x) && (f_out f' <? x_end x) then inl f'
                                       else inr (f', None)
                         | FBreak f' mode msg => inr (f', Some (mode, msg))
                         end).
    pose proof (iterK_nat_rel (fun f g => fE f = fE g)
                  (fun p q : ffs * option (Z * option Z) => fE (fst p) = fE (fst q) /\ snd p = snd q)
                  (S (pred (Z.to_nat N))) bks (fstep_fn x0 s) (mkF i o h b l d op fr ob)
                  (mkF i o h b l d op fr (arr_make NO 0))) as REL.
    assert (STEP : forall a1 a2, fE a1 = fE a2 ->
              sum_rel (fun f g => fE f = fE g)
                (fun p q : ffs * option (Z * option Z) => fE (fst p) = fE (fst q) /\ snd p = snd q)
                (bks a1) (fstep_fn x0 s a2)).
    { intros a1 a2 E. unfold bks. rewrite fstep_fn_eq.
      pose proof (fast_trip_rel x (arr_make (x_wsize x) 0) s a1 a2 E) as R.
      destruct (fast_trip_bk x s a1) as [f1|f1 m1 g1], (fast_trip x0 s a2) as [f2|f2 m2 g2];
        cbn [SR] in R; try contradiction.
      - destruct (fE_fields f1 f2 R) as (Ei & Eo & _ & _). rewrite Ei, Eo. cbn [x_last x_end xwin].
        destruct ((f_in f1 <? x_last x) && (f_out f1 <? x_end x)); cbn [sum_rel fst snd]; [exact R|].
        split; [exact R | reflexivity].
      - destruct R as (R & <- & <-). cbn [sum_rel fst snd]. split; [exact R | reflexivity]. }
    specialize (REL STEP eq_refl).
    unfold LPOST, lres in LP.
    destruct (iterK_nat _ bks _) as [a1|p1], (iterK_nat _ (fstep_fn x0 s) _) as [a2|p2]; cbn [sum_rel] in REL;
      try contradiction; cbv zeta in LP.
    - destruct (fE_fields a1 a2 REL) as (Ei & Eo & Eh & Eb). cbn [fst snd] in LP |- *.
      destruct LP as ((B1 & B2) & _ & O1 & I1 & C1 & _). rewrite Ei, Eo, Eh, Eb in *.
      split; [split; [exact B1 | exact B2]|]. split; [exact O1|]. split; [exact I1|]. split; [lia | exact I].
    - destruct p1 as [f1 m1], p2 as [f2 m2]. destruct REL as [R E]. cbn [fst snd] in R, E, LP |- *. subst m2.
      destruct (fE_fields f1 f2 R) as (Ei & Eo & Eh & Eb).
      destruct LP as ((B1 & B2) & _ & O1 & I1 & C1 & M1). rewrite Ei, Eo, Eh, Eb in *.
      split; [split; [exact B1 | exact B2]|]. split; [exact O1|]. split; [exact I1|]. split; [lia | exact M1].
  Qed.

  (** the same, with the loop's answer written out (for [eapply] against an unfolded goal) *)
  Lemma bk_loop2 : forall N i o h b l d op fr ob, 0 < N ->
    0 <= b < 64 -> 0 <= h < 2 ^ b -> 0 <= i -> i + 6 <= NI -> 0 <= o -> o + 258 <= NO ->
    FB (fst (iterZ N (fun f => match fast_trip_bk x s f with
                               | FCont f' => if (f_in f' <? x_last x) && (f_out f' <? x_end x) then inl f'
                                             else inr (f', None)
                               | FBreak f' mode msg => inr (f', Some (mode, msg))
                               end) (fun f => (f, None)) (mkF i o h b l d op fr ob)))
    /\ o <= f_out (fst (iterZ N (fun f => match fast_trip_bk x s f with
                               | FCont f' => if (f_in f' <? x_last x) && (f_out f' <? x_end x) then inl f'
                                             else inr (f', None)
                               | FBreak f' mode msg => inr (f', Some (mode, msg))
                               end) (fun f => (f, None)) (mkF i o h b l d op fr ob))) <= NO
    /\ i <= f_in (fst (iterZ N (fun f => match fast_trip_bk x s f with
                               | FCont f' => if (f_in f' <? x_last x) && (f_out f' <? x_end x) then inl f'
                                             else inr (f', None)
                               | FBreak f' mode msg => inr (f', Some (mode, msg))
                               end) (fun f => (f, None)) (mkF i o h b l d op fr ob))) <= NI
    /\ 8 * f_in (fst (iterZ N (fun f => match fast_trip_bk x s f with
                               | FCont f' => if (f_in f' <? x_last x) && (f_out f' <? x_end x) then inl f'
                                             else inr (f', None)
                               | FBreak f' mode msg => inr (f', Some (mode, msg))
                               end) (fun f => (f, None)) (mkF i o h b l d op fr ob)))
       - f_bits (fst (iterZ N (fun f => match fast_trip_bk x s f with
                               | FCont f' => if (f_in f' <? x_last x) && (f_out f' <? x_end x) then inl f'
                                             else inr (f', None)
                               | FBreak f' mode msg => inr (f', Some (mode, msg))
                               end) (fun f => (f, None)) (mkF i o h b l d op fr ob))) >= 8 * i - b + 1
    /\ match snd (iterZ N (fun f => match fast_trip_bk x s f with
                               | FCont f' => if (f_in f' <? x_last x) && (f_out f' <? x_end x) then inl f'
                                             else inr (f', None)
                               | FBreak f' mode msg => inr (f', Some (mode, msg))
                               end) (fun f => (f, None)) (mkF i o h b l d op fr ob)) with
       | None => True | Some (md, _) => md = BAD \/ md = TYPE end.
  Proof. intros. exact (bk_loop N i o h b l d op fr ob H H0 H1 H2 H3 H4 H5). Qed.
End BkLoop.

(* ------------------------------------------------------------------------ *)
(** ** one fast call of inflateBack's LEN *)
(* ------------------------------------------------------------------------ *)

(** [inflate_fast_bk] on a call with room ([avail_in >= 6], [avail_out >= 258]), its output starting at the window
    ([ir_out = next_out + avail_out], so [beg = 0]) and bits < 8: at least one input bit used, next_in / avail_in and
    next_out / avail_out moved together, bits < 8 again, the input, the registers and every state field but hold,
    bits and the mode untouched, the mode LEN's own or BAD / TYPE. *)
Lemma ifbk_spec : forall s c r,
  6 <= ic_avail_in c < 2 ^ 31 -> 258 <= ic_avail_out c -> 0 <= ic_next_in c -> 0 <= ic_next_out c ->
  ir_out r = ic_next_out c + ic_avail_out c -> ic_next_out c + ic_avail_out c < 2 ^ 32 ->
  0 <= is_whave s <= is_wsize s -> 0 <= is_wnext s <= is_wsize s -> is_wsize s < 2 ^ 32 -> is_sane s <> 0 ->
  0 <= is_bits s < 8 -> 0 <= is_hold s < 2 ^ is_bits s ->
  (forall j, 0 <= j < ic_next_in c + ic_avail_in c -> 0 <= arr_get (ic_input c) j < 256) ->
  0 <= is_lenbits s <= 15 -> 0 <= is_distbits s <= 15 ->
  (exists extL, tab_ok LENS (fun i => code_at s (is_lencode s) i) (is_lenbits s) extL = true) ->
  (exists extD, tab_ok DISTS (fun i => code_at s (is_distcode s) i) (is_distbits s) extD = true) ->
  let w' := inflate_fast_bk (mkW s c r) in
  w_r w' = r /\ ic_input (w_c w') = ic_input c
  /\ 8 * ic_avail_in (w_c w') + is_bits (w_s w') < 8 * ic_avail_in c + is_bits s
  /\ ic_next_in c <= ic_next_in (w_c w') /\ 0 <= ic_avail_in (w_c w')
  /\ ic_next_in (w_c w') + ic_avail_in (w_c w') = ic_next_in c + ic_avail_in c
  /\ 0 <= is_bits (w_s w') < 8 /\ 0 <= is_hold (w_s w') < 2 ^ is_bits (w_s w')
  /\ ic_next_out c <= ic_next_out (w_c w') /\ 0 <= ic_avail_out (w_c w')
  /\ ic_next_out (w_c w') + ic_avail_out (w_c w') = ic_next_out c + ic_avail_out c
  /\ is_wsize (w_s w') = is_wsize s /\ is_wnext (w_s w') = is_wnext s /\ is_sane (w_s w') = is_sane s
  /\ is_whave (w_s w') = is_whave s
  /\ (is_mode (w_s w') = is_mode s \/ is_mode (w_s w') = BAD \/ is_mode (w_s w') = TYPE).
Proof.
  intros s c r Hai Hao Hni Hno Hout Hno32 Hwh Hwn Hws Hsn Hbt Hhd Hin Hlb Hdb [extL TL] [extD TD]. cbv zeta.
  pose proof (zmask_ones (is_lenbits s) ltac:(lia)) as Zl. rewrite Z.min_l in Zl by lia.
  pose proof (zmask_ones (is_distbits s) ltac:(lia)) as Zd. rewrite Z.min_l in Zd by lia.
  dst s. rename f_hold into sh. rename f_bits into sb.
  destruct c as [c_in c_ni c_ai c_ob c_no c_ao c_ti c_to c_ad c_dt c_msg].
  destruct r as [r_nx r_hv r_pt r_lf r_hd r_bt r_in r_out r_ret].
  cbn [ic_input ic_next_in ic_avail_in ic_next_out ic_avail_out ir_out is_whave is_wsize is_wnext is_sane is_bits
       is_hold is_lenbits is_distbits is_lencode is_distcode] in *.
  unfold inflate_fast_bk. wred.
  match goal with |- context [iterZ ?N ?st ?d ?a] =>
    let BL := fresh "BL" in
    assert (BL : FB (fst (iterZ N st d a)) /\ c_no <= f_out (fst (iterZ N st d a)) <= c_no + c_ao
                 /\ c_ni <= f_in (fst (iterZ N st d a)) <= c_ni + c_ai
                 /\ 8 * f_in (fst (iterZ N st d a)) - InflateFast.f_bits (fst (iterZ N st d a)) >= 8 * c_ni - sb + 1
                 /\ match snd (iterZ N st d a) with None => True | Some (md, _) => md = BAD \/ md = TYPE end)
      by (eapply (bk_loop2 _ _ (c_ni + c_ai) (c_no + c_ao));
          cbn; first [ exact TL | exact TD | exact Zl | exact Zd | exact Hsn | exact Hhd
                     | (intros i Hi; apply Hin; lia) | (rewrite ?Hout, ?wrap32_id by lia; lia) ]);
    destruct (iterZ N st d a) as [f mm] end.
  cbn [fst snd] in BL. destruct f as [fi fo fh fb fl fd fop ffr fob]. unfold FB in BL. cbn in BL.
  destruct BL as ((Hb1 & Hh1) & Ho1 & Hi1 & Hc1 & Hm1).
  assert (Elen : Z.shiftr fb 3 = fb / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (Elen8 : Z.shiftl (fb / 8) 3 = fb / 8 * 8) by (rewrite Z.shiftl_mul_pow2 by lia; reflexivity).
  assert (D8 : 0 <= fb - fb / 8 * 8 < 8) by (pose proof (Z.mod_pos_bound fb 8 ltac:(lia)); rewrite Z.mod_eq in *; lia).
  assert (Elast : wrap32 (c_ai - 5) = c_ai - 5) by (apply wrap32_id; lia).
  assert (Eend : wrap32 (c_ao - 257) = c_ao - 257) by (apply wrap32_id; lia).
  assert (Q8 : 0 <= fb / 8 <= 7 /\ 8 * (fb / 8) <= fb < 8 * (fb / 8) + 8).
  { pose proof (Z.mul_div_le fb 8 ltac:(lia)). pose proof (Z.mod_pos_bound fb 8 ltac:(lia)).
    pose proof (Z.div_pos fb 8 ltac:(lia) ltac:(lia)). rewrite Z.mod_eq in * by lia.
    assert (fb / 8 < 8) by (apply Z.div_lt_upper_bound; lia). lia. }
  assert (Gin : c_ni <= fi - fb / 8) by lia.
  destruct mm as [[md [msg|]]|]; wred; cbn;
    rewrite ?Elen, ?Elen8, ?Elast, ?Eend, ?avail_if; rewrite ?(wrap32_id (fb - fb / 8 * 8)) by lia;
    rewrite ?(wrap32_id (5 + (c_ni + (c_ai - 5)) - (fi - fb / 8))) by lia;
    rewrite ?(wrap32_id (257 + (c_no + (c_ao - 257)) - fo)) by lia;
    rewrite ?land_zmask_mod by lia.
  all: split; [reflexivity|]; split; [reflexivity|].
  all: split; [lia|]; split; [lia|]; split; [lia|]; split; [lia|]; split; [lia|].
  all: split; [apply Z.mod_pos_bound; apply Z.pow_pos_nonneg; lia|].
  all: split; [lia|]; split; [lia|]; split; [lia|].
  all: split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|].
  - right. exact Hm1.
  - right. exact Hm1.
  - left. reflexivity.
Qed.
