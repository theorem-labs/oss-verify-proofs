(* SPDX-License-Identifier: MIT *)
(** * GzDA.E_St: the output-budget arm for deflate_stored (mode 0)

    [stored_E]: deflate_stored does not raise [E_Pot.EG], except by 5 when it ends the stream, and at Z_NO_FLUSH it
    returns need_more.  On the kit's [RefDeflSafeL0.SI] (no lookahead, no symbols, nothing pending between steps),
    [EG] is [olen + bits + 6 * (strstart - block_start) + Rres - 12 * next_in] ([EG_SI]).  A direct-copy trip
    ([est_trip]) adds its header (at most 5 net of the bits), copies [l] window bytes (-5 each: +1 out, -6 window)
    and [n] input bytes (-11 each: +1 out, -12 in); a trip of no bytes only happens as the last block of a
    Z_FINISH.  Moving input into the window costs -6 a byte ([est_fillw]); the final block ([est_final]) is as a
    trip from the window. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface DeflateState Trees DeflateLz DeflateBlk Deflate
  DeflateSafe FillWinModel FlushBlockModel TrSmallModel SendModel RefDeflateRel RefDeflFastM RefDeflSafeI1 RefDeflSafeI2
  RefDeflSafeI4 RefDeflSafeS RefDeflStored2 RefDeflStored4 RefDeflStored5 RefDeflStored6 RefDeflStored7 RefDeflSafeL0
  DeflateOverlay BoundArith BoundTfb BoundMc BoundFw.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDA Require Import E_Pot E_Fb.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** the fields [EG] reads that a stored block leaves alone *)
Definition SWK (s : deflate_state) :=
  (ds_status s, ds_wrap s, ds_strstart s, ds_lookahead s, ds_match_available s, ds_sym_next s).

Lemma keeps_SWK : keeps SWK true false.
Proof.
  constructor; intros; try discriminate;
    try match goal with tt : tree_id |- _ => destruct tt end; match goal with ss : deflate_state |- _ => destruct ss; reflexivity end.
Qed.

Lemma wupd_SW : forall t u, ds_status (st_wupd t u) = ds_status t /\ ds_wrap (st_wupd t u) = ds_wrap t.
Proof.
  intros t u. unfold st_wupd. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; dsred; split; reflexivity.
Qed.

Lemma fillw_SW : forall t n, ds_status (st_fillw t n) = ds_status t /\ ds_wrap (st_fillw t n) = ds_wrap t.
Proof.
  intros t n. unfold st_fillw. destruct (negb (n =? 0)); [| split; reflexivity].
  pose proof (CF4_read_buf t (RB_window (ds_strstart t)) n) as C.
  destruct (read_buf t (RB_window (ds_strstart t)) n) as [s' k]. cbn [fst] in C. unfold CF4 in C.
  injection C as _ _ Ew Es. cbv beta iota zeta. dsred. split; assumption.
Qed.

Lemma est_hw : forall t, EG (hw_st t) = EG t.
Proof. intros t. unfold hw_st. destruct (_ <? _); reflexivity. Qed.

Lemma est_slide3 : forall t h, EG (fst (st_slide3 t h)) = EG t.
Proof.
  intros t h. unfold st_slide3. destruct (_ && _); [| reflexivity]. cbv zeta. cbn [fst].
  repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    unfold EG, ebud, Rres, Mloc, olen, nsym; dsred; lia.
Qed.

Section ESt.
  Variables (c0 : cstrm) (s0 : deflate_state) (flush : Z).
  Hypothesis HC0 : C0OK' c0.
  Let HC0w : C0OK c0 := c0'_ok _ HC0.
  Local Notation SI := (RefDeflSafeL0.SI c0 s0).

  Lemma EG_SI : forall s, SI s ->
    EG s = olen s + cdiv8 (ds_bi_valid s) + 6 * (ds_strstart s - ds_block_start s) + Rres s - 12 * cs_next_in (ds_strm s).
  Proof.
    intros s HS. pose proof (SI_facts c0 s0 HC0 s HS) as (D & X & _ & _ & _ & _ & Hl0 & _ & Hsn & _).
    pose proof HS as (_ & _ & Hm & _ & _ & Hp). pose proof (dx_notslow _ X ltac:(rewrite Hm; lia)) as Hma.
    unfold EG, ebud, Mloc, nsym. rewrite Hp, Hl0, Hsn, Hma. change (0 / 3) with 0. lia.
  Qed.

  Lemma est_emit : forall t, SI t -> sb_hdr t <= cs_avail_out (ds_strm t) -> EG (st_emit1 t flush) <= EG t + 5.
  Proof.
    intros t HS Hh. pose proof (SI_facts c0 s0 HC0 t HS) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hbv & _).
    pose proof (emit_stage c0 s0 flush HC0 t HS Hh) as ES. cbv zeta in ES. destruct ES as (HS4 & SF4 & LZ4 & Ebs4 & _).
    pose proof (emit1_facts t flush (SI_st_entry c0 s0 HC0 t HS) Hh) as E. cbv zeta in E.
    destruct E as (_ & I4 & _ & _ & BV4 & _ & _ & _ & OL4 & _).
    pose proof (SF_fields _ _ SF4) as (_ & _ & (Ewr & Est & _) & _).
    pose proof (LZS_fields _ _ LZ4) as (_ & Estr & _).
    destruct I4 as (_ & Enin & _).
    rewrite (EG_SI _ HS4), (EG_SI _ HS). unfold Rres, olen in *. rewrite BV4, Ewr, Est, Estr, Ebs4, Enin, OL4.
    pose proof (sb_hdr_eq t ltac:(lia)) as [Eh _]. rewrite Eh. change (2 ^ 3) with 8. unfold cdiv8.
    Z.to_euclidean_division_equations. lia.
  Qed.

  Lemma est_lcopy : forall t l, SI t -> 0 <= l -> ds_block_start t + l <= ds_strstart t -> l <= cs_avail_out (ds_strm t) ->
    EG (st_lcopy t l) = EG t - 5 * l.
  Proof.
    intros t l HS Hl Hbl Hla.
    pose proof (lcopy_stage c0 s0 HC0 t l HS Hl Hbl Hla) as C. cbv zeta in C. destruct C as (HS' & _).
    pose proof (lcopy_facts t l Hl) as F. cbv zeta in F.
    destruct F as (I & _ & _ & BV & _ & _ & _ & OL & BS & _ & _ & _ & _ & SS & _ & _ & _ & _ & WR & _).
    destruct I as (_ & Enin & _).
    assert (Est : ds_status (st_lcopy t l) = ds_status t) by reflexivity.
    rewrite (EG_SI _ HS'), (EG_SI _ HS). unfold Rres, olen in *. rewrite BV, OL, BS, SS, WR, Est, Enin. lia.
  Qed.

  Lemma est_rdo : forall t n, SI t -> 0 < n <= cs_avail_in (ds_strm t) -> n <= cs_avail_out (ds_strm t) ->
    EG (st_rdo t n) = EG t - 11 * n.
  Proof.
    intros t n HS Hn Hna.
    pose proof (rdo_stage c0 s0 HC0 t n HS Hn Hna) as R. cbv zeta in R. destruct R as (HS' & SF' & LZ' & Ebs' & _ & _ & Enin' & _).
    pose proof (rdo_facts t n Hn) as F. cbv zeta in F. destruct F as (_ & _ & _ & BV & _ & _ & _ & _ & _ & _ & _ & OL & _).
    pose proof (SF_fields _ _ SF') as (_ & _ & (Ewr & Est & _) & _).
    pose proof (LZS_fields _ _ LZ') as (_ & Estr & _).
    rewrite (EG_SI _ HS'), (EG_SI _ HS). unfold Rres, olen in *. rewrite BV, OL, Est, Ewr, Estr, Ebs', Enin'. lia.
  Qed.

  (** a direct-copy trip: its header, then [sb_len] bytes from the window and the input *)
  Lemma est_trip : forall t mb, SI t -> sb_broke t flush mb = false -> EG (st_trip t flush) <= EG t + 5 - 5 * sb_len t.
  Proof.
    intros t mb HS Hb.
    pose proof (SI_facts c0 s0 HC0 t HS) as (D & X & V & Sw & Sl & Epbs & Hl0 & Hbs & Hsn & Hmt & Hstr & Ewsz & Hwr & Hpo & Hbv & Hbb & Hao & Hai & _).
    unfold sb_broke in Hb. apply Bool.orb_false_iff in Hb. destruct Hb as [Hb _]. apply Z.ltb_ge in Hb.
    pose proof (sb_len_range t ltac:(lia) Hb) as (Rl1 & Rl2 & Rl3).
    pose proof (sb_len1_eq t ltac:(lia)) as (_ & _ & Rl4).
    assert (Eleft : sb_left t = ds_strstart t - ds_block_start t) by (unfold sb_left; apply wrap32_id; lia).
    rewrite Eleft in Rl4.
    unfold st_trip.
    pose proof (emit_stage c0 s0 flush HC0 t HS Hb) as E. cbv zeta in E. destruct E as (HS3 & _ & ELZ3 & Ebs3 & Eao3 & Eai3 & _).
    pose proof (LZS_fields _ _ ELZ3) as (_ & Estr3 & _).
    pose proof (est_emit t HS Hb) as EE.
    set (t3 := st_emit1 t flush) in *. clearbody t3.
    unfold st_copy. rewrite Eleft.
    destruct (Z.eqb_spec (ds_strstart t - ds_block_start t) 0) as [L0|L0]; cbn [negb fst snd].
    - destruct (Z.eq_dec (sb_len t) 0) as [N0|N0].
      + rewrite N0, st_rdo_0'. lia.
      + rewrite (est_rdo t3 (sb_len t) HS3 ltac:(rewrite Eai3; lia) ltac:(rewrite Eao3; lia)). lia.
    - set (l := lc_len (ds_strstart t - ds_block_start t) (sb_len t)).
      assert (El : 0 <= l <= sb_len t /\ l <= ds_strstart t - ds_block_start t
                   /\ (sb_len t - l <> 0 -> l = ds_strstart t - ds_block_start t))
        by (subst l; unfold lc_len; destruct (Z.ltb_spec (sb_len t) (ds_strstart t - ds_block_start t)); lia).
      pose proof (lcopy_stage c0 s0 HC0 t3 l HS3 ltac:(lia) ltac:(rewrite Ebs3, Estr3; lia) ltac:(rewrite Eao3; lia)) as C.
      cbv zeta in C. destruct C as (HS4 & _ & _ & _ & Eao4 & Eai4 & _).
      pose proof (est_lcopy t3 l HS3 ltac:(lia) ltac:(rewrite Ebs3, Estr3; lia) ltac:(rewrite Eao3; lia)) as EL.
      set (t4 := st_lcopy t3 l) in *. clearbody t4.
      destruct (Z.eq_dec (sb_len t - l) 0) as [N0|N0].
      + rewrite N0, st_rdo_0'. lia.
      + rewrite (est_rdo t4 (sb_len t - l) HS4 ltac:(rewrite Eai4, Eai3; lia) ltac:(rewrite Eao4, Eao3; lia)). lia.
  Qed.

  (** a trip that does not end the stream copies at least one byte *)
  Lemma trip_len1 : forall t mb, 1 <= mb -> sb_broke t flush mb = false -> sb_lastv t flush = 0 -> 0 <= sb_len t ->
    1 <= sb_len t.
  Proof.
    intros t mb Hmb Hb El Hl0.
    unfold sb_broke in Hb. apply Bool.orb_false_iff in Hb. destruct Hb as [_ Hb2].
    destruct (Z.eqb_spec (sb_len t) 0) as [Z0|Z0]; [exfalso | lia].
    unfold sb_lastv in El. unfold sb_brk in Hb2. rewrite Z0 in El, Hb2.
    replace (0 <? mb) with true in Hb2 by (symmetry; apply Z.ltb_lt; lia). cbn [andb] in Hb2.
    destruct (Z.eqb_spec flush Z_FINISH) as [F|F].
    - rewrite F in Hb2. destruct (0 =? wrap32 (sb_left t + cs_avail_in (ds_strm t))); cbn in El, Hb2; discriminate.
    - cbn in Hb2. discriminate Hb2.
  Qed.

  Lemma est_loop : forall fuel t mb, SI t -> 1 <= mb ->
    EG (fst (deflate_stored_loop fuel t flush mb)) <= EG t + (if snd (deflate_stored_loop fuel t flush mb) =? 0 then 0 else 5)
    /\ (snd (deflate_stored_loop fuel t flush mb) <> 0 -> flush = Z_FINISH).
  Proof.
    induction fuel as [|f IH]; intros t mb HS Hmb.
    - cbn [deflate_stored_loop fst snd Z.eqb]. split; [lia | intros H; exfalso; exact (H eq_refl)].
    - rewrite sloop_S'. destruct (sb_broke t flush mb) eqn:Hb.
      + cbn [fst snd Z.eqb]. split; [lia | intros H; exfalso; exact (H eq_refl)].
      + pose proof (trip_stage c0 s0 flush HC0 t mb HS Hb) as T. cbv zeta in T. destruct T as [HS1 _].
        pose proof (est_trip t mb HS Hb) as ET.
        pose proof (SI_facts c0 s0 HC0 t HS) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hai & _).
        assert (Hlen0 : 0 <= sb_len t).
        { unfold sb_broke in Hb. apply Bool.orb_false_iff in Hb. destruct Hb as [Hb _]. apply Z.ltb_ge in Hb.
          pose proof (sb_len_range t ltac:(lia) Hb) as (Rl1 & _). lia. }
        destruct (Z.eqb_spec (sb_lastv t flush) 0) as [El|El].
        * pose proof (trip_len1 t mb Hmb Hb El Hlen0) as L1.
          destruct (IH _ mb HS1 Hmb) as [A B]. split; [lia | exact B].
        * cbn [fst snd]. replace (sb_lastv t flush =? 0) with false by (symmetry; apply Z.eqb_neq; exact El).
          change (if false then 0 else 5) with 5.
          split; [lia|]. intros _.
          destruct (Z.eq_dec flush Z_FINISH) as [F|F]; [exact F | exfalso; exact (El (sb_lastv_nf t flush F))].
  Qed.

  Lemma est_wupd : forall t used, SI t -> 0 <= used <= cs_next_in (ds_strm t) -> EG (st_wupd t used) <= EG t.
  Proof.
    intros t used HS Hu.
    destruct (Z.eq_dec used 0) as [U0|U0]; [rewrite U0, st_wupd_0; lia|].
    pose proof (SI_facts c0 s0 HC0 t HS) as (_ & _ & _ & Sw & _ & _ & _ & Hbs & _).
    pose proof (wupd_stage c0 s0 HC0 t used HS Hu) as W. cbv zeta in W. destruct W as (HS' & Estrm & Hbs').
    pose proof (SI_st_entry c0 s0 HC0 t HS) as [HV _ _ _ _ _].
    pose proof (wupd_so_inv t used HV ltac:(lia) Hu) as (_ & BS & _).
    destruct BS as (_ & _ & BV & _). destruct (wupd_SW t used) as [Est Ewr].
    rewrite (EG_SI _ HS'), (EG_SI _ HS). unfold Rres, olen. rewrite Estrm, BV, Est, Ewr, (Hbs' U0). lia.
  Qed.

  Lemma est_fillw : forall t n, SI t -> 0 <= n <= cs_avail_in (ds_strm t) -> n <= 2 * ds_w_size t - ds_strstart t ->
    EG (st_fillw t n) <= EG t.
  Proof.
    intros t n HS Hn Hroom.
    pose proof (fillw_stage c0 s0 HC0 t n HS Hn Hroom) as F. cbv zeta in F.
    destruct F as (HS' & Estr' & Ebs' & _ & Eai' & Eao' & Ebv' & _).
    pose proof (SI_facts c0 s0 HC0 t HS) as (_ & _ & V & _).
    pose proof (SI_facts c0 s0 HC0 _ HS') as (_ & _ & V' & _).
    pose proof (sv_out _ _ V) as O. pose proof (sv_out _ _ V') as O'. pose proof (sv_inlen _ _ V) as I. pose proof (sv_inlen _ _ V') as I'.
    destruct (fillw_SW t n) as [Est Ewr].
    rewrite (EG_SI _ HS'), (EG_SI _ HS). unfold Rres, olen. unfold zlen in O, O'.
    rewrite Estr', Ebs', Ebv', Est, Ewr. lia.
  Qed.

  Lemma est_final : forall t, SI t ->
    EG (fst (st_final t flush)) <= EG t + (if efin (snd (st_final t flush)) then 5 else 0)
    /\ (flush = Z_NO_FLUSH -> snd (st_final t flush) = need_more).
  Proof.
    intros t HS.
    pose proof (SI_facts c0 s0 HC0 t HS) as (D & X & V & Sw & Sl & Epbs & Hl0 & Hbs & Hsn & Hmt & Hstr & Ewsz & Hwr & Hpo & Hbv & Hbb & Hao & Hai & _).
    pose proof HS as (_ & _ & _ & _ & _ & Hp).
    rewrite st_final_eq. destruct (fin_cond t flush) eqn:Ec; cbn [fst snd].
    2:{ cbn [efin block_state_eqb orb]. split; [lia | intros _; reflexivity]. }
    assert (Elast : flush = Z_NO_FLUSH -> fin_last t flush = 0).
    { intros F. unfold fin_last. rewrite F. reflexivity. }
    split; [| intros F; rewrite (Elast F); reflexivity].
    pose proof (sb_hdr_eq t ltac:(lia)) as [Eh Hh].
    assert (Hth : 1 <= t_have t <= 65535).
    { unfold t_have, MIN, MAX_STORED. change (Z.shiftr (ds_bi_valid t + 42) 3) with (sb_hdr t). rewrite Eh, Epbs.
      destruct (Z.ltb_spec 65535 (ds_lit_bufsize t * 4 - (ds_bi_valid t + 42) / 2 ^ 3)); lia. }
    assert (Eleft : wrap32 (ds_strstart t - ds_block_start t) = ds_strstart t - ds_block_start t) by (apply wrap32_id; lia).
    assert (Hlen : fin_len t = Z.min (ds_strstart t - ds_block_start t) (t_have t)).
    { unfold fin_len, MIN. rewrite Eleft. destruct (Z.ltb_spec (t_have t) (ds_strstart t - ds_block_start t)); lia. }
    unfold st_femit.
    pose proof (tsb_facts t (Some (ds_block_start t)) (fin_len t) (fin_last t flush) ltac:(lia) Hbb) as T. cbv zeta in T.
    destruct T as (F1 & F2 & _ & _ & F5 & _ & F7).
    pose proof (k_tr_stored_block SWK true false keeps_SWK eq_refl t (Some (ds_block_start t)) (fin_len t) (fin_last t flush)) as K.
    set (s1 := tr_stored_block t (Some (ds_block_start t)) (fin_len t) (fin_last t flush)) in *. clearbody s1.
    unfold SWK in K. injection K as Est Ewr Estr Elook Ema Esn.
    set (s2 := set_block_start s1 (ds_block_start s1 + fin_len t)).
    assert (P2 : ds_pending s2 = sb_hdr t + fin_len t) by (subst s2; dsred; rewrite F1, Hp; lia).
    assert (B2 : ds_bi_valid s2 = 0) by (subst s2; dsred; exact F2).
    assert (TB : tr_flush_bits s2 = s2) by (apply tr_flush_bits_0; exact B2).
    rewrite (EG_flush_pending s2 ltac:(lia) ltac:(rewrite TB, P2; lia)
               ltac:(rewrite TB; subst s2; dsred; rewrite F5; lia)).
    assert (E2 : EG s2 = EG t + sb_hdr t - cdiv8 (ds_bi_valid t) - 5 * fin_len t).
    { rewrite (EG_SI _ HS). unfold EG, ebud, Rres, Mloc, olen, nsym. rewrite P2, B2.
      subst s2. dsred. rewrite F5, F7, Est, Ewr, Estr, Elook, Ema, Esn, Hl0, Hsn.
      pose proof (dx_notslow _ X ltac:(pose proof HS as (_ & _ & Hm & _); rewrite Hm; lia)) as Hma. rewrite Hma.
      change (0 / 3) with 0. unfold cdiv8. change ((0 + 7) / 8) with 0. lia. }
    rewrite E2.
    assert (Hb5 : sb_hdr t - cdiv8 (ds_bi_valid t) <= 5).
    { rewrite Eh. change (2 ^ 3) with 8. unfold cdiv8. Z.to_euclidean_division_equations. lia. }
    destruct (Z.eq_dec (fin_len t) 0) as [L0|L0].
    - assert (Lf : fin_last t flush = 1).
      { assert (Lz : ds_strstart t - ds_block_start t = 0) by lia.
        unfold fin_cond in Ec. cbv zeta in Ec. rewrite Eleft, Lz in Ec.
        assert (Cm : (t_mb t <=? 0) = false).
        { apply Z.leb_gt. unfold t_mb, MIN. destruct (Z.ltb_spec (ds_w_size t) (t_have t)); lia. }
        rewrite Cm in Ec. change (0 =? 0) with true in Ec. cbn [orb negb] in Ec.
        apply andb_prop in Ec as [Ec Hle]. apply andb_prop in Ec as [Ec Hai0]. apply andb_prop in Ec as [Ef _].
        unfold fin_last. rewrite Ef, Hai0, L0, Eleft, Lz. reflexivity. }
      rewrite Lf. cbn [negb Z.eqb efin block_state_eqb orb]. lia.
    - destruct (negb (fin_last t flush =? 0)); cbn [efin block_state_eqb orb]; lia.
  Qed.
End ESt.

(** E's arm for stored *)
Theorem stored_E : forall c0 s fl, BFPRE c0 s fl -> dmode s = 0 ->
  EG (fst (deflate_stored s fl)) <= EG s + (if efin (snd (deflate_stored s fl)) then 5 else 0)
  /\ (fl = Z_NO_FLUSH -> snd (deflate_stored s fl) = need_more).
Proof.
  intros c0 s fl (HC0 & HDC & Hp & Hst & _) Hm.
  assert (HS : RefDeflSafeL0.SI c0 s s).
  { split; [exact HDC|]. split; [reflexivity|]. split; [exact Hm|]. split; [exact Hst|]. split; [apply OUTLE_refl | exact Hp]. }
  pose proof (SI_facts c0 s HC0 s HS) as (D & X & V & Sw & Sl & Epbs & Hl0 & Hbs & Hsn & Hmt & Hstr & Ewsz & Hwr & Hpo & Hbv & Hbb & Hao & Hai & _).
  rewrite deflate_stored_eq. cbv zeta.
  set (mb := wrap32 (MIN (ds_pending_buf_size s - 5) (ds_w_size s))).
  assert (Hmb : 1 <= mb).
  { subst mb. unfold MIN. rewrite Epbs.
    destruct (Z.ltb_spec (ds_w_size s) (ds_lit_bufsize s * 4 - 5)); rewrite wrap32_id by lia; lia. }
  set (fuel := Z.to_nat (cs_avail_out (ds_strm s) + 1)).
  destruct (est_loop c0 s fl HC0 fuel s mb HS Hmb) as [LE LF].
  destruct (loop_stage c0 s fl HC0 fuel s mb HS) as [HSL HaiL].
  set (sL := fst (deflate_stored_loop fuel s fl mb)) in *.
  set (last := snd (deflate_stored_loop fuel s fl mb)) in *.
  clearbody sL last.
  pose proof (SI_facts c0 s HC0 sL HSL) as (_ & _ & VL & _).
  pose proof (sv_inlen _ _ V) as Il. pose proof (sv_inlen _ _ VL) as IlL. pose proof (sv_nin _ _ V) as Ni.
  pose proof (sv_ain _ _ VL) as AiL.
  assert (Eused : wrap32 (cs_avail_in (ds_strm s) - cs_avail_in (ds_strm sL)) = cs_avail_in (ds_strm s) - cs_avail_in (ds_strm sL))
    by (apply wrap32_id; lia).
  rewrite Eused.
  set (u := cs_avail_in (ds_strm s) - cs_avail_in (ds_strm sL)).
  pose proof (est_wupd c0 s HC0 sL u HSL ltac:(subst u; lia)) as EW.
  pose proof (wupd_stage c0 s HC0 sL u HSL ltac:(subst u; lia)) as W. cbv zeta in W. destruct W as (HSW & _ & _).
  pose proof (hw_stage c0 s HC0 (st_wupd sL u) HSW) as (HS2 & _).
  rewrite <- (est_hw (st_wupd sL u)) in EW.
  set (s2 := hw_st (st_wupd sL u)) in *. clearbody s2.
  destruct (Z.eqb_spec last 0) as [El|El]; cbn [negb].
  2:{ cbn [fst snd efin block_state_eqb orb].
      try change (if false then 0 else 5) with 5 in LE.
      split; [lia | intros F; exfalso; pose proof (LF El) as F'; rewrite F in F'; discriminate F']. }
  try change (if true then 0 else 5) with 0 in LE.
  destruct (negb (fl =? Z_NO_FLUSH) && negb (fl =? Z_FINISH) && (cs_avail_in (ds_strm s2) =? 0)
            && (ds_strstart s2 =? ds_block_start s2)) eqn:Ebd.
  { cbn [fst snd efin block_state_eqb orb]. split; [lia|].
    intros F. rewrite F in Ebd. cbn in Ebd. discriminate Ebd. }
  pose proof (SI_facts c0 s HC0 s2 HS2) as (_ & _ & _ & Sw2 & _ & _ & _ & Hbs2 & _ & _ & Hstr2 & Ewsz2 & _).
  assert (Ehave : wrap32 (ds_window_size s2 - ds_strstart s2) = 2 * ds_w_size s2 - ds_strstart s2)
    by (rewrite Ewsz2; apply wrap32_id; lia).
  rewrite Ehave.
  pose proof (slide3_stage c0 s HC0 s2 _ HS2 eq_refl) as SL3. cbv zeta in SL3. destruct SL3 as (HS3 & _ & Ehave3 & Ews3).
  pose proof (est_slide3 s2 (2 * ds_w_size s2 - ds_strstart s2)) as E3.
  destruct (st_slide3 s2 (2 * ds_w_size s2 - ds_strstart s2)) as [s3 have]. cbn [fst snd] in HS3, Ehave3, Ews3, E3 |- *.
  pose proof (SI_facts c0 s HC0 s3 HS3) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hstr3 & _ & _ & _ & _ & _ & _ & Hai3 & _).
  assert (Hfm : 0 <= fmin have (cs_avail_in (ds_strm s3)) <= cs_avail_in (ds_strm s3)
                /\ fmin have (cs_avail_in (ds_strm s3)) <= 2 * ds_w_size s3 - ds_strstart s3).
  { unfold fmin. rewrite Ehave3, Ews3.
    destruct (Z.ltb_spec (cs_avail_in (ds_strm s3)) (2 * ds_w_size s2 - ds_strstart s3)); lia. }
  pose proof (est_fillw c0 s HC0 s3 _ HS3 (proj1 Hfm) (proj2 Hfm)) as EF.
  pose proof (fillw_stage c0 s HC0 s3 _ HS3 (proj1 Hfm) (proj2 Hfm)) as FW. cbv zeta in FW. destruct FW as (HS4 & _).
  pose proof (hw_stage c0 s HC0 _ HS4) as (HS5 & _).
  rewrite <- (est_hw (st_fillw s3 (fmin have (cs_avail_in (ds_strm s3))))) in EF.
  destruct (est_final c0 s fl HC0 _ HS5) as [EN NN].
  split; [lia | exact NN].
Qed.
