(* SPDX-License-Identifier: MIT *)
(** * GzDA.E_Ls: the output-budget arm for deflate_slow (mode 4)

    [slow_E]: deflate_slow does not raise [E_Pot.EG], except by 5 when it ends the stream, and at Z_NO_FLUSH it
    returns need_more.  On the kit's [RefDeflSafeL5.STI], each body step's decision ([st_decide]):
    - a match ([st_sdist], [prev_length - 1 >= 2] bytes): +6 for the symbol, 6 per byte into the block, 12 per byte
      out of the lookahead, and the pending literal's 6 released;
    - a pending literal ([st_slit]): +6 for the symbol, a full buffer's flush ([E_Fb.EG_fboW]), then one byte from
      the lookahead into the block (-6);
    - a new pending literal ([st_avail]): +6 for match_available, +6 into the block, -12 out of the lookahead.
    The tail tallies a pending literal (+6) and clears match_available (-6), then [deflate_tail]. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface DeflateState Trees DeflateLz DeflateBlk Deflate
  DeflateSafe DeflateOverlay FillWinModel FlushBlockModel RefDeflateRel RefDeflSafeG RefDeflSafeF RefDeflSafeI1
  RefDeflSafeI2 RefDeflSafeI4 RefDeflSafeI6 RefDeflSafeFB RefDeflSafeL2 RefDeflSafeLF RefDeflFastM RefDeflFast6
  RefDeflSlow2 RefDeflSlow6 RefDeflSafeL5 BoundArith BoundTfb BoundMc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDA Require Import E_Pot E_Fb E_Lf.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma EG_tallyf : forall a b, TALLYF a b -> EG b = EG a + 6.
Proof.
  intros a b (T & Estr & Elook & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & N & _).
  pose proof (TF_fields _ _ T) as (_ & (_ & _ & _ & Ema & _) & (Ebs & Ewr & Est & _) & _ & (Estrm & Epd & _ & Ebv & _) & _).
  unfold EG, ebud, Rres, Mloc, olen. rewrite Estrm, Epd, Ebv, Ema, Ebs, Ewr, Est, Estr, Elook. lia.
Qed.

Lemma EG_adv1 : forall x, EG (set_lookahead (set_strstart x (ds_strstart x + 1)) (ds_lookahead x - 1)) = EG x - 6.
Proof. intros x. unfold EG, ebud, Rres, Mloc, olen, nsym. dsred. lia. Qed.

Lemma EG_avail : forall x, ds_match_available x = 0 -> EG (fst (st_avail x)) = EG x.
Proof. intros x H. unfold st_avail. cbn [fst]. unfold EG, ebud, Rres, Mloc, olen, nsym. dsred. lia. Qed.

Lemma EG_clear_ma : forall x, EG (set_match_available x 0) = EG x - 6 * ds_match_available x.
Proof. intros x. unfold EG, ebud, Rres, Mloc, olen, nsym. dsred. lia. Qed.

Lemma decide_nobreak : forall x, snd (st_decide x) <> LBreak.
Proof.
  intros x. unfold st_decide. destruct (dist_cond x); [apply bflush_nobreak|].
  destruct (negb _).
  - unfold st_slit. destruct (tr_tally_lit _ _) as [s1 b]. cbn [snd]. destruct (_ =? 0); discriminate.
  - unfold st_avail. cbn [snd]. discriminate.
Qed.

(** the tail after [tail_st], from the kit's [TAILOK] facts *)
Lemma EG_tail_slow : forall c0 u fl, C0OK c0 -> dwf u -> SV c0 u -> DXX u -> BND u ->
  (forall last, 0 <= last <= 1 -> fb_entry u last) -> (ds_sym_next u = 0 -> DX u) ->
  ds_status u <> FINISH_STATE -> dmode u <> 0 -> 0 <= ds_strstart u ->
  EG (fst (deflate_tail (tail_st u) fl)) <= EG u + (if efin (snd (deflate_tail (tail_st u) fl)) then 5 else 0).
Proof.
  intros c0 u fl HC D V XX B FE XD Hst Hm Hss.
  pose proof (dwf_sizes u D) as (Sw & _).
  assert (Hv : 0 <= (if ds_strstart u <? MIN_MATCH - 1 then ds_strstart u else MIN_MATCH - 1) <= ds_strstart u
               /\ (if ds_strstart u <? MIN_MATCH - 1 then ds_strstart u else MIN_MATCH - 1) <= ds_w_size u)
    by (destruct (Z.ltb_spec (ds_strstart u) (MIN_MATCH - 1)); unfold MIN_MATCH in *; lia).
  destruct (tail_insert_facts u _ (proj1 Hv) (proj2 Hv) D XX B FE XD) as (Dst & XXst & Bst & FEst & _).
  change (set_insert u (if ds_strstart u <? MIN_MATCH - 1 then ds_strstart u else MIN_MATCH - 1)) with (tail_st u)
    in Dst, XXst, Bst, FEst.
  set (st := tail_st u) in *.
  assert (Vst : SV c0 st) by (apply (SV_strm c0 u st eq_refl V)).
  assert (EGst : EG st = EG u) by reflexivity.
  assert (FBO : forall last, 0 <= last <= 1 -> EG (flush_block_only st last) <= EG st + (if nsym st =? 0 then 5 else 0))
    by (intros last Hl; exact (EG_fboW c0 st last HC Dst Vst XXst (FEst last Hl) Hst Hm)).
  unfold deflate_tail.
  destruct (Z.eqb_spec fl Z_FINISH) as [F|F].
  - rewrite flush_block_eq'. specialize (FBO 1 ltac:(lia)).
    assert (K : (if nsym st =? 0 then 5 else 0) <= 5) by (destruct (_ =? 0); lia).
    revert FBO. generalize (flush_block_only st 1). intros sf FBO.
    destruct (cs_avail_out (ds_strm sf) =? 0); cbn [fst snd negb Z.eqb efin block_state_eqb orb]; lia.
  - destruct (Z.eqb_spec (ds_sym_next st) 0) as [N0|N0]; cbn [negb].
    + cbn [fst snd efin block_state_eqb orb]. lia.
    + rewrite flush_block_eq'. specialize (FBO 0 ltac:(lia)).
      assert (Nn : (nsym st =? 0) = false).
      { apply Z.eqb_neq. pose proof (fe_sn _ _ (FEst 0 ltac:(lia))) as Esn. intros N. apply N0. rewrite Esn, N. reflexivity. }
      replace (if nsym st =? 0 then 5 else 0) with 0 in FBO by (rewrite Nn; reflexivity).
      revert FBO. generalize (flush_block_only st 0). intros sf FBO.
      destruct (cs_avail_out (ds_strm sf) =? 0); cbn [fst snd negb Z.eqb efin block_state_eqb orb]; lia.
Qed.

Section ELs.
  Variables (c0 : cstrm) (s0 : deflate_state) (flush : Z).
  Hypothesis HC0 : C0OK' c0.
  Let HC0w : C0OK c0 := c0'_ok _ HC0.

  Lemma es_body_break : forall s, snd (st_sbody s flush) = LBreak -> flush <> Z_NO_FLUSH.
  Proof.
    intros s. unfold st_sbody. destruct (snd (st_fill s flush)) as [o|] eqn:Eo.
    - cbn [snd]. intros ->. exact (ef_fill_break s flush Eo).
    - unfold st_srest. intros H. exfalso. exact (decide_nobreak _ H).
  Qed.

  (** the decision, from the state after st_fill ([s1]), its hash ([s2]) and its lazy match ([s4]) *)
  Lemma es_decide : forall s1 s2 s4, STI c0 s0 s1 -> 1 <= ds_lookahead s1 -> SHREL s1 s2 -> SMREL s1 s2 s4 ->
    EG (fst (st_decide s4)) <= EG s1.
  Proof.
    intros s1 s2 s4 HF1 Hl1 HR MR.
    pose proof (STI_facts c0 s0 s1 HF1) as (_ & _ & _ & _ & _ & _ & Hma1 & _ & _ & Hn1 & _).
    pose proof MR as (T4 & Estr4 & Elook4 & Esn4 & _ & _ & _ & _ & _ & _ & _ & _ & Ema4 & _).
    pose proof (TS_fields _ _ T4) as (_ & _ & (Ebs4 & Ewr4 & Est4 & _) & _ & (Estrm4 & Epd4 & _ & Ebv4 & _) & _).
    assert (E4 : EG s4 = EG s1).
    { unfold EG, ebud, Rres, Mloc, olen, nsym. rewrite Estrm4, Epd4, Ebv4, Ema4, Ebs4, Ewr4, Est4, Estr4, Elook4, Esn4. lia. }
    unfold st_decide. destruct (dist_cond s4) eqn:Hdc.
    - pose proof (sdist_stage c0 s0 s1 s2 s4 HF1 Hl1 HR MR Hdc) as SD. cbv zeta in SD.
      destruct SD as (R & _ & Hml3 & Hmll & _).
      pose proof (sdist_send c0 s0 s1 _ HF1 R Hml3 Hmll) as SE.
      pose proof (send_facts c0 s0 HC0 s1 _ _ 1 HF1 SE) as SF.
      destruct SF as (D7 & V7 & _ & _ & Hm7 & Hst7 & _ & _ & _ & _ & N7 & _ & _ & _ & FE7 & XX7 & _).
      destruct R as (T7 & Estr7 & Elook7 & _ & Ema7 & _).
      pose proof (TS_fields _ _ T7) as (_ & _ & (Ebs7 & Ewr7 & Est7 & _) & _ & (Estrm7 & Epd7 & _ & Ebv7 & _) & _).
      rewrite fst_bflush. generalize (snd (st_sdist s4)). intros bf.
      set (s7 := fst (st_sdist s4)) in *. clearbody s7.
      assert (E7 : EG s7 <= EG s1).
      { unfold EG, ebud, Rres, Mloc, olen. rewrite Estrm7, Epd7, Ebv7, Ema7, Ebs7, Ewr7, Est7, Estr7, Elook7. lia. }
      destruct bf; [| exact E7].
      pose proof (EG_fboW c0 s7 0 HC0w D7 V7 XX7 FE7 Hst7 ltac:(rewrite Hm7; lia)) as B.
      replace (if nsym s7 =? 0 then 5 else 0) with 0 in B by (rewrite (proj2 (Z.eqb_neq (nsym s7) 0)) by lia; reflexivity).
      lia.
    - destruct (Z.eqb_spec (ds_match_available s4) 0) as [Hma0|Hma0]; cbn [negb].
      + rewrite (EG_avail s4 Hma0). lia.
      + assert (Hma4 : ds_match_available s4 = 1) by (rewrite Ema4 in Hma0 |- *; lia).
        pose proof (smid_facts c0 s0 HC0 s1 s2 s4 HF1 Hl1 HR MR Hdc Hma4) as SM. cbv zeta in SM.
        unfold st_slit.
        destruct (tr_tally_lit s4 (arr_get (ds_window s4) (ds_strstart s4 - 1))) as [s5 b]. cbn [fst snd] in SM |- *.
        destruct SM as (_ & D5 & V5 & XX5 & FE5 & _ & _ & Hst5 & Hm5 & Estrm5 & Estr5 & Elook5 & _ & SE & Hma5 & _ & _ & _ & N5 & _).
        destruct SE as (TS5 & _).
        pose proof (TS_fields _ _ TS5) as (_ & _ & (Ebs5' & Ewr5' & Est5' & _) & _ & (_ & Epd5' & _ & Ebv5' & _) & _).
        assert (Ebs5 : ds_block_start s5 = ds_block_start s1) by (rewrite <- Ebs5'; reflexivity).
        assert (Ewr5 : ds_wrap s5 = ds_wrap s1) by (rewrite <- Ewr5'; reflexivity).
        assert (Est5 : ds_status s5 = ds_status s1) by (rewrite <- Est5'; reflexivity).
        assert (Epd5 : ds_pending s5 = ds_pending s1) by (rewrite <- Epd5'; reflexivity).
        assert (Ebv5 : ds_bi_valid s5 = ds_bi_valid s1) by (rewrite <- Ebv5'; reflexivity).
        assert (E5 : EG s5 = EG s1 + 6).
        { unfold EG, ebud, Rres, Mloc, olen. rewrite Estrm5, Epd5, Ebv5, Hma5, Ebs5, Ewr5, Est5, Estr5, Elook5.
          rewrite Ema4 in Hma4. lia. }
        rewrite EG_adv1. destruct b; [| lia].
        pose proof (EG_fboW c0 s5 0 HC0w D5 V5 XX5 FE5 Hst5 ltac:(rewrite Hm5; lia)) as B.
        replace (if nsym s5 =? 0 then 5 else 0) with 0 in B by (rewrite (proj2 (Z.eqb_neq (nsym s5) 0)) by lia; reflexivity).
        lia.
  Qed.

  Lemma es_step : forall s, STI c0 s0 s -> EG (fst (st_sbody s flush)) <= EG s.
  Proof.
    intros s HF. pose proof (sfill_stage c0 s0 flush HC0 s HF) as FS. cbv zeta in FS.
    destruct FS as (HF1 & _ & _ & _ & _ & Ews1 & Hnone & _ & _ & Hss1 & _).
    pose proof (ef_fill s flush) as F1.
    unfold st_sbody. destruct (snd (st_fill s flush)) as [o|] eqn:Eo; cbn [fst].
    - lia.
    - pose proof (Hnone eq_refl) as Hl1.
      pose proof (shash_stage c0 s0 _ HF1 Hl1) as HS. cbv zeta in HS. destruct HS as [HR Hlm].
      rewrite <- Ews1 in Hss1.
      pose proof (slm_stage c0 s0 _ (fst (st_hash (fst (st_fill s flush)))) (snd (st_hash (fst (st_fill s flush))))
                    HF1 Hl1 Hss1 HR Hlm) as LM. cbv zeta in LM. destruct LM as [MR _].
      unfold st_srest. pose proof (es_decide _ _ _ HF1 Hl1 HR MR). lia.
  Qed.

  Lemma es_loop : forall fuel s, STI c0 s0 s -> lz_meas s < Z.of_nat fuel ->
    EG (fst (deflate_slow_loop fuel s flush)) <= EG s
    /\ (snd (deflate_slow_loop fuel s flush) = None -> flush <> Z_NO_FLUSH).
  Proof.
    induction fuel as [|f IH]; intros s HF Hmz.
    { exfalso. pose proof (STI_facts c0 s0 s HF) as (D & _ & V & _). pose proof (sv_ain _ _ V).
      pose proof (df_look _ D). unfold lz_meas in Hmz. cbn [Z.of_nat] in Hmz. lia. }
    rewrite sloop_step'. pose proof (sstep c0 s0 flush HC0 FB_CALL_ok s HF) as [_ HC].
    pose proof (es_step s HF) as ES.
    destruct (snd (st_sbody s flush)) eqn:Eb; cbn [fst snd].
    - destruct HC as [HI' Hm']. destruct (IH _ HI' ltac:(lia)) as [A B]. split; [lia | exact B].
    - split; [exact ES | intros _; exact (es_body_break s Eb)].
    - split; [exact ES | intros H; discriminate H].
  Qed.
End ELs.

(** E's arm for slow *)
Theorem slow_E : forall c0 s fl, BFPRE c0 s fl -> dmode s = 4 ->
  EG (fst (deflate_slow s fl)) <= EG s + (if efin (snd (deflate_slow s fl)) then 5 else 0)
  /\ (fl = Z_NO_FLUSH -> snd (deflate_slow s fl) = need_more).
Proof.
  intros c0 s fl (HC0 & HDC & Hp & Hst & _) Hm.
  assert (HF : STI c0 s s).
  { split; [exact HDC|]. split; [reflexivity|]. split; [exact Hp|]. split; [exact Hm|]. split; [exact Hst | apply OUTLE_refl]. }
  pose proof HDC as [[D0 X0] V0].
  assert (Hmz : 0 <= lz_meas s) by (unfold lz_meas; pose proof (df_look _ D0); pose proof (sv_ain _ _ V0); lia).
  pose proof (es_loop c0 s fl HC0 (lz_fuel s) s HF (lz_fuel_meas s Hmz)) as LP.
  pose proof (sloop c0 s fl HC0 FB_CALL_ok (lz_fuel s) s HF (lz_fuel_meas s Hmz)) as [_ KL].
  rewrite deflate_slow_eq.
  destruct (deflate_slow_loop (lz_fuel s) s fl) as [L [bs|]]; cbn [fst snd] in LP, KL |- *.
  - destruct KL as (_ & _ & _ & ->). destruct LP as [LE _]. cbn [efin block_state_eqb orb]. split; [lia | intros _; reflexivity].
  - destruct LP as [LE LN]. destruct KL as [HFL HlL].
    pose proof (STI_facts c0 s L HFL) as (D & X & V & _ & _ & Sl & Hma & _ & _ & Hn & _).
    destruct (Z.eqb_spec (ds_match_available L) 0) as [M0|M0]; cbn [negb].
    + destruct (TAILOK_STI c0 s HC0 L HFL HlL M0) as (D' & V' & XX' & B' & _ & _ & Hst' & Hm' & _ & _ & _ & _ & Hstr' & FE' & XD' & _).
      pose proof (EG_tail_slow c0 L fl (c0'_ok _ HC0) D' V' XX' B' FE' XD' Hst' ltac:(rewrite Hm'; lia) Hstr') as T.
      split; [lia | intros F; exfalso; exact (LN eq_refl F)].
    + assert (M1 : ds_match_available L = 1) by (destruct Hma as [H|H]; [contradiction | exact H]).
      pose proof (TAILOK_lit c0 s HC0 L HFL HlL M1) as TL.
      destruct (slit_tally_eq L) as [Es _]. rewrite Es in TL. fold (break1_st L) in TL.
      destruct TL as (D' & V' & XX' & B' & _ & _ & Hst' & Hm' & _ & _ & _ & _ & Hstr' & FE' & XD' & _).
      assert (EB : EG (break1_st L) = EG L).
      { destruct (tally_lit_gen L (arr_get (ds_window L) (ds_strstart L - 1)) (df_bl _ D) (df_tl _ D) (DX_BQ L X) Hn
                    ltac:(lia) (df_bb _ D) (dx_tfc _ X DeflateState.TL) (dx_tfc _ X DeflateState.TD)) as [TY _].
        cbv zeta in TY. rewrite Es in TY.
        pose proof (EG_tallyf _ _ TY) as E1.
        destruct TY as (T1 & _).
        pose proof (TF_fields _ _ T1) as (_ & (_ & _ & _ & Ema1 & _) & _).
        unfold break1_st. rewrite EG_clear_ma, Ema1, M1. lia. }
      pose proof (EG_tail_slow c0 (break1_st L) fl (c0'_ok _ HC0) D' V' XX' B' FE' XD' Hst' ltac:(rewrite Hm'; lia) Hstr') as T.
      split; [lia | intros F; exfalso; exact (LN eq_refl F)].
Qed.
