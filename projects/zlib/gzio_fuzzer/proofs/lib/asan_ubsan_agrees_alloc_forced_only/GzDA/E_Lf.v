(* SPDX-License-Identifier: MIT *)
(** * GzDA.E_Lf: the output-budget arm for deflate_fast (mode 3)

    [fast_E]: deflate_fast does not raise [E_Pot.EG], except by 5 when it ends the stream, and at Z_NO_FLUSH it
    returns need_more.  On the kit's [RefDeflSafeL2.FTI]: the hash and match stages change none of the fields
    [EG] reads; a literal or match of [adv >= 1] bytes moves 12 per byte out of the lookahead and puts 6 per byte
    into the block plus 6 for its symbol; a full buffer's flush ([E_Fb.EG_fboW]) costs no more than its symbols
    paid. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface DeflateState Trees DeflateLz DeflateBlk Deflate
  DeflateSafe DeflateOverlay FillWinModel FlushBlockModel RefDeflateRel RefDeflSafeG RefDeflSafeF RefDeflSafeI1
  RefDeflSafeI2 RefDeflSafeI4 RefDeflSafeI6 RefDeflSafeFB RefDeflSafeL2 RefDeflSafeLF RefDeflFastM RefDeflFast6
  BoundArith BoundTfb BoundMc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDA Require Import E_Pot E_Fb.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma fst_bflush : forall x b, fst (st_bflush x b) = if b then flush_block_only x 0 else x.
Proof.
  intros x b. unfold st_bflush. destruct b; [| reflexivity]. rewrite flush_block_eq'.
  destruct (cs_avail_out (ds_strm (flush_block_only x 0)) =? 0); reflexivity.
Qed.

Lemma bflush_nobreak : forall x b, snd (st_bflush x b) <> LBreak.
Proof.
  intros x b. unfold st_bflush. destruct b; [| cbn [snd]; discriminate].
  rewrite flush_block_eq'. destruct (_ =? 0); cbn [snd]; discriminate.
Qed.

Lemma ef_fill : forall s flush, EG (fst (st_fill s flush)) = EG s.
Proof.
  intros s flush. unfold st_fill. destruct (_ <? MIN_LOOKAHEAD); [| reflexivity]. cbv zeta. rewrite <- (EG_fill_window s).
  destruct (_ && _); [| destruct (_ =? 0)]; reflexivity.
Qed.

Lemma ef_fill_break : forall s flush, snd (st_fill s flush) = Some LBreak -> flush <> Z_NO_FLUSH.
Proof.
  intros s flush. unfold st_fill. destruct (_ <? MIN_LOOKAHEAD); [| intros H; discriminate H]. cbv zeta.
  destruct ((ds_lookahead (fill_window s) <? MIN_LOOKAHEAD) && (flush =? Z_NO_FLUSH)) eqn:E1; [intros H; discriminate H|].
  destruct (Z.eqb_spec (ds_lookahead (fill_window s)) 0) as [E0|E0]; [| intros H; discriminate H].
  intros _ F. rewrite E0, F in E1. discriminate E1.
Qed.

Section ELf.
  Variables (c0 : cstrm) (s0 : deflate_state) (flush : Z).
  Hypothesis HC0 : C0OK' c0.
  Let HC0w : C0OK c0 := c0'_ok _ HC0.

  Lemma ef_body_break : forall s, snd (st_body s flush) = LBreak -> flush <> Z_NO_FLUSH.
  Proof.
    intros s. rewrite st_body_eq2. destruct (snd (st_fill s flush)) as [o|] eqn:Eo.
    - cbn [snd]. intros ->. exact (ef_fill_break s flush Eo).
    - unfold st_rest. intros H. exfalso. exact (bflush_nobreak _ _ H).
  Qed.

  (** the hash, match and tally stages and the flush, from the state after st_fill ([s1]) *)
  Lemma ef_rest : forall s1, FTI c0 s0 s1 -> 1 <= ds_lookahead s1 ->
    (ds_lookahead s1 < MIN_LOOKAHEAD -> ds_strstart s1 + ds_lookahead s1 <= 2 * ds_w_size s1 - 2) ->
    ds_strstart s1 + MIN_LOOKAHEAD <= 2 * ds_w_size s1 ->
    EG (fst (st_rest s1)) <= EG s1.
  Proof.
    intros s1 HF1 Hl1 Hslack Hss1.
    pose proof (hash_stage c0 s0 s1 HF1 Hl1) as HS. cbv zeta in HS. destruct HS as [HR Hlm].
    set (s2 := fst (st_hash s1)) in *. set (hh := snd (st_hash s1)) in *.
    pose proof (match_stage c0 s0 s1 s2 hh HF1 Hl1 HR Hlm) as MR.
    set (s3 := st_match s2 hh) in *.
    pose proof (tally_stage c0 s0 s1 s2 s3 HF1 Hl1 HR MR) as TS. cbv zeta in TS.
    destruct TS as [(adv & TR & Hadv1 & Hadv2 & Hadv3 & _) _].
    pose proof (trip_end c0 s0 HC0 s1 s2 s3 _ adv HF1 Hl1 Hslack HR MR TR (conj Hadv1 Hadv2) Hadv3) as TE.
    destruct TE as (D7 & V7 & _ & _ & Hm7 & Hst7 & _ & _ & _ & _ & N7 & _ & _ & _ & _ & FE7 & XX7 & T71 & _).
    pose proof (FTI_facts c0 s0 s1 HF1) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hn1 & _).
    pose proof HR as (_ & Estr2 & _ & Elook2 & _). pose proof MR as (_ & Estr3 & Elook3 & _).
    pose proof TR as (_ & Estr7 & Elook7 & _).
    pose proof (TF_fields _ _ T71) as (_ & (_ & _ & _ & Ema & _) & (Ebs & Ewr & Est & _) & _ & (Estrm & Epd & _ & Ebv & _) & _).
    unfold st_rest. fold s2 hh s3. rewrite fst_bflush.
    generalize (snd (st_tally s3)). intros bf.
    set (s7 := fst (st_tally s3)) in *. clearbody s7.
    assert (E7 : EG s7 <= EG s1).
    { unfold EG, ebud, Rres, Mloc, olen. rewrite Estrm, Epd, Ebv, Ema, Ebs, Ewr, Est, Estr7, Elook7, Estr3, Elook3, Estr2, Elook2.
      lia. }
    destruct bf; [| exact E7].
    pose proof (EG_fboW c0 s7 0 HC0w D7 V7 XX7 FE7 Hst7 ltac:(rewrite Hm7; lia)) as B.
    replace (if nsym s7 =? 0 then 5 else 0) with 0 in B by (rewrite (proj2 (Z.eqb_neq (nsym s7) 0)) by lia; reflexivity).
    lia.
  Qed.

  Lemma ef_step : forall s, FTI c0 s0 s -> EG (fst (st_body s flush)) <= EG s.
  Proof.
    intros s HF. pose proof (fill_stage c0 s0 flush HC0 s HF) as FS. cbv zeta in FS.
    destruct FS as (HF1 & _ & _ & _ & _ & Ews1 & Hnone & _ & _ & Hss1 & _).
    pose proof (ef_fill s flush) as F1.
    rewrite st_body_eq2. destruct (snd (st_fill s flush)) as [o|] eqn:Eo; cbn [fst].
    - lia.
    - destruct (Hnone eq_refl) as [Hl1 Hslack]. rewrite <- Ews1 in Hslack, Hss1.
      pose proof (ef_rest _ HF1 Hl1 Hslack Hss1). lia.
  Qed.

  Lemma ef_loop : forall fuel s, FTI c0 s0 s -> lz_meas s < Z.of_nat fuel ->
    EG (fst (deflate_fast_loop fuel s flush)) <= EG s
    /\ (snd (deflate_fast_loop fuel s flush) = None -> flush <> Z_NO_FLUSH).
  Proof.
    induction fuel as [|f IH]; intros s HF Hmz.
    { exfalso. pose proof (FTI_facts c0 s0 s HF) as (D & _ & V & _). pose proof (sv_ain _ _ V).
      pose proof (df_look _ D). unfold lz_meas in Hmz. cbn [Z.of_nat] in Hmz. lia. }
    rewrite loop_step. pose proof (fast_step c0 s0 flush HC0 FB_CALL_ok s HF) as [_ HC].
    pose proof (ef_step s HF) as ES.
    destruct (snd (st_body s flush)) eqn:Eb; cbn [fst snd].
    - destruct HC as [HI' Hm']. destruct (IH _ HI' ltac:(lia)) as [A B]. split; [lia | exact B].
    - split; [exact ES | intros _; exact (ef_body_break s Eb)].
    - split; [exact ES | intros H; discriminate H].
  Qed.
End ELf.

(** E's arm for fast *)
Theorem fast_E : forall c0 s fl, BFPRE c0 s fl -> dmode s = 3 ->
  EG (fst (deflate_fast s fl)) <= EG s + (if efin (snd (deflate_fast s fl)) then 5 else 0)
  /\ (fl = Z_NO_FLUSH -> snd (deflate_fast s fl) = need_more).
Proof.
  intros c0 s fl (HC0 & HDC & Hp & Hst & _) Hm.
  assert (HF : FTI c0 s s).
  { split; [exact HDC|]. split; [reflexivity|]. split; [exact Hp|]. split; [exact Hm|]. split; [exact Hst | apply OUTLE_refl]. }
  pose proof HDC as [[D X] V].
  assert (Hmz : 0 <= lz_meas s) by (unfold lz_meas; pose proof (df_look _ D); pose proof (sv_ain _ _ V); lia).
  pose proof (ef_loop c0 s fl HC0 (lz_fuel s) s HF (lz_fuel_meas s Hmz)) as LP.
  pose proof (fast_loop c0 s fl HC0 FB_CALL_ok (lz_fuel s) s HF (lz_fuel_meas s Hmz)) as [_ KL].
  unfold deflate_fast. destruct (deflate_fast_loop (lz_fuel s) s fl) as [L [bs|]]; cbn [fst snd] in LP, KL |- *.
  - destruct KL as (_ & _ & _ & ->). destruct LP as [LE _]. cbn [efin block_state_eqb orb]. split; [lia | intros _; reflexivity].
  - destruct LP as [LE LN]. destruct KL as [HFL HlL].
    pose proof HFL as (HDCL & _ & HpL & HmL & HstL & _).
    pose proof (FTI_facts c0 s L HFL) as (_ & _ & _ & Sw & _ & _ & _ & _ & _ & _ & _ & _ & Hstr & _).
    pose proof (EG_tailv c0 L (if ds_strstart L <? MIN_MATCH - 1 then ds_strstart L else MIN_MATCH - 1) fl (c0'_ok _ HC0)
                  HDCL HpL ltac:(rewrite HmL; lia) HstL
                  ltac:(destruct (Z.ltb_spec (ds_strstart L) (MIN_MATCH - 1)); unfold MIN_MATCH in *; lia)
                  ltac:(destruct (Z.ltb_spec (ds_strstart L) (MIN_MATCH - 1)); unfold MIN_MATCH in *; lia)) as T.
    split; [lia | intros F; exfalso; exact (LN eq_refl F)].
Qed.
