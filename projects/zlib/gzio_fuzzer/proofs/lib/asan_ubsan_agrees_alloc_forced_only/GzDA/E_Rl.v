(* SPDX-License-Identifier: MIT *)
(** * GzDA.E_Rl: the output-budget arm for deflate_rle (mode 2)

    [rle_E]: deflate_rle does not raise [E_Pot.EG], except by 5 when it ends the stream, and at Z_NO_FLUSH it
    returns need_more.  As [E_Hf], on the kit's [RefDeflSafeL4.RTI]: a run or literal of [adv >= 1] bytes moves
    12 per byte out of the lookahead and puts 6 per byte into the block plus 6 for its symbol. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface DeflateState Trees DeflateLz DeflateBlk Deflate
  DeflateSafe DeflateOverlay FillWinModel FlushBlockModel RefDeflateRel RefDeflSafeG RefDeflSafeF RefDeflSafeI1
  RefDeflSafeI2 RefDeflSafeI4 RefDeflSafeI6 RefDeflSafeFB RefDeflSafeL2 RefDeflSafeL4 RefDeflSafeLF RefDeflFastM
  BoundArith BoundTfb BoundMc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDA Require Import E_Pot E_Fb E_Hf.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section ERl.
  Variables (c0 : cstrm) (s0 : deflate_state) (flush : Z).
  Hypothesis HC0 : C0OK' c0.
  Let HC0w : C0OK c0 := c0'_ok _ HC0.

  Lemma er_body_eq : forall s,
    rl_body s flush = match snd (rl_fill s flush) with
                      | Some o => (fst (rl_fill s flush), o)
                      | None => st_bflush0 (fst (rl_tally (rl_run (fst (rl_fill s flush)))))
                                           (snd (rl_tally (rl_run (fst (rl_fill s flush)))))
                      end.
  Proof.
    intros s. unfold rl_body. destruct (rl_fill s flush) as [s1 e]. cbn [fst snd].
    destruct e; [reflexivity|]. destruct (rl_tally (rl_run s1)); reflexivity.
  Qed.

  Lemma er_fill : forall s, EG (fst (rl_fill s flush)) = EG s.
  Proof.
    intros s. unfold rl_fill. destruct (_ <=? MAX_MATCH); [| reflexivity]. cbv zeta. rewrite <- (EG_fill_window s).
    destruct (_ && _); [| destruct (_ =? 0)]; reflexivity.
  Qed.

  Lemma er_fill_break : forall s, snd (rl_fill s flush) = Some LBreak -> flush <> Z_NO_FLUSH.
  Proof.
    intros s. unfold rl_fill. destruct (_ <=? MAX_MATCH); [| intros H; discriminate H]. cbv zeta.
    destruct ((ds_lookahead (fill_window s) <=? MAX_MATCH) && (flush =? Z_NO_FLUSH)) eqn:E1; [intros H; discriminate H|].
    destruct (Z.eqb_spec (ds_lookahead (fill_window s)) 0) as [E0|E0]; [| intros H; discriminate H].
    intros _ F. rewrite E0, F in E1. discriminate E1.
  Qed.

  Lemma er_body_break : forall s, snd (rl_body s flush) = LBreak -> flush <> Z_NO_FLUSH.
  Proof.
    intros s. rewrite er_body_eq. destruct (snd (rl_fill s flush)) as [o|] eqn:Eo.
    - cbn [snd]. intros ->. exact (er_fill_break s Eo).
    - intros H. exfalso. exact (bflush0_nobreak _ _ H).
  Qed.

  (** a run's or literal's tally and its flush, from the state after rl_fill ([s1]) *)
  Lemma er_tally : forall s1, RTI c0 s0 s1 -> 1 <= ds_lookahead s1 ->
    EG (fst (st_bflush0 (fst (rl_tally (rl_run s1))) (snd (rl_tally (rl_run s1))))) <= EG s1.
  Proof.
    intros s1 HF1 Hl1.
    pose proof (rtally_stage c0 s0 s1 HF1 Hl1) as TS. cbv zeta in TS. destruct TS as ((adv & TR & Hadv & Hadv2) & _).
    pose proof (rtrip_end c0 s0 HC0 s1 _ adv HF1 Hl1 TR Hadv Hadv2) as TE.
    destruct TE as (D7 & V7 & _ & _ & Hm7 & Hst7 & _ & _ & _ & _ & N7 & _ & _ & _ & _ & FE7 & XX7 & _).
    pose proof (RTI_facts c0 s0 s1 HF1) as (_ & _ & _ & _ & _ & _ & _ & Hn1 & _).
    destruct TR as (T7 & Estr7 & Elook7 & _).
    pose proof (TF_fields _ _ T7) as (_ & (_ & _ & _ & Ema & _) & (Ebs & Ewr & Est & _) & _ & (Estrm & Epd & _ & Ebv & _) & _).
    generalize (snd (rl_tally (rl_run s1))). intros bf.
    set (s7 := fst (rl_tally (rl_run s1))) in *. clearbody s7.
    assert (E7 : EG s7 <= EG s1).
    { unfold EG, ebud, Rres, Mloc, olen. rewrite Estrm, Epd, Ebv, Ema, Ebs, Ewr, Est, Estr7, Elook7. lia. }
    apply Z.le_trans with (EG s7); [| exact E7]. apply EG_bflush0. intros _.
    pose proof (EG_fboW c0 s7 0 HC0w D7 V7 XX7 FE7 Hst7 ltac:(rewrite Hm7; lia)) as B.
    replace (if nsym s7 =? 0 then 5 else 0) with 0 in B by (rewrite (proj2 (Z.eqb_neq (nsym s7) 0)) by lia; reflexivity).
    lia.
  Qed.

  Lemma er_step : forall s, RTI c0 s0 s -> EG (fst (rl_body s flush)) <= EG s.
  Proof.
    intros s HF. pose proof (rfill_stage c0 s0 flush HC0 s HF) as FS. cbv zeta in FS.
    destruct FS as (HF1 & _ & _ & _ & Hnone & _).
    pose proof (er_fill s) as F1.
    rewrite er_body_eq. destruct (snd (rl_fill s flush)) as [o|] eqn:Eo; cbn [fst].
    - lia.
    - pose proof (er_tally _ HF1 (Hnone eq_refl)). lia.
  Qed.

  Lemma er_loop : forall fuel s, RTI c0 s0 s -> lz_meas s < Z.of_nat fuel ->
    EG (fst (deflate_rle_loop fuel s flush)) <= EG s
    /\ (snd (deflate_rle_loop fuel s flush) = None -> flush <> Z_NO_FLUSH).
  Proof.
    induction fuel as [|f IH]; intros s HF Hmz.
    { exfalso. pose proof (RTI_facts c0 s0 s HF) as (D & _ & V & _). pose proof (sv_ain _ _ V).
      pose proof (df_look _ D). unfold lz_meas in Hmz. cbn [Z.of_nat] in Hmz. lia. }
    rewrite rloop_step. pose proof (rle_step c0 s0 flush HC0 FB_CALL_ok s HF) as [_ HC].
    pose proof (er_step s HF) as ES.
    destruct (snd (rl_body s flush)) eqn:Eb; cbn [fst snd].
    - destruct HC as [HI' Hm']. destruct (IH _ HI' ltac:(lia)) as [A B]. split; [lia | exact B].
    - split; [exact ES | intros _; exact (er_body_break s Eb)].
    - split; [exact ES | intros H; discriminate H].
  Qed.
End ERl.

(** E's arm for rle *)
Theorem rle_E : forall c0 s fl, BFPRE c0 s fl -> dmode s = 2 ->
  EG (fst (deflate_rle s fl)) <= EG s + (if efin (snd (deflate_rle s fl)) then 5 else 0)
  /\ (fl = Z_NO_FLUSH -> snd (deflate_rle s fl) = need_more).
Proof.
  intros c0 s fl (HC0 & HDC & Hp & Hst & _) Hm.
  assert (HF : RTI c0 s s).
  { split; [exact HDC|]. split; [reflexivity|]. split; [exact Hp|]. split; [exact Hm|]. split; [exact Hst | apply OUTLE_refl]. }
  pose proof HDC as [[D X] V].
  assert (Hmz : 0 <= lz_meas s) by (unfold lz_meas; pose proof (df_look _ D); pose proof (sv_ain _ _ V); lia).
  pose proof (er_loop c0 s fl HC0 (lz_fuel s) s HF (lz_fuel_meas s Hmz)) as LP.
  pose proof (rle_loop c0 s fl HC0 FB_CALL_ok (lz_fuel s) s HF (lz_fuel_meas s Hmz)) as [_ KL].
  unfold deflate_rle. destruct (deflate_rle_loop (lz_fuel s) s fl) as [L [bs|]]; cbn [fst snd] in LP, KL |- *.
  - destruct KL as (_ & _ & _ & ->). destruct LP as [LE _]. cbn [efin block_state_eqb orb]. split; [lia | intros _; reflexivity].
  - destruct LP as [LE LN]. destruct KL as [HFL HlL].
    pose proof HFL as (HDCL & _ & HpL & HmL & HstL & _).
    pose proof (RTI_facts c0 s L HFL) as (_ & _ & _ & Sw & _ & _ & _ & _ & _ & _ & Hstr & _).
    pose proof (EG_tail c0 L fl (c0'_ok _ HC0) HDCL HpL ltac:(rewrite HmL; lia) HstL Hstr ltac:(lia)) as T.
    change (deflate_tail (set_insert L 0) fl) with (tail0 L fl).
    split; [lia | intros F; exfalso; exact (LN eq_refl F)].
Qed.
