(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * GzDA.QZ_Rl: K3's arm for deflate_rle (mode 2): it keeps [QZ]
    (                         ,           (a): [rle_QZ] without the three size premises it never read.)

    [rle_QZ] is               's [QZ_ARM 2 deflate_rle], spelled out, in [QZ_Hf]'s shape: the kit's loop invariant
    ([RefDeflSafeL4.RTI]) plus [RQF] ([PQ], match_length below MIN_MATCH, [QZ_Hr.Q4] as at the call).  A tally
    emits a match of length adv >= 3 (resetting match_length) or a literal (adv = 1, the run was short); either way
    strstart moves past block_start ([RTREL]). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.DeflateSafe ubsan_halts.Z.DeflateOverlay ubsan_halts.Z.FillWinModel
  ubsan_halts.Z.FlushBlockModel ubsan_halts.Z.RefDeflateRel ubsan_halts.Z.RefDeflSafeG ubsan_halts.Z.RefDeflSafeF
  ubsan_halts.Z.RefDeflSafeI1 ubsan_halts.Z.RefDeflSafeI2 ubsan_halts.Z.RefDeflSafeI4 ubsan_halts.Z.RefDeflSafeI6
  ubsan_halts.Z.RefDeflSafeFB ubsan_halts.Z.RefDeflSafeL2 ubsan_halts.Z.RefDeflSafeL4 ubsan_halts.Z.RefDeflSafeLF
  ubsan_halts.Z.RefDeflFastM.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzDA.Br_qzd Core.GzDA.QZ_Hr.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section Rl.
  Variables (c0 : cstrm) (s0 : deflate_state) (flush : Z).
  Hypothesis HC0 : C0OK' c0.
  Let HC0w : C0OK c0 := c0'_ok _ HC0.

  (** what the loop keeps beyond the kit's [RTI] *)
  Definition RQF (s : deflate_state) : Prop := PQ s /\ ds_match_length s < MIN_MATCH /\ Q4 s = Q4 s0.
  Definition RQ (s : deflate_state) : Prop := RTI c0 s0 s /\ RQF s.

  Lemma rq_body_eq : forall s,
    rl_body s flush = match snd (rl_fill s flush) with
                      | Some o => (fst (rl_fill s flush), o)
                      | None => st_bflush0 (fst (rl_tally (rl_run (fst (rl_fill s flush)))))
                                           (snd (rl_tally (rl_run (fst (rl_fill s flush)))))
                      end.
  Proof.
    intros s. unfold rl_body. destruct (rl_fill s flush) as [s1 e]. cbn [fst snd].
    destruct e; [reflexivity|]. destruct (rl_tally (rl_run s1)); reflexivity.
  Qed.

  Lemma rq_fill : forall s, RQ s -> RQF (fst (rl_fill s flush)).
  Proof.
    intros s (HF & HP & Hml & HQ4). pose proof HF as (HDC & _ & _ & Hm & Hst & _).
    unfold rl_fill. destruct (Z.leb_spec (ds_lookahead s) MAX_MATCH) as [H0|H0];
      [| cbn [fst]; exact (conj HP (conj Hml HQ4))].
    pose proof (DC_fill_window c0 s HC0w HDC ltac:(rewrite Hm; lia) Hst
                  ltac:(unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *; lia)) as FW.
    cbv zeta in FW. destruct FW as (_ & _ & _ & R & Eext & _).
    destruct (fwr_q _ _ R) as (EQ & Eml & Ema & Esn).
    assert (G : RQF (fill_window s)).
    { split; [unfold PQ in *; rewrite Ema, Esn, Eext; exact HP|].
      split; [rewrite Eml; exact Hml | rewrite EQ; exact HQ4]. }
    set (X := fill_window s) in *. clearbody X. cbv zeta.
    destruct (_ && _); [| destruct (ds_lookahead X =? 0)]; cbn [fst]; exact G.
  Qed.

  (** the tallied state [s7] (a variable): [RQF], and [RQF] of its flush *)
  Lemma rq_t7 : forall s1 s7 adv, RTI c0 s0 s1 -> 1 <= ds_lookahead s1 -> RQF s1 -> RTREL s1 s7 adv ->
    1 <= adv <= ds_lookahead s1 -> adv <= 258 ->
    RQF s7 /\ RQF (flush_block_only s7 0).
  Proof.
    intros s1 s7 adv HF1 Hl1 HQ1 TR Hadv Hadv2.
    pose proof (rtrip_end c0 s0 HC0 s1 s7 adv HF1 Hl1 TR Hadv Hadv2) as TE.
    destruct TE as (D7 & V7 & _ & _ & Hm7 & Hst7 & _ & _ & _ & _ & _ & _ & _ & _ & _ & FE7 & XX7 & B7).
    pose proof TR as (T7 & Estr7 & _ & Hml7 & _).
    destruct (tf_q _ _ T7) as (EQ7 & Ema7 & Ebs7).
    pose proof (RTI_facts c0 s0 s1 HF1) as (_ & _ & _ & _ & _ & _ & Hma1 & _ & _ & _ & _ & _ & _ & Hext1).
    destruct HQ1 as (_ & _ & HQ41).
    assert (G7 : RQF s7).
    { split; [unfold PQ; right; rewrite Estr7, Ebs7; lia|].
      split; [exact (proj2 Hml7) | rewrite EQ7; exact HQ41]. }
    split; [exact G7|].
    pose proof (fbo_q c0 s7 0 HC0w D7 V7 XX7 FE7 Hst7 ltac:(rewrite Hm7; lia) B7) as FQ. cbv zeta in FQ.
    destruct FQ as (EQf & Emlf & Emaf & Esnf & _).
    destruct G7 as (_ & Gml & GQ4).
    split; [unfold PQ; left; split; [rewrite Emaf, Ema7; exact Hma1 | exact Esnf]|].
    split; [rewrite Emlf; exact Gml | rewrite EQf; exact GQ4].
  Qed.

  (** st_bflush0 on variable states: the kit's outcome plus [RQF] *)
  Lemma rq_bflush : forall s s7 (bf : bool), RQF s7 -> RQF (flush_block_only s7 0) ->
    match snd (st_bflush0 s7 bf) with
    | LCont => RTI c0 s0 (fst (st_bflush0 s7 bf)) /\ lz_meas (fst (st_bflush0 s7 bf)) < lz_meas s
    | LBreak => RTI c0 s0 (fst (st_bflush0 s7 bf)) /\ ds_lookahead (fst (st_bflush0 s7 bf)) = 0
    | LRet bs => RRET c0 s0 (fst (st_bflush0 s7 bf)) bs
    end ->
    match snd (st_bflush0 s7 bf) with
    | LCont => RQ (fst (st_bflush0 s7 bf))
    | LBreak => RQ (fst (st_bflush0 s7 bf))
    | LRet _ => RQF (fst (st_bflush0 s7 bf))
    end.
  Proof.
    intros s s7 bf G7 Gf. unfold st_bflush0. destruct bf; [| cbn [fst snd]; intros OUT; exact (conj (proj1 OUT) G7)].
    rewrite flush_block_eq'. revert Gf. generalize (flush_block_only s7 0). intros sf Gf.
    destruct (cs_avail_out (ds_strm sf) =? 0); cbn [fst snd]; intros OUT; [exact Gf | exact (conj (proj1 OUT) Gf)].
  Qed.

  (** a run, its tally and its flush, from the state after rl_fill ([s1], a variable) *)
  Lemma rq_tally : forall s s1, RTI c0 s0 s1 -> lz_meas s1 = lz_meas s -> 1 <= ds_lookahead s1 -> RQF s1 ->
    match snd (st_bflush0 (fst (rl_tally (rl_run s1))) (snd (rl_tally (rl_run s1)))) with
    | LCont => RQ (fst (st_bflush0 (fst (rl_tally (rl_run s1))) (snd (rl_tally (rl_run s1)))))
    | LBreak => RQ (fst (st_bflush0 (fst (rl_tally (rl_run s1))) (snd (rl_tally (rl_run s1)))))
    | LRet _ => RQF (fst (st_bflush0 (fst (rl_tally (rl_run s1))) (snd (rl_tally (rl_run s1)))))
    end.
  Proof.
    intros s s1 HF1 Emeas Hl1 HQ1.
    pose proof (rtally_stage c0 s0 s1 HF1 Hl1) as TS. cbv zeta in TS.
    destruct TS as ((adv & TR & Hadv & Hadv2) & Ebf & _).
    pose proof (rle_outcome c0 s0 HC0 FB_CALL_ok s s1 (fst (rl_tally (rl_run s1))) adv (snd (rl_tally (rl_run s1)))
                  HF1 Emeas Hl1 TR Hadv Hadv2 Ebf) as [_ OUT].
    destruct (rq_t7 s1 (fst (rl_tally (rl_run s1))) adv HF1 Hl1 HQ1 TR Hadv Hadv2) as [G7 Gf].
    exact (rq_bflush s (fst (rl_tally (rl_run s1))) (snd (rl_tally (rl_run s1))) G7 Gf OUT).
  Qed.

  Lemma rq_step : forall s, RQ s ->
    match snd (rl_body s flush) with
    | LCont => RQ (fst (rl_body s flush))
    | LBreak => RQ (fst (rl_body s flush))
    | LRet _ => RQF (fst (rl_body s flush))
    end.
  Proof.
    intros s HQs. pose proof HQs as (HF & _).
    pose proof (rfill_stage c0 s0 flush HC0 s HF) as FS. cbv zeta in FS.
    destruct FS as (HF1 & Emeas & _ & _ & Hnone & _ & _ & Hnc & _).
    pose proof (rq_fill s HQs) as HQ1.
    rewrite rq_body_eq.
    destruct (snd (rl_fill s flush)) as [o|] eqn:Eo.
    - destruct o as [| |bs].
      + exfalso. exact (Hnc eq_refl).
      + exact (conj HF1 HQ1).
      + exact HQ1.
    - exact (rq_tally s (fst (rl_fill s flush)) HF1 Emeas (Hnone eq_refl) HQ1).
  Qed.

  Lemma rq_loop : forall fuel s, RQ s -> lz_meas s < Z.of_nat fuel ->
    match snd (deflate_rle_loop fuel s flush) with
    | None => RQ (fst (deflate_rle_loop fuel s flush)) /\ ds_lookahead (fst (deflate_rle_loop fuel s flush)) = 0
    | Some _ => RQF (fst (deflate_rle_loop fuel s flush))
    end.
  Proof.
    induction fuel as [|f IH]; intros s HQs Hmz.
    { exfalso. pose proof (RTI_facts c0 s0 s (proj1 HQs)) as (D & _ & V & _). pose proof (sv_ain _ _ V).
      pose proof (df_look _ D). unfold lz_meas in Hmz. cbn [Z.of_nat] in Hmz. lia. }
    rewrite rloop_step. pose proof (rle_step c0 s0 flush HC0 FB_CALL_ok s (proj1 HQs)) as [_ HC].
    pose proof (rq_step s HQs) as HQn.
    destruct (snd (rl_body s flush)); cbn [fst snd].
    - destruct HC as [_ Hm']. exact (IH _ HQn ltac:(lia)).
    - split; [exact HQn | exact (proj2 HC)].
    - exact HQn.
  Qed.

  (** the whole call, from [RQ] at the call *)
  Theorem rle_q : RQ s0 ->
    RQF (fst (deflate_rle s0 flush)) /\ (snd (deflate_rle s0 flush) = block_done -> ds_sym_next (fst (deflate_rle s0 flush)) = 0).
  Proof.
    intros HQs. pose proof (proj1 HQs) as HF. pose proof HF as (HDC & _). pose proof HDC as [[D X] V].
    assert (Hmz : 0 <= lz_meas s0) by (unfold lz_meas; pose proof (df_look _ D); pose proof (sv_ain _ _ V); lia).
    pose proof (rq_loop (lz_fuel s0) s0 HQs (lz_fuel_meas s0 Hmz)) as LP.
    pose proof (rle_loop c0 s0 flush HC0 FB_CALL_ok (lz_fuel s0) s0 HF (lz_fuel_meas s0 Hmz)) as [_ KL].
    unfold deflate_rle. destruct (deflate_rle_loop (lz_fuel s0) s0 flush) as [L [bs|]]; cbn [fst snd] in LP, KL |- *.
    - destruct KL as (_ & _ & _ & Ebs). split; [exact LP | intros H; rewrite Ebs in H; discriminate H].
    - destruct LP as ((HFL & HPL & HmlL & HQ4L) & _). pose proof HFL as (HDCL & _ & HpL & HmL & HstL & _).
      pose proof (RTI_facts c0 s0 L HFL) as (_ & _ & _ & _ & _ & _ & HmaL & _).
      pose proof (tail_q c0 L flush HC0w HDCL HpL ltac:(rewrite HmL; lia) HstL HPL HmaL) as T. cbv zeta in T.
      change (deflate_tail (set_insert L 0) flush) with (tail0 L flush).
      destruct T as (EQ & Eml & HP' & Hbd).
      split; [| exact Hbd]. split; [exact HP'|]. split; [rewrite Eml; exact HmlL | rewrite EQ; exact HQ4L].
  Qed.
End Rl.

(** K3's arm for rle:               's [QZ_ARM 2 deflate_rle] *)
Theorem rle_QZ : forall c0 s flush, BFPRE c0 s flush -> dmode s = 2 -> QZ s -> ds_last_flush s <> -2 ->
  QZ (fst (deflate_rle s flush)) /\ (snd (deflate_rle s flush) = block_done -> ds_sym_next (fst (deflate_rle s flush)) = 0).
Proof.
  intros c0 s flush (HC0 & HDC & Hp & Hst & _) Hm Q Hlf.
  assert (HF : RTI c0 s s).
  { split; [exact HDC|]. split; [reflexivity|]. split; [exact Hp|]. split; [exact Hm|]. split; [exact Hst | apply OUTLE_refl]. }
  assert (HQs : RQ c0 s s).
  { split; [exact HF|]. split; [exact (qz_pq _ Q)|]. split; [exact (proj2 (qz_hr _ Q (or_intror Hm))) | reflexivity]. }
  destruct (rle_q c0 s flush HC0 HQs) as [(HP' & Hml' & HQ4') HB].
  split; [| exact HB].
  exact (QZ_of_hr s _ Q (or_intror Hm) Hlf HQ4' HP' Hml').
Qed.
