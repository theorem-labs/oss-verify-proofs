(** * Bridge.DMatch.MHuff — group M: pair D16-huff, the whole [deflate_huff] ([m_deflate_huff]).

    S5's [deflate_huff] (Z/DeflateBlk) against RT's [deflate_huff] (Spec/PngModel/Deflate), in the shape of the
    deflate_fast pair (MFast1 / MFast4-7):
    - [m_huff_early]: the top-of-trip fill (both fill only at lookahead 0) and its two early exits;
    - [m_huff_emit]: the literal ([MFast5]'s literal branch, with match_length := 0 first);
    - [m_huff_step]: one trip, related by MFast6's [fstep_rel] (the measure [msr] drops on every continuing trip);
    - [m_huff_loop] / [m_deflate_huff]: MFast7's loop and tail, the tail with [insert := 0] on both sides.
    deflate_huff never inserts a hash and never searches, so group R's chain invariant survives a trip by
    monotonicity alone ([ms_inv_adv]): [head] / [prev] are untouched and [strstart] only grows.

    The fuel is relational as in MFast7: both fuels start above RT's [msr], which drops on every continuing trip,
    so neither loop runs out.  No S5-only termination fact is used. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require DeflateState DeflateLz DeflateBlk Trees.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Base Chunk ZBitsOut Trees Deflate.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge Require Import IRelArr IRelDefl S5Fields.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge.Risk Require MsDefs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge.DEmit Require Import DEmitIface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge.DMatch Require Import DMatchDefs MBasic MLz MFill1 MFast1 MFast2
  MFast4 MFast5 MFast6 MFast7.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge.DMatch Require MFill2 MFill3 MFill4.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Module SLz := OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z.DeflateLz.
Module SBlk := OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z.DeflateBlk.
Module STr := OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z.Trees.

(* ------------------------------------------------------------------------- *)
(* 1.  Both trips, cut after the fill                                        *)
(* ------------------------------------------------------------------------- *)

Definition s5_huff_early (s : DS.deflate_state) (flush : Z) : DS.deflate_state * option SBlk.loop_out :=
  if Z.eqb (DS.ds_lookahead s) 0 then
    let s := SLz.fill_window s in
    if Z.eqb (DS.ds_lookahead s) 0 then
      if Z.eqb flush Z_NO_FLUSH then (s, Some (SBlk.LRet SLz.need_more)) else (s, Some SBlk.LBreak)
    else (s, None)
  else (s, None).

Definition s5_huff_emit (s : DS.deflate_state) : DS.deflate_state * bool :=
  let s := DS.set_match_length s 0 in
  let '(s, bflush) := STr.tr_tally_lit s (arr_get (DS.ds_window s) (DS.ds_strstart s)) in
  let s := DS.set_lookahead s (DS.ds_lookahead s - 1) in
  let s := DS.set_strstart s (DS.ds_strstart s + 1) in
  (s, bflush).

Lemma m_s5_huff_body_shape : forall s flush,
  SBlk.deflate_huff_body s flush
  = match s5_huff_early s flush with
    | (s', Some o) => (s', o)
    | (s', None) => let (s3, bf) := s5_huff_emit s' in s5_flush_step s3 bf
    end.
Proof.
  intros s flush. unfold SBlk.deflate_huff_body. fold (s5_huff_early s flush).
  destruct (s5_huff_early s flush) as [s' [o|]]; [reflexivity|].
  unfold s5_huff_emit, s5_flush_step. cbv zeta.
  destruct (STr.tr_tally_lit _ _) as [s4 bf]. reflexivity.
Qed.

Definition rt_huff_emit (p0 : RD.DSt) : bool * RD.DSt :=
  let g := RD.d_cfg p0 in
  let l0 := RD.setL_matchlen 0 (RD.d_ls p0) in
  let tt := RT.tr_tally_lit (RD.ls_window l0 (RD.ls_strstart l0)) (RC.dg_sym_end g) (RD.d_ts p0) in
  (fst tt, RD.setD_ls (RD.setL_strstart (RD.ls_strstart l0 + 1) (RD.setL_lookahead (RD.ls_lookahead l0 - 1) l0))
                      (RD.setD_ts (snd tt) p0)).

Lemma m_rt_dh_body_shape : forall flush p0,
  RD.dh_body flush p0 = rt_flush_step (fst (rt_huff_emit p0)) (snd (rt_huff_emit p0)).
Proof. intros flush p0. reflexivity. Qed.

Lemma dh_fill_cfg : forall t, RD.d_cfg (RD.dh_fill t) = RD.d_cfg t.
Proof. intros t. unfold RD.dh_fill, RD.fill_if. destruct (RD.dh_need t); reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  The top-of-trip fill                                                  *)
(* ------------------------------------------------------------------------- *)

Theorem m_huff_early : forall s t po pi flush,
  dst_rel s t po pi -> mt_inv t -> em_inv s ->
  let e := s5_huff_early s flush in
  let p0 := RD.dh_fill t in
  dst_rel (fst e) p0 po pi /\ mt_inv p0 /\ em_inv (fst e)
  /\ Chunk.zlen (RD.zs_in (RD.d_strm p0)) + RD.ls_lookahead (RD.d_ls p0)
     = Chunk.zlen (RD.zs_in (RD.d_strm t)) + RD.ls_lookahead (RD.d_ls t)
  /\ match snd e with
     | Some (SBlk.LRet b) => b = SLz.need_more /\ (RD.dh_need t && RD.dh_need p0) = true /\ Z.eqb flush 0 = true
     | Some SBlk.LBreak => (RD.dh_need t && RD.dh_need p0) = true /\ Z.eqb flush 0 = false
     | Some SBlk.LCont => False
     | None => (RD.dh_need t && RD.dh_need p0) = false /\ 1 <= RD.ls_lookahead (RD.d_ls p0)
     end.
Proof.
  intros s t po pi flush Hd Hm He e p0.
  pose proof (lzr_la _ _ (proj1 (proj1 (m_dst_split _ _ _ _) Hd))) as Ela.
  pose proof (m_cfg_facts t Hm) as Hc.
  pose proof (RK.mi_look _ (mt_ms t Hm)) as Hlk.
  subst e p0. unfold s5_huff_early, RD.dh_fill, RD.dh_need.
  change Z_NO_FLUSH with 0.
  rewrite Ela.
  destruct (Z.eqb_spec (RD.ls_lookahead (RD.d_ls t)) 0) as [L0|L0]; cbn [andb fst snd].
  - destruct (MFill4.m_fill_window s t po pi Hd Hm ltac:(lia)) as (F1 & F2 & F3 & F4).
    pose proof (m_fill_measure t (cf_w_size _ Hc)) as Fm.
    pose proof (lzr_la _ _ (proj1 (proj1 (m_dst_split _ _ _ _) F1))) as Ela'.
    pose proof (RK.mi_look _ (mt_ms _ F2)) as Hlk'.
    rewrite Ela'.
    assert (He' : em_inv (SLz.fill_window s)) by (exact (em_inv_frame s _ F4 He)).
    destruct (Z.eqb_spec (RD.ls_lookahead (RD.d_ls (RD.fill_if true t))) 0) as [L1|L1];
      [destruct (Z.eqb_spec flush 0) as [Fz|Fz]|]; cbn [andb fst snd];
      (split; [exact F1|]); (split; [exact F2|]); (split; [exact He'|]); (split; [exact Fm|]).
    + split; [reflexivity|]. split; reflexivity.
    + split; reflexivity.
    + split; [reflexivity | lia].
  - change (RD.fill_if false t) with t.
    split; [exact Hd|]. split; [exact Hm|]. split; [exact He|]. split; [reflexivity|].
    split; [reflexivity | lia].
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  The literal                                                           *)
(* ------------------------------------------------------------------------- *)

Theorem m_huff_emit : forall s1 p0 po pi,
  dst_rel s1 p0 po pi -> em_inv s1 -> mt_inv p0 -> 1 <= RD.ls_lookahead (RD.d_ls p0) ->
  snd (s5_huff_emit s1) = fst (rt_huff_emit p0)
  /\ dst_rel (fst (s5_huff_emit s1)) (snd (rt_huff_emit p0)) po pi
  /\ em_core (fst (s5_huff_emit s1))
  /\ (snd (s5_huff_emit s1) = false -> em_inv (fst (s5_huff_emit s1))).
Proof.
  intros s1 p0 po pi Hd He Hm Hla1.
  pose proof (mt_ms p0 Hm) as Hms.
  pose proof (RK.mi_room _ Hms) as Hrm. pose proof (RK.mi_str _ Hms) as Hss0.
  pose proof (mt_ws p0 Hm) as Hws. rewrite Hws in Hrm.
  (* match_length := 0 on both sides *)
  assert (Hd0 : dst_rel (DS.set_match_length s1 0) (RD.setD_ls (RD.setL_matchlen 0 (RD.d_ls p0)) p0) po pi).
  { pose proof Hd as Hd'. apply m_dst_split in Hd' as [Hl Hn].
    assert (Hl' : lz_rel s1 (RD.setD_ls (RD.d_ls p0) p0)) by (rewrite rt_setD_ls_eta; exact Hl).
    assert (Hd'' : dst_rel s1 (RD.setD_ls (RD.d_ls p0) p0) po pi) by (rewrite rt_setD_ls_eta; exact Hd).
    exact (m_lz_step s1 (DS.set_match_length s1 0) (RD.setD_ls (RD.d_ls p0) p0) (RD.setL_matchlen 0 (RD.d_ls p0))
             po pi Hd'' eq_refl (lz_set_match_length s1 p0 (RD.d_ls p0) 0 0 Hl' eq_refl)). }
  assert (He0 : em_inv (DS.set_match_length s1 0))
    by (exact (em_inv_frame s1 (DS.set_match_length s1 0)
                 (MFill2.m_em_of_nonlz s1 (DS.set_match_length s1 0) eq_refl) He)).
  pose proof Hd0 as Hd0'. apply m_dst_split in Hd0' as [Hl1 Hn1].
  pose proof (lzr_ss _ _ Hl1) as Ess. pose proof (lzr_win _ _ Hl1) as Hrw.
  cbn [RD.d_ls RD.setD_ls RD.setL_matchlen RD.ls_strstart RD.ls_window RD.ls_windowsize] in Ess, Hrw.
  rewrite Hws in Hrw. unfold arr_rel in Hrw.
  unfold s5_huff_emit, rt_huff_emit. cbv zeta.
  set (s1' := DS.set_match_length s1 0) in *.
  set (l0 := RD.setL_matchlen 0 (RD.d_ls p0)) in *.
  assert (Ew : arr_get (DS.ds_window s1') (DS.ds_strstart s1') = RD.ls_window l0 (RD.ls_strstart l0))
    by (rewrite Ess; subst l0; rt_ls; apply Hrw; lia).
  rewrite Ew.
  destruct (pair_tr_tally_lit s1' (RD.setD_ls l0 p0) po pi (RD.ls_window l0 (RD.ls_strstart l0)) Hd0 He0)
    as (T1 & T2 & T3 & T4).
  cbn [RD.d_cfg RD.d_ts RD.setD_ls] in T1, T2, T3, T4 |- *.
  destruct (STr.tr_tally_lit s1' (RD.ls_window l0 (RD.ls_strstart l0))) as [st bf] eqn:ET.
  destruct (RT.tr_tally_lit (RD.ls_window l0 (RD.ls_strstart l0)) (RC.dg_sym_end (RD.d_cfg p0)) (RD.d_ts p0))
    as [bf' ts'] eqn:ER.
  cbn [fst snd] in T1, T2, T3, T4 |- *. subst bf'.
  rewrite rt_ts_ls in T1. set (P1 := RD.setD_ts ts' p0) in *.
  pose proof T1 as T1'. apply m_dst_split in T1' as [Hlz Hnl].
  pose proof (lzr_la _ _ Hlz) as Ela'. pose proof (lzr_ss _ _ Hlz) as Ess'.
  cbn [RD.d_ls RD.setD_ls] in Ela', Ess'.
  assert (C1 : lz_rel (DS.set_lookahead st (DS.ds_lookahead st - 1))
                      (RD.setD_ls (RD.setL_lookahead (RD.ls_lookahead l0 - 1) l0) P1))
    by (apply lz_set_lookahead; [exact Hlz | rewrite Ela'; reflexivity]).
  assert (C2 : lz_rel (DS.set_strstart (DS.set_lookahead st (DS.ds_lookahead st - 1))
                         (DS.ds_strstart (DS.set_lookahead st (DS.ds_lookahead st - 1)) + 1))
                      (RD.setD_ls (RD.setL_strstart (RD.ls_strstart l0 + 1)
                                     (RD.setL_lookahead (RD.ls_lookahead l0 - 1) l0)) P1))
    by (apply lz_set_strstart; [exact C1 | rewrite ds_strstart__set_lookahead, Ess'; reflexivity]).
  split; [reflexivity|].
  set (sfin := DS.set_strstart (DS.set_lookahead st (DS.ds_lookahead st - 1))
                 (DS.ds_strstart (DS.set_lookahead st (DS.ds_lookahead st - 1)) + 1)) in *.
  assert (Hvf : nonlz_view sfin = nonlz_view st) by reflexivity.
  split.
  - change (RD.setD_ls (RD.setL_strstart (RD.ls_strstart l0 + 1) (RD.setL_lookahead (RD.ls_lookahead l0 - 1) l0)) P1)
      with (RD.setD_ls (RD.setL_strstart (RD.ls_strstart l0 + 1) (RD.setL_lookahead (RD.ls_lookahead l0 - 1) l0))
              (RD.setD_ls l0 P1)).
    eapply m_lz_step; [exact T1 | exact Hvf | exact C2].
  - split; [exact (em_core_frame st _ (MFill2.m_em_of_nonlz _ _ Hvf) T3)|].
    intros E. exact (em_inv_frame st _ (MFill2.m_em_of_nonlz _ _ Hvf) (T4 E)).
Qed.

(** RT's literal, field by field. *)
Lemma rt_huff_emit_facts : forall p0,
  mt_inv p0 -> 1 <= RD.ls_lookahead (RD.d_ls p0) -> emit_facts p0 (snd (rt_huff_emit p0)).
Proof.
  intros p0 Hm Hla1.
  unfold rt_huff_emit. cbv zeta. cbn [snd].
  constructor; cbn [RD.d_cfg RD.d_wrap RD.d_ls RD.d_strm RD.setD_ls RD.setD_ts]; rt_ls;
    try reflexivity; try lia.
  all: constructor; reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 4.  Group R's invariants across a trip                                    *)
(* ------------------------------------------------------------------------- *)

(** A trip that leaves [head], [prev], [insert] and the window size alone, moves [strstart] up and keeps
    [strstart + lookahead], keeps the chain invariant: every chain entry below the old [strstart] is below the new. *)
Lemma ms_inv_adv : forall p t',
  RK.ms_inv p -> RD.d_cfg t' = RD.d_cfg p ->
  RD.ls_head (RD.d_ls t') = RD.ls_head (RD.d_ls p) -> RD.ls_prev (RD.d_ls t') = RD.ls_prev (RD.d_ls p) ->
  RD.ls_insert (RD.d_ls t') = RD.ls_insert (RD.d_ls p) ->
  RD.ls_windowsize (RD.d_ls t') = RD.ls_windowsize (RD.d_ls p) ->
  RD.ls_strstart (RD.d_ls p) <= RD.ls_strstart (RD.d_ls t') ->
  RD.ls_strstart (RD.d_ls t') + RD.ls_lookahead (RD.d_ls t')
    = RD.ls_strstart (RD.d_ls p) + RD.ls_lookahead (RD.d_ls p) ->
  0 <= RD.ls_lookahead (RD.d_ls t') ->
  RK.ms_inv t'.
Proof.
  intros p t' Hp Ec Eh Epv Ei Ews Hss Hsum Hla.
  destruct Hp as [C1 C2 C3 C4 C5 C6 C7 C8 C9 C10].
  unfold MsDefs.ms_chain_ok, MsDefs.ms_prev_cl in C1. destruct C1 as [Ch Cp].
  constructor; rewrite ?Ec, ?Ews; try assumption; try lia.
  unfold MsDefs.ms_chain_ok, MsDefs.ms_prev_cl. rewrite ?Ec, Eh, Epv. split.
  - intros i Hi. destruct (Ch i Hi) as [A [B|B]]; split; [exact A | left; exact B | exact A | right; lia].
  - (* J2-G2 batch: the reachable-slot clause, monotone in strstart *)
    destruct Cp as [WS [Ph Pq]]. exists WS. split; [exact Ph|].
    intros q Hq. destruct (Pq q Hq) as (A & B & C). split; [exact A|]. split; [exact B|].
    destruct C as [C|[C D]]; [left; exact C | right; split; [lia | exact D]].
Qed.

(** ... and so does a flush, which moves only [block_start] (and the output side). *)
Lemma ms_inv_fb : forall last t, RK.ms_inv t -> RK.ms_inv (snd (RD.flush_block last t)).
Proof.
  intros last t Hm. destruct (rt_fb_frame last t) as [FR FL].
  apply (ms_inv_adv t _ Hm (rf_cfg _ _ FR)); rewrite FL; rt_ls; try reflexivity; try lia.
  exact (RK.mi_look _ Hm).
Qed.

(** The trip's end state, with or without its flush, keeps [mt_inv]. *)
Lemma mt_inv_huff_end : forall p0 t',
  mt_inv p0 -> emit_facts p0 t' ->
  RD.ls_head (RD.d_ls t') = RD.ls_head (RD.d_ls p0) -> RD.ls_prev (RD.d_ls t') = RD.ls_prev (RD.d_ls p0) ->
  RD.ls_matchlen (RD.d_ls t') = 0 ->
  mt_inv t'.
Proof.
  intros p0 t' Hm Ef Eh Epv Eml0.
  pose proof Ef as [EF Ew Ehw Ema Eml Epl Esum Eadv Ela Ebs Ems Eins Ews].
  pose proof (mt_ma p0 Hm) as Hma0. pose proof (mt_ml p0 Hm) as Hml0.
  assert (Hms : RK.ms_inv t')
    by (apply (ms_inv_adv p0 t' (mt_ms p0 Hm) (rf_cfg _ _ EF) Eh Epv Eins Ews); lia).
  apply (mt_inv_trip p0 t' Hm Hms).
  - intros Hq. rewrite (rf_cfg _ _ EF) in Hq. pose proof (mt_fast p0 Hm Hq) as [_ HF2].
    unfold MsDefs.ms_fast_inv. rewrite Eml0, Epl. change RC.MIN_MATCH with 3 in *. lia.
  - intros _. unfold MsDefs.ms_slow_inv. rewrite Eml0. change RC.MIN_MATCH with 3. split; [left; lia | lia].
  - exact EF.
  - exact Ew.
  - exact Ehw.
  - rewrite Ema. destruct Hma0 as [M|[M1 M2]]; [left; exact M | right; split; [exact M1 | lia]].
  - lia.
  - rewrite Epl. exact (proj2 Hml0).
  - exact Esum.
  - lia.
  - left; exact Ebs.
  - intros Hq. exfalso. rewrite Eml0 in Hq. change RC.MIN_MATCH with 3 in Hq. lia.
  - intros Hq. change RC.MIN_MATCH with 3 in Hq. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* 5.  One trip                                                              *)
(* ------------------------------------------------------------------------- *)

Theorem m_huff_step : forall s t po pi flush,
  dst_rel s t po pi -> mt_inv t -> em_inv s ->
  fstep_rel t po pi (msr t) (SBlk.deflate_huff_body s flush) (RD.dh_step flush t).
Proof.
  intros s t po pi flush Hd Hm He.
  destruct (m_huff_early s t po pi flush Hd Hm He) as (E1 & E2 & E3 & E5 & E6).
  cbv zeta in E1, E2, E3, E5, E6.
  rewrite m_s5_huff_body_shape. unfold RD.dh_step. change Base.Z_NO_FLUSH with 0.
  set (p0 := RD.dh_fill t) in *.
  destruct (s5_huff_early s flush) as [s' [o|]] eqn:EE; cbn [fst snd] in E1, E3, E6.
  - destruct o as [| |b]; [destruct E6 | |].
    + (* LBreak *)
      destruct E6 as [C1 C2]. rewrite C1, C2. cbn [fstep_rel].
      split; [exact E1|]. split; [exact E2 | exact E3].
    + (* LRet need_more *)
      destruct E6 as (Eb & C1 & C2). subst b. rewrite C1, C2. cbn [fstep_rel].
      split; [reflexivity|]. split; [exact E1|]. split; [exact E2|]. intros _. exact E3.
  - destruct E6 as (C1 & Hla1). rewrite C1. cbv iota. rewrite m_rt_dh_body_shape.
    destruct (m_huff_emit s' p0 po pi E1 E3 E2 Hla1) as (X1 & X2 & X3 & X4).
    pose proof (rt_huff_emit_facts p0 E2 Hla1) as Ef.
    pose proof (fb_lz_of_emit p0 _ E2 Ef) as Hfb.
    assert (Ehd : RD.ls_head (RD.d_ls (snd (rt_huff_emit p0))) = RD.ls_head (RD.d_ls p0)) by reflexivity.
    assert (Epv : RD.ls_prev (RD.d_ls (snd (rt_huff_emit p0))) = RD.ls_prev (RD.d_ls p0)) by reflexivity.
    assert (Eml0 : RD.ls_matchlen (RD.d_ls (snd (rt_huff_emit p0))) = 0) by reflexivity.
    destruct (s5_huff_emit s') as [s3 bf] eqn:ES.
    destruct (rt_huff_emit p0) as [bf' t3] eqn:ER.
    cbn [fst snd] in X1, X2, X3, X4, Ef, Hfb, Ehd, Epv, Eml0 |- *. subst bf'.
    pose proof (mt_inv_huff_end p0 t3 E2 Ef Ehd Epv Eml0) as Hmt3.
    pose proof Ef as [EF Ew Ehw Ema Eml Epl Esum Eadv Ela Ebs Ems Eins Ews].
    unfold rt_flush_step, s5_flush_step.
    destruct bf.
    + (* a flush *)
      destruct (pair_flush_block s3 t3 po pi 0 X2 X3 Hfb ltac:(lia)) as (Y1 & Y2 & Y3).
      destruct (rt_fb_frame 0 t3) as [FF FL].
      pose proof (s5_flush_none_avail s3 0) as Hnav.
      pose proof (mt_inv_flush_block 0 t3 Hmt3) as Hmt4.
      destruct (SBlk.flush_block s3 0) as [s4 r5] eqn:EF5.
      destruct (RD.flush_block 0 t3) as [r4 t4] eqn:EF4.
      cbn [fst snd] in Y1, Y2, Y3, FF, FL, Hnav, Hmt4.
      destruct r5 as [bs|]; cbn [option_map] in Y2; subst r4; cbn [fstep_rel].
      * split; [reflexivity|]. split; [exact Y1|]. split; [exact Hmt4 | exact Y3].
      * split; [exact Y1|]. split; [exact Hmt4|]. split; [exact (Y3 (Hnav eq_refl))|].
        split; [|rewrite (rf_cfg _ _ FF), (rf_cfg _ _ EF); subst p0; apply dh_fill_cfg].
        unfold msr. rewrite (rf_in _ _ FF), FL. rt_ls. rewrite (rf_in _ _ EF). lia.
    + (* no flush *)
      cbn [fstep_rel].
      split; [exact X2|]. split; [exact Hmt3|]. split; [exact (X4 eq_refl)|].
      split; [|rewrite (rf_cfg _ _ EF); subst p0; apply dh_fill_cfg].
      unfold msr. rewrite (rf_in _ _ EF). lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* 6.  The loop, the tail, the whole call                                    *)
(* ------------------------------------------------------------------------- *)

Theorem m_huff_loop : forall n m s t po pi flush,
  dst_rel s t po pi -> mt_inv t -> em_inv s ->
  msr t < Z.of_nat n -> msr t < Z.of_nat m ->
  floop_rel po pi (SBlk.deflate_huff_loop n s flush) (RD.dh_loop m flush t).
Proof.
  induction n as [|n IH]; intros m s t po pi flush Hd Hm He Hn Hmm;
    pose proof (msr_nonneg t Hm) as H0; [lia|].
  destruct m as [|m]; [lia|].
  pose proof (m_huff_step s t po pi flush Hd Hm He) as Hs.
  cbn [SBlk.deflate_huff_loop RD.dh_loop].
  destruct (SBlk.deflate_huff_body s flush) as [s' [| |bs]];
    destruct (RD.dh_step flush t) as [t'|bs' t'|t']; cbn [fstep_rel] in Hs; try contradiction.
  - destruct Hs as (H1 & H2 & H3 & H4 & H5).
    apply IH; try assumption; lia.
  - exact Hs.
  - exact Hs.
Qed.

Lemma rt_tail_huff_shape : forall flush t,
  RD.ds_tail flush false false t = rt_tail_core flush (RD.setD_ls (RD.setL_insert 0 (RD.d_ls t)) t).
Proof. intros flush t. reflexivity. Qed.

Theorem m_huff_tail : forall s t po pi flush,
  dst_rel s t po pi -> mt_inv t -> em_inv s ->
  let s2 := DS.set_insert s 0 in
  bs_of (snd (SBlk.deflate_tail s2 flush)) = fst (RD.ds_tail flush false false t)
  /\ dst_rel (fst (SBlk.deflate_tail s2 flush)) (snd (RD.ds_tail flush false false t)) po pi
  /\ mt_inv (snd (RD.ds_tail flush false false t))
  /\ (DS.cs_avail_out (DS.ds_strm (fst (SBlk.deflate_tail s2 flush))) <> 0 ->
      em_inv (fst (SBlk.deflate_tail s2 flush))).
Proof.
  intros s t po pi flush Hd Hm He s2. subst s2. rewrite rt_tail_huff_shape.
  pose proof (RK.mi_str _ (mt_ms t Hm)) as Hst.
  destruct (m_tail_insert s t po pi 0 0 Hd Hm He eq_refl ltac:(lia)) as (J1 & J2 & J3).
  exact (m_tail_core _ _ po pi flush J1 J2 (em_inv_core _ J3)).
Qed.

Theorem m_deflate_huff : forall s t pre_out pre_in flush,
  dst_rel s t pre_out pre_in -> mt_inv t -> em_inv s ->
  bs_of (snd (SBlk.deflate_huff s flush)) = fst (RD.deflate_huff flush t)
  /\ dst_rel (fst (SBlk.deflate_huff s flush)) (snd (RD.deflate_huff flush t)) pre_out pre_in
  /\ mt_inv (snd (RD.deflate_huff flush t))
  /\ (DS.cs_avail_out (DS.ds_strm (fst (SBlk.deflate_huff s flush))) <> 0 ->
      em_inv (fst (SBlk.deflate_huff s flush))).
Proof.
  intros s t po pi flush Hd Hm He.
  pose proof (msr_nonneg t Hm) as H0. unfold msr in H0.
  assert (Hn : msr t < Z.of_nat (SBlk.lz_fuel s)).
  { pose proof Hd as (_ & Hl & _). unfold SBlk.lz_fuel, msr.
    rewrite (MFill4.m_avail_zlen s t po pi Hd), (lzr_la _ _ Hl). lia. }
  assert (Hf : msr t < Z.of_nat (RD.ds_fuel t)) by (unfold RD.ds_fuel, msr; lia).
  pose proof (m_huff_loop _ _ s t po pi flush Hd Hm He Hn Hf) as HL.
  unfold SBlk.deflate_huff, RD.deflate_huff.
  destruct (SBlk.deflate_huff_loop (SBlk.lz_fuel s) s flush) as [s1 [b|]];
    destruct (RD.dh_loop (RD.ds_fuel t) flush t) as [[b'|] t1]; cbn [floop_rel] in HL; try contradiction.
  - exact HL.
  - destruct HL as (H1 & H2 & H3). exact (m_huff_tail s1 t1 po pi flush H1 H2 H3).
Qed.

Print Assumptions m_deflate_huff.
