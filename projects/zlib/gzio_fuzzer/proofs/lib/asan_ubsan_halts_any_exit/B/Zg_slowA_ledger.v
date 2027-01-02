(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel FlushBlockModel RefDeflSafeW RefDeflFast1 RefDeflFastM RefDeflFast6 RefDeflSlow2 RefDeflSlow3 RefDeflSlow6 BoundSlow DeflateOverlay.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefDeflStored2 RefDeflStored4 RefDeflStored5 RefDeflStored6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_slow_frame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface Zlib_iface Z_defl_iface Z_trees_iface Z_slowA_ledger Zg_defl_ifaceA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Zg_slowA_ledger () := KReplay.lz_vm "##KxI99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00C!tMeB?Zg_slowA_ledger3SLEC!tD+4Init9Datatypes4negbC56Stdlib6ZArith6BinInt1Z3eqbK!u#?1I!t#<bool!uGh!vn1?set_block_start!u2=leb!tLt9ds_w_size!t%t:set_insert!t&t<set_str!vP%!u0xwindow!t&t;set_matches!zH@2!sD=8positive!sKI3!u;g6ZIface7arr_upd!zGy!w9l!t|&9arr_slic!{Du8cs_inpu!z<u7ds_strm!~g=su!~gu:cs_next_in!{Zu!uH%!}cy>!yO+!#4u$!#6=<t!vTvds!~''!zun8arr_bli!#8Z=ad!}9y!#7Vl:!t%&Blk3MIN!v=n6wrap32!sxf!#?A36SLE_upK!#>C05Logic2eq!#>]>prod!#@~x2GS!}Iucs_avail!~Nj>RefDeflStored67st_wupd!{#<2le!#CI<andb!#3-w!#BE,I!xQ73and00!tg<3fstK!xoA1!sc=sndK!tC<!s^3!sA%5proj1!vc>!#3$=p!#<8o<!}&%_range!yGv9st_slide3".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Definition ledgerW (BW k : Z) (X : deflate_state) : Prop :=
  0 <= k /\ 16383 * k <= BW /\ 0 <= cs_avail_in (ds_strm X) /\ 0 <= ds_match_available X /\ 16383 * k + 3 * za_W X <= BW.
(* what a walk's return continuations get: the W bound, and the spend within the whole budget *)
Definition retW (BW FO k : Z) (X : deflate_state) : Prop :=
  16383 * k <= BW + 49149 * FO /\ 16383 * k + 3 * za_W X <= BW + 49149 * FO.

Lemma ledgerW_k : forall BW k X, ledgerW BW k X -> 0 <= k.
Proof. intros BW k X (K & _ & _ & _ & _). exact K. Qed.

Lemma ledgerW_ai : forall BW k X, ledgerW BW k X -> 0 <= cs_avail_in (ds_strm X).
Proof. intros BW k X (_ & _ & A & _ & _). exact A. Qed.

Lemma ledgerW_ma : forall BW k X, ledgerW BW k X -> 0 <= ds_match_available X.
Proof. intros BW k X (_ & _ & _ & M & _). exact M. Qed.

(* W at least its symbols and lookahead *)
Lemma ledgerW_low : forall BW k X, ledgerW BW k X -> ds_sym_next X / 3 + ds_lookahead X <= za_W X.
Proof. intros BW k X (_ & _ & A & M & _). unfold za_W. lia. Qed.

Lemma ledgerW_kle : forall BW BUD k X, ledgerW BW k X -> BW <= 16383 * BUD -> k <= BUD.
Proof. intros BW BUD k X (_ & K & _ & _ & _) B. lia. Qed.

Lemma ledgerW_step : forall BW k X Y, ledgerW BW k X -> 0 <= cs_avail_in (ds_strm Y) -> 0 <= ds_match_available Y ->
  za_W Y <= za_W X -> ledgerW BW k Y.
Proof. intros BW k X Y (K & K2 & _ & _ & L) A M E. unfold ledgerW. lia. Qed.

(* a full block: W lower by 16383, 3 credits *)
Lemma ledgerW_flush : forall BW k X Y, ledgerW BW k X -> 16383 <= za_W X -> 0 <= cs_avail_in (ds_strm Y) -> 0 <= ds_match_available Y ->
  za_W Y + 16383 <= za_W X -> ledgerW BW (k + ZA_TRFB_COST) Y.
Proof. intros BW k X Y (K & K2 & _ & _ & L) WX A M E. unfold ledgerW, ZA_TRFB_COST. lia. Qed.

Lemma ledgerW_credit : forall BW BUD k X, ledgerW BW k X -> BW <= 16383 * BUD -> 16383 <= za_W X -> k + ZA_TRFB_COST <= BUD.
Proof. intros BW BUD k X (K & _ & _ & _ & L) B E. unfold ZA_TRFB_COST. lia. Qed.

Lemma ledgerW_ret : forall BW FO k X, ledgerW BW k X -> 0 <= FO -> retW BW FO k X.
Proof. intros BW FO k X (K & K2 & _ & _ & L) F. unfold retW. lia. Qed.

(* the tail block: paid by FO = 1 *)
Lemma ledgerW_tail : forall BW FO BUD k X Y, ledgerW BW k X -> BW + 49149 * FO <= 16383 * BUD -> 1 <= FO ->
  za_W Y <= za_W X -> k + ZA_TRFB_COST <= BUD /\ retW BW FO (k + ZA_TRFB_COST) Y.
Proof. intros BW FO BUD k X Y (K & K2 & _ & _ & L) B F E. unfold retW, ZA_TRFB_COST. lia. Qed.
(* za_same's credit part, its last conjunct (at either width: RT_ART adds rt_vsh before it) *)
Lemma za_same_credit : forall (RT : rt_sig) (Σ0 Σc : rts RT) k, za_same RT Σ0 Σc k -> rt_credit RT Σ0 - k <= rt_credit RT Σc.
Proof. intros RT Σ0 Σc k H. unfold za_same in H. decompose [and] H. assumption. Qed.

Lemma credit_of_same : forall (RT : rt_sig) (Σ0 Σc : rts RT) BUD k, za_same RT Σ0 Σc k -> BUD <= rt_credit RT Σ0 ->
  k + ZA_TRFB_COST <= BUD -> ZA_TRFB_COST <= rt_credit RT Σc.
Proof. intros RT Σ0 Σc BUD k SAME H0 H1. pose proof (za_same_credit RT Σ0 Σc k SAME). lia. Qed.

Lemma ledgerW_init : forall d, 0 <= cs_avail_in (ds_strm d) -> 0 <= ds_match_available d -> 0 <= za_W d -> ledgerW (3 * za_W d) 0 d.
Proof. intros d A M W0. unfold ledgerW. lia. Qed.

Lemma za_W_nonneg : forall X, 0 <= ds_sym_next X -> 0 <= ds_lookahead X -> 0 <= cs_avail_in (ds_strm X) -> 0 <= ds_match_available X ->
  0 <= za_W X.
Proof. intros X H1 H2 H3 H4. unfold za_W. pose proof (Z.div_pos (ds_sym_next X) 3 H1 ltac:(lia)). lia. Qed.

Lemma wpre_budget : forall d fo, 3 * za_W d + 49149 * fo <= 16383 * za_wpre d fo.
Proof.
  intros d fo. unfold za_wpre.
  pose proof (Z.div_mod (3 * za_W d + 49149 * fo + 16382) 16383 ltac:(lia)) as E.
  pose proof (Z.mod_pos_bound (3 * za_W d + 49149 * fo + 16382) 16383 ltac:(lia)) as M. lia.
Qed.

Lemma wpost_of_ret : forall d d' fo k, 16383 * k + 3 * za_W d' <= 3 * za_W d + 49149 * fo -> k <= za_wpost d d' fo.
Proof. intros d d' fo k H. unfold za_wpost. apply Z.div_le_lower_bound; lia. Qed.

(* a walk's spend, from its return: within za_wpost (the post) and within za_wpre (the credit it was given) *)
Lemma ret_cost : forall d d' fo k, retW (3 * za_W d) fo k d' -> k <= Z.min (za_wpost d d' fo) (za_wpre d fo).
Proof.
  intros d d' fo k [H1 H2]. apply Z.min_glb; [apply wpost_of_ret; exact H2|].
  pose proof (wpre_budget d fo). lia.
Qed.

Lemma tail_forced_one : forall t flush, flush = Z_FINISH \/ ds_sym_next t <> 0 -> tail_forced t flush = 1.
Proof.
  intros t flush [H|H]; unfold tail_forced; [rewrite H; reflexivity|].
  replace (ds_sym_next t =? 0) with false by (symmetry; apply Z.eqb_neq; exact H). destruct (flush =? Z_FINISH); reflexivity.
Qed.

Lemma tail_forced_range : forall t flush, 0 <= tail_forced t flush <= 1.
Proof. intros t flush. unfold tail_forced. destruct (_ || _); lia. Qed.

Lemma loop_forced_range : forall r pre flush, 0 <= loop_forced r pre flush <= 1.
Proof. intros r pre flush. unfold loop_forced. destruct (snd r); [lia| apply tail_forced_range]. Qed.

Lemma AI_SF : forall s s', SF s' = SF s -> cs_avail_in (ds_strm s') = cs_avail_in (ds_strm s).
Proof. intros s s' E. unfold SF in E. congruence. Qed.

(* W of the model's steps *)
Lemma za_W_same : forall X Y, ds_sym_next Y = ds_sym_next X -> ds_lookahead Y = ds_lookahead X ->
  cs_avail_in (ds_strm Y) = cs_avail_in (ds_strm X) -> ds_match_available Y = ds_match_available X -> za_W Y = za_W X.
Proof. intros X Y E1 E2 E3 E4. unfold za_W. rewrite E1, E2, E3, E4. reflexivity. Qed.

Lemma za_W_sym3 : forall X Y, ds_sym_next Y = ds_sym_next X + 3 -> za_W Y = za_W X + 1 + (ds_lookahead Y - ds_lookahead X)
  + (cs_avail_in (ds_strm Y) - cs_avail_in (ds_strm X)) + (ds_match_available Y - ds_match_available X).
Proof.
  intros X Y E. unfold za_W. rewrite E. replace (ds_sym_next X + 3) with (ds_sym_next X + 1 * 3) by lia.
  rewrite Z.div_add by lia. lia.
Qed.

Lemma W_avail0 : forall X, ds_match_available X = 0 -> za_W (avail0_st X) = za_W X.
Proof.
  intros X MA. unfold za_W.
  change (ds_sym_next (avail0_st X)) with (ds_sym_next X). change (ds_lookahead (avail0_st X)) with (ds_lookahead X - 1).
  change (cs_avail_in (ds_strm (avail0_st X))) with (cs_avail_in (ds_strm X)). change (ds_match_available (avail0_st X)) with 1. lia.
Qed.

Lemma W_ltail : forall X, za_W (ltail_st X) = za_W X - 1.
Proof.
  intros X. unfold za_W.
  change (ds_sym_next (ltail_st X)) with (ds_sym_next X). change (ds_lookahead (ltail_st X)) with (ds_lookahead X - 1).
  change (cs_avail_in (ds_strm (ltail_st X))) with (cs_avail_in (ds_strm X)).
  change (ds_match_available (ltail_st X)) with (ds_match_available X). lia.
Qed.

Lemma W_slit1 : forall X, za_W (slit1 X) = za_W X + 1.
Proof.
  intros X. rewrite (za_W_sym3 X (slit1 X) (proj1 (SNE_slit1 X))).
  change (ds_lookahead (slit1 X)) with (ds_lookahead X). change (cs_avail_in (ds_strm (slit1 X))) with (cs_avail_in (ds_strm X)).
  change (ds_match_available (slit1 X)) with (ds_match_available X). lia.
Qed.

(* Field facts are stated against the fields of a variable state: the kernel then checks them by reducing one side,
   never by comparing two large state terms (a `change` between two such terms passed the tactic check and then hung
   the kernel at Qed). *)
Lemma F_break1 : forall X, ds_lookahead (break1_st X) = ds_lookahead X /\ cs_avail_in (ds_strm (break1_st X)) = cs_avail_in (ds_strm X)
  /\ ds_match_available (break1_st X) = 0.
Proof. intros X. split; [reflexivity| split; reflexivity]. Qed.

Lemma SN_break1 : forall X, ds_sym_next (break1_st X) = ds_sym_next X + 3.
Proof. intros X. unfold break1_st, slit1. dsred. lia. Qed.

Lemma W_break1 : forall X, za_W (break1_st X) = za_W X + 1 - ds_match_available X.
Proof.
  intros X. destruct (F_break1 X) as (E1 & E2 & E3).
  rewrite (za_W_sym3 X _ (SN_break1 X)), E1, E2, E3. lia.
Qed.

Lemma F_ltail : forall X, ds_sym_next (ltail_st X) = ds_sym_next X /\ cs_avail_in (ds_strm (ltail_st X)) = cs_avail_in (ds_strm X)
  /\ ds_match_available (ltail_st X) = ds_match_available X.
Proof. intros X. split; [reflexivity| split; reflexivity]. Qed.

Lemma W_tail_st : forall X, za_W (tail_st X) = za_W X.
Proof. intros X. apply za_W_same; reflexivity. Qed.

Lemma W_hash_st : forall X, za_W (hash_st X) = za_W X.
Proof. intros X. apply za_W_same; reflexivity. Qed.

Lemma W_prev_st : forall X, za_W (prev_st X) = za_W X.
Proof. intros X. apply za_W_same; reflexivity. Qed.

Lemma W_st_lm : forall s hh, za_W (st_lm s hh) = za_W s.
Proof.
  intros s hh. unfold st_lm. destruct (sl_lm_cond s hh); [| reflexivity]. cbv zeta.
  destruct (longest_match_ms s hh) as (ms & E). rewrite E. destruct (sl_filter _); apply za_W_same; reflexivity.
Qed.

Lemma W_fill : forall X fl, za_W (fst (st_fill X fl)) = za_W X.
Proof.
  intros X fl. unfold st_fill. pose proof (fill_window_keep X) as K. unfold fw_keep in K.
  destruct (_ <? _); [| reflexivity].
  destruct K as (_ & _ & _ & _ & _ & _ & _ & K8 & _ & _ & _ & _ & _ & K14 & _ & _ & _ & _ & _ & _ & K21).
  cbv zeta. unfold za_W. destruct (_ && _); [| destruct (_ =? 0)]; cbn [fst]; rewrite K8, K14; lia.
Qed.

Lemma MA_fill : forall X fl, ds_match_available (fst (st_fill X fl)) = ds_match_available X.
Proof.
  intros X fl. unfold st_fill. pose proof (fill_window_keep X) as K. unfold fw_keep in K.
  destruct (_ <? _); [| reflexivity].
  destruct K as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & K14 & _).
  cbv zeta. destruct (_ && _); [| destruct (_ =? 0)]; cbn [fst]; exact K14.
Qed.

Lemma MA_st_lm : forall s hh, ds_match_available (st_lm s hh) = ds_match_available s.
Proof.
  intros s hh. unfold st_lm. destruct (sl_lm_cond s hh); [| reflexivity]. cbv zeta.
  destruct (longest_match_ms s hh) as (ms & E). rewrite E. destruct (sl_filter _); reflexivity.
Qed.

Lemma AI_fill : forall X fl, (ds_lookahead X < MIN_LOOKAHEAD -> fw_wf 32768 32768 X) -> 0 <= cs_avail_in (ds_strm X) ->
  0 <= cs_avail_in (ds_strm (fst (st_fill X fl))).
Proof.
  intros X fl FW A0. unfold st_fill. destruct (Z.ltb_spec (ds_lookahead X) MIN_LOOKAHEAD) as [Hl|Hl]; [| exact A0].
  pose proof (fill_window_facts 32768 32768 X (FW Hl) Hl) as F. cbv zeta in F. destruct F as (HW' & _).
  pose proof (wf_ai _ _ _ HW') as AI. cbv zeta. destruct (_ && _); [| destruct (_ =? 0)]; cbn [fst]; lia.
Qed.

(* the fill that leaves lookahead 0 has read all the input (the tail's avail_in = 0, Q2) *)
Lemma AI_fill_break : forall X fl, (ds_lookahead X < MIN_LOOKAHEAD -> fw_wf 32768 32768 X) ->
  snd (st_fill X fl) = Some LBreak -> ds_lookahead (fst (st_fill X fl)) = 0 /\ cs_avail_in (ds_strm (fst (st_fill X fl))) = 0.
Proof.
  intros X fl FW. unfold st_fill. destruct (Z.ltb_spec (ds_lookahead X) MIN_LOOKAHEAD) as [Hl|Hl]; [| cbn [snd]; discriminate].
  pose proof (fill_window_facts 32768 32768 X (FW Hl) Hl) as F. cbv zeta in F. destruct F as (_ & _ & _ & _ & _ & DR).
  cbv zeta. destruct (_ && _); [cbn [snd]; discriminate|].
  destruct (Z.eqb_spec (ds_lookahead (fill_window X)) 0) as [E|E]; cbn [fst snd]; [| discriminate].
  intros _. split; [exact E|]. apply DR. rewrite E. unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH. lia.
Qed.

(* flush_block_only empties the symbol buffer and keeps lookahead, avail_in and the held literal *)
Definition LMA (s : deflate_state) : Z * Z * Z := (ds_lookahead s, ds_match_available s, cs_avail_in (ds_strm s)).

Lemma keeps_LMA : keeps LMA true true.
Proof. constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end; match goal with ss : deflate_state |- _ => destruct ss; reflexivity end. Qed.

Lemma LMA_tfb : forall u buf len last, LMA (tr_flush_block u buf len last) = LMA u.
Proof. intros. rewrite (k_tr_flush_block LMA keeps_LMA). unfold tfb_X0. destruct (_ && _); [destruct u|]; reflexivity. Qed.

Lemma LMA_tr_flush_bits : forall u, LMA (tr_flush_bits u) = LMA u.
Proof. intros u. destruct (tr_flush_bits_cases u) as [E|[E|E]]; rewrite E; reflexivity. Qed.

Lemma LMA_flush_pending : forall u, LMA (flush_pending u) = LMA u.
Proof.
  intros u. rewrite flush_pending_eq. cbv zeta. rewrite <- (LMA_tr_flush_bits u). generalize (tr_flush_bits u). intros t.
  destruct (_ =? 0); [reflexivity|]. unfold fp_tail. cbv zeta. destruct (_ =? 0); reflexivity.
Qed.

Lemma W_flush_pending : forall s, za_W (flush_pending s) = za_W s.
Proof.
  intros s. pose proof (LMA_flush_pending s) as E. pose proof (SN_flush_pending s) as E4. unfold LMA in E. unfold SN in E4.
  injection E as E1 E2 E3. apply za_W_same; assumption.
Qed.

Lemma SNMA_flush_pending : forall s, ds_sym_next (flush_pending s) = ds_sym_next s /\ ds_match_available (flush_pending s) = ds_match_available s.
Proof.
  intros s. pose proof (LMA_flush_pending s) as E. pose proof (SN_flush_pending s) as E4. unfold LMA in E. unfold SN in E4.
  injection E as E1 E2 E3. split; assumption.
Qed.

Lemma LMA_set_block_start : forall s v, LMA (set_block_start s v) = LMA s.
Proof. intros s v. reflexivity. Qed.

Lemma LMA_fbo : forall X last, LMA (flush_block_only X last) = LMA X.
Proof. intros X last. rewrite fbo_unfold, LMA_flush_pending, LMA_set_block_start, LMA_tfb. reflexivity. Qed.

Lemma W_fbo : forall X last, za_W (flush_block_only X last) = za_W X - ds_sym_next X / 3.
Proof.
  intros X last. pose proof (LMA_fbo X last) as E. unfold LMA in E. injection E as F1 F2 F3.
  unfold za_W. rewrite SN_flush_block_only, F1, F2, F3. rewrite Z.div_0_l by lia. lia.
Qed.

Lemma AI_fbo : forall X last, cs_avail_in (ds_strm (flush_block_only X last)) = cs_avail_in (ds_strm X).
Proof. intros X last. pose proof (LMA_fbo X last) as E. unfold LMA in E. injection E as F1 F2 F3. exact F3. Qed.

Lemma LA_fbo : forall X last, ds_lookahead (flush_block_only X last) = ds_lookahead X /\ ds_match_available (flush_block_only X last) = ds_match_available X.
Proof. intros X last. pose proof (LMA_fbo X last) as E. unfold LMA in E. injection E as F1 F2 F3. split; assumption. Qed.

(* the slow walk's match: tally_dist, lookahead - (prev_length - 1), the insert loop, match_available := 0 *)
Lemma LAAI_slow_insert : forall n s mi, ds_lookahead (deflate_slow_insert n s mi) = ds_lookahead s
  /\ ds_strm (deflate_slow_insert n s mi) = ds_strm s.
Proof.
  induction n as [|n IH]; intros s mi; [split; reflexivity|].
  cbn [deflate_slow_insert]. unfold insert_string.
  destruct (ds_strstart (set_strstart s (ds_strstart s + 1)) <=? mi); dsred; (destruct (negb _); [rewrite (proj1 (IH _ mi)), (proj2 (IH _ mi))|]; dsred; split; reflexivity).
Qed.

Lemma LA_tally_dist : forall X d l, ds_lookahead (fst (tr_tally_dist X d l)) = ds_lookahead X
  /\ ds_prev_length (fst (tr_tally_dist X d l)) = ds_prev_length X.
Proof. intros X d l. split; reflexivity. Qed.

Lemma LAMA_st_sdist : forall X, ds_lookahead (fst (st_sdist X)) = wrap32 (ds_lookahead X - (ds_prev_length X - 1))
  /\ ds_match_available (fst (st_sdist X)) = 0.
Proof.
  intros X. unfold st_sdist. destruct (tr_tally_dist X _ _) as [s1 b] eqn:ET.
  destruct (LA_tally_dist X (wrap32 (ds_strstart X - 1 - ds_prev_match X)) (ds_prev_length X - 3)) as [E1 E2].
  rewrite ET in E1, E2. cbn [fst] in E1, E2 |- *.
  split; [| reflexivity].
  match goal with |- ds_lookahead (set_strstart (set_match_length (set_match_available (deflate_slow_insert ?n ?s3 ?mi) 0) 2) _) = _ =>
    transitivity (ds_lookahead s3); [exact (proj1 (LAAI_slow_insert n s3 mi))|] end.
  transitivity (wrap32 (ds_lookahead s1 - (ds_prev_length s1 - 1))); [reflexivity|]. rewrite E1, E2. reflexivity.
Qed.

Lemma W_sdist : forall X, 0 <= ds_lookahead X - (ds_prev_length X - 1) < 2^32 ->
  za_W (fst (st_sdist X)) = za_W X + 2 - ds_prev_length X - ds_match_available X.
Proof.
  intros X R. destruct (LAMA_st_sdist X) as [E1 E2]. destruct (SNE_st_sdist X) as (E3 & _ & _).
  assert (E4 : cs_avail_in (ds_strm (fst (st_sdist X))) = cs_avail_in (ds_strm X)) by (pose proof (SF_st_sdist' X) as E; unfold SF in E; congruence).
  rewrite (za_W_sym3 X _ E3), E1, E2, E4. rewrite wrap32_id by exact R. lia.
Qed.

Lemma AI_sdist : forall X, cs_avail_in (ds_strm (fst (st_sdist X))) = cs_avail_in (ds_strm X).
Proof. intros X. pose proof (SF_st_sdist' X) as E. unfold SF in E. congruence. Qed.

(* deflate_stored keeps the lookahead, the symbols and the held literal, and only reads input: its W does not grow.
   SLE a X: X has a's lookahead, symbols and held literal, and at most a's input left.  The stage lemmas follow
   RefDeflStored6's decomposition of deflate_stored; each is stated on a state variable. *)
Definition GS (s : deflate_state) : Z * Z * Z := (ds_lookahead s, ds_sym_next s, ds_match_available s).

Lemma keeps_GS : keeps GS true false.
Proof. constructor; intros; try discriminate; try match goal with tt : tree_id |- _ => destruct tt end; match goal with ss : deflate_state |- _ => destruct ss; reflexivity end. Qed.

Definition SLE (a X : deflate_state) : Prop := GS X = GS a /\ 0 <= cs_avail_in (ds_strm X) <= cs_avail_in (ds_strm a).

Lemma SLE_refl : forall s, 0 <= cs_avail_in (ds_strm s) -> SLE s s.
Proof. intros s A. split; [reflexivity| lia]. Qed.
Lemma SLE_ai : forall a X, SLE a X -> 0 <= cs_avail_in (ds_strm X).
Proof. intros a X (_ & A & _). exact A. Qed.
Lemma SLE_trans : forall a b c, SLE a b -> SLE b c -> SLE a c.
Proof. intros a b c (E1 & A1 & B1) (E2 & A2 & B2). split; [congruence| lia]. Qed.
Lemma SLE_W : forall a X, SLE a X -> za_W X <= za_W a.
Proof. intros a X (E & A & B). unfold GS in E. injection E as E1 E2 E3. unfold za_W. rewrite E1, E2, E3. lia. Qed.

Lemma SLE_up : forall a X Y, SLE a X -> GS Y = GS X -> cs_avail_in (ds_strm Y) = cs_avail_in (ds_strm X) -> SLE a Y.
Proof. intros a X Y (E1 & A1 & B1) E2 E3. split; [congruence| lia]. Qed.

Lemma SLE_tsb : forall a X buf len last, SLE a X -> SLE a (tr_stored_block X buf len last).
Proof.
  intros a X buf len last H. apply (SLE_up a X _ H); [exact (k_tr_stored_block GS true false keeps_GS eq_refl X buf len last)|].
  rewrite (k_tr_stored_block ds_strm true true keeps_strm eq_refl X buf len last). reflexivity.
Qed.

Lemma SLE_fp : forall a X, SLE a X -> SLE a (flush_pending X).
Proof.
  intros a X H. pose proof (LMA_flush_pending X) as E. pose proof (SN_flush_pending X) as E4. unfold LMA in E. unfold SN in E4.
  injection E as E1 E2 E3. apply (SLE_up a X _ H); [unfold GS; rewrite E1, E2, E4; reflexivity| exact E3].
Qed.

Lemma SLE_bs : forall a X v, SLE a X -> SLE a (set_block_start X v).
Proof. intros a X v H. apply (SLE_up a X _ H); reflexivity. Qed.

Lemma SLE_patch : forall a X len, SLE a X -> SLE a (RefDeflStored2.sb_patch X len).
Proof. intros a X len H. apply (SLE_up a X _ H); reflexivity. Qed.

Lemma SLE_lcopy : forall a X len, SLE a X -> SLE a (RefDeflStored4.st_lcopy X len).
Proof. intros a X len H. apply (SLE_up a X _ H); reflexivity. Qed.

Lemma SLE_hw : forall a X, SLE a X -> SLE a (RefDeflStored5.hw_st X).
Proof. intros a X H. unfold RefDeflStored5.hw_st. destruct (_ <? _); [apply (SLE_up a X _ H); reflexivity| exact H]. Qed.

Lemma SLE_rb0 : forall X dst n, 0 <= n -> 0 <= cs_avail_in (ds_strm X) -> SLE X (fst (read_buf X dst n)).
Proof.
  intros X dst n N A. unfold read_buf. cbv zeta.
  destruct (Z.ltb_spec n (cs_avail_in (ds_strm X))) as [E1|E1]; cbv beta iota.
  - destruct (Z.eqb_spec n 0) as [E2|E2]; cbv beta iota; [apply SLE_refl; exact A|].
    destruct dst; cbn [fst]; repeat match goal with |- context [if ?c then _ else _] => destruct c end;
      (split; [reflexivity| cbn; lia]).
  - destruct (Z.eqb_spec (cs_avail_in (ds_strm X)) 0) as [E2|E2]; cbv beta iota; [apply SLE_refl; exact A|].
    destruct dst; cbn [fst]; repeat match goal with |- context [if ?c then _ else _] => destruct c end;
      (split; [reflexivity| cbn; lia]).
Qed.

Lemma SLE_rb : forall a X dst n, SLE a X -> 0 <= n -> SLE a (fst (read_buf X dst n)).
Proof. intros a X dst n H N. exact (SLE_trans a X _ H (SLE_rb0 X dst n N (SLE_ai _ _ H))). Qed.

Lemma SLE_rdo : forall a X n, SLE a X -> 0 <= n -> SLE a (RefDeflStored6.st_rdo X n).
Proof.
  intros a X n H N. unfold RefDeflStored6.st_rdo. destruct (negb (n =? 0)); [| exact H]. cbv zeta.
  destruct (read_buf X RB_next_out n) as [Y m] eqn:ER. cbv beta iota.
  assert (SY : SLE a Y) by (replace Y with (fst (read_buf X RB_next_out n)) by (rewrite ER; reflexivity); apply SLE_rb; assumption).
  apply (SLE_up a Y _ SY); reflexivity.
Qed.

Lemma SLE_fillw : forall a X have, SLE a X -> 0 <= have -> SLE a (RefDeflStored6.st_fillw X have).
Proof.
  intros a X have H N. unfold RefDeflStored6.st_fillw. destruct (negb (have =? 0)); [| exact H]. cbv zeta.
  destruct (read_buf X (RB_window (ds_strstart X)) have) as [Y m] eqn:ER. cbv beta iota.
  assert (SY : SLE a Y)
    by (replace Y with (fst (read_buf X (RB_window (ds_strstart X)) have)) by (rewrite ER; reflexivity); apply SLE_rb; assumption).
  apply (SLE_up a Y _ SY); reflexivity.
Qed.

Lemma SLE_emit1 : forall a X flush, SLE a X -> SLE a (RefDeflStored6.st_emit1 X flush).
Proof. intros a X flush H. unfold RefDeflStored6.st_emit1. apply SLE_fp. apply SLE_patch. apply SLE_tsb. exact H. Qed.

Lemma SLE_copy : forall a X left len, SLE a X -> 0 <= len ->
  SLE a (fst (RefDeflStored6.st_copy X left len)) /\ 0 <= snd (RefDeflStored6.st_copy X left len).
Proof.
  intros a X left len H N. unfold RefDeflStored6.st_copy. destruct (negb (left =? 0)); cbn [fst snd].
  - split; [apply SLE_lcopy; exact H|]. unfold RefDeflStored2.lc_len. destruct (Z.ltb_spec len left); cbv beta iota; lia.
  - split; [exact H| exact N].
Qed.

Lemma SLE_body : forall s flush mb, 0 <= cs_avail_in (ds_strm s) -> SLE s (fst (fst (deflate_stored_body s flush mb))).
Proof.
  intros s flush mb A. rewrite RefDeflStored6.deflate_stored_body_eq.
  destruct (cs_avail_out (ds_strm s) <? RefDeflStored2.sb_hdr s) eqn:E1; [cbn [fst]; apply SLE_refl; exact A|].
  destruct (RefDeflStored2.sb_brk s flush mb); [cbn [fst]; apply SLE_refl; exact A|].
  apply Z.ltb_ge in E1.
  assert (L0 : 0 <= RefDeflStored2.sb_len s).
  { unfold RefDeflStored2.sb_len, RefDeflStored2.sb_len1. cbv zeta.
    pose proof (wrap32_range (RefDeflStored2.sb_left s + cs_avail_in (ds_strm s))) as WR.
    repeat match goal with |- context [if ?c then _ else _] => destruct c end; lia. }
  pose proof (SLE_emit1 s s flush (SLE_refl s A)) as S3.
  destruct (SLE_copy s _ (RefDeflStored2.sb_left s) _ S3 L0) as [S4 L4]. cbv zeta.
  destruct (RefDeflStored6.st_copy (RefDeflStored6.st_emit1 s flush) (RefDeflStored2.sb_left s) (RefDeflStored2.sb_len s)) as [s4 len'] eqn:EC.
  cbn [fst snd] in S4, L4 |- *. apply SLE_rdo; assumption.
Qed.

Lemma SLE_loop : forall fuel s flush mb, 0 <= cs_avail_in (ds_strm s) -> SLE s (fst (deflate_stored_loop fuel s flush mb)).
Proof.
  induction fuel as [|f IH]; intros s flush mb A; [apply SLE_refl; exact A|].
  rewrite RefDeflStored6.sloop_S. pose proof (SLE_body s flush mb A) as SB.
  destruct (deflate_stored_body s flush mb) as [[s1 last] broke] eqn:EB. cbn [fst] in SB |- *.
  destruct broke; [exact SB|]. destruct (last =? 0); [| exact SB].
  apply (SLE_trans s s1 _ SB). apply IH. exact (SLE_ai _ _ SB).
Qed.

Lemma SLE_wupd : forall a X used, SLE a X -> SLE a (RefDeflStored6.st_wupd X used).
Proof.
  ltac2:(KReplay.run1z (kr_t_Zg_slowA_ledger ()) [] "##[_p%1p%2p%3p'2g0000S10Q10g001QS11g001oS12f2f1O2g003Gg003ef1g004BS13O2O1S14g004`S15Q15Q12f!s-%0f0g005@S16!s6%g006aS17g007>S18f4O1f3!t#$8YS19g00:5S1:g00;SS1;g00<oS1<f4g00>LS1=g00>jg00?OS1>O1O1S1?O2S1@g00@4S1AQ!u'$AGS1BQ1@O1Q13g00BbS1C!sA%D7S1Dg00EQS1E!sI$S1FO1g00FjS1Gg00GGS1HQ1FO1Q18!sH&IO2Q1IO4O4O2S1J!s?$JO1O2S1Kg00HcS1LQ1K!s8%MQ19Q1:Q1;!um%Q17Q!t$$J@S1Nf4O1Q1Lf4O1O2f3O2S1O!v=+K`S1PQ1L!s_'Pg00L=S1Q!ss$:f4Q1G!sc&Q!v^%O2O2S1Rg00MYS1SQ11Q1BQ1RO1S1TQ13Q1T!t|$R!tD$!s-$O6O2S1UO1S1VQ1?O2Q1<Q1Ug00NmS1WQ1VQ1=Q!v~$2O2Q1Un010!s#$20101S1XO1S1Yg00OJS1ZQ1XO1O2!uk$XQ1YO2Q1X!sY1f4!s600S1[Q!wr$!tz$[!ti&!s-$C!s<$DQ1E!s7$S1\O1!uk$HQ1\!yE%f3!wO']Q1W!sa$]!s@%O2S1^!s:$ZQ1^O1S1_g00PeS1`f3g00R8S1a!st$8!sF$Q1_O2!u]%O2!u\3b!t$$b!wm$!u62O2f!xD%8f3O1f!vD$!{b'6Q!{U'f0!xw-<f5!w2$S1c!uq-c!z`$!ul1cO1S1d!ul,d!zG&!s>$eO2Q1e!uv'f!s?$f!z5%g!t~$g!wR+!z?3Q1Nf5!z:%5!uK%!u,&0Q!z21Q!z,+5!z,&!s]$8!s]%O2S1hQ!z$,hO1S1i!u<$i!t]$h!x=&h!z$'jO1S1k!z$,j!wh$k!y{1j!wE3lO1S1m!x8$l!uW%n!uM$lQ1mO2Q1l!yy25!yy3o!w--o!tb&o!yy3oO1S1p!w3,pO1f4!v:$!w%&q!yy'q!s@%O2S1r!yy'rO1S1sQ1`f4Q!yo,rO1Q1s!yo=t!sv$t!sE%f0g00SJS1uf5f4!yR$M!sF$M!wj$2g00TeS1vg00U?S1wQ1w!u5$!xT$!v5$xg00U_S1y!~m%Q1v!#5@$W6S1zQ1E!s=$1O2O6Q!#3p%!zf$7!t:$!y>0f0!x~B6!x~&6!x~%6!x~'{!x~-{O1S1|!x~$|!v,${!wB&{!x~'}O1S1~!{t%20!y%$}!vp$~!y%1}!vW221O1S22Q1ZQ21!{M'21Q22O2Q21!x~26!x~223!x~,23!tb%!s-%!x~-23O1S24!x~+24O1f5O2f5!x~&25!x~&25!s@%O2S26!x~&26O1S27Q1`f5!x~,26O1Q27!x~,S28!sh$8!xp'Q1n!w^,8!w^99!wU6!~4%Lf7!wU%7!wU&29!wU,29O1S2:Q13Q2:!t\$9!uq&9!wU&2;O1S2<!}U+2;Q1WQ2<!wR/S2=Q2;!wU3>!sn$!sI$Q2>!sD3?!w5-?!tB&?!w53?O1S2@!w5,@O1f6O2f6!w5'A!w5'A!s@%O2S2B!w5'BO1S2CQ1`f6!w5-BO1Q2C!w5/D!sh$D!w5+20!w5,9!w519!w8,<!w+&8!w+&8!w+%!w|&S2E!w+-EO1S2F!w+$F!tS$E!uh&E!w+'G!u'$QQ2GO1!{M02G!vX3H!s`$HO1S2IO2S2J!vh-J!s~&J!vh3JO1S2K!vh,KO1f7O2f7!vh'L!vh'L!s@%O2S2M!vh'MO1S2NQ1`f7!vh-MO1Q2N!vh/O!sh$O!zw,uf8!#3P29Q2=!sM$=O1S2PO2S2Q!u8-Q!u8&Q!u83QO1S2R!u8,R!xz3S!u8'S!xz,T!u8'TO1S2U!xz3TO1Q2U!u8/V!sh$VO1O2f5Q1vQ1xQ1y!|J%S2W!#6<$Q!#67$7!#67$S2XO6!ua;;!sv$!|R$YO2S2Z!ua-Z!ua&Z!ua3ZO1S2[!ua,[!ua3\!ua'\!ua,]!ua']O1S2^!ua3]O1Q2^!ua/_!sh$_!ua&2WQ2XO6i201bn0112001!z0%pB212!{|?2H!uK-HO1Q2I!uF1!zj$`!uF,`!z;3a!uF'a!z;,b!uF'bO1S2c!z;3bO1Q2c!uF/d!sh$d!z;?2=!tx-=O1Q2P!tx1!zR$e!tx,e!w@3f!tx'f!w@,g!tx'gO1S2h!w@3gO1Q2h!tx/i!sh$i!w@1!t~8;!t~-;O1Q2Y!t~1!yo$j!t~,j!t~3k!t~'k!t~,l!t~'lO1S2m!t~3lO1Q2m!t~/n!sh$n!t~1!y;7!yO81uf6f5!uN/f5!uM+!#EI,!uP/f5O1!uL+!s5'!#BX/2o!uP'o!#BX'2p!uP'pO1S2q!#BX12pO1Q2q!uP/r!sh$r!uP$3!~M,5O!#A`'!~J&5!#A[&!umO4f3f3f1!s~,3!s~43!s~80!sj'!td$!#=o$4!#JW'!#Jy%2O1f!#IC0<f2!#Am%s!yN-sO!#Jc32sO1S2t!yN,!s1$8!s>&uO2Q2u!w-'v!s?$v!#5@$w!vN$wO!#Jc>2!x@%!w+$!to%!#Dc?2!s]$!sV$!uL&!wa%x!#<-,xO1S2yQ13Q2y!t]$x!#69%x!#<-&zO1S2{!#@4+zQ1WQ2{!#<90z!#<92|O1S2}!yH$|!uJ'2|Q2}O2Q2|!#D`12!#D`2~!w'-~!t_&~!#7r2~O1S30!w0+30!w|%f1!v~&31!{-&31!s@%O2S32!{-&32O1S33Q1`f1!{-,32O1Q33!#J`;34!sv$!#V@$!u+2O2e!yl$g00XS!#ZV$O2ei211HpB0121i224used!s4$2i231X!s1$3i241a!s1$4o").
Qed.

Lemma SLE_slide3 : forall a X have, SLE a X -> 0 <= have ->
  SLE a (fst (RefDeflStored6.st_slide3 X have)) /\ 0 <= snd (RefDeflStored6.st_slide3 X have).
Proof.
  ltac2:(KReplay.run1z (kr_t_Zg_slowA_ledger ()) [] "##=Gp%1p'2g0000S10Q10g001QS11g001oS12f2f1O2g00YnS13g004BS14!s:&ZJg00K`S15f2g00W6S16g00EQS17f3O1O!sM%6ag007>S18f3O1g00ZhS19!sG$2!sG$4`S1:Q1:g00\HS1;Q12f6g00\cS1<Q10Q11!sD%U?S1=!s7%O2f0g00]@S1>!sI+!s/$5g00HcS1?!s7/L=S1@g00;SS1Ag00:5S1Bg005@S1Cf5g00FjS1DQ19f5O1Q18f5!tm%S1EQ1DQ1?Q1E!s?$!s-$!s@%Fg00MYS1GQ!vO$AGS1HQ1FO1S1IQ14Q1I!sV$FO1!sf$FO1O6O2S1JO1S1Kg00>LS1Lg00>jS1Mg00?OS1NO1O1S1OO2S1Pg00<oS1QQ1Jg00NmS1RQ1KQ1LQ!sN$2O2Q1Jn010!s#$20101S1SO1S1Tg00OJS1UQ1S!wN&8YS1VQ1SQ1TO2Q1S!s^1g00R8S1WQ1Rf4!u-$!s^$O1O4Q!w%'f5f4O4!s^00S1XO3O2Q13Q14g00]`S1Y!wX'!sA$!wq&^=S1ZQ12f5!w_+Q!wk-Q1@Q1AQ1BQ1Cf4!w:$9f4!wR%4!w8'[!wR'[!wR&[!s@'\Q!wM$Q1HQ1\O1S1]!wH$]!sL$\!wH&\!wH'^O1S1_Q1OO2Q1QQ1^Q1RQ1_!vw1^!vw3`O1S1aQ1UQ1`O1O2S1bQ1VQ1`Q1aO2Q1`!sW3c!v6'Q!vv%3!t\$!sb&dO1S1eO2S1fQ1b!u~$:Q12f7!v1%f0!t&$!v<76!v<&6!v<%6!uz'g!v<'g!v<&g!s@'h!v<-hO1S1i!tc$i!sL$h!v<&h!v<'jO1S1k!v<,j!v<$k!v</S1lQ1j!uf3m!sn$mO1O2Q1m!sD1O2f0Q1P!u^,8!uV+f0!t5$!uU'7!uU&7!uU%7!t@'n!uU'n!uU&n!s@'o!uU-oO1S1p!uU$p!sL$o!uU&o!uU'q!uE$@Q1qO1!x`1q!uG3r!s`$r!sF%!{+$SJS1sf7f6!u4$l!sF$lO1O2f4g00TeS1tQ1=!s%$1Q1!v#$!}4%U_!wo%S1uQ1t!sD$6Q17!s;$!s=$vO6Q!t%-j!t%$j!t%%Q1uQ1vO6i201bn0112001!ts%pB212!vx4r!w5%!su&l!sh,!s:+j!s:,!sw7!s:7g00^XQ1fg00_3Q1eg00_OQ1O!vc$M!s%1N!uM$!s$'!#86$_lQ1dO1O3O4Q!#84$5Q!#8/+!#7m'cQ1eO4S1w!#3^+Q!#3Y+!s<$O2S1xeQ!s&$!#3Z$f4!sR'f3O!#:U$!t3>f4f3O4S1y!t18y!t1'zeQ1ze!w69!t%$4!t%+g00aDf3f!s^${!s}8!s<$O2ei211NpB0121i221H!s1$2i234have!s4$3i241X!s1$4i251a!s1$5o").
Qed.

Lemma SLE_final : forall a X flush, SLE a X -> SLE a (fst (RefDeflStored6.st_final X flush)).
Proof.
  intros a X flush H. unfold RefDeflStored6.st_final. cbv zeta.
  destruct (_ || _); cbn [fst]; [apply SLE_fp; apply SLE_bs; apply SLE_tsb; exact H| exact H].
Qed.

Lemma SLE_post_hw : forall a X last flush, SLE a X -> SLE a (fst (RefDeflStored6.post_hw X last flush)).
Proof.
  intros a X last flush H. rewrite RefDeflStored6.post_hw_eq.
  destruct (negb (last =? 0)); [exact H|].
  destruct (_ && _); [exact H|].
  destruct (SLE_slide3 a X (wrap32 (ds_window_size X - ds_strstart X)) H (proj1 (wrap32_range _))) as [S4 N4].
  destruct (RefDeflStored6.st_slide3 X (wrap32 (ds_window_size X - ds_strstart X))) as [s4 have] eqn:ES.
  cbn [fst snd] in S4, N4. cbv beta iota.
  rewrite RefDeflStored6.post_slide_eq. apply SLE_final. apply SLE_hw. apply SLE_fillw; [exact S4|].
  unfold RefDeflStored5.fmin. destruct (_ <? _); cbv beta iota; [exact (SLE_ai _ _ S4)| exact N4].
Qed.

Lemma SLE_stored : forall s flush, 0 <= cs_avail_in (ds_strm s) -> SLE s (fst (deflate_stored s flush)).
Proof.
  intros s flush A. rewrite RefDeflStored6.deflate_stored_eq1.
  pose proof (SLE_loop (Z.to_nat (cs_avail_out (ds_strm s) + 1)) s flush (wrap32 (MIN (ds_pending_buf_size s - 5) (ds_w_size s))) A) as S1.
  destruct (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm s) + 1)) s flush (wrap32 (MIN (ds_pending_buf_size s - 5) (ds_w_size s))))
    as [s1 last] eqn:EL.
  cbn [fst] in S1. rewrite RefDeflStored6.post_loop_eq. apply SLE_post_hw. apply SLE_hw. apply SLE_wupd. exact S1.
Qed.

Lemma W_stored : forall s flush, 0 <= cs_avail_in (ds_strm s) -> za_W (fst (deflate_stored s flush)) <= za_W s.
Proof. intros s flush A. exact (SLE_W _ _ (SLE_stored s flush A)). Qed.
