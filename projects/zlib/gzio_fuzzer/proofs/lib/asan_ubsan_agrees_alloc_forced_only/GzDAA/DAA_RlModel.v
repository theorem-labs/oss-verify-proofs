(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefDeflFast6.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 227 of its 263 lines of code are new or changed and 510 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzDAA/DAA_RlModel.v of this fuzz target, with its module paths changed. *)
(** * GzDAA.DAA_RlModel: deflate_rle's model, unrolled the way the machine runs it, for gzio's ASan proofs

    The ASan twin of the plain [GzDA.Rl_model], [GzDA.Rl_scanm] and [GzDA.Rl_distm] (and the model lemmas of
    [GzDA.Rl_top] / [GzDA.Rl_scan]), over [DAA_Model] / [DAA_HfModel]: the loop's result [rle_res] (its tail is
    [DAA_HfModel.huff_tailres]), the body split at the fill test ([rle_body_eq]), the frame facts along the loop
    over the ASan tree's [P.Zg_slow_frame.SCFGg]; the run scan's rounds ([rcmp_round_mis], [rcmp_round_all]), the
    run length [rl_len] and the scan's state ([rl_scan_ok], [rl_scan_short]); the distance-1 match tally
    ([rdist1], [rdist2], [rl_tally_dist_eq]). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_slow_model Z_slow_frame Zg_slow_frame Zg_fast_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk DeflateOverlay FlushBlockModel FillWinModel
  SendModel RefFlushBlk13 RefDeflFast1 RefDeflFastM RefDeflFast2 RefDeflFast3 RefDeflFast6 RefDeflSafeW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAA Require Import DAA_Model DAA_HfModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** ** The loop *)

Definition rle_res (flush : Z) (f : nat) (X : deflate_state) : deflate_state * block_state :=
  match snd (deflate_rle_loop f X flush) with
  | Some bs => (fst (deflate_rle_loop f X flush), bs)
  | None => huff_tailres (fst (deflate_rle_loop f X flush)) flush
  end.

Lemma deflate_rle_res : forall s flush, deflate_rle s flush = rle_res flush (lz_fuel s) s.
Proof.
  intros s flush. unfold deflate_rle, rle_res, huff_tailres.
  destruct (deflate_rle_loop (lz_fuel s) s flush) as [s' [bs|]]; reflexivity.
Qed.

Lemma rl_loop_step : forall f s flush,
  deflate_rle_loop (S f) s flush
  = match snd (deflate_rle_body s flush) with
    | LCont => deflate_rle_loop f (fst (deflate_rle_body s flush)) flush
    | LBreak => (fst (deflate_rle_body s flush), None)
    | LRet bs => (fst (deflate_rle_body s flush), Some bs)
    end.
Proof.
  intros f s flush. cbn [deflate_rle_loop].
  destruct (deflate_rle_body s flush) as [s' o]. cbn [fst snd]. destruct o; reflexivity.
Qed.

Lemma rle_res_S : forall flush f X,
  rle_res flush (S f) X = match snd (deflate_rle_body X flush) with
                          | LCont => rle_res flush f (fst (deflate_rle_body X flush))
                          | LBreak => huff_tailres (fst (deflate_rle_body X flush)) flush
                          | LRet bs => (fst (deflate_rle_body X flush), bs)
                          end.
Proof. intros flush f X. unfold rle_res. rewrite rl_loop_step. destruct (snd (deflate_rle_body X flush)); reflexivity. Qed.

Definition rtail_safe (flush : Z) (f : nat) (X : deflate_state) : Prop :=
  match snd (deflate_rle_loop f X flush) with Some _ => True | None => hr_tail_ok 32768 (fst (deflate_rle_loop f X flush)) flush end.

Lemma rtail_safe_S : forall flush f X,
  rtail_safe flush (S f) X = match snd (deflate_rle_body X flush) with
                             | LCont => rtail_safe flush f (fst (deflate_rle_body X flush))
                             | LBreak => hr_tail_ok 32768 (fst (deflate_rle_body X flush)) flush
                             | LRet bs => True
                             end.
Proof. intros flush f X. unfold rtail_safe. rewrite rl_loop_step. destruct (snd (deflate_rle_body X flush)); reflexivity. Qed.

Lemma rle_loop_ok_S : forall ws hs f s flush,
  rle_loop_ok ws hs (S f) s flush
  = (rle_trip_ok ws hs s flush /\ match snd (deflate_rle_body s flush) with LCont => rle_loop_ok ws hs f (fst (deflate_rle_body s flush)) flush | _ => True end).
Proof. reflexivity. Qed.

Lemma rle_safe_open : forall d flush, rle_safe d flush -> ds_w_size d = 32768 -> ds_hash_size d = 32768 ->
  RefDeflFast1.DWF d /\ rle_loop_ok 32768 32768 (lz_fuel d) d flush /\ rtail_safe flush (lz_fuel d) d.
Proof. intros d flush (W & LK & T) E1 E2. rewrite E1, E2 in LK. rewrite E1 in T. split; [exact W|]. split; [exact LK| exact T]. Qed.

(** the body, split at the fill test as the machine runs it *)
Lemma rle_body_eq : forall s flush,
  deflate_rle_body s flush =
  match snd (rl_fill s flush) with
  | Some o => (fst (rl_fill s flush), o)
  | None => st_bflush (fst (rl_tally (rl_scan (fst (rl_fill s flush))))) (snd (rl_tally (rl_scan (fst (rl_fill s flush)))))
  end.
Proof.
  intros s flush. rewrite DeflateSafe.rl_body_eq. unfold DeflateSafe.rl_body.
  change (DeflateSafe.rl_fill s flush) with (rl_fill s flush).
  destruct (rl_fill s flush) as [s1 [o|]]; cbn [fst snd]; [reflexivity|].
  change (DeflateSafe.rl_tally (DeflateSafe.rl_run s1)) with (rl_tally (rl_scan s1)).
  destruct (rl_tally (rl_scan s1)) as [s3 b]. reflexivity.
Qed.

Lemma SF_rl_scan : forall s, SF (rl_scan s) = SF s.
Proof.
  intros s. unfold rl_scan. cbv zeta.
  destruct (_ && _); [|reflexivity].
  destruct (rle_cmpk _ _ _ _) as [scan ok]. destruct ok; [|reflexivity].
  destruct (_ <? _); reflexivity.
Qed.

Lemma SF_rl_tally : forall s, SF (fst (rl_tally s)) = SF s.
Proof.
  intros s. unfold rl_tally. destruct (MIN_MATCH <=? ds_match_length s); [|apply SF_st_lit].
  unfold tr_tally_dist. cbv zeta. reflexivity.
Qed.

Lemma rl_tally_snd : forall s, snd (rl_tally s) = (ds_sym_next s + 3 =? ds_sym_end s).
Proof.
  intros s. unfold rl_tally. destruct (MIN_MATCH <=? ds_match_length s); [|rewrite tally_lit_eq; reflexivity].
  unfold tr_tally_dist. cbv zeta. unfold set_Freq, Freq, sym_buf_set. cbn [tree_fc set_tree_fc fst snd]. dsred. f_equal. lia.
Qed.

Lemma rl_fill_frameg : forall inp X flush, SCFGg inp X -> (ds_lookahead X <= MAX_MATCH -> fw_wf 32768 32768 X) ->
  SCFGg inp (fst (rl_fill X flush)) /\ OUT (fst (rl_fill X flush)) = OUT X.
Proof.
  intros inp X flush C FW. unfold rl_fill.
  destruct (Z.leb_spec (ds_lookahead X) MAX_MATCH) as [E|NE]; [|split; [exact C| reflexivity]].
  destruct (SCFGg_fill inp X C (proj1 (wf_ai _ _ _ (FW E)))) as [C' O']. cbv zeta.
  destruct (_ && _); [|destruct (_ =? 0)]; split; assumption.
Qed.

Lemma rbody_frameg : forall inp X flush, SCFGg inp X -> rle_trip_ok 32768 32768 X flush ->
  SCFGg inp (fst (deflate_rle_body X flush)) /\ (OUT X <= OUT (fst (deflate_rle_body X flush)))%nat.
Proof.
  intros inp X flush C (_ & FW & _ & HOK). destruct (rl_fill_frameg inp X flush C FW) as [C1 O1]. rewrite rle_body_eq.
  destruct (snd (rl_fill X flush)) as [o|] eqn:EO; cbn [fst]; [split; [exact C1| rewrite O1; apply le_n]|].
  specialize (HOK eq_refl). rewrite <- O1. set (X1 := fst (rl_fill X flush)) in *. clearbody X1.
  cbv zeta in HOK. destruct HOK as (_ & _ & _ & _ & _ & FOK).
  pose proof (SF_rl_scan X1) as E2. pose proof (SF_rl_tally (rl_scan X1)) as E7.
  set (X7 := fst (rl_tally (rl_scan X1))) in *. clearbody X7.
  assert (E71 : SF X7 = SF X1) by (rewrite E7; exact E2).
  pose proof (SCFGg_SF _ _ _ E71 C1) as C7. pose proof (OUT_SF _ _ E71) as O7.
  rewrite st_bflush_fst. destruct (snd (rl_tally (rl_scan X1))).
  - split; [apply SCFGg_fbo; [exact C7| exact (FOK eq_refl)]|]. rewrite <- O7. apply fbo_out_mono.
  - split; [exact C7| rewrite O7; apply le_n].
Qed.

Lemma OUT_rres : forall inp flush f X, SCFGg inp X -> rle_loop_ok 32768 32768 f X flush ->
  (OUT X <= OUT (fst (rle_res flush f X)))%nat.
Proof.
  intros inp flush. induction f as [|f IH]; intros X C LOK; [destruct LOK|].
  rewrite rle_loop_ok_S in LOK. destruct LOK as [TOK LOK]. rewrite rle_res_S.
  destruct (rbody_frameg inp X flush C TOK) as [C' O'].
  destruct (snd (deflate_rle_body X flush)) as [| |bs].
  - eapply Nat.le_trans; [exact O'| apply IH; assumption].
  - eapply Nat.le_trans; [exact O'| apply OUT_htailres].
  - exact O'.
Qed.

(** ** The run scan *)

Definition rl_len (W : arr) (ss prev : Z) : Z := rle_cmp_loop 33%nat W prev (ss + 2) (ss + 258) - ss.

Lemma rcmpk_mis : forall k W prev sc j, (1 <= j <= k)%nat ->
  (forall t, 1 <= t < Z.of_nat j -> arr_get W (sc + t) = prev) ->
  arr_get W (sc + Z.of_nat j) <> prev ->
  rle_cmpk k W prev sc = (sc + Z.of_nat j, false).
Proof.
  induction k as [|k IH]; intros W prev sc j Hj HE HN; [lia|]. cbn [rle_cmpk].
  destruct (Nat.eq_dec j 1) as [->|NJ].
  - change (Z.of_nat 1) with 1 in *. destruct (Z.eqb_spec prev (arr_get W (sc + 1))) as [E|E]; [congruence|reflexivity].
  - rewrite (proj2 (Z.eqb_eq _ _) (eq_sym (HE 1 ltac:(lia)))).
    rewrite (IH W prev (sc + 1) (j - 1)%nat ltac:(lia)).
    + f_equal. lia.
    + intros t Ht. replace (sc + 1 + t) with (sc + (t + 1)) by lia. apply HE. lia.
    + replace (sc + 1 + Z.of_nat (j - 1)) with (sc + Z.of_nat j) by lia. exact HN.
Qed.

Lemma rcmpk_all : forall k W prev sc,
  (forall t, 1 <= t <= Z.of_nat k -> arr_get W (sc + t) = prev) ->
  rle_cmpk k W prev sc = (sc + Z.of_nat k, true).
Proof.
  induction k as [|k IH]; intros W prev sc HE; cbn [rle_cmpk]; [f_equal; lia|].
  rewrite (proj2 (Z.eqb_eq _ _) (eq_sym (HE 1 ltac:(lia)))). rewrite IH.
  - f_equal. lia.
  - intros t Ht. replace (sc + 1 + t) with (sc + (t + 1)) by lia. apply HE. lia.
Qed.

Lemma rcmp_round_mis : forall f W prev ss i j, (1 <= j <= 8)%nat ->
  (forall t, 1 <= t < Z.of_nat j -> arr_get W (ss + 2 + i + t) = prev) ->
  arr_get W (ss + 2 + i + Z.of_nat j) <> prev ->
  rle_cmp_loop (S f) W prev (ss + 2 + i) (ss + 258) = ss + 2 + i + Z.of_nat j.
Proof. intros f W prev ss i j Hj HE HN. cbn [rle_cmp_loop]. rewrite (rcmpk_mis 8 W prev _ j Hj HE HN). reflexivity. Qed.

Lemma rcmp_round_all : forall f W prev ss i,
  (forall t, 1 <= t <= 8 -> arr_get W (ss + 2 + i + t) = prev) ->
  rle_cmp_loop (S f) W prev (ss + 2 + i) (ss + 258)
  = if i + 10 <? 258 then rle_cmp_loop f W prev (ss + 2 + (i + 8)) (ss + 258) else ss + 2 + i + 8.
Proof.
  intros f W prev ss i HE. cbn [rle_cmp_loop]. rewrite (rcmpk_all 8 W prev _ HE). change (Z.of_nat 8) with 8. cbn [andb].
  replace (ss + 2 + i + 8 <? ss + 258) with (i + 10 <? 258) by (destruct (Z.ltb_spec (i + 10) 258); destruct (Z.ltb_spec (ss + 2 + i + 8) (ss + 258)); lia).
  destruct (i + 10 <? 258); [|reflexivity]. f_equal; lia.
Qed.

Lemma rcmpk_range : forall k W prev sc,
  fst (rle_cmpk k W prev sc) <= sc + Z.of_nat k
  /\ ((1 <= k)%nat -> sc + 1 <= fst (rle_cmpk k W prev sc))
  /\ (snd (rle_cmpk k W prev sc) = true -> fst (rle_cmpk k W prev sc) = sc + Z.of_nat k).
Proof.
  induction k as [|k IH]; intros W prev sc; cbn [rle_cmpk fst snd].
  - split; [lia|]. split; [lia| intros _; lia].
  - destruct (Z.eqb prev (arr_get W (sc + 1))).
    + destruct (IH W prev (sc + 1)) as (H1 & H2 & H3). split; [lia|]. split.
      * intros _. destruct k as [|k']; [cbn [rle_cmpk fst]; lia| specialize (H2 ltac:(lia)); lia].
      * intros E. rewrite (H3 E). lia.
    + cbn [fst snd]. split; [lia|]. split; [intros _; lia| discriminate].
Qed.

Lemma rcl_bound : forall f W prev sc strend (k : nat), (1 <= k)%nat -> (k <= f)%nat -> strend = sc + 8 * Z.of_nat k ->
  sc + 1 <= rle_cmp_loop f W prev sc strend <= strend.
Proof.
  induction f as [|f IH]; intros W prev sc strend k K1 KF E; [lia|]. cbn [rle_cmp_loop].
  pose proof (rcmpk_range 8 W prev sc) as (R1 & R2 & R3).
  destruct (rle_cmpk 8 W prev sc) as [sc' ok]. cbn [fst snd] in R1, R2, R3. specialize (R2 ltac:(lia)).
  change (Z.of_nat 8) with 8 in R1, R3.
  destruct ok; cbn [andb]; [|lia].
  specialize (R3 eq_refl). destruct (Z.ltb_spec sc' strend) as [LT|GE]; [|lia].
  destruct (IH W prev sc' strend (k - 1)%nat ltac:(lia) ltac:(lia) ltac:(lia)) as [B1 B2]. lia.
Qed.

Lemma rl_len_bound : forall W ss prev, 3 <= rl_len W ss prev <= 258.
Proof.
  intros W ss prev. unfold rl_len.
  destruct (rcl_bound 33 W prev (ss + 2) (ss + 258) 32 ltac:(lia) ltac:(lia) ltac:(lia)) as [B1 B2]. lia.
Qed.

(** the scan's state: a run of at least three (clamped to the lookahead), or match_length 0 *)
Definition rl_clamp (la len : Z) : Z := if la <? len then la else len.

Lemma clamp_ge : forall la len, la <= len -> rl_clamp la len = la.
Proof. intros la len H. unfold rl_clamp. destruct (Z.ltb_spec la len); lia. Qed.
Lemma clamp_lt : forall la len, len < la -> rl_clamp la len = len.
Proof. intros la len H. unfold rl_clamp. destruct (Z.ltb_spec la len); lia. Qed.

Lemma ml_la : forall s v, ds_lookahead (set_match_length s v) = ds_lookahead s. Proof. reflexivity. Qed.
Lemma ml_ss : forall s v, ds_strstart (set_match_length s v) = ds_strstart s. Proof. reflexivity. Qed.
Lemma ml_win : forall s v, ds_window (set_match_length s v) = ds_window s. Proof. reflexivity. Qed.
Lemma ml_ml : forall s v, ds_match_length (set_match_length s v) = v. Proof. reflexivity. Qed.
Lemma ml_ml2 : forall s v w, set_match_length (set_match_length s v) w = set_match_length s w. Proof. reflexivity. Qed.

Lemma rl_scan_ok : forall X,
  MIN_MATCH <= ds_lookahead X -> 0 < ds_strstart X ->
  rle_cmpk 3 (ds_window X) (arr_get (ds_window X) (ds_strstart X - 1)) (ds_strstart X - 1) = (ds_strstart X + 2, true) ->
  rl_scan X = set_match_length X (rl_clamp (ds_lookahead X) (rl_len (ds_window X) (ds_strstart X) (arr_get (ds_window X) (ds_strstart X - 1)))).
Proof.
  intros X H1 H2 E. unfold rl_scan. cbv zeta. rewrite !ml_la, !ml_ss, !ml_win.
  replace (MIN_MATCH <=? ds_lookahead X) with true by (symmetry; apply Z.leb_le; exact H1).
  replace (0 <? ds_strstart X) with true by (symmetry; apply Z.ltb_lt; exact H2). cbn [andb].
  rewrite E. cbv beta iota zeta. rewrite !ml_la, !ml_ml, !ml_ml2.
  unfold rl_clamp, rl_len, MAX_MATCH.
  replace (258 - (ds_strstart X + 258 - rle_cmp_loop 33 (ds_window X) (arr_get (ds_window X) (ds_strstart X - 1)) (ds_strstart X + 2) (ds_strstart X + 258)))
    with (rle_cmp_loop 33 (ds_window X) (arr_get (ds_window X) (ds_strstart X - 1)) (ds_strstart X + 2) (ds_strstart X + 258) - ds_strstart X) by lia.
  destruct (_ <? _); reflexivity.
Qed.

Lemma rl_scan_short : forall X,
  (ds_lookahead X < MIN_MATCH \/ ds_strstart X <= 0
   \/ snd (rle_cmpk 3 (ds_window X) (arr_get (ds_window X) (ds_strstart X - 1)) (ds_strstart X - 1)) = false) ->
  rl_scan X = set_match_length X 0.
Proof.
  intros X H. unfold rl_scan. cbv zeta. rewrite !ml_la, !ml_ss, !ml_win.
  destruct H as [H|[H|H]].
  - replace (MIN_MATCH <=? ds_lookahead X) with false by (symmetry; apply Z.leb_gt; exact H). reflexivity.
  - replace (0 <? ds_strstart X) with false by (symmetry; apply Z.ltb_ge; exact H). rewrite andb_false_r. reflexivity.
  - destruct (_ && _); [|reflexivity].
    destruct (rle_cmpk 3 _ _ _) as [sc ok]. cbn [snd] in H. subst ok. reflexivity.
Qed.

(** the scan only sets match_length *)
Lemma rl_scan_ml : forall s, rl_scan s = set_match_length s (ds_match_length (rl_scan s)).
Proof.
  intros s. unfold rl_scan. cbv zeta.
  destruct (_ && _); [|reflexivity].
  destruct (rle_cmpk _ _ _ _) as [scan ok]. destruct ok; [|reflexivity].
  destruct (_ <? _); reflexivity.
Qed.
Lemma rl_scan_la : forall s, ds_lookahead (rl_scan s) = ds_lookahead s. Proof. intros s. rewrite (rl_scan_ml s) at 1. reflexivity. Qed.
Lemma rl_scan_ss : forall s, ds_strstart (rl_scan s) = ds_strstart s. Proof. intros s. rewrite (rl_scan_ml s) at 1. reflexivity. Qed.

Lemma rl_tally_lit : forall s, ds_match_length s < MIN_MATCH -> rl_tally s = (tlit1 s, ds_sym_next s + 3 =? ds_sym_end s).
Proof.
  intros s H. unfold rl_tally. replace (MIN_MATCH <=? ds_match_length s) with false by (symmetry; apply Z.leb_gt; exact H).
  apply tally_lit_eq.
Qed.

(** ** The distance-1 match tally *)

Definition rdist1 (X : deflate_state) : deflate_state :=
  let sn := ds_sym_next X in
  let lb := ds_lit_bufsize X in
  let dist := wrap16 1 in
  let len := wrap8 (ds_match_length X - 3) in
  let X1 := set_sym_next X (sn + 1) in
  let X2 := set_pending_buf X1 (arr_set (ds_pending_buf X) (lb + sn) (wrap8 dist)) in
  let X3 := set_sym_next X2 (sn + 2) in
  let X4 := set_pending_buf X3 (arr_set (ds_pending_buf X2) (lb + sn + 1) (wrap8 (Z.shiftr dist 8))) in
  let X5 := set_sym_next X4 (sn + 3) in
  let X6 := set_pending_buf X5 (arr_set (ds_pending_buf X4) (lb + sn + 2) (wrap8 len)) in
  let code := arr_get length_code_a len + 257 in
  set_dyn_ltree_fc X6 (arr_set (ds_dyn_ltree_fc X) code (wrap16 (arr_get (ds_dyn_ltree_fc X) code + 1))).

Definition rdist2 (X : deflate_state) : deflate_state :=
  let dc := arr_get dist_code_a 0 in
  let X1 := set_dyn_dtree_fc X (arr_set (ds_dyn_dtree_fc X) dc (wrap16 (arr_get (ds_dyn_dtree_fc X) dc + 1))) in
  set_match_length (set_strstart (set_lookahead X1 (ds_lookahead X - ds_match_length X)) (ds_strstart X + ds_match_length X)) 0.

Lemma rl_dcode0 : d_code (wrap16 (wrap16 1 - 1)) = arr_get dist_code_a 0.
Proof. reflexivity. Qed.

Lemma rl_tally_dist_eq : forall Y, MIN_MATCH <= ds_match_length Y ->
  fst (rl_tally Y) = rdist2 (rdist1 Y) /\ snd (rl_tally Y) = Z.eqb (ds_sym_next Y + 3) (ds_sym_end Y).
Proof.
  intros Y H. unfold rl_tally. replace (MIN_MATCH <=? ds_match_length Y) with true by (symmetry; apply Z.leb_le; exact H).
  unfold tr_tally_dist, MIN_MATCH, LITERALS. cbv zeta. unfold set_Freq, Freq, sym_buf_set. cbn [tree_fc set_tree_fc fst snd].
  rewrite rl_dcode0.
  split.
  - unfold rdist2, rdist1. cbv zeta. dsred. symmetry. mpeel.
  - dsred. f_equal. lia.
Qed.
