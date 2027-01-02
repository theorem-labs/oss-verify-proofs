(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2027-01: the faster lia of WalkLia.v is loaded. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Zp_slow_model Zp_slow_frame Zgp_slow_frame Zgp_fast_model Zgp_huff_model.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk DeflateOverlay FlushBlockModel FillWinModel SendModel RefFlushBlk13 RefDeflFast1 RefDeflFastM RefDeflFast2 RefDeflFast3 RefDeflFast6 DeflateSafe RefDeflSafeL4.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import WalkLia.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma rl_fill_fst : forall s flush, fst (rl_fill s flush) = if ds_lookahead s <=? MAX_MATCH then fill_window s else s.
Proof.
  intros s flush. unfold rl_fill. destruct (ds_lookahead s <=? MAX_MATCH); [|reflexivity].
  destruct (_ && _); [reflexivity|]. destruct (ds_lookahead (fill_window s) =? 0); reflexivity.
Qed.

Lemma rl_body_eq2 : forall s flush,
  rl_body s flush = match snd (rl_fill s flush) with
                    | Some o => (fst (rl_fill s flush), o)
                    | None => st_bflush (fst (rl_tally (rl_run (fst (rl_fill s flush))))) (snd (rl_tally (rl_run (fst (rl_fill s flush)))))
                    end.
Proof.
  intros s flush. unfold rl_body. destruct (rl_fill s flush) as [s1 e]. cbn [fst snd].
  destruct e as [o|]; [reflexivity|]. destruct (rl_tally (rl_run s1)) as [s3 b]. reflexivity.
Qed.

Definition rtail_safe (flush : Z) (f : nat) (X : deflate_state) : Prop :=
  match snd (deflate_rle_loop f X flush) with Some _ => True | None => tail0_ok fb_safe (fst (deflate_rle_loop f X flush)) flush end.

Definition rle_safe (d : deflate_state) (flush : Z) : Prop := DWF d /\ rle_ok fb_safe d flush.

Lemma rle_safe_open : forall d flush, rle_safe d flush ->
  DWF d /\ rl_loop_ok fb_safe (lz_fuel d) d flush /\ rtail_safe flush (lz_fuel d) d
  /\ lz_keeps d (fst (deflate_rle d flush)) /\ DOK (fst (deflate_rle d flush)).
Proof. intros d flush (W & LK & T & K & D). unfold rtail_safe. split; [exact W|]. split; [exact LK|]. split; [exact T|]. split; [exact K| exact D]. Qed.

Definition rle_tailres (s1 : deflate_state) (flush : Z) : deflate_state * block_state :=
  deflate_tail (set_insert s1 0) flush.

Definition rle_res (flush : Z) (f : nat) (X : deflate_state) : deflate_state * block_state :=
  match snd (deflate_rle_loop f X flush) with
  | Some bs => (fst (deflate_rle_loop f X flush), bs)
  | None => rle_tailres (fst (deflate_rle_loop f X flush)) flush
  end.

Lemma deflate_rle_res : forall s flush, deflate_rle s flush = rle_res flush (lz_fuel s) s.
Proof.
  intros s flush. unfold deflate_rle, rle_res, rle_tailres.
  destruct (deflate_rle_loop (lz_fuel s) s flush) as [s' r]. cbn [fst snd]. destruct r; reflexivity.
Qed.

Lemma rloop_step' : forall f s flush,
  deflate_rle_loop (S f) s flush
  = match snd (rl_body s flush) with
    | LCont => deflate_rle_loop f (fst (rl_body s flush)) flush
    | LBreak => (fst (rl_body s flush), None)
    | LRet bs => (fst (rl_body s flush), Some bs)
    end.
Proof.
  intros f s flush. cbn [deflate_rle_loop]. rewrite rl_body_eq.
  destruct (rl_body s flush) as [s' o]. cbn [fst snd]. destruct o; reflexivity.
Qed.

Lemma rle_res_S : forall flush f X,
  rle_res flush (S f) X = match snd (rl_body X flush) with
                          | LCont => rle_res flush f (fst (rl_body X flush))
                          | LBreak => rle_tailres (fst (rl_body X flush)) flush
                          | LRet bs => (fst (rl_body X flush), bs)
                          end.
Proof. intros flush f X. unfold rle_res. rewrite rloop_step'. destruct (snd (rl_body X flush)); reflexivity. Qed.

Lemma rtail_safe_S : forall flush f X,
  rtail_safe flush (S f) X = match snd (rl_body X flush) with
                             | LCont => rtail_safe flush f (fst (rl_body X flush))
                             | LBreak => tail0_ok fb_safe (fst (rl_body X flush)) flush
                             | LRet bs => True
                             end.
Proof. intros flush f X. unfold rtail_safe. rewrite rloop_step'. destruct (snd (rl_body X flush)); reflexivity. Qed.

Lemma OUT_rtailres : forall s1 flush, (OUT s1 <= OUT (fst (rle_tailres s1 flush)))%nat.
Proof. intros s1 flush. exact (OUT_htailres s1 flush). Qed.

Definition rtd1 (X : deflate_state) : deflate_state :=
  let sn := ds_sym_next X in
  let lb := ds_lit_bufsize X in
  let len := wrap8 (ds_match_length X - 3) in
  let X1 := set_sym_next X (sn + 1) in
  let X2 := set_pending_buf X1 (arr_set (ds_pending_buf X) (lb + sn) (wrap8 1)) in
  let X3 := set_sym_next X2 (sn + 2) in
  let X4 := set_pending_buf X3 (arr_set (ds_pending_buf X2) (lb + sn + 1) (wrap8 0)) in
  let X5 := set_sym_next X4 (sn + 3) in
  let X6 := set_pending_buf X5 (arr_set (ds_pending_buf X4) (lb + sn + 2) (wrap8 len)) in
  let code := arr_get length_code_a len + 257 in
  set_dyn_ltree_fc X6 (arr_set (ds_dyn_ltree_fc X) code (wrap16 (arr_get (ds_dyn_ltree_fc X) code + 1))).

Definition rtd2 (X : deflate_state) : deflate_state :=
  set_match_length
    (set_strstart
       (set_lookahead (set_dyn_dtree_fc X (arr_set (ds_dyn_dtree_fc X) 0 (wrap16 (arr_get (ds_dyn_dtree_fc X) 0 + 1))))
                      (ds_lookahead X - ds_match_length X))
       (ds_strstart X + ds_match_length X))
    0.

Lemma d_code_0 : d_code 0 = 0.
Proof. reflexivity. Qed.

Local Ltac mleaf := first [ reflexivity | lia | progress f_equal; mleaf ].
Local Ltac mpeel :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [mpeel | mleaf]
  | |- @eq deflate_state (set_pending_buf (set_sym_next _ _) _) (set_sym_next _ _) =>
      etransitivity; [apply swap_pb_sn|]; mpeel
  | |- @eq deflate_state (set_sym_next (set_pending_buf _ _) _) (set_pending_buf _ _) =>
      etransitivity; [symmetry; apply swap_pb_sn|]; mpeel
  end.

Lemma rl_tally_dist_eq : forall X, 3 <= ds_match_length X ->
  rl_tally X = (rtd2 (rtd1 X), Z.eqb (ds_sym_next X + 3) (ds_sym_end X)).
Proof.
  intros X ML. unfold rl_tally. replace (MIN_MATCH <=? ds_match_length X) with true by (symmetry; apply Z.leb_le; unfold MIN_MATCH; lia).
  unfold tr_tally_dist, MIN_MATCH, LITERALS. cbv zeta.
  unfold set_Freq, Freq, sym_buf_set. cbn [tree_fc set_tree_fc fst snd].
  change (wrap16 1) with 1. change (Z.shiftr 1 8) with 0. change (wrap16 (1 - 1)) with 0. rewrite d_code_0.
  match goal with |- (?a, ?b) = (?c, ?d) => assert (E1 : a = c); [| rewrite E1; f_equal; dsred; f_equal; lia] end.
  unfold rtd2, rtd1. cbv zeta. dsred. symmetry. mpeel.
Qed.

Lemma SF_rtd : forall X, SF (rtd2 (rtd1 X)) = SF X. Proof. reflexivity. Qed.
Lemma SF_rl_run : forall X, SF (rl_run X) = SF X.
Proof.
  intros X. unfold rl_run. cbv zeta. destruct (_ && _); [|reflexivity].
  destruct (rle_cmpk _ _ _ _) as [sc ok]. destruct ok; [|reflexivity]. destruct (_ <? _); reflexivity.
Qed.

Lemma rl_tally_lit_eq : forall X, ds_match_length X < 3 ->
  rl_tally X = (tlit1 X, Z.eqb (ds_sym_next X + 3) (ds_sym_end X)).
Proof.
  intros X ML. unfold rl_tally. replace (MIN_MATCH <=? ds_match_length X) with false by (symmetry; apply Z.leb_gt; unfold MIN_MATCH; lia).
  etransitivity; [| apply tally_lit_eq]. reflexivity.
Qed.

Lemma SF_rl_tally : forall X, SF (fst (rl_tally X)) = SF X.
Proof.
  intros X. destruct (Z_lt_le_dec (ds_match_length X) 3) as [LT|GE].
  - rewrite (rl_tally_lit_eq X LT). cbn [fst]. apply SF_tlit1.
  - rewrite (rl_tally_dist_eq X GE). cbn [fst]. apply SF_rtd.
Qed.

Lemma set_ml_set_ml' : forall X a b, set_match_length (set_match_length X a) b = set_match_length X b.
Proof. intros X a b. destruct X; reflexivity. Qed.

Lemma rcmpk_mis : forall k W pv sc j, (1 <= j <= k)%nat ->
  (forall t, 1 <= t < Z.of_nat j -> arr_get W (sc + t) = pv) ->
  arr_get W (sc + Z.of_nat j) <> pv ->
  rle_cmpk k W pv sc = (sc + Z.of_nat j, false).
Proof.
  induction k as [|k IH]; intros W pv sc j Hj HE HN; [lia|]. cbn [rle_cmpk].
  destruct (Nat.eq_dec j 1) as [->|NJ].
  - change (Z.of_nat 1) with 1 in *. destruct (Z.eqb_spec pv (arr_get W (sc + 1))) as [E|NE]; [exfalso; apply HN; symmetry; exact E|reflexivity].
  - rewrite (proj2 (Z.eqb_eq _ _) (eq_sym (HE 1 ltac:(lia)))).
    rewrite (IH W pv (sc + 1) (j - 1)%nat ltac:(lia)).
    + f_equal; lia.
    + intros t Ht. replace (sc + 1 + t) with (sc + (t + 1)) by lia. apply HE. lia.
    + replace (sc + 1 + Z.of_nat (j - 1)) with (sc + Z.of_nat j) by lia. exact HN.
Qed.

Lemma rcmpk_all : forall k W pv sc,
  (forall t, 1 <= t <= Z.of_nat k -> arr_get W (sc + t) = pv) ->
  rle_cmpk k W pv sc = (sc + Z.of_nat k, true).
Proof.
  induction k as [|k IH]; intros W pv sc HE; cbn [rle_cmpk]; [f_equal; lia|].
  rewrite (proj2 (Z.eqb_eq _ _) (eq_sym (HE 1 ltac:(lia)))). rewrite IH.
  - f_equal; lia.
  - intros t Ht. replace (sc + 1 + t) with (sc + (t + 1)) by lia. apply HE. lia.
Qed.

Definition rl_len (W : arr) (ss : Z) : Z := rle_cmp_loop 33%nat W (arr_get W (ss - 1)) (ss + 2) (ss + 258) - ss.

Lemma rcmp_round_mis : forall f W pv ss i j, (1 <= j <= 8)%nat ->
  (forall t, 1 <= t < Z.of_nat j -> arr_get W (ss + 2 + i + t) = pv) ->
  arr_get W (ss + 2 + i + Z.of_nat j) <> pv ->
  rle_cmp_loop (S f) W pv (ss + 2 + i) (ss + 258) = ss + 2 + i + Z.of_nat j.
Proof. intros f W pv ss i j Hj HE HN. cbn [rle_cmp_loop]. rewrite (rcmpk_mis 8 W pv _ j Hj HE HN). reflexivity. Qed.

Lemma rcmp_round_all : forall f W pv ss i,
  (forall t, 1 <= t <= 8 -> arr_get W (ss + 2 + i + t) = pv) ->
  rle_cmp_loop (S f) W pv (ss + 2 + i) (ss + 258)
  = if i + 10 <? 258 then rle_cmp_loop f W pv (ss + 2 + (i + 8)) (ss + 258) else ss + 2 + i + 8.
Proof.
  intros f W pv ss i HE. cbn [rle_cmp_loop]. rewrite (rcmpk_all 8 W pv _ HE). change (Z.of_nat 8) with 8. cbn [andb].
  replace (ss + 2 + i + 8 <? ss + 258) with (i + 10 <? 258) by (destruct (Z.ltb_spec (i + 10) 258); destruct (Z.ltb_spec (ss + 2 + i + 8) (ss + 258)); lia).
  destruct (i + 10 <? 258); [|reflexivity]. f_equal; lia.
Qed.

Lemma rle_cmpk_lower : forall k w prev scan, (1 <= k)%nat -> scan + 1 <= fst (rle_cmpk k w prev scan).
Proof.
  intros k w prev scan Hk. destruct k as [|k]; [lia|]. cbn [rle_cmpk].
  destruct (prev =? arr_get w (scan + 1)); [|cbn [fst]; lia].
  pose proof (rle_cmpk_range k w prev (scan + 1)) as R. cbv zeta in R. destruct (rle_cmpk k w prev (scan + 1)) as [sc ok]. cbn [fst snd] in R |- *. lia.
Qed.

Lemma rle_cmp_loop_ge : forall f w pv sc se, sc <= rle_cmp_loop f w pv sc se.
Proof.
  induction f as [|f IH]; intros w pv sc se; cbn [rle_cmp_loop]; [lia|].
  pose proof (rle_cmpk_range 8 w pv sc) as R. cbv zeta in R. destruct (rle_cmpk 8 w pv sc) as [sc' ok]. cbn [fst snd] in R.
  destruct (ok && (sc' <? se)); [|lia]. pose proof (IH w pv sc' se). lia.
Qed.

Lemma rle_cmp_loop_lower : forall f w pv sc se, (1 <= f)%nat -> sc + 1 <= rle_cmp_loop f w pv sc se.
Proof.
  intros f w pv sc se Hf. destruct f as [|f]; [lia|]. cbn [rle_cmp_loop].
  pose proof (rle_cmpk_lower 8 w pv sc ltac:(lia)) as LO. destruct (rle_cmpk 8 w pv sc) as [sc' ok]. cbn [fst] in LO.
  destruct (ok && (sc' <? se)); [|lia]. pose proof (rle_cmp_loop_ge f w pv sc' se). lia.
Qed.

Lemma rl_len_bound : forall W ss, 3 <= rl_len W ss <= 258.
Proof.
  intros W ss. unfold rl_len.
  pose proof (rle_cmp_loop_lower 33 W (arr_get W (ss - 1)) (ss + 2) (ss + 258) ltac:(lia)).
  pose proof (rle_cmp_loop_range 33 W (arr_get W (ss - 1)) (ss + 2) (ss + 258) ltac:(lia) ltac:(exists 32; lia)). lia.
Qed.

Definition rl_early (W : arr) (ss : Z) : bool := snd (rle_cmpk 3%nat W (arr_get W (ss - 1)) (ss - 1)).

Lemma rl_early_mis : forall W ss j, (1 <= j <= 3)%nat ->
  (forall t, 1 <= t < Z.of_nat j -> arr_get W (ss - 1 + t) = arr_get W (ss - 1)) ->
  arr_get W (ss - 1 + Z.of_nat j) <> arr_get W (ss - 1) -> rl_early W ss = false.
Proof. intros W ss j Hj HE HN. unfold rl_early. rewrite (rcmpk_mis 3 W _ _ j Hj HE HN). reflexivity. Qed.

Lemma rl_early_all : forall W ss,
  (forall t, 1 <= t <= 3 -> arr_get W (ss - 1 + t) = arr_get W (ss - 1)) -> rl_early W ss = true.
Proof. intros W ss HE. unfold rl_early. rewrite (rcmpk_all 3 W _ _ HE). reflexivity. Qed.

Definition rl_ml (X : deflate_state) : Z :=
  if (MIN_MATCH <=? ds_lookahead X) && (0 <? ds_strstart X) then
    if rl_early (ds_window X) (ds_strstart X)
    then (if ds_lookahead X <? rl_len (ds_window X) (ds_strstart X) then ds_lookahead X else rl_len (ds_window X) (ds_strstart X))
    else 0
  else 0.

Lemma rl_run_eq : forall X, rl_run X = set_match_length X (rl_ml X).
Proof.
  intros X. unfold rl_run, rl_ml, rl_early.
  change (ds_lookahead (set_match_length X 0)) with (ds_lookahead X).
  change (ds_strstart (set_match_length X 0)) with (ds_strstart X).
  change (ds_window (set_match_length X 0)) with (ds_window X).
  destruct (_ && _); [|reflexivity].
  pose proof (rle_cmpk_range 3 (ds_window X) (arr_get (ds_window X) (ds_strstart X - 1)) (ds_strstart X - 1)) as R. cbv zeta in R.
  destruct (rle_cmpk 3 _ _ _) as [sc ok]. cbn [fst snd] in R |- *. destruct ok; [|reflexivity].
  destruct R as [_ R2]. specialize (R2 eq_refl). change (Z.of_nat 3) with 3 in R2.
  replace sc with (ds_strstart X + 2) by lia.
  cbv zeta. rewrite !set_ml_set_ml'.
  change (ds_lookahead (set_match_length X ?v)) with (ds_lookahead X).
  change (ds_match_length (set_match_length X ?v)) with v.
  unfold rl_len. change MAX_MATCH with 258.
  set (lp := rle_cmp_loop 33 _ _ _ _).
  replace (258 - (ds_strstart X + 258 - lp)) with (lp - ds_strstart X) by lia.
  destruct (ds_lookahead X <? lp - ds_strstart X); reflexivity.
Qed.

Section CFGPR.
Context {ws hs lb : Z}.
Local Notation SCFGg := (SCFGg ws hs lb).

Lemma rfill_frameg : forall inp X flush, SCFGg inp X -> (ds_lookahead X <= MAX_MATCH -> fw_wf (ds_w_size X) (ds_hash_size X) X) ->
  SCFGg inp (fst (rl_fill X flush)) /\ OUT (fst (rl_fill X flush)) = OUT X.
Proof.
  intros inp X flush C FW. rewrite rl_fill_fst. destruct (Z.leb_spec (ds_lookahead X) MAX_MATCH) as [E|NE]; [|split; [exact C| reflexivity]].
  exact (SCFGg_fill inp X C (proj1 (wf_ai _ _ _ (FW E)))).
Qed.

Lemma rbody_frameg : forall inp X flush, SCFGg inp X -> rl_trip_ok fb_safe X flush ->
  SCFGg inp (fst (rl_body X flush)) /\ (OUT X <= OUT (fst (rl_body X flush)))%nat.
Proof.
  intros inp X flush C (_ & FW & HOK). destruct (rfill_frameg inp X flush C (fun E => proj1 (FW E))) as [C1 O1]. rewrite rl_body_eq2.
  destruct (snd (rl_fill X flush)) as [o|] eqn:EO; cbn [fst]; [split; [exact C1| rewrite O1; apply le_n]|].
  specialize (HOK eq_refl). rewrite <- O1. set (X1 := fst (rl_fill X flush)) in *. clearbody X1.
  destruct HOK as [_ TOK]. destruct TOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & FOK).
  pose proof (SF_rl_run X1) as E2. set (X2 := rl_run X1) in *. clearbody X2.
  pose proof (SCFGg_SF _ _ _ E2 C1) as C2. pose proof (OUT_SF _ _ E2) as O2. rewrite <- O2.
  pose proof (SF_rl_tally X2) as E7. set (X7 := fst (rl_tally X2)) in *. clearbody X7.
  pose proof (SCFGg_SF _ _ _ E7 C2) as C7. pose proof (OUT_SF _ _ E7) as O7.
  rewrite st_bflush_fst. destruct (snd (rl_tally X2)).
  - split; [apply SCFGg_fbo; [exact C7| exact (fblk_ok_flush_ok _ _ (FOK eq_refl))]|]. rewrite <- O7. apply fbo_out_mono.
  - split; [exact C7| rewrite O7; apply le_n].
Qed.

Lemma OUT_rres : forall inp flush f X, SCFGg inp X -> rl_loop_ok fb_safe f X flush ->
  (OUT X <= OUT (fst (rle_res flush f X)))%nat.
Proof.
  intros inp flush. induction f as [|f IH]; intros X C LOK; [destruct LOK|].
  rewrite rl_loop_ok_S in LOK. destruct LOK as [TOK LOK]. rewrite rle_res_S.
  destruct (rbody_frameg inp X flush C TOK) as [C' O'].
  destruct (snd (rl_body X flush)) as [| |bs].
  - eapply Nat.le_trans; [exact O'| apply IH; assumption].
  - eapply Nat.le_trans; [exact O'| apply OUT_rtailres].
  - exact O'.
Qed.

End CFGPR.
