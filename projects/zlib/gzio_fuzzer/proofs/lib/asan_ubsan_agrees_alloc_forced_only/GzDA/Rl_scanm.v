(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefDeflFast6.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 227 of its 263 lines of code are new or changed and 510 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from lib/asan_halts_any_exit/GzDAA/DAA_RlModel.v of this fuzz target, with its module paths and module names changed; 1 of its 105 lines of code is new or changed and 159 lines of the source are left out. *)
(** * GzDA.Rl_scanm: deflate_rle's run scan, the model side (row 6)

    The scan compares window[strstart - 1] (prev) with the bytes after it: three ([rle_cmpk 3]), then rounds of
    eight ([rle_cmp_loop 33], stopping at strend = strstart + 258).  As [P.Z_lmatch_model] does for
    longest_match's compare loop: a round with a mismatch at its j-th byte ([rcmp_round_mis]), a round that
    matches all eight ([rcmp_round_all]), the run length [rl_len] (3 .. 258), and the scan's state
    ([rl_scan_ok], [rl_scan_short]). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz DeflateBlk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDA Require Import DA_Model.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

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
