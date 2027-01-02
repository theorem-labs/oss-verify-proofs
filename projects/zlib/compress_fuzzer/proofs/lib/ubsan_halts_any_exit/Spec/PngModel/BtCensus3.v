(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import
  Base Bits Huff Trees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import
  BtWin BtCensus1 BtCensus2 BtStep.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_BtCensus3 () := "I47Corelib7Numbers7BinNums1Z00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z3subK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C56Stdlib6ZArith6BinInt1Z2ltC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees9HEAP_SIZEC;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel9BtCensus39TripShape<ts_new_slotsI47Corelib4Init5Logic2eq00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees5t_dadC56Stdlib6ZArith6BinInt1Z3addI47Corelib4Init5Logic2or00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel9BtCensus16lcountI47Corelib4Init5Logic2ex00C;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel9BtCensus39TripShape5ts_nmC47Corelib4Init5Logic3notC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel9BtCensus36pcountK47Corelib7Numbers7BinNums1Z01C;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel9BtCensus39TripShape=ts_node_boundC;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel9BtCensus39TripShape=ts_node_freshC47Corelib4Init5Logic8eq_ind_rC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5BtWin3indC56Stdlib6ZArith6BinInt1Z3eqbC47Corelib4Init5Logic6eq_symI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool02C56Stdlib6ZArith6BinInt1Z7eqb_neqC47Corelib4Init5Logic6eq_indK47Corelib4Init9Datatypes4bool01K47Corelib4Init9Datatypes4list02I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega7EnvRing5PExpr01K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr04C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC56Stdlib6ZArith6BinInt1Z8eqb_reflC;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel9BtCensus39TripShape<ts_lcount_A6C56Stdlib6ZArith6BinInt1Z6eq_decI47Corelib4Init6Specif7sumbool00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees4Tree00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees8t_setdadC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees9t_setfreqC47Corelib4Init5Logic:not_eq_symK47Corelib4Init5Logic3and01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega=RingMicromega3Op205K47Corelib4Init5Logic2or01K46Stdlib9micromega5Tauto8GFormula07K47Corelib7Numbers7BinNums8positive01I47Corelib4Init5Logic5False00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel9BtCensus38trip_dadC;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel9BtCensus39TripShape@ts_parked_not_nmK46Stdlib9micromega5Tauto8GFormula03K47Corelib4Init5Logic2or02K47Corelib4Init5Logic2ex01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5BtWin7ind_0_1C;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel9BtCensus39TripShape@ts_parked_frozen".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** Parked-window count: positions [hm .. HEAP_SIZE). *)
Definition pcount (hp : zarr) (hm x : Z) : Z :=
  wcount hp hm (Z.to_nat (HEAP_SIZE - hm)) x.

(** ** Window micro-algebra *)

Lemma lcount_shrink : forall hp hl x,
  1 <= hl ->
  lcount hp hl x = lcount hp (hl - 1) x + ind (Z.eqb (hp hl) x).
Proof.
  intros hp hl x Hl. unfold lcount.
  replace (Z.to_nat hl) with (S (Z.to_nat (hl - 1)))
    by (rewrite <- Z2Nat.inj_succ by lia; f_equal; lia).
  rewrite wcount_grow_high.
  rewrite Z2Nat.id by lia.
  replace (1 + (hl - 1)) with hl by lia.
  reflexivity.
Qed.

Lemma lcount_ext : forall hp hp' hl x,
  0 <= hl ->
  (forall i, 1 <= i <= hl -> hp' i = hp i) ->
  lcount hp' hl x = lcount hp hl x.
Proof.
  intros hp hp' hl x Hl H. unfold lcount.
  apply wcount_ext_window. intros i Hi.
  apply H. rewrite Z2Nat.id in Hi by lia. lia.
Qed.

Lemma pcount_ext : forall hp hp' hm x,
  (forall p, hm <= p < HEAP_SIZE -> hp' p = hp p) ->
  pcount hp' hm x = pcount hp hm x.
Proof.
  intros hp hp' hm x H. unfold pcount.
  apply wcount_ext_window. intros i Hi.
  apply H.
  destruct (Z_le_gt_dec hm HEAP_SIZE) as [Hle|Hgt].
  - rewrite Z2Nat.id in Hi by lia. lia.
  - replace (Z.to_nat (HEAP_SIZE - hm)) with O in Hi by lia.
    cbn [Z.of_nat] in Hi. lia.
Qed.

(** Growing the parked window one slot down. *)
Lemma pcount_grow : forall hp hm x,
  hm <= HEAP_SIZE ->
  pcount hp (hm - 1) x = ind (Z.eqb (hp (hm - 1)) x) + pcount hp hm x.
Proof.
  intros hp hm x Hm. unfold pcount.
  replace (HEAP_SIZE - (hm - 1)) with (HEAP_SIZE - hm + 1) by lia.
  replace (Z.to_nat (HEAP_SIZE - hm + 1)) with (S (Z.to_nat (HEAP_SIZE - hm)))
    by (rewrite <- Z2Nat.inj_succ by lia; f_equal; lia).
  rewrite wcount_grow_low.
  reflexivity.
Qed.

Lemma pcount_member : forall hp hm p,
  hm <= p < HEAP_SIZE ->
  1 <= pcount hp hm (hp p).
Proof.
  intros hp hm p Hp. unfold pcount.
  apply (wcount_of_member hp hm _ (hp p) p); [|reflexivity].
  rewrite Z2Nat.id by lia. lia.
Qed.

Lemma lcount_member : forall hp hl i,
  1 <= i <= hl ->
  1 <= lcount hp hl (hp i).
Proof.
  intros hp hl i Hi. unfold lcount.
  apply (wcount_of_member hp 1 _ (hp i) i); [|reflexivity].
  rewrite Z2Nat.id by lia. lia.
Qed.

(** ** Dad reads through the trip's tree writes *)

Lemma t_dad_setfreq : forall t i v x, t_dad (t_setfreq t i v) x = t_dad t x.
Proof. reflexivity. Qed.

Lemma t_freq_setdad : forall t i v x, t_freq (t_setdad t i v) x = t_freq t x.
Proof. reflexivity. Qed.

Lemma t_dad_setdad_same : forall t i v,
  0 <= v < 65536 -> t_dad (t_setdad t i v) i = v.
Proof.
  intros t i v Hv. unfold t_setdad, t_dad. cbn [tr_dl].
  rewrite zset_same. unfold u16. apply Z.mod_small. lia.
Qed.

Lemma t_dad_setdad_other : forall t i v x,
  x <> i -> t_dad (t_setdad t i v) x = t_dad t x.
Proof.
  intros t i v x Hx. unfold t_setdad, t_dad. cbn [tr_dl].
  apply zset_other. exact Hx.
Qed.

(** The trip's tree: dads of [n] and [m] become [node], all else unchanged. *)
Lemma trip_dad : forall t n m node fv x,
  n <> m -> 0 <= node < 65536 ->
  t_dad (t_setdad (t_setdad (t_setfreq t node fv) m node) n node) x
  = if Z.eqb x n then node else if Z.eqb x m then node else t_dad t x.
Proof.
  intros t n m node fv x Hnm Hnode.
  destruct (Z.eqb x n) eqn:En.
  - apply Z.eqb_eq in En. subst x. apply t_dad_setdad_same. exact Hnode.
  - apply Z.eqb_neq in En.
    rewrite t_dad_setdad_other by exact En.
    destruct (Z.eqb x m) eqn:Em.
    + apply Z.eqb_eq in Em. subst x. apply t_dad_setdad_same. exact Hnode.
    + apply Z.eqb_neq in Em.
      rewrite t_dad_setdad_other by exact Em.
      apply t_dad_setfreq.
Qed.

Lemma trip_freq : forall t n m node fv x,
  x <> node ->
  t_freq (t_setdad (t_setdad (t_setfreq t node fv) m node) n node) x
  = t_freq t x.
Proof.
  intros t n m node fv x Hx.
  rewrite !t_freq_setdad.
  unfold t_setfreq, t_freq. cbn [tr_fc]. apply zset_other. exact Hx.
Qed.

(** ** The invariant *)

Record CensusInv (elems maxc1 : Z) (t1 : Tree) (hlen1 : Z) (st : BtSt) : Prop :=
mkCensusInv {
  cv_nd   : elems <= b_node st;
  cv_hm   : b_hmax st = HEAP_SIZE - 2 * (b_node st - elems);
  cv_hl   : b_hlen st = hlen1 - (b_node st - elems);
  cv_cons : forall x,
      lcount (b_heap st) (b_hlen st) x + pcount (b_heap st) (b_hmax st) x
      = ind (live_b t1 maxc1 x)
        + ind ((elems <=? x) && (x <? b_node st));
  cv_dad  : forall c,
      wsum (fun p => ind (Z.eqb (t_dad (b_tree st) (b_heap st p)) c))
           (b_hmax st) (Z.to_nat (HEAP_SIZE - b_hmax st))
      = 2 * ind ((elems <=? c) && (c <? b_node st));
  cv_ord  : forall p, b_hmax st <= p < HEAP_SIZE ->
      elems <= t_dad (b_tree st) (b_heap st p) < b_node st
      /\ (1 <= lcount (b_heap st) (b_hlen st)
                      (t_dad (b_tree st) (b_heap st p))
          \/ exists p', b_hmax st <= p' < p
               /\ b_heap st p' = t_dad (b_tree st) (b_heap st p));
  cv_frq  : forall x, x < elems -> t_freq (b_tree st) x = t_freq t1 x;
  cv_dlf  : forall y,
      lcount (b_heap st) (b_hlen st) y + pcount (b_heap st) (b_hmax st) y = 0 ->
      tr_dl (b_tree st) y = tr_dl t1 y
}.

(** Mutual exclusion of the two right-hand indicators. *)
Lemma total_le_1 : forall elems maxc1 t1 nd x,
  maxc1 < elems ->
  ind (live_b t1 maxc1 x) + ind ((elems <=? x) && (x <? nd)) <= 1.
Proof.
  intros elems maxc1 t1 nd x Hme.
  destruct (Z_le_gt_dec elems x) as [Hx|Hx].
  - rewrite (live_b_false_high t1 maxc1 x) by lia. cbn [ind].
    pose proof (ind_0_1 ((elems <=? x) && (x <? nd))). lia.
  - replace ((elems <=? x) && (x <? nd)) with false
      by (symmetry; apply andb_false_intro1; apply Z.leb_gt; lia).
    cbn [ind]. pose proof (ind_0_1 (live_b t1 maxc1 x)). lia.
Qed.

(** Extending the created range by its fresh top. *)
Lemma created_extend : forall elems node c,
  0 <= elems <= node ->
  ind (Z.eqb node c) + ind ((elems <=? c) && (c <? node))
  = ind ((elems <=? c) && (c <? node + 1)).
Proof.
  intros elems node c He.
  destruct (Z.eqb node c) eqn:Ec.
  - apply Z.eqb_eq in Ec. subst c.
    replace ((elems <=? node) && (node <? node)) with false
      by (symmetry; apply andb_false_intro2; apply Z.ltb_ge; lia).
    replace ((elems <=? node) && (node <? node + 1)) with true
      by (symmetry; apply andb_true_intro;
          split; [apply Z.leb_le; lia | apply Z.ltb_lt; lia]).
    reflexivity.
  - apply Z.eqb_neq in Ec.
    destruct (Z.ltb c node) eqn:El.
    + apply Z.ltb_lt in El.
      replace (Z.ltb c (node + 1)) with true
        by (symmetry; apply Z.ltb_lt; lia).
      reflexivity.
    + apply Z.ltb_ge in El.
      replace (Z.ltb c (node + 1)) with false
        by (symmetry; apply Z.ltb_ge; lia).
      reflexivity.
Qed.

(** One [pq_down] level with the no-room guard, fuel kept VARIABLE — a [cbn]
    on literal fuel unfolds every level and duplicates the array term
    exponentially (measured: hung this file's build). *)
Lemma pq_down_norec : forall f t dep hp hlen v k,
  Z.leb (2 * k) hlen = false ->
  pq_down (S f) t dep hp hlen v k = zset hp k v.
Proof.
  intros f t dep hp hlen v k Hg. cbn [pq_down]. rewrite Hg. reflexivity.
Qed.

(** The sift on a one-element heap fixes slot 1. *)
Lemma pqdownheap_singleton : forall t dep hp,
  pqdownheap t dep hp 1 1 1 = hp 1.
Proof.
  intros t dep hp. unfold pqdownheap.
  change 12%nat with (S 11)%nat.
  rewrite pq_down_norec by reflexivity.
  apply zset_same.
Qed.

(** ** One trip, on the shape

    Every intermediate array is a parameter with its defining equation
    (BtStep.v's discipline).  [fv] is the combined frequency and [dep'] the
    depth write — neither is constrained: counts and dads do not read them. *)
Section TripShape.

Variables (elems maxc1 : Z) (t1 : Tree) (hlen1 : Z).
Variables (t : Tree) (dep : zarr) (hp : zarr) (hl hm node : Z).
Variables (n m : Z) (A1 A2 A3 A4 A5 A6 : zarr) (t' : Tree) (fv : Z)
          (dep' : zarr).

Hypothesis Hme  : maxc1 < elems.
Hypothesis Hel  : 0 < elems <= L_CODES.
Hypothesis Hh1  : hlen1 <= L_CODES.
Hypothesis Hhl2 : 2 <= hl.
Hypothesis Hgap : 2 * hl + 1 <= hm.
Hypothesis Hhm  : hm <= HEAP_SIZE.
Hypothesis Hnd  : elems <= node.
Hypothesis Ehm  : hm = HEAP_SIZE - 2 * (node - elems).
Hypothesis Ehl  : hl = hlen1 - (node - elems).
Hypothesis Hcons : forall x,
  lcount hp hl x + pcount hp hm x
  = ind (live_b t1 maxc1 x) + ind ((elems <=? x) && (x <? node)).

Hypothesis En  : n = hp 1.
Hypothesis EA1 : A1 = zset hp 1 (hp hl).
Hypothesis EA2 : A2 = pqdownheap t dep A1 (hl - 1) 1.
Hypothesis Em  : m = A2 1.
Hypothesis EA3 : A3 = zset A2 (hm - 1) n.
Hypothesis EA4 : A4 = zset A3 (hm - 2) m.
Hypothesis Et' : t' = t_setdad (t_setdad (t_setfreq t node fv) m node) n node.
Hypothesis EA5 : A5 = zset A4 1 node.
Hypothesis EA6 : A6 = pqdownheap t' dep' A5 (hl - 1) 1.

(** The removed value's count, through the removal and the sift. *)
Lemma ts_lcount_A2 : forall x,
  lcount A2 (hl - 1) x = lcount hp hl x - ind (Z.eqb n x).
Proof.
  intro x.
  rewrite EA2, pqdownheap_count by lia.
  rewrite EA1, lcount_zset by lia.
  rewrite (lcount_shrink hp hl x) by lia.
  rewrite En. lia.
Qed.

Lemma ts_n_live : lcount hp hl n = 1 /\ pcount hp hm n = 0.
Proof.
  pose proof (Hcons n) as Hc.
  pose proof (total_le_1 elems maxc1 t1 node n Hme) as Hle.
  assert (Hmem : 1 <= lcount hp hl n)
    by (rewrite En; apply lcount_member; lia).
  pose proof (wcount_nonneg hp hm (Z.to_nat (HEAP_SIZE - hm)) n) as Hp0.
  unfold pcount in *. lia.
Qed.

Lemma ts_nm : n <> m /\ lcount hp hl m = 1 /\ pcount hp hm m = 0.
Proof.
  pose proof (Hcons m) as Hc.
  pose proof (total_le_1 elems maxc1 t1 node m Hme) as Hle.
  assert (Hmem : 1 <= lcount A2 (hl - 1) m)
    by (rewrite Em; apply lcount_member; lia).
  rewrite ts_lcount_A2 in Hmem.
  pose proof (wcount_nonneg hp hm (Z.to_nat (HEAP_SIZE - hm)) m) as Hp0.
  pose proof (ind_0_1 (Z.eqb n m)) as Hi.
  assert (Hne : n <> m).
  { intro Heq.
    rewrite <- Heq in Hmem, Hc, Hle, Hp0.
    rewrite Z.eqb_refl in Hmem. cbn [ind] in Hmem.
    unfold pcount in *. lia. }
  replace (Z.eqb n m) with false in Hmem
    by (symmetry; apply Z.eqb_neq; exact Hne).
  cbn [ind] in Hmem.
  unfold pcount in *. split; [exact Hne | lia].
Qed.

Lemma ts_node_fresh :
  lcount hp hl node = 0 /\ pcount hp hm node = 0
  /\ n <> node /\ m <> node.
Proof.
  pose proof (Hcons node) as Hc.
  rewrite (live_b_false_high t1 maxc1 node) in Hc by lia.
  replace ((elems <=? node) && (node <? node)) with false in Hc
    by (symmetry; apply andb_false_intro2; apply Z.ltb_ge; lia).
  cbn [ind] in Hc.
  pose proof (wcount_nonneg hp 1 (Z.to_nat hl) node) as Hl0.
  pose proof (wcount_nonneg hp hm (Z.to_nat (HEAP_SIZE - hm)) node) as Hp0.
  unfold lcount, pcount in *.
  destruct ts_n_live as [Hn1 _]. destruct ts_nm as [_ [Hm1 _]].
  unfold lcount, pcount in *.
  split; [lia|]. split; [lia|].
  split; intro Heq; rewrite Heq in *; lia.
Qed.

Lemma ts_node_bound : 0 <= node < 65536.
Proof. unfold L_CODES in *. lia. Qed.

(** Old parked window: positions and values untouched. *)
Lemma ts_parked_frozen : forall p, hm <= p < HEAP_SIZE -> A6 p = hp p.
Proof.
  intros p Hp.
  rewrite EA6, pqdownheap_outside by lia.
  rewrite EA5, zset_other by lia.
  rewrite EA4, zset_other by lia.
  rewrite EA3, zset_other by lia.
  rewrite EA2, pqdownheap_outside by lia.
  rewrite EA1, zset_other by lia.
  reflexivity.
Qed.

Lemma ts_new_slots : A6 (hm - 1) = n /\ A6 (hm - 2) = m.
Proof.
  split.
  - rewrite EA6, pqdownheap_outside by lia.
    rewrite EA5, zset_other by lia.
    rewrite EA4, zset_other by lia.
    rewrite EA3, zset_same. reflexivity.
  - rewrite EA6, pqdownheap_outside by lia.
    rewrite EA5, zset_other by lia.
    rewrite EA4, zset_same. reflexivity.
Qed.

(** Live counts at trip exit. *)
Lemma ts_lcount_A6 : forall x,
  lcount A6 (hl - 1) x
  = lcount hp hl x - ind (Z.eqb n x) - ind (Z.eqb m x) + ind (Z.eqb node x).
Proof.
  intro x.
  rewrite EA6, pqdownheap_count by lia.
  assert (HA41 : A4 1 = m).
  { rewrite EA4, zset_other by lia. rewrite EA3, zset_other by lia.
    rewrite Em. reflexivity. }
  rewrite EA5, lcount_zset by lia.
  rewrite HA41.
  assert (HA4l : lcount A4 (hl - 1) x = lcount A2 (hl - 1) x).
  { apply lcount_ext; [lia|]. intros i Hi.
    rewrite EA4, zset_other by lia. rewrite EA3, zset_other by lia.
    reflexivity. }
  rewrite HA4l, ts_lcount_A2.
  rewrite (Z.eqb_sym m x), (Z.eqb_sym node x). lia.
Qed.

(** Parked counts at trip exit: the two fresh slots, then the frozen window. *)
Lemma ts_pcount_A6 : forall x,
  pcount A6 (hm - 2) x
  = pcount hp hm x + ind (Z.eqb n x) + ind (Z.eqb m x).
Proof.
  intro x.
  destruct ts_new_slots as [Hn1 Hm2].
  replace (hm - 2) with (hm - 1 - 1) by lia.
  rewrite (pcount_grow A6 (hm - 1) x) by lia.
  rewrite (pcount_grow A6 hm x) by lia.
  replace (hm - 1 - 1) with (hm - 2) by lia.
  rewrite Hn1, Hm2.
  rewrite (pcount_ext hp A6 hm x ts_parked_frozen).
  rewrite (Z.eqb_sym m x), (Z.eqb_sym n x). lia.
Qed.


(** Old parked values are neither of the two just-removed live values. *)
Lemma ts_parked_not_nm : forall p, hm <= p < HEAP_SIZE ->
  hp p <> n /\ hp p <> m.
Proof.
  intros p Hp.
  destruct ts_n_live as [_ Hpn]. destruct ts_nm as [_ [_ Hpm]].
  split; intro Heq.
  - pose proof (pcount_member hp hm p Hp) as H. rewrite Heq in H.
    unfold pcount in *. lia.
  - pose proof (pcount_member hp hm p Hp) as H. rewrite Heq in H.
    unfold pcount in *. lia.
Qed.

Hypothesis Hdad : forall c,
  wsum (fun p => ind (Z.eqb (t_dad t (hp p)) c)) hm (Z.to_nat (HEAP_SIZE - hm))
  = 2 * ind ((elems <=? c) && (c <? node)).
Hypothesis Hord : forall p, hm <= p < HEAP_SIZE ->
  elems <= t_dad t (hp p) < node
  /\ (1 <= lcount hp hl (t_dad t (hp p))
      \/ exists p', hm <= p' < p /\ hp p' = t_dad t (hp p)).
Hypothesis Hfrq : forall x, x < elems -> t_freq t x = t_freq t1 x.
Hypothesis Hdlf : forall y, lcount hp hl y + pcount hp hm y = 0 ->
                  tr_dl t y = tr_dl t1 y.

Lemma ts_dad_A6 : forall c,
  wsum (fun p => ind (Z.eqb (t_dad t' (A6 p)) c))
       (hm - 2) (Z.to_nat (HEAP_SIZE - (hm - 2)))
  = 2 * ind ((elems <=? c) && (c <? node + 1)).
Proof.
  intro c.
  destruct ts_new_slots as [Hn1 Hm2].
  destruct ts_nm as [Hnm _].
  pose proof ts_node_bound as Hnb.
  assert (Hsz : Z.to_nat (HEAP_SIZE - (hm - 2))
                = S (S (Z.to_nat (HEAP_SIZE - hm)))).
  { replace (HEAP_SIZE - (hm - 2)) with (Z.succ (Z.succ (HEAP_SIZE - hm)))
      by lia.
    rewrite !Z2Nat.inj_succ by lia. reflexivity. }
  rewrite Hsz.
  rewrite (wsum_split_first _ (hm - 2)).
  rewrite (wsum_split_first _ (hm - 2 + 1)).
  replace (hm - 2 + 1) with (hm - 1) by lia.
  replace (hm - 1 + 1) with hm by lia.
  rewrite Hn1, Hm2.
  rewrite Et'.
  rewrite (trip_dad t n m node fv m Hnm Hnb).
  rewrite (trip_dad t n m node fv n Hnm Hnb).
  replace (Z.eqb m n) with false by (symmetry; apply Z.eqb_neq; auto).
  rewrite !Z.eqb_refl.
  assert (Htail : wsum (fun p => ind (Z.eqb
              (t_dad (t_setdad (t_setdad (t_setfreq t node fv) m node) n node)
                     (A6 p)) c))
            hm (Z.to_nat (HEAP_SIZE - hm))
          = wsum (fun p => ind (Z.eqb (t_dad t (hp p)) c))
              hm (Z.to_nat (HEAP_SIZE - hm))).
  { apply wsum_ext. intros p Hp.
    assert (Hp' : hm <= p < HEAP_SIZE).
    { split; [lia|].
      destruct Hp as [_ Hp2]. rewrite Z2Nat.id in Hp2 by lia. lia. }
    rewrite (ts_parked_frozen p Hp').
    destruct (ts_parked_not_nm p Hp') as [Hpn Hpm].
    rewrite (trip_dad t n m node fv (hp p) Hnm Hnb).
    replace (Z.eqb (hp p) n) with false by (symmetry; apply Z.eqb_neq; auto).
    replace (Z.eqb (hp p) m) with false by (symmetry; apply Z.eqb_neq; auto).
    reflexivity. }
  rewrite Htail, (Hdad c).
  (* the created-range indicator extends by exactly the fresh node *)
  destruct (Z.eqb node c) eqn:Ec.
  - apply Z.eqb_eq in Ec. subst c.
    replace ((elems <=? node) && (node <? node)) with false
      by (symmetry; apply andb_false_intro2; apply Z.ltb_ge; lia).
    replace ((elems <=? node) && (node <? node + 1)) with true
      by (symmetry; apply andb_true_intro;
          split; [apply Z.leb_le; lia | apply Z.ltb_lt; lia]).
    cbn [ind]. lia.
  - apply Z.eqb_neq in Ec.
    replace ((elems <=? c) && (c <? node + 1))
      with ((elems <=? c) && (c <? node)); [cbn [ind]; lia|].
    destruct (Z.ltb c node) eqn:El.
    + apply Z.ltb_lt in El.
      replace (Z.ltb c (node + 1)) with true
        by (symmetry; apply Z.ltb_lt; lia).
      reflexivity.
    + apply Z.ltb_ge in El.
      replace (Z.ltb c (node + 1)) with false
        by (symmetry; apply Z.ltb_ge; lia).
      reflexivity.
Qed.

Lemma ts_ord_A6 : forall p, hm - 2 <= p < HEAP_SIZE ->
  elems <= t_dad t' (A6 p) < node + 1
  /\ (1 <= lcount A6 (hl - 1) (t_dad t' (A6 p))
      \/ exists p', hm - 2 <= p' < p /\ A6 p' = t_dad t' (A6 p)).
Proof.
  ltac2:(KReplay.run1 (kr_t_BtCensus3 ()) [] "p%1p%2p%3p%4p'2g0000S10g000NS11g000iS12g001ES13p,2hmg001bS14g002@S15g002eS16O1O1S17O2S18f0O2S19g003JS1:f0g003fS1;O2O2S1<g005EQ11g0075S1=Q10p,2A6Q13p,2hmQ14Q16O1O2S1>O1S1?p,1nO3S1@Q1=Q10p,2A6Q18O1S1Ap,1mO3S1BO2Q11Q1@Q1BQ11Q11Q12p,5elemsg007OS1Cp,2t'p,2A6f3O1O2S1DO2Q1:Q1Dg008jS1Ep,4nodeQ14Q16O1O2S1FO2O2g009GS1GQ12Q14Q16O1g009aS1Hp,2A6Q13p,2hlQ14Q16O1O2S1IQ1DO3O2g00;AS1JQ10Q10Q11Q11Q19Q1:f0f4O2O2Q1=Q10p,2A6f0O1Q1Cp,2t'p,2A6f4O1O2O3O2i202p'pB0120O2O2O2f0Q1@Q1Bg00;[Q11g00=DS1KQ1=Q10p,1np,1mO3O1S1LQ11Q1=Q10Q1Hp,2hpp,2hlp,1mO3S1MQ14Q16O1O3Q1=Q10g00=]S1Np,2hpp,2hmp,1mO3g00?=S1OO3O2S1PO2Q11Q1LQ1PQ11Q11Q12p,5elemsQ1Cp,2t'p,2A6f8O1O2S1QO2Q1:Q1QQ1FO2O2Q1GQ12Q14Q16O1Q1Hp,2A6Q1IQ1QO3O2Q1JQ10Q10Q11Q11Q19Q1:f0f9O2O2Q1=Q10p,2A6f0O1Q1Cp,2t'p,2A6f9O1O2O3O2pB0120O2O2O2f0Q1LQ1Pg00?[Q11Q12Q1Op,4nodeO2Q1:p,4nodeQ14Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q16O1O1S1RO1S1SO1O1O1O1O1O1O1O1O1O1O1O1O1O1O2O2g00ALQ11Q1=Q10Q1Hp,2hpp,2hlp,4nodeO3S1TQ1OO3S1UQ11Q1=Q10Q1Np,2hpp,2hmp,4nodeO3Q1OO3S1VQ11Q1KQ1=Q10p,1np,4nodeO3O1S1WQ1KQ1=Q10p,1mp,4nodeO3O1S1XO2S1YO2S1ZO2Q11Q1UQ1ZQ11Q11Q12p,5elemsQ1Cp,2t'p,2A6f>O1O2S1[O2Q1:Q1[Q1FO2O2Q1GQ12Q14Q16O1Q1Hp,2A6Q1IQ1[O3O2Q1JQ10Q10Q11Q11Q19Q1:f0f?O2O2Q1=Q10p,2A6f0O1Q1Cp,2t'p,2A6f?O1O2O3O2pB0120O2O2O2f0Q1UQ1ZQ11Q1VQ1YQ11Q11Q12p,5elemsQ1Cp,2t'p,2A6fBO1O2S1\O2Q1:Q1\Q1FO2O2Q1GQ12Q14Q16O1Q1Hp,2A6Q1IQ1\O3O2Q1JQ10Q10Q11Q11Q19Q1:f0fCO2O2Q1=Q10p,2A6f0O1Q1Cp,2t'p,2A6fCO1O2O3O2pB0120O2O2O2f0Q1VQ1YQ11Q1WQ1XQ11Q11Q12p,5elemsQ1Cp,2t'p,2A6fFO1O2S1]O2Q1:Q1]Q1FO2O2Q1GQ12Q14Q16O1Q1Hp,2A6Q1IQ1]O3O2Q1JQ10Q10Q11Q11Q19Q1:f0fGO2O2Q1=Q10p,2A6f0O1Q1Cp,2t'p,2A6fGO1O2O3O2pB0120O2O2O2f0Q1WQ1Xg00C=S1^Q10Q1EQ13Q13Q1Tg00C[S1_g00E4S1`p,1np,4nodeO2S1aO1O2Q1_Q1`p,1mp,4nodeO2S1bO1S1cO2Q1_Q1`p,4nodep,4nodeO2S1dO1S1eO2Q10Q1=Q10f0Q14Q16O1O3S1fi211zpB0121g00EQS1gg00EmS1hQ1ag00FMS1iQ10Q10Q11Q1=Q1hQ1`f1f0O2Q1iO3Q1KQ1=Q10f2f1O3O1S1jpB1000Q1KQ1=Q10f1f0O3O1Q1=Q1hQ1`f2f1O2Q1iO3pB1000S1kQ1jQ1=Q1hQ1`f3f2O2Q1iO3pB1000g00Fmf1f0O2f0n2001000000120000000i221ypB0122i231xpB0123S1lQ10Q10Q1kpB1122pB1123S1mf0p,1np,4nodef2O3i241HpB2124O4Q1=Q1hQ1iQ1aO3g00GNS1nQ1hQ1iQ1hQ1=Q10Q1EQ13Q13Q1TQ1_f0O1O2Q1cO2Q1eO2Q14Q16O1O3i251bpB0125Q1gQ1hQ1bQ1iQ1lQ1mf0p,1mp,4nodef2O3pB2124O4Q1=Q1hQ1iQ1bO3Q1nQ1hQ1iQ1hQ1=Q10Q1EQ13Q13Q1TQ1_Q1iO1O2S1oQ1_f0O1O2Q1eO2Q14Q16O1O3pB0125Q1^Q1hg00GjS1pQ1hQ1=Q10Q1EQ13Q1oQ1_Q1iO1O2S1qQ1_f0O1O2Q14Q16O1O3pB0125Q10g00HJS1rg00HjS1sg00IVS1tg00JBS1uQ10g00JkS1vQ10g00KTQ10g00L5Q16O1O2S1wg00LSS1xQ10g00M<S1yg00M[S1zO1O2S1{O3Q1xQ10Q1zO2S1|O3g00N:S1}O2g00NfS1~Q1sO1O3g00OFS20Q1sO1g00OfS21Q10f1O2g00PDS22Q10O1g00PbS23g00QFS24Q10O1g00R1S25g00RPS26Q26g00S0S27g00SPS28Q24Q10O1Q25Q26Q26Q27g00T4S29Q10g00T_S2:Q10Q16O2S2;g00UBS2<g00UiS2=Q10Q1OO2S2>O4g00VLS2?O7g00VlS2@Q26O1Q28Q24Q10O1Q25Q26Q26Q27Q29Q10g00WNS2AQ10g00X1S2BQ10Q2BQ10Q2;Q2>O3Q2>O3S2CQ2=Q10Q14Q16O1O2S2DO3Q2<Q2DO4Q2?O7O8g00XTQ24Q10O1Q27O2S2Eg00Y6f0f2g00YhS2FQ1hQ1pO2Q1=Q1hg00ZBf0f2O2Q1pO3dg00ZnQ10Q1Of1O3O4S2Gi264__ffpB2126i278__varmappB2127i285__witpB2128i294__x1pB0129Q10Q1=Q10f0Q1OO3Q1=Q10Q1EQ13Q13f1Q1OO2Q1OO2Q14Q16O1O2Q14Q16O1O3pB1000pB1129f0Q1Tf<O2i2:7__arithpB212:Q1=Q10Q1EQ1qQ1_Q1pO1O2Q14Q16O1O3eQ1dg00[MS2Hp,4nodeO1O6Q1bf0O6pB2124Q1af0O6pB2124Q1Hp,2A6Q1Ip,4nodeO3S2Ig00[oS2Jp,4nodeO1O6Q1=Q10Q2IQ14Q16O1O3g00]_S2KfJQ18O2g00^?S2LQ1=Q10fJQ18O3S2MQ1KQ2MO1O2Q2LQ1=Q10fKQ18O3S2NQ1KQ2NO1Q11Q11Q12p,5elemsQ1Cp,2t'p,2A6fLO1O2S2OO2Q1:Q2OQ1FO2O2Q1GQ12Q14Q16O1Q1Hp,2A6Q1IQ2OO3O2Q1JQ10Q10Q11Q11Q19Q1:f0fMO2O2Q1=Q10p,2A6f0O1Q1Cp,2t'p,2A6fMO1O2O3O2pB0120O2O2O2f0Q1=Q10fLQ18O3S2PQ1^Q10Q18Q10Q1<Q11Q11Q12p,5elemsQ1Cp,2t'p,2A6f1O1O2S2QO2Q1:Q2QQ1FO2O2Q1GQ12Q14Q16O1Q1Hp,2A6Q1IQ2QO3O2Q1JQ10Q10Q11Q11Q19Q1:f0f2O2O2Q1=Q10p,2A6f0O1Q1Cp,2t'p,2A6f2O1O2S2RO3O2pB0120O2O2O2i2;2HppB112;i2<1ppB012<Q11Q12Q18Q18O2S2SQ1:Q18Q1;O2O2Q1^Q10p,1mQ10Q11Q11Q12p,5elemsQ1Cp,2t'f0O2S2TO2Q1:Q2TQ1FO2O2S2UQ1GQ12Q14Q16O1Q1Hp,2A6Q1IQ2TO3O2S2VQ1JQ10Q10Q11Q11Q19Q1:f0Q18O2O2S2WQ1=Q10p,2A6f0O1Q1Cp,2t'f1O2O3S2XO2pB0120O2O2O2pB0121Q1^g00^_S2Yg00`;S2ZQ2Zg00aYp,1tp,4nodep,2fvO3p,1mp,4nodeO3p,1np,4nodeO3S2[Q2YQ11Q11Q12p,5elemsQ1Cf0p,1mO2S2\O2Q1:Q2\Q1FO2O2Q1GQ12Q14Q16O1Q1Hp,2A6Q1IQ2\O3O2Q1JQ10Q10Q11Q2WQ1=Q10p,2A6f0O1Q1Cf1p,1mO2O3O2pB0120O2O2O2i2=2t'pB012=Q1^Q10Q1hQ10Q1`p,1mp,1nO2S2]p,4nodeQ1hQ10Q1`p,1mp,1mO2S2^p,4nodeQ1Cp,1tp,1mO2S2_n0100000020000S2`n0100000020000Q10Q11Q11Q12p,5elemsf0O2S2aQ1:f0Q1FO2O2S2bQ1GQ12Q14Q16O1Q1Hp,2A6Q1If0O3O2S2cQ1JQ10Q10Q11Q2WQ1=Q10p,2A6f0O1f1O3S2dO2pB0120O2O2O2pB0121Q1gQ1hQ2]Q1iQ1lQ1mf0p,1mp,1ng00c8S2eQ10p,1np,1mfEO4O3pB2124O4Q1=Q1hQ1iQ2]O3Q1nQ1hQ1iQ1hQ11Q11Q12p,5elemsQ1hQ10f0p,4nodeQ2`n0100000020000S2fO2Q1:Q2fQ1FO2O2Q1GQ12Q14Q16O1Q1Hp,2A6Q1IQ2fO3O2Q1JQ10Q10Q11Q2WQ1=Q10p,2A6f0O1Q1hQ10f1p,4nodeQ2`n0100000020000O3O2pB0120O2O2O2pB0125Q1^Q1hQ1pQ1hQ11Q11Q12p,5elemsQ1hQ10f0p,4nodeQ2_n0100000020000S2gO2Q1:Q2gQ1FO2O2Q1GQ12Q14Q16O1Q1Hp,2A6Q1IQ2gO3O2Q1JQ10Q10Q11Q2WQ1=Q10p,2A6f0O1Q1hQ10f1p,4nodeQ2_n0100000020000O3O2pB0120O2O2O2pB0125g00cXS2hQ11Q12p,5elemsp,4nodeO2Q1:p,4nodeQ1FO2O2S2iQ1GQ12Q14Q16O1Q2IO2S2jQ1JQ10Q10Q11Q2WQ1=Q10p,2A6f0O1p,4nodeO3S2kO2pB0120O2S2lO2Q10Q10Q1~Q1sO1Q20Q1sO1g00d3S2mQ10Q21Q10f2O2S2nf1g00dQS2oQ10O1O4S2pQ22Q10O1Q23Q24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q2;g00doS2qQ2:Q10Q15Q16O1O2S2rO4Q2?O7S2sQ2@Q26O1g00eVS2tQ24Q10O1Q25Q26Q26Q27Q2sQ28Q24Q10O1Q25Q26Q26Q27Q29Q10Q2rg00f:S2uQ2AQ10Q2rQ2DO3O4Q2?O7O7O8Q2EQ2GpB2126pB2127pB2128pB0129i2>4__x2pB012>Q10Q10Q12f0f1O2S2vQ11Q12f1f2O2Q1:f2Q1Ef2Q14Q16O1O2O2O2pB1000pB1129pB112>f0p,4nodep,5elemsp,3HndO3pB212:S2wg00faS2xQ2jQ2lQ10Q10Q10Q10Q1rQ1sQ1tQ1uQ10Q1vQ10Q1wQ1xQ10Q1yQ1yQ1yQ1yQ1zO1O1S2yO1S2zO1S2{O2S2|O3Q1|O3Q1}O2S2}Q1rQ1sQ1tQ1uQ10Q1xQ10Q2zO2S2~Q1uQ10Q1xQ10Q2yO2S30Q1{O3O3Q1}O2Q1rQ1sQ2}Q1rQ1sQ2}Q1rQ1sQ2}Q1rQ1sQ2}Q1rQ1sQ2}Q1rQ1sQ2}Q1~Q1sO1O3O3O3O3O3O3O3O3Q20Q1sO1Q2mQ10Q2mQ10Q2mQ10Q2oQ10O1f4Q21Q10f4O2S31O4f4Q2mQ10Q21Q10f3O2S32f4Q2oQ10O1O4O4f1Q2mQ10Q2mQ10Q2nf4Q2oQ10O1O4f4Q2oQ10O1O4O4Q22Q10O1Q23Q24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q2;Q2<Q2DO4Q2?O7Q2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27g00g;S33Q24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q2:Q10Q15Q15g00g_S34Q16O1O1S35O1O2S36Q2<Q2:Q10Q34Q1RO1O2S37O4Q2?O7O6S38Q2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q33Q24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q2:Q10Q15Q34Q15Q16O1O1S39O1S3:O2S3;Q2<Q37O4Q2?O7O6S3<Q2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q33Q24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q3;Q2<Q36O4Q2?O7O6S3=Q2@Q26O1Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q2DQ2qQ2;O4Q2?O7S3>O8O8O8O8Q2EQ2GpB2126pB2127pB2128pB0129pB012>i2?4__x3pB012?i2@4__x4pB012@S3?Q10Q10Q10Q10Q1fQ1=Q10f4f2O3g00hDS3@pB1000Q1=Q10f4f3O3Q3@pB1000Q1=Q10f5f6O3Q3@pB1000Q12Q14Q16O1f4O2pB1000pB1000pB1000pB1000pB1129pB112>pB112?pB112@S3Af0p,1mp,1np,4nodeQ2If6f7f8fFO8pB212:O3O4Q2^Q2Hp,1mO1O6Q2]f0O6pB2124Q1CQ2[p,1mO2g00haS3Bp,1tp,1np,1mp,4nodep,2fvp,1mfDfBO8O6p,2t'p,3Et'O6Q1AfHO6pB012;fMf0fLO7i2A1epB012Af0O1Q1KQ2PO1Q2KfMQ1>O2Q2LQ1=Q10fMQ1>O3S3CQ1KQ3CO1O2Q2LQ1=Q10fNQ1>O3S3DQ1KQ3DO1Q11Q11Q12p,5elemsQ1Cp,2t'p,2A6fOO1O2S3EO2Q1:Q3EQ1FO2O2Q1GQ12Q14Q16O1Q1Hp,2A6Q1IQ3EO3O2Q1JQ10Q10Q11Q11Q19Q1:f0fPO2O2Q1=Q10p,2A6f0O1Q1Cp,2t'p,2A6fPO1O2O3O2pB0120O2O2O2f0Q1=Q10fOQ1>O3S3FQ1^Q10Q1>Q10Q1<Q1KQ1=Q10f1Q18O3O1Q11Q11Q12p,5elemsQ2RO2Q1:Q2RQ1FO2O2Q1GQ12Q14Q16O1Q1Hp,2A6Q1IQ2RO3O2Q1JQ10Q10Q11Q11Q19Q1:f0f3O2O2Q1=Q10p,2A6f0O1Q1DO3O2pB0120O2O2O2i2B3Hp2pB112BpB112;pB012<Q11Q12Q18Q1>O2S3GQ1:Q1>Q1;O2O2Q1KQ1=Q10Q1>Q18O3O1Q1^Q10p,1nQ10Q11Q2UQ1GQ2VQ1JQ10Q10Q11Q11Q19Q1:f0Q1>O2O2S3HQ2XO2pB0120O2O2O2pB0121Q1^Q2YQ2[Q2YQ11Q11Q12p,5elemsQ1Cf0p,1nO2S3IO2Q1:Q3IQ1FO2O2Q1GQ12Q14Q16O1Q1Hp,2A6Q1IQ3IO3O2Q1JQ10Q10Q11Q3HQ1=Q10p,2A6f0O1Q1Cf1p,1nO2O3O2pB0120O2O2O2pB012=Q1^Q10Q1hQ10Q1`p,1np,1nO2S3Jp,4nodeQ1hQ10Q1`p,1np,1mO2p,4nodeQ1Cp,1tp,1nO2n0100000020000S3Kn0100000020000Q10Q11Q2bQ1GQ2cQ1JQ10Q10Q11Q3HQ2dO2pB0120O2O2O2pB0121Q1^Q1hQ1pQ1hQ11Q11Q12p,5elemsQ1hQ10f0p,4nodeQ3Kn0100000020000S3LO2Q1:Q3LQ1FO2O2Q1GQ12Q14Q16O1Q1Hp,2A6Q1IQ3LO3O2Q1JQ10Q10Q11Q3HQ1=Q10p,2A6f0O1Q1hQ10f1p,4nodeQ3Kn0100000020000O3O2pB0120O2O2O2pB0125Q2hQ2iQ1GQ2jQ1JQ10Q10Q11Q3HQ2kO2pB0120O2S3MO2Q2wQ2xQ2jQ3MQ3?Q3Af0p,1mp,1np,4nodeQ2If9f:f;fIO8pB212:O3O4Q3JQ2Hp,1nO1O6Q1CQ2[p,1nO2Q3Bp,1tp,1np,1mp,4nodep,2fvp,1nfHfFO8O6p,2t'p,3Et'O6Q1?fMO6pB012BpB012;fPf0fOf3O8pB012Af0O1Q1KQ3FO1Q10Q10Q10Q1~Q1sO1Q20Q1sO1Q2mQ10Q2nf1Q32O4S3NQ22Q10O1Q23Q24Q10O1Q25Q26Q26Q27Q33Q24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q2rQ2<Q2BQ10Q2;Q2DO3S3OO4Q2?O7O6S3PQ2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q33Q24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q2rQ2<Q2BQ10Q2;Q2=Q10Q17O2S3QO3S3RO4Q2?O7O6S3SQ2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q2tQ24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q3RQ2qQ2rO4Q2?O7S3TQ28Q24Q10O1Q25Q26Q26Q27Q29Q10Q2rQ2uQ2:Q10Q34Q16O1O2S3UO4Q2?O7S3VO7S3WQ2@Q26O1Q2tQ24Q10O1Q25Q26Q26Q27Q2sQ3VO7S3XO8O8O8Q2EQ2GpB2126pB2127pB2128pB0129pB012>pB012?Q10Q10Q10Q1=Q10f1Q13f0Q14Q16O1O2O3Q3@pB1000S3YQ1=Q10f2Q13f1Q17O2S3ZO3Q3@pB1000S3[Q11Q12Q13f2Q17O2S3\f3O2S3]Q1:f3f4O2O2Q11Q12f3f4O2Q1:f4f5O2O2pB1000pB1000pB1000pB1129pB112>pB112?f0Q1;fQp,2hmf1f4fPO6pB212:Q11Q12p,2hmfPO2Q1:fPQ1;O2O2Q1^Q10p,2hpfQO1Q10Q11Q2UQ1GQ2VQ1JQ10Q10Q11Q11Q19Q1:f0fSO2O2Q2XO2pB0120O2O2O2pB0121g00jCfQf0O2Q11Q1KQ1=Q10p,2hpfQO1p,1nO3O1Q1KQ1=Q10p,2hpfQO1p,1mO3O1O2Q11Q1KQ1=Q10p,2hpfRO1p,1nO3O1Q1KQ1=Q10p,2hpfRO1p,1mO3O1Q11Q11Q12p,5elemsQ1Cp,2t'p,2hpfSO1O2S3^O2Q1:Q3^Q1FO2O2Q1GQ12Q14Q16O1Q1Hp,2A6Q1IQ3^O3O2Q1JQ10Q10Q11Q11Q19Q1:f0fTO2O2Q1=Q10p,2A6f0O1Q1Cp,2t'p,2hpfTO1O2O3O2pB0120O2O2O2f0Q1KQ1=Q10p,2hpfTO1p,1nO3O1Q1KQ1=Q10p,2hpfUO1p,1mO3O1Q1^Q2YQ2[Q2YQ11Q11Q12p,5elemsQ1Cf0p,2hpfWO1O2S3_O2Q1:Q3_Q1FO2O2Q1GQ12Q14Q16O1Q1Hp,2A6Q1IQ3_O3O2Q1JQ10Q10Q11Q11Q19Q1:f0fXO2O2S3`Q1=Q10p,2A6f0O1Q1Cf1p,2hpfXO1O2O3O2pB0120O2O2O2pB012=Q1^Q10Q1hQ10Q1`p,2hpfVO1p,1nO2S3ap,4nodeQ1hQ10Q1`p,2hpfVO1p,1mO2p,4nodeQ1Cp,1tp,2hpfVO1O2n0100000020000n0100000020000Q10Q11Q2bQ1GQ2cQ1JQ10Q10Q11Q3`Q2dO2pB0120O2O2O2pB0121Q1gQ1hQ3aQ1iQ1lQ1mf0p,2hpfWO1p,1nf2O3pB2124O4Q1=Q1hQ1iQ3aO3Q1nQ1hQ1iQ1hQ11Q11Q12p,5elemsQ1hQ10f0p,4nodeQ1hQ10Q1`p,2hpfXO1p,1mO2S3bp,4nodeQ1Cp,1tp,2hpfXO1O2S3cn0100000020000n0100000020000S3dO2Q1:Q3dQ1FO2O2Q1GQ12Q14Q16O1Q1Hp,2A6Q1IQ3dO3O2Q1JQ10Q10Q11Q11Q19Q1:f0fYO2S3eO2Q1=Q10p,2A6f0O1Q1hQ10f1p,4nodeQ1hQ10Q1`p,2hpfYO1p,1mO2p,4nodeQ1Cp,1tp,2hpfYO1O2S3fn0100000020000n0100000020000O3O2pB0120O2O2O2pB0125Q1gQ1hQ1`p,2hpfWO1p,1mO2S3gQ1iQ1lQ1mf0p,2hpfXO1p,1mf2O3pB2124O4Q1=Q1hQ1iQ3gO3Q1nQ1hQ1iQ1hQ11Q11Q12p,5elemsQ1hQ10f0p,4nodeQ3fn0100000020000S3hO2Q1:Q3hQ1FO2O2Q1GQ12Q14Q16O1Q1Hp,2A6Q1IQ3hO3O2Q1JQ10Q10Q11Q11Q19Q1:f0fZO2S3iO2Q1=Q10p,2A6f0O1Q1hQ10f1p,4nodeQ1Cp,1tp,2hpfZO1O2S3jn0100000020000O3O2pB0120O2O2O2pB0125p,4HordfXf7O2Q11Q11Q12p,5elemsQ3cO2Q1:Q3cp,4nodeO2O2Q1GQ12Q14Q16O1Q1Hp,2hpp,2hlQ3cO3O2Q1JQ10Q10Q11Q11Q12p,2hmf0O2S3kQ3eO2Q1=Q10p,2hpf0O1Q3fO3O2pB0120O2O2O2Q11Q11Q12p,5elemsQ3fO2Q1:Q3fp,4nodeO2O2Q1GQ12Q14Q16O1Q1Hp,2hpp,2hlQ3fO3O2Q1JQ10Q10Q11Q11Q3kQ3iO2Q1=Q10p,2hpf0O1Q3jO3O2pB0120O2O2Q11Q11Q12p,5elemsQ3jO2Q1:Q3jQ1FO2O2Q1GQ12Q14Q16O1Q1Hp,2A6Q1IQ3jO3O2Q1JQ10Q10Q11Q11Q19Q1:f0f[O2O2Q1=Q10p,2A6f0O1Q1Cp,1tp,2hpf[O1O2S3lO3O2pB0120O2O2O2f0Q11Q12p,5elemsQ3lO2Q1:Q3lp,4nodeO2O2Q1GQ12Q14Q16O1Q1Hp,2hpp,2hlQ1Cp,1tp,2hpf\O1O2O3O2Q1JQ10Q10Q11Q11Q3kQ1:f0f]O2O2Q1=Q10p,2hpf0O1Q1Cp,1tp,2hpf]O1O2S3mO3O2pB0120O2O2Q2hQ11Q12p,5elemsQ3mO2Q1:Q3mQ1FO2O2Q1GQ12Q14Q16O1Q1Hp,2A6Q1IQ3mO3O2Q1JQ10Q10Q11Q11Q19Q1:f0f^O2O2Q1=Q10p,2A6f0O1Q1Cp,1tp,2hpf^O1O2S3nO3O2pB0120O2O2p-0Q10Q10Q10Q10Q10Q1~Q1sO1Q20Q1sO1Q2mQ10Q2mQ10Q2mQ10Q31f5Q2oQ10O1O4f2Q2mQ10Q2oQ10O1f5Q21Q10f5O2S3oO4O4f1Q32O4Q22Q10O1Q23Q24Q10O1Q25Q26Q26Q27Q3XQ2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q33Q24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q2:Q10Q15Q34Q34Q16O1O1S3pO1O2S3qQ2<Q2BQ10Q2:Q10Q1SO2S3rQ2DO3S3sO4Q2?O7O6Q2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q33Q24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q3qQ2<Q2BQ10Q3rQ3QO3S3tO4Q2?O7O6Q2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q2tQ24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q3tQ2qQ3qO4Q2?O7g00l7S3uQ24Q10O1Q25Q26Q26Q27f7O6O7Q2@Q26O1Q2tQ24Q10O1Q25Q26Q26Q27Q2sQ28Q24Q10O1Q25Q26Q26Q27Q29Q10Q2rQ2uQ2AQ10Q3UQ2DO3O4Q2?O7O7O8O8O8O8Q2EQ2GpB2126pB2127pB2128pB0129pB012>pB012?pB012@i2C4__x5pB012Ci2D4__p1pB012Dp-0Q10Q10Q10Q10Q10Q11Q2vQ1:f1f2O2O2S3vQ1=Q10f5Q13f4Q14Q16O1O2O3Q3@pB1000Q1=Q10f6Q13f5Q17O2O3Q3@pB1000Q11Q12Q13f6Q17O2f7O2f8O2Q11Q12f4f5O2Q1:f5Q1Ef6Q14Q16O1O2O2O2pB1000pB1000pB1000pB1000pB1129pB112>pB112?pB112@pB112CpB112Df0Q1:f^Q1;O2f^p,2hmp,4nodeQ3np,5elemsf2f>fAf]O:pB212:Q3mQ10Q2Kf0p,1nO2Q2LQ1=Q10f0p,1nO3S3wQ1KQ3wO1O2Q2LQ1=Q10f1p,1nO3S3xQ1KQ3xO1Q1GQ12Q14Q16O1Q1Hp,2A6Q1If2O3O2S3yQ1JQ10Q10Q11Q11Q19Q1:f0faO2O2Q1=Q10p,2A6f0O1f3O3S3zO2pB0120O2O2f0Q1=Q10f2p,1nO3S3{Q1^Q10p,1nQ10Q11Q2aQ1:f0p,4nodeO2O2S3|Q1GQ12Q14Q16O1Q1Hp,2hpp,2hlf1O3O2S3}Q1JQ10Q10Q11Q11Q3kQ1:f0fdO2S3~O2Q1=Q10p,2hpf0O1f2O3S40O2pB0120O2O2Q1GQ3yQ1JQ10Q10Q11Q11Q19Q1:f0feO2S41O2Q3zO2pB0120O2O2i2E5HdisjpB112Ei2F6HrangepB112Fi2G1dpB012GQ11Q12p,5elemsp,1nO2Q1:p,1np,4nodeO2O2Q1GQ12Q14Q16O1Q1Hp,2hpp,2hlp,1nO3O2Q1JQ10Q10Q11Q11Q3kQ1:f0fcO2O2Q1=Q10p,2hpf0O1p,1nO3O2pB0120O2O2g00l[S42Q12Q14Q16O1Q1Hp,2A6Q1Ip,1nO3O2Q1JQ10Q10Q11Q11Q19Q3~O2S43Q1=Q10p,2A6f0O1p,1nO3O2pB0120S44O2g00m5S45Q10Q44Q1>Q2hQ11Q3GQ1:Q1>fcO2O2Q1@p-0Q10Q10Q1~Q1sO1Q20Q1sO1Q2pQ22Q10O1Q23Q24Q10O1Q25Q26Q26Q27Q3PQ2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q3SQ2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q2tQ24Q10O1Q25Q26Q26Q27Q3TQ3uQ24Q10O1Q25Q26Q26Q27f4O6O7S46Q2@Q26O1Q2tQ24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q3RQ2qQ3OO4Q2?O7Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q3OQ2uQ2rO4Q2?O7O7O8O8O8Q2EQ2GpB2126pB2127pB2128pB0129pB012>pB012Dp-0Q10Q10Q3YQ3[Q11Q3]f4O2Q11Q12Q13f3Q17O2S47Q13f3Q14Q16O1O2S48O2Q1:Q48f4O2O2pB1000pB1000pB1000pB1129pB112>pB112Df0Q1:fdQ1;O2fdp,2hmfDfGfcO6pB212:f^O4O4O3pB012EpB012Ff3f0f5f4O8pB012Af0O1Q1KQ3{O1S49Q2Kf3p,1mO2Q2LQ1=Q10f3p,1mO3S4:Q1KQ4:O1O2Q2LQ1=Q10f4p,1mO3S4;Q1KQ4;O1Q1GQ12Q14Q16O1Q1Hp,2A6Q1If5O3O2Q1JQ10Q10Q11Q43Q1=Q10p,2A6f0O1f6O3O2pB0120O2O2f0Q1=Q10f5p,1mO3S4<Q1^Q10p,1mQ10Q3|Q1GQ3}Q1JQ10Q10Q11Q11Q3kQ1:f0fgO2S4=O2S4>Q40O2pB0120O2O2Q49Q1GQ12Q14Q16O1Q1Hp,2A6Q1If3O3O2Q1JQ10Q10Q11Q11Q19Q1:f0fiO2S4?O2Q1=Q10p,2A6f0O1f4O3O2pB0120O2O2i2H3HdnpB112HpB112EpB112FpB012GQ11Q12p,5elemsp,1mO2Q1:p,1mp,4nodeO2O2Q1GQ12Q14Q16O1Q1MO2Q1JQ10Q10Q11Q11Q3kQ1:f0ffO2S4@O2S4AQ1=Q10p,2hpf0O1p,1mO3O2pB0120O2O2Q1KQ1=Q10p,1mp,1nO3O1Q42Q12Q14Q16O1Q1Hp,2A6Q1Ip,1mO3O2Q1JQ10Q10Q11Q11Q19Q1:f0fhO2O2S4BQ1=Q10p,2A6f0O1p,1mO3O2pB0120S4CO2Q45Q10Q4CQ18Q2hQ11Q2SQ1:Q18fgO2O2Q1Bp-0Q10Q10Q1~Q1sO1Q20Q1sO1Q2pQ22Q10O1Q23Q24Q10O1Q25Q26Q26Q27Q3SQ2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q46Q2@Q26O1Q2tQ24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q3RQ2qQ3RO4Q2?O7Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q3RQ2uQ2rO4Q2?O7O7O8O8Q2EQ2GpB2126pB2127pB2128pB0129pB012>pB012Dp-0Q10Q10Q1=Q10f1Q13f0Q17O2O3Q3@pB1000Q11Q12Q3Zf2O2f3O2Q11Q12Q3\Q3\O2Q1:Q3\f3O2O2pB1000pB1000pB1129pB112>pB112Df0Q1:fhQ1;O2fhp,2hmfKfgO5pB212:faO4O4O3pB012HpB012EpB012Ff6f0f8f7f3O9pB012Af0O1Q1KQ4<O1Q1GQ12Q14Q16O1Q1Hp,2hpp,2hlf6O3O2Q1JQ10Q10Q11Q11Q3kQ41O2Q1=Q10p,2hpf0O1f7O3O2pB0120O2Q1GQ12Q14Q16O1Q1Hp,2A6Q1If7O3O2Q1JQ10Q10Q11Q11Q19Q4@O2Q1=Q10p,2A6f0O1f8O3O2pB0120O2O2f7Q12Q14Q16O1Q1Hp,2hpp,2hlf7O3O2Q2xQ12Q14Q16O1Q1Hp,2A6Q1If8O3S4DO2Q1JQ10Q10Q11Q11Q19Q4=O2Q1=Q10p,2A6f0O1f9O3O2pB0120O2Q1^Q10Q1EQ13Q13Q1Hp,2hpp,2hlf8O3Q1_Q1`p,1nf8O2S4EO1O2Q1_Q1`p,1mf8O2O1O2Q1_Q1`p,4nodef8O2O1O2Q10Q12Q14Q16O1f0O2pB0121Q1gQ1hQ4EQ1iQ1lQ1mf0p,1nf9Q2eQ10f9p,1nf6O4O3pB2124O4Q1=Q1hQ1iQ4EO3Q1nQ1hQ1iQ1hQ12Q14Q16O1Q1EQ13Q13Q1Hp,2hpp,2hlf:O3Q1_f0O1O2Q1_Q1`p,1mf:O2S4FO1O2Q1_Q1`p,4nodef:O2S4GO1S4HO2O2pB0125Q1gQ1hQ1`p,1mf9O2S4IQ1iQ1lQ1mf0p,1mf:Q2eQ10f:p,1mf4O4O3pB2124O4Q1=Q1hQ1iQ4IO3Q1nQ1hQ1iQ1hQ12Q14Q16O1Q1EQ13Q13Q1Hp,2hpp,2hlf;O3Q1_Q1iO1O2S4JQ1_f0O1O2Q1_Q1`p,4nodef;O2O1S4KO2O2pB0125g00mOQ4GO1Q11Q12Q1OQ4HO2Q12Q4HQ14Q16O1O2O2Q2FQ10Q1Cp,1tp,2hpfiO1O2S4LO2Q1=Q10f;Q4LO3S4MeQ4Mp-0p-0p-0Q10Q10Q10Q10Q10Q10Q10Q10Q10Q1rQ1sQ1tQ1uQ10Q1xQ10Q1yQ1yQ1yQ1yQ1yQ1yQ1yQ1yQ1yQ2{O1O1O1S4NO1O1S4OO1S4PO1S4QO1S4RO1O2S4SQ1uQ10Q1xQ10Q4PO2S4TQ1|O3O3Q1}O2S4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ1tQ1uQ10Q1xQ10Q4RO2Q1uQ10Q1xQ10Q4OO2Q2|O3O3Q1}O2S4VQ1rQ1sQ4VQ1rQ1sQ4VQ1rQ1sQ4VQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4VQ1rQ1sQ4VQ1rQ1sQ4VQ1rQ1sQ4VQ1rQ1sQ4VQ1rQ1sQ4VQ1rQ1sQ4VQ1rQ1sQ4VQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4VQ1rQ1sQ4VQ1rQ1sQ4VQ1rQ1sQ4VQ1rQ1sQ4VQ1rQ1sQ4VQ1rQ1sQ4VQ1rQ1sQ4VQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4VQ1rQ1sQ4VQ1rQ1sQ4VQ1rQ1sQ4VQ1rQ1sQ4VQ1rQ1sQ4VQ1rQ1sQ4VQ1rQ1sQ4VQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4UQ1rQ1sQ4VQ1rQ1sQ4VQ1rQ1sQ4VQ1rQ1sQ4VQ1~Q1sO1O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3Q20Q1sO1Q2mQ10Q2mQ10Q2mQ10Q32f9Q2oQ10O1O4f2Q2mQ10Q31f9Q2mQ10Q21Q10f9O2f9Q2oQ10O1O4O4S4WO4f1Q2mQ10Q2mQ10Q2oQ10O1f9Q2mQ10Q21Q10f8O2f6Q2oQ10O1O4O4S4Xf9Q2mQ10Q3of9Q21Q10f7O2O4S4YO4O4Q22Q10O1Q23Q24Q10O1Q25Q26Q26Q27Q2tQ24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q2>Q2qQ2rO4Q2?O7Q3uQ24Q10O1Q25Q26Q26Q27f;O6S4ZO7Q2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q33Q24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q2:Q10Q15Q34Q39O1S4[O1O2S4\Q2<Q2:Q10Q34Q35O1O2S4]O4Q2?O7O6Q2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q33Q24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q4\Q2<Q2:Q10Q4[O2S4^O4Q2?O7O6Q2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q3>Q2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q2tQ24Q10O1Q25Q26Q26Q27Q3uQ24Q10O1Q25Q26Q26Q27f<O6S4_Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q4\Q2uQ3;O4Q2?O7O7Q2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q33Q24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q2:Q10Q34Q3:O1O2S4`Q2<Q4]O4Q2?O7O6Q2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q33Q24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q4`Q2<Q4^O4Q2?O7O6Q2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q33Q24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q2:Q10Q34Q3pO1O2S4aQ2<Q3sO4Q2?O7O6Q2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q33Q24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q4aQ2<Q3tO4Q2?O7O6Q2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q33Q24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q4]Q2<Q3;O4Q2?O7O6Q2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q33Q24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q4^Q2<Q3;O4Q2?O7O6Q2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q33Q24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q4^Q2<Q4]O4Q2?O7O6Q2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q2tQ24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q3tQ2qQ4aO4Q2?O7Q3uQ24Q10O1Q25Q26Q26Q27f=O6S4bO7Q2@Q26O1Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q2DQ2qQ2AQ10Q2CQ2rO3O4Q2?O7O8O8O8O8O8O8O8O8O8O8O8O8O8Q2EQ2GpB2126pB2127pB2128pB0129pB012>pB012?pB012@pB012Ci2I4__x6pB012Ii2J4__x7pB012Ji2K4__x8pB012Ki2L4__x9pB012LpB012Di2M4__p2pB012Mi2N4__p3pB012Np-0p-0p-0Q10Q10Q10Q10Q10Q10Q10Q10Q10Q11Q12Q1Of1O2f9O2Q1=Q10f9f6O3Q3@pB1000Q1=Q10f:f6O3Q3@pB1000Q12Q14Q16O1f3O2Q11f>Q1:f<f7O2O2Q1=Q10f<f:O3Q3@pB1000Q1=Q10f=f:O3Q3@pB1000Q1=Q10f=Q13f9Q14Q16O1O2O3Q3@pB1000Q1=Q10f>Q13f:Q17O2O3Q3@pB1000Q1=Q10f>f<O3Q3@pB1000S4cQ1=Q10f>f=O3Q3@pB1000S4dQ1=Q10f?f@O3Q3@pB1000S4eQ11Q12Q13f>Q17O2fBO2fGO2Q12Q14Q16O1Q1EQ13Q13f=Q1OO2Q1OO2f>O2O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1129pB112>pB112?pB112@pB112CpB112IpB112JpB112KpB112LpB112DpB112MpB112Nf0Q1:fkQ1;O2Q12p,5elemsf=O2Q12Q1_Q1`p,4nodef=O2O1S4fQ14Q16O1O2f=p,2hpfkO1fkp,1mp,1np,4nodep,2hmQ4fQ1Hp,2hpp,2hlf=O3f2f7f:f5f?fEfFfKfNfRfSfafjOIpB212:i2O5heq_dpB212OQ12Q14Q16O1Q1EQ13Q4JQ1_Q1iO1O2Q4KO2O2epB2124Q4Ff0O6pB2124Q1`p,1nf9O2f0O6pB2124Q4DQ2Jf8O1O6O3i2P5HlivepB012Pf0O1Q1JQ10Q10Q11Q4AQ1=Q10p,2hpf0O1f8O3O2pB0120O2Q1JQ10Q10Q11Q4>Q1=Q10p,2hpf0O1f9O3O2pB0120Q1GQ12Q14Q16O1Q1Hp,2A6Q1If9O3O2Q1JQ10Q10Q11Q4BQ1=Q10p,2A6f0O1f:O3O2pB0120O2O2f0Q10Q11Q11Q3kQ4?O2Q1=Q10p,2hpf0O1f;O3O2Q11Q11Q12p,2hmf1O2Q1:f1fjO2O2Q1=Q10p,2hpf1O1f<O3Q1GQ12Q14Q16O1Q1Hp,2A6Q1If=O3O2Q1JQ10Q10Q11Q11Q19Q1:f0flO2O2Q1=Q10p,2A6f0O1f>O3O2pB0120O2O2f0Q11Q12p,2hmf3O2Q1:f3flO2O2Q1=Q10p,2hpf4O1f?O3Q42Q12Q14Q16O1Q1Hp,2A6Q1If@O3O2Q1JQ10Q10Q11Q11Q19Q1:f0foO2O2Q1=Q10p,2A6f0O1fAO3O2pB0120S4gO2Q45Q10Q4gf5Q2hQ11Q12Q18f5O2Q1:f5fnO2O2Q1=Q10p,2A6f5O1f@O3Q2FQ10Q1Cp,1tp,2hpfnO1O2S4hO2Q1=Q10f@Q4hO3S4ieS4jQ4ip-0Q10Q10Q10Q1~Q1sO1Q20Q1sO1Q3NQ22Q10O1Q23Q24Q10O1Q25Q26Q26Q27Q3XQ2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q33Q24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q3UQ2<Q3OO4Q2?O7O6Q2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q33Q24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q3UQ2<Q3RO4Q2?O7O6Q2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q2tQ24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q3RQ2qQ3UO4Q2?O7Q3uQ24Q10O1Q25Q26Q26Q27f5O6O7Q2@Q26O1Q3WO8O8O8O8Q2EQ2GpB2126pB2127pB2128pB0129pB012>pB012?pB012Dp-0Q10Q10Q10Q3vQ1=Q10f3Q13f1Q14Q16O1O2O3Q3@pB1000Q1=Q10f4Q3\O3Q3@pB1000Q11Q12Q47f5O2f6O2Q11Q12Q13f4Q17O2f5O2Q1:f5f6O2O2pB1000pB1000pB1000pB1000pB1129pB112>pB112?pB112Df0Q1:fpQ1;O2S4kfpf7p,2hmf3fPfSfoO8pB212:pB212OQ4jQ4ip-0p-0p-0Q10Q10Q10Q10Q10Q10Q10Q10Q10Q1rQ1sQ1tQ1uQ10Q4SQ1uQ10Q4TQ2~O3O3Q1}O2S4lQ1rQ1sQ4lQ1rQ1sQ1tQ1uQ10Q1xQ10Q4QO2Q1uQ10Q1xQ10Q4NO2Q1|O3O3Q1}O2S4mQ1rQ1sQ4mQ1rQ1sQ1tQ1uQ10Q4SQ1uQ10Q4TQ1uQ10Q2|Q30O3O3O3Q1}O2S4nQ1rQ1sQ4mQ1rQ1sQ4lQ1rQ1sQ4lQ1rQ1sQ4lQ1rQ1sQ4lQ1rQ1sQ4mQ1rQ1sQ4nQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4lQ1rQ1sQ4lQ1rQ1sQ4lQ1rQ1sQ4lQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4nQ1rQ1sQ4mQ1rQ1sQ4lQ1rQ1sQ4lQ1rQ1sQ4lQ1rQ1sQ4lQ1rQ1sQ4mQ1rQ1sQ4nQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4lQ1rQ1sQ4lQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4lQ1rQ1sQ4lQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4nQ1rQ1sQ4mQ1rQ1sQ4lQ1rQ1sQ4lQ1rQ1sQ4lQ1rQ1sQ4lQ1rQ1sQ4mQ1rQ1sQ4nQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4lQ1rQ1sQ4lQ1rQ1sQ4lQ1rQ1sQ4lQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4nQ1rQ1sQ4mQ1rQ1sQ4lQ1rQ1sQ4lQ1rQ1sQ4lQ1rQ1sQ4lQ1rQ1sQ4mQ1rQ1sQ4nQ1rQ1sQ4mQ1rQ1sQ4mQ1rQ1sQ4lQ1rQ1sQ4lQ1~Q1sO1O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3Q20Q1sO1Q2mQ10Q2mQ10Q4Xf2Q4YO4f1Q2mQ10Q4Wf3Q2oQ10O1O4O4Q22Q10O1Q23Q24Q10O1Q25Q26Q26Q27Q33Q24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q4`Q2<Q36O4Q2?O7O6Q2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q33Q24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q4`Q2<Q3;O4Q2?O7O6Q2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q2tQ24Q10O1Q25Q26Q26Q27Q2sQ28Q24Q10O1Q25Q26Q26Q27Q29Q10Q2rQ2uQ3qO4Q2?O7O7Q2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q2tQ24Q10O1Q25Q26Q26Q27Q4ZQ28Q24Q10O1Q25Q26Q26Q27Q29Q10Q4`Q2uQ37O4Q2?O7O7Q2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q33Q24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q2:Q10Q15Q3:O1O2S4oQ2<Q36O4Q2?O7O6Q2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q33Q24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q4oQ2<Q3;O4Q2?O7O6Q2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q2tQ24Q10O1Q25Q26Q26Q27Q4_Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q3qQ2uQ3UO4Q2?O7O7Q2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q33Q24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q3qQ2<Q3OO4Q2?O7O6Q2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q33Q24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q3qQ2<Q3RO4Q2?O7O6Q2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q38Q2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q3<Q2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q3=Q2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q2tQ24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q3RQ2qQ3qO4Q2?O7Q4bO7Q2@Q26O1Q3XO8O8O8O8O8O8O8O8O8O8O8O8O8Q2EQ2GpB2126pB2127pB2128pB0129pB012>pB012?pB012@pB012CpB012IpB012JpB012KpB012LpB012DpB012MpB012Np-0p-0p-0Q10Q10Q10Q10Q10Q10Q10Q10Q10Q1=Q10f8f5O3Q3@pB1000Q1=Q10f9f5O3Q3@pB1000Q11Q12f2f3O2Q1:f3f8O2O2Q11f<Q1:f;f6O2O2Q1=Q10f;f9O3Q3@pB1000Q1=Q10f<f9O3Q3@pB1000Q11f@Q1:f<f8O2O2Q1=Q10f=Q13f7Q14Q16O1O2O3Q3@pB1000Q1=Q10f>Q13f8Q17O2O3Q3@pB1000Q4cQ4dQ4eQ11Q12Q13f<Q17O2fBO2fGO2Q11Q12f=f>O2Q1:f>f?O2O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1129pB112>pB112?pB112@pB112CpB112IpB112JpB112KpB112LpB112DpB112MpB112Nf0Q4kQ12p,2hmfpO2Q12p,5elemsfBO2fBp,2hpfpO1fpp,1mp,1np,4nodeQ1;f7p,2hmf<f?f3fDfJfKfOfPfSfWfXfffoOIpB212:pB212OQ11Q12p,2hmf5O2Q1:f5Q1;O2O2Q1^Q10p,2hpf6O1Q10Q1=Q10f0fBO3pB0121f1p,2A6f6O1g00nlS4pf6f0O2O6i2Q4Hp'wpB212QO4O4O3i2R3HeqpB012Ri2S3Hp'pB012Sf1f0O2n2001000000121000000pB0124pB0120f1f0O2n2001000000121123000pB0124f0O1n200100000021100011000i2T3HdmpB012Tf0O1i2U1si2V1nn200112U00021112A1112VpB212UpB012Hf0O1n200112U00021112A1112VpB212UpB212GO4pB012EpB012Ff1f0O2n2001000010121000000i2W1apB212WQ3bf0O6pB2124Q1`p,2hpfWO1p,1nO2f0O6pB2124Q1CQ2[p,2hpfVO1O2Q3Bp,1tp,1np,1mp,4nodep,2fvp,2hpfVO1fLfJO8O6p,2t'p,3Et'O6i2X3HxmpB012Xi2Y3HxnpB012Yf1f0O2n2001000010121000000pB212Wp,2A6fQO1Q4pfQf0O2O6i2Z3HpwpB212Zi2[3Hp1pB012[f0O1n200112U01021112A1112VpB212UpB012Bf0O1n200112U01021112A1112VpB212Ui2\:HnodecountpB212\i2]3HmnpB012]i2^3HnnpB012^f1f0O2n2001000010121000000pB0124i2_3HpnpB012_f1f0O2n2001000010121000000pB0124i2`3HlnpB012`f1f0O2n2001000010121000000pB212Wi2a3HnbpB212ai2b2_HpB012bi2c3HnmpB012cf1f0O2n2001000010121000000pB212Wi2d3Hm2pB012di2e3Hn1pB012ef1f0O2n2001000010121000000pB212WpB012;pB012<o").
Qed.

Lemma ts_frq_A6 : forall x, x < elems -> t_freq t' x = t_freq t1 x.
Proof.
  intros x Hx. rewrite Et', trip_freq by lia. apply Hfrq. exact Hx.
Qed.

Lemma ts_dlf_A6 : forall y,
  lcount A6 (hl - 1) y + pcount A6 (hm - 2) y = 0 ->
  tr_dl t' y = tr_dl t1 y.
Proof.
  intros y Htot0.
  rewrite ts_lcount_A6, ts_pcount_A6 in Htot0.
  pose proof (wcount_nonneg hp 1 (Z.to_nat hl) y) as Hl0.
  pose proof (wcount_nonneg hp hm (Z.to_nat (HEAP_SIZE - hm)) y) as Hp0.
  pose proof (ind_0_1 (Z.eqb node y)) as Hbn.
  destruct ts_n_live as [Hn1 _]. destruct ts_nm as [Hnm [Hm1 _]].
  unfold lcount, pcount in *.
  assert (Hyn : y <> n) by (intro He; rewrite <- He in Hn1; lia).
  assert (Hym : y <> m) by (intro He; rewrite <- He in Hm1; lia).
  rewrite Et'.
  unfold t_setdad. cbn [tr_dl].
  rewrite zset_other by exact Hyn.
  rewrite zset_other by exact Hym.
  change (tr_dl (t_setfreq t node fv) y) with (tr_dl t y).
  apply Hdlf. lia.
Qed.

(** The whole invariant at the successor state, assembled. *)
Lemma ts_census_out :
  CensusInv elems maxc1 t1 hlen1
    {| b_tree := t'; b_heap := A6; b_dep := dep';
       b_hlen := hl - 1; b_hmax := hm - 2; b_node := node + 1 |}.
Proof.
  constructor; cbn [b_tree b_heap b_dep b_hlen b_hmax b_node].
  - lia.
  - lia.
  - lia.
  - intro x.
    rewrite ts_lcount_A6, ts_pcount_A6.
    pose proof (Hcons x) as Hc.
    pose proof (created_extend elems node x ltac:(lia)) as Hext. lia.
  - exact ts_dad_A6.
  - exact ts_ord_A6.
  - exact ts_frq_A6.
  - exact ts_dlf_A6.
Qed.

(** The final trip's singleton sift leaves the fresh node at slot 1. *)
Lemma ts_done_slot : hl = 2 -> A6 1 = node.
Proof.
  intro H2.
  rewrite EA6, H2.
  replace (2 - 1) with 1 by lia.
  rewrite pqdownheap_singleton.
  rewrite EA5. apply zset_same.
Qed.

End TripShape.


(** ** The step and the loop, on [BtSt] *)

Lemma census_step : forall elems maxc1 t1 hlen1 st st',
  maxc1 < elems -> 0 < elems <= L_CODES -> hlen1 <= L_CODES ->
  2 <= b_hlen st -> Gap st -> b_hmax st <= HEAP_SIZE ->
  (bt_step st = BtCont st' \/ bt_step st = BtDone st') ->
  CensusInv elems maxc1 t1 hlen1 st ->
  CensusInv elems maxc1 t1 hlen1 st'
  /\ b_hlen st' = b_hlen st - 1
  /\ b_hmax st' = b_hmax st - 2
  /\ b_node st' = b_node st + 1
  /\ (b_hlen st = 2 -> b_heap st' 1 = b_node st).
Proof.
  intros elems maxc1 t1 hlen1 st st' Hme Hel Hh1 Hhl2 Hgap Hhm Hst Hinv.
  destruct Hinv as [Hnd Ehm Ehl Hcons Hdad Hord Hfrq Hdlf].
  unfold Gap in Hgap.
  unfold bt_step, SMALLEST in Hst. cbv zeta in Hst.
  destruct (Z.leb 2 (b_hlen st - 1));
    destruct Hst as [Hst|Hst]; try discriminate;
    inversion Hst; subst st'; cbn [b_tree b_heap b_dep b_hlen b_hmax b_node];
    replace (b_hmax st - 1 - 1) with (b_hmax st - 2) by lia;
    (split;
     [ eapply ts_census_out; try reflexivity; try assumption; lia
     | split; [reflexivity | split; [reflexivity | split; [reflexivity|]]];
       intro H2; eapply ts_done_slot; try reflexivity; exact H2 ]).
Qed.

Lemma census_loop : forall fuel elems maxc1 t1 hlen1 st,
  maxc1 < elems -> 0 < elems <= L_CODES -> hlen1 <= L_CODES ->
  2 <= b_hlen st -> Gap st -> b_hmax st <= HEAP_SIZE ->
  CensusInv elems maxc1 t1 hlen1 st ->
  match bt_loop fuel st with
  | Some stf => CensusInv elems maxc1 t1 hlen1 stf
                /\ b_hlen stf = 1
                /\ b_heap stf 1 = b_node stf - 1
  | None => True
  end.
Proof.
  induction fuel as [|f IH];
    intros elems maxc1 t1 hlen1 st Hme Hel Hh1 Hhl2 Hgap Hhm Hinv.
  - exact I.
  - cbn [bt_loop].
    destruct (bt_step st) as [st'|st'] eqn:Est.
    + assert (Hor : bt_step st = BtCont st' \/ bt_step st = BtDone st')
        by (left; exact Est).
      destruct (census_step elems maxc1 t1 hlen1 st st'
                  Hme Hel Hh1 Hhl2 Hgap Hhm Hor Hinv)
        as [Hinv' [Ehl' [Ehm' [End' Hdone]]]].
      assert (Hlen' : 2 <= b_hlen st').
      { unfold bt_step, SMALLEST in Est. cbv zeta in Est.
        destruct (Z.leb 2 (b_hlen st - 1)) eqn:E2; [|discriminate].
        apply Z.leb_le in E2. lia. }
      assert (Hgap' : Gap st') by (unfold Gap in *; lia).
      assert (Hhm' : b_hmax st' <= HEAP_SIZE) by lia.
      exact (IH elems maxc1 t1 hlen1 st' Hme Hel Hh1 Hlen' Hgap' Hhm' Hinv').
    + assert (Hor : bt_step st = BtCont st' \/ bt_step st = BtDone st')
        by (right; exact Est).
      destruct (census_step elems maxc1 t1 hlen1 st st'
                  Hme Hel Hh1 Hhl2 Hgap Hhm Hor Hinv)
        as [Hinv' [Ehl' [Ehm' [End' Hdone]]]].
      assert (H2 : b_hlen st = 2).
      { unfold bt_step, SMALLEST in Est. cbv zeta in Est.
        destruct (Z.leb 2 (b_hlen st - 1)) eqn:E2; [discriminate|].
        apply Z.leb_gt in E2. lia. }
      split; [exact Hinv'|]. split; [lia|].
      rewrite (Hdone H2). lia.
Qed.

Print Assumptions census_step.
Print Assumptions census_loop.
