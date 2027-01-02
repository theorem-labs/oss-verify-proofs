(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/varnish/esi_parse_fuzzer/proofs/lib/Zk/RF_free.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 536 of its 609 lines of code are new or changed and 2676 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzMW/MWarm.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import STree Malloc MI_Arith MI_Bits.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Definition WARM_N : Z := 65536.
(** The largest size class of a size in [1, WARM_N]. *)
Definition WARM_SC : Z := 44.
(** The live bound: an allocation is served while fewer than [WARM_L] slots are live. *)
Definition WARM_L : Z := 12.

Definition cptr_eq_dec (x y : cptr) : {x = y} + {x <> y} := decide (x = y).

(** Every set bit of [m] lies in [lo, hi]. *)
Definition bits_in (m lo hi : Z) : Prop := 0 <= m /\ forall j, Z.testbit m j = true -> lo <= j <= hi.

(** The group [g] (memory [base]) that serves size class [sc] in [cs]. *)
Record wgroup (cs : mstate) (sc : Z) (g base : aptr) : Prop := mkWG {
  wg_active : active cs sc = Some g;
  wg_mem : m_mem (get_meta_rec cs g) = Some base;
  wg_sc : m_sizeclass (get_meta_rec cs g) = sc;
  wg_ring : m_next (get_meta_rec cs g) = Some g;
  wg_last : WARM_L <= m_last_idx (get_meta_rec cs g) <= 31;
  wg_aidx : group_active_idx cs base = m_last_idx (get_meta_rec cs g);
  wg_avail : bits_in (m_avail (get_meta_rec cs g)) 1 (m_last_idx (get_meta_rec cs g));
  wg_freed : bits_in (m_freed (get_meta_rec cs g)) 1 (m_last_idx (get_meta_rec cs g));
  wg_disj : Z.land (m_avail (get_meta_rec cs g)) (m_freed (get_meta_rec cs g)) = 0;
  wg_slots : forall i, 0 <= i <= m_last_idx (get_meta_rec cs g) -> s_slots cs !! slot_of cs g i = Some (g, i)
}.

(** Slot [i] of [g] is allocated: past slot 0, in neither mask. *)
Definition w_alloc (cs : mstate) (g : aptr) (i : Z) : Prop :=
  1 <= i <= m_last_idx (get_meta_rec cs g)
  /\ Z.testbit (m_avail (get_meta_rec cs g)) i = false /\ Z.testbit (m_freed (get_meta_rec cs g)) i = false.

(** [s] is an allocated slot of a serving group. *)
Definition wlive (cs : mstate) (s : cptr) : Prop :=
  exists sc g base i, 0 <= sc <= WARM_SC /\ wgroup cs sc g base /\ w_alloc cs g i /\ s = slot_of cs g i.

Definition warm (R : list cptr) (cs : mstate) : Prop :=
  (forall sc, 0 <= sc <= WARM_SC -> exists g base, wgroup cs sc g base)
  /\ Forall (wlive cs) R
  /\ (forall sc g base i, 0 <= sc <= WARM_SC -> wgroup cs sc g base -> w_alloc cs g i -> In (slot_of cs g i) R).

(* ------------------------------------------------------------------------- *)
(* The state algebra                                                         *)
(* ------------------------------------------------------------------------- *)

(** What a slot's address and a group's place in the model read of its meta. *)
Definition same_shape (r r' : meta) : Prop :=
  m_mem r' = m_mem r /\ m_last_idx r' = m_last_idx r /\ m_maplen r' = m_maplen r /\ m_sizeclass r' = m_sizeclass r
  /\ m_next r' = m_next r.

Lemma same_shape_sym : forall r r', same_shape r r' -> same_shape r' r.
Proof. intros r r' (E1 & E2 & E3 & E4 & E5). repeat split; congruence. Qed.

Lemma slot_start_shape : forall r r' i, same_shape r r' -> slot_start' r' i = slot_start' r i.
Proof. intros r r' i (E1 & E2 & E3 & E4 & _). unfold slot_start', get_stride. rewrite E1, E2, E3, E4. reflexivity. Qed.

(** [cs'] is [cs] but for the masks of [g]'s meta. *)
Definition same_but (g : aptr) (cs cs' : mstate) : Prop :=
  (forall sc, active cs' sc = active cs sc) /\ (forall b, group_active_idx cs' b = group_active_idx cs b)
  /\ s_slots cs' = s_slots cs /\ (forall x, x <> g -> get_meta_rec cs' x = get_meta_rec cs x)
  /\ same_shape (get_meta_rec cs g) (get_meta_rec cs' g).

Lemma same_but_sym : forall g cs cs', same_but g cs cs' -> same_but g cs' cs.
Proof.
  intros g cs cs' (Ha & Hg & Hs & Ho & Hsh). split; [intros sc; rewrite Ha; reflexivity|].
  split; [intros b; rewrite Hg; reflexivity|]. split; [rewrite Hs; reflexivity|].
  split; [intros x N; rewrite (Ho x N); reflexivity | apply same_shape_sym; exact Hsh].
Qed.

Lemma slot_of_same : forall g cs cs' x i, same_but g cs cs' -> slot_of cs' x i = slot_of cs x i.
Proof.
  intros g cs cs' x i (_ & _ & _ & Ho & Hs). unfold slot_of. destruct (decide (x = g)) as [->|N].
  - apply slot_start_shape. exact Hs.
  - rewrite (Ho x N). reflexivity.
Qed.

Lemma wgroup_same : forall g cs cs' sc x b, same_but g cs cs' -> x <> g -> wgroup cs sc x b -> wgroup cs' sc x b.
Proof.
  intros g cs cs' sc x b Hs N W. pose proof Hs as (Ha & Hg & Hsl & Ho & _).
  destruct W as [W1 W2 W3 W4 W5 W6 W7 W8 W9 W10]. constructor; rewrite ?(Ho x N).
  - rewrite Ha. exact W1.
  - exact W2.
  - exact W3.
  - exact W4.
  - exact W5.
  - rewrite Hg. exact W6.
  - exact W7.
  - exact W8.
  - exact W9.
  - intros i Hi. rewrite Hsl, (slot_of_same g cs cs' x i Hs). exact (W10 i Hi).
Qed.

(** A slot is free when its bit is in either mask. *)
Definition free_bit (r : meta) (j : Z) : bool := Z.testbit (m_avail r) j || Z.testbit (m_freed r) j.

Lemma free_bit_false : forall r j,
  free_bit r j = false <-> Z.testbit (m_avail r) j = false /\ Z.testbit (m_freed r) j = false.
Proof. intros r j. unfold free_bit. apply orb_false_iff. Qed.

Lemma wgroup_sc_eq : forall cs sc sc' g b b', wgroup cs sc g b -> wgroup cs sc' g b' -> sc' = sc.
Proof. intros cs sc sc' g b b' W W'. rewrite <- (wg_sc _ _ _ _ W), <- (wg_sc _ _ _ _ W'). reflexivity. Qed.

(** The serving group of [sc] in [cs], carried to [cs'] (only its masks changed). *)
Lemma wgroup_masks : forall cs cs' sc g base, wgroup cs sc g base -> same_but g cs cs' ->
  bits_in (m_avail (get_meta_rec cs' g)) 1 (m_last_idx (get_meta_rec cs g)) ->
  bits_in (m_freed (get_meta_rec cs' g)) 1 (m_last_idx (get_meta_rec cs g)) ->
  Z.land (m_avail (get_meta_rec cs' g)) (m_freed (get_meta_rec cs' g)) = 0 ->
  wgroup cs' sc g base.
Proof.
  intros cs cs' sc g base W Hs Ha' Hf' Hd'. pose proof Hs as (Hact & Hgai & Hsl & Ho & Hsh).
  pose proof Hsh as (Sm & Sl & Smp & Ssc & Snx).
  destruct W as [W1 W2 W3 W4 W5 W6 W7 W8 W9 W10]. constructor.
  - rewrite Hact. exact W1.
  - rewrite Sm. exact W2.
  - rewrite Ssc. exact W3.
  - rewrite Snx. exact W4.
  - rewrite Sl. exact W5.
  - rewrite Hgai, Sl. exact W6.
  - rewrite Sl. exact Ha'.
  - rewrite Sl. exact Hf'.
  - exact Hd'.
  - intros i Hi. rewrite Sl in Hi. rewrite Hsl, (slot_of_same g cs cs' g i Hs). exact (W10 i Hi).
Qed.

(** An allocation takes slot [k] of the serving group [g]: [warm] holds again with the new slot live. *)
Lemma warm_take : forall R cs cs' sc g base k,
  warm R cs -> 0 <= sc <= WARM_SC -> wgroup cs sc g base -> same_but g cs cs' ->
  bits_in (m_avail (get_meta_rec cs' g)) 1 (m_last_idx (get_meta_rec cs g)) ->
  bits_in (m_freed (get_meta_rec cs' g)) 1 (m_last_idx (get_meta_rec cs g)) ->
  Z.land (m_avail (get_meta_rec cs' g)) (m_freed (get_meta_rec cs' g)) = 0 ->
  free_bit (get_meta_rec cs g) k = true ->
  (forall j, free_bit (get_meta_rec cs' g) j = free_bit (get_meta_rec cs g) j && negb (j =? k)) ->
  warm (slot_of cs g k :: R) cs'.
Proof.
  intros R cs cs' sc g base k (Hgr & HR & Hc) Hsc W Hs Ha' Hf' Hd' Hk Hfb.
  pose proof Hs as (Hact & Hgai & Hsl & Ho & Hsh). pose proof Hsh as (Sm & Sl & Smp & Ssc & Snx).
  pose proof (wgroup_masks cs cs' sc g base W Hs Ha' Hf' Hd') as W'.
  assert (Hkr : 1 <= k <= m_last_idx (get_meta_rec cs g)).
  { unfold free_bit in Hk. apply orb_true_iff in Hk as [Hk|Hk];
      [exact (proj2 (wg_avail _ _ _ _ W) k Hk) | exact (proj2 (wg_freed _ _ _ _ W) k Hk)]. }
  split; [|split].
  - intros sc' Hsc'. destruct (Hgr sc' Hsc') as (g' & b' & W2). destruct (decide (g' = g)) as [->|N].
    + rewrite (wgroup_sc_eq cs sc sc' g base b' W W2). exists g, base. exact W'.
    + exists g', b'. exact (wgroup_same g cs cs' sc' g' b' Hs N W2).
  - constructor.
    + exists sc, g, base, k. split; [exact Hsc|]. split; [exact W'|]. split.
      * unfold w_alloc. rewrite Sl. split; [exact Hkr|]. apply free_bit_false.
        rewrite Hfb, Z.eqb_refl, andb_false_r. reflexivity.
      * rewrite (slot_of_same g cs cs' g k Hs). reflexivity.
    + eapply Forall_impl; [exact HR|]. intros s (sc'' & g'' & b'' & i & Hsc'' & W2 & Hal & ->).
      destruct (decide (g'' = g)) as [->|N].
      * exists sc, g, base, i. split; [exact Hsc|]. split; [exact W'|]. split.
        -- unfold w_alloc in *. rewrite Sl. destruct Hal as (Hi & Ha0 & Hf0). split; [exact Hi|].
           apply free_bit_false. rewrite Hfb. apply andb_false_intro1. apply free_bit_false. split; assumption.
        -- rewrite (slot_of_same g cs cs' g i Hs). reflexivity.
      * exists sc'', g'', b'', i. split; [exact Hsc''|]. split; [exact (wgroup_same g cs cs' sc'' g'' b'' Hs N W2)|].
        split.
        -- unfold w_alloc in *. rewrite (Ho g'' N). exact Hal.
        -- rewrite (slot_of_same g cs cs' g'' i Hs). reflexivity.
  - intros sc' g' b' i Hsc' W2 Hal. rewrite (slot_of_same g cs cs' g' i Hs).
    destruct (decide (g' = g)) as [->|N].
    + unfold w_alloc in Hal. rewrite Sl in Hal. destruct Hal as (Hi & Hb0).
      pose proof (proj2 (free_bit_false _ _) Hb0) as E. rewrite Hfb in E.
      destruct (Z.eqb_spec i k) as [->|Nik]; [left; reflexivity|].
      right. apply (Hc sc g base i Hsc W). unfold w_alloc. split; [exact Hi|]. apply free_bit_false.
      rewrite andb_true_r in E. exact E.
    + right. apply (Hc sc' g' b' i Hsc' (wgroup_same g cs' cs sc' g' b' (same_but_sym g cs cs' Hs) N W2)).
      unfold w_alloc in *. rewrite <- (Ho g' N). exact Hal.
Qed.

(** A free slot of a serving group is no live slot (the slot table names each slot's group and index once). *)
Lemma warm_fresh : forall R cs sc g base k, warm R cs -> 0 <= sc <= WARM_SC -> wgroup cs sc g base ->
  free_bit (get_meta_rec cs g) k = true -> ~ In (slot_of cs g k) R.
Proof.
  intros R cs sc g base k (_ & HR & _) Hsc W Hk Hin.
  assert (Hkr : 1 <= k <= m_last_idx (get_meta_rec cs g)).
  { unfold free_bit in Hk. apply orb_true_iff in Hk as [Hk'|Hk'];
      [exact (proj2 (wg_avail _ _ _ _ W) k Hk') | exact (proj2 (wg_freed _ _ _ _ W) k Hk')]. }
  rewrite List.Forall_forall in HR. destruct (HR _ Hin) as (sc' & g' & b' & i & Hsc' & W2 & Hal & E).
  pose proof Hal as (Hi & Ha0 & Hf0).
  pose proof (wg_slots _ _ _ _ W k ltac:(lia)) as S1.
  pose proof (wg_slots _ _ _ _ W2 i ltac:(lia)) as S2.
  rewrite <- E, S1 in S2. injection S2 as E1 E2. subst g' i.
  unfold free_bit in Hk. rewrite Ha0, Hf0 in Hk. discriminate Hk.
Qed.

(** Slots of serving groups are distinct exactly when their (group, index) pairs are. *)
Lemma slot_of_inj : forall cs sc sc' g g' b b' i i', wgroup cs sc g b -> wgroup cs sc' g' b' ->
  0 <= i <= m_last_idx (get_meta_rec cs g) -> 0 <= i' <= m_last_idx (get_meta_rec cs g') ->
  slot_of cs g i = slot_of cs g' i' -> g = g' /\ i = i'.
Proof.
  intros cs sc sc' g g' b b' i i' W W' Hi Hi' E.
  pose proof (wg_slots _ _ _ _ W i Hi) as S. pose proof (wg_slots _ _ _ _ W' i' Hi') as S'.
  rewrite E in S. rewrite S in S'. injection S' as -> ->. split; reflexivity.
Qed.

(** A free returns slot [i] of the serving group [g]: [warm] holds again without it. *)
Lemma warm_give : forall R cs cs' sc g base i,
  warm R cs -> 0 <= sc <= WARM_SC -> wgroup cs sc g base -> same_but g cs cs' ->
  bits_in (m_avail (get_meta_rec cs' g)) 1 (m_last_idx (get_meta_rec cs g)) ->
  bits_in (m_freed (get_meta_rec cs' g)) 1 (m_last_idx (get_meta_rec cs g)) ->
  Z.land (m_avail (get_meta_rec cs' g)) (m_freed (get_meta_rec cs' g)) = 0 ->
  w_alloc cs g i ->
  (forall j, free_bit (get_meta_rec cs' g) j = free_bit (get_meta_rec cs g) j || (j =? i)) ->
  warm (remove cptr_eq_dec (slot_of cs g i) R) cs'.
Proof.
  intros R cs cs' sc g base i (Hgr & HR & Hc) Hsc W Hs Ha' Hf' Hd' Hai Hfb.
  pose proof Hs as (Hact & Hgai & Hsl & Ho & Hsh). pose proof Hsh as (Sm & Sl & Smp & Ssc & Snx).
  pose proof (wgroup_masks cs cs' sc g base W Hs Ha' Hf' Hd') as W'.
  pose proof Hai as (Hir & _).
  split; [|split].
  - intros sc' Hsc'. destruct (Hgr sc' Hsc') as (g' & b' & W2). destruct (decide (g' = g)) as [->|N].
    + rewrite (wgroup_sc_eq cs sc sc' g base b' W W2). exists g, base. exact W'.
    + exists g', b'. exact (wgroup_same g cs cs' sc' g' b' Hs N W2).
  - apply List.Forall_forall. intros s Hin. apply in_remove in Hin as [Hin Hne].
    rewrite List.Forall_forall in HR. destruct (HR s Hin) as (sc'' & g'' & b'' & j & Hsc'' & W2 & Hal & ->).
    destruct (decide (g'' = g)) as [->|N].
    + exists sc, g, base, j. split; [exact Hsc|]. split; [exact W'|]. split.
      * unfold w_alloc in *. rewrite Sl. destruct Hal as (Hj & Hb0). split; [exact Hj|].
        apply free_bit_false. rewrite Hfb. apply orb_false_intro; [apply free_bit_false; exact Hb0|].
        apply Z.eqb_neq. intros ->. exact (Hne eq_refl).
      * rewrite (slot_of_same g cs cs' g j Hs). reflexivity.
    + exists sc'', g'', b'', j. split; [exact Hsc''|]. split; [exact (wgroup_same g cs cs' sc'' g'' b'' Hs N W2)|].
      split.
      * unfold w_alloc in *. rewrite (Ho g'' N). exact Hal.
      * rewrite (slot_of_same g cs cs' g'' j Hs). reflexivity.
  - intros sc' g' b' j Hsc' W2 Hal. rewrite (slot_of_same g cs cs' g' j Hs).
    destruct (decide (g' = g)) as [->|N].
    + unfold w_alloc in Hal. rewrite Sl in Hal. destruct Hal as (Hj & Hb0).
      pose proof (proj2 (free_bit_false _ _) Hb0) as E. rewrite Hfb in E. apply orb_false_iff in E as [E1 E2].
      apply Z.eqb_neq in E2. apply in_in_remove.
      * intros Ee. apply E2. exact (proj2 (slot_of_inj cs sc sc g g base base j i W W ltac:(lia) ltac:(lia) Ee)).
      * apply (Hc sc g base j Hsc W). unfold w_alloc. split; [exact Hj|]. apply free_bit_false. exact E1.
    + pose proof (wgroup_same g cs' cs sc' g' b' (same_but_sym g cs cs' Hs) N W2) as W3.
      unfold w_alloc in Hal. rewrite (Ho g' N) in Hal.
      apply in_in_remove.
      * intros Ee. apply N. exact (proj1 (slot_of_inj cs sc' sc g' g b' base j i W3 W ltac:(lia) ltac:(lia) Ee)).
      * apply (Hc sc' g' b' j Hsc' W3 Hal).
Qed.

(* ------------------------------------------------------------------------- *)
(* Masks                                                                     *)
(* ------------------------------------------------------------------------- *)

Lemma bits_in_nonzero : forall m lo hi, bits_in m lo hi -> m <> 0 -> 0 < m.
Proof. intros m lo hi [H _] N. lia. Qed.

Lemma bits_in_take : forall m L k, bits_in m 1 L -> 0 <= k -> Z.testbit m k = true -> bits_in (m - 2 ^ k) 1 L.
Proof.
  intros m L k [Hn Hb] Hk Ht. split.
  - rewrite (sub_bit_ldiff m k Hn Hk Ht). apply Z.ldiff_nonneg. left. exact Hn.
  - intros j Hj. destruct (Z_lt_le_dec j 0) as [Nj|Pj]; [rewrite Z.testbit_neg_r in Hj by lia; discriminate|].
    rewrite (testbit_sub_bit m k j Hn Hk Pj Ht) in Hj. apply andb_prop in Hj as [Hj _]. exact (Hb j Hj).
Qed.

(** Setting a clear bit is adding its power. *)
Lemma add_bit_testbit : forall f i j, 0 <= f -> 0 <= i -> 0 <= j -> Z.testbit f i = false ->
  Z.testbit (f + 2 ^ i) j = Z.testbit f j || (i =? j).
Proof.
  intros f i j Hf Hi Hj Hb.
  assert (D : Z.land f (2 ^ i) = 0).
  { apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.pow2_bits_eqb, Z.bits_0 by lia.
    destruct (Z.eqb_spec i n) as [<-|NE]; [rewrite Hb; reflexivity | apply andb_false_r]. }
  rewrite (Z.add_nocarry_lxor _ _ D), (Z.lxor_lor _ _ D), Z.lor_spec, Z.pow2_bits_eqb by lia. reflexivity.
Qed.

Lemma lor_bit_testbit : forall f i j, 0 <= i -> 0 <= j -> Z.testbit (Z.lor f (bit i)) j = Z.testbit f j || (i =? j).
Proof. intros f i j Hi Hj. rewrite Z.lor_spec, testbit_bit by lia. reflexivity. Qed.

Lemma bits_in_land_mask : forall f L, 0 <= L -> bits_in f 1 L -> Z.land f (mask_upto L) = f.
Proof.
  intros f L HL [Hn Hb]. apply Z.bits_inj'. intros j Hj. rewrite Z.land_spec, testbit_mask_upto by lia.
  destruct (Z.testbit f j) eqn:E; [|reflexivity]. pose proof (Hb j E). cbn. apply Z.leb_le. lia.
Qed.

Lemma bits_in_ldiff_mask : forall f L, 0 <= L -> bits_in f 1 L -> Z.ldiff f (mask_upto L) = 0.
Proof.
  intros f L HL [Hn Hb]. apply Z.bits_inj'. intros j Hj. rewrite Z.ldiff_spec, testbit_mask_upto, Z.bits_0 by lia.
  destruct (Z.testbit f j) eqn:E; [|reflexivity]. pose proof (Hb j E). cbn.
  replace (j <=? L) with true by (symmetry; apply Z.leb_le; lia). reflexivity.
Qed.

(** Bit 0 is clear in a mask of slots past 0, and set in every [mask_upto]. *)
Lemma bits_in_ne_mask : forall f L, 0 <= L -> bits_in f 1 L -> f <> mask_upto L.
Proof.
  intros f L HL [Hn Hb] E.
  assert (T : Z.testbit (mask_upto L) 0 = true) by (rewrite testbit_mask_upto by lia; apply Z.leb_le; exact HL).
  rewrite <- E in T. pose proof (Hb 0 T). lia.
Qed.

Lemma bits_in_lor : forall a b L, bits_in a 1 L -> bits_in b 1 L -> bits_in (Z.lor a b) 1 L.
Proof.
  intros a b L [Ha Hba] [Hb Hbb]. split; [apply Z.lor_nonneg; split; assumption|].
  intros j Hj. rewrite Z.lor_spec in Hj. apply orb_true_iff in Hj as [Hj|Hj]; [exact (Hba j Hj) | exact (Hbb j Hj)].
Qed.

(** A free never empties a serving group: with slot 0 out of both masks, [mask + self] is not every slot. *)
Lemma mask_self_ne_all : forall m i L, 0 <= L -> bits_in m 1 L -> 1 <= i -> Z.testbit m i = false ->
  m + bit i <> mask_upto L.
Proof.
  intros m i L HL [Hn Hb] Hi Ht E. unfold bit in E.
  assert (T : Z.testbit (m + 2 ^ i) 0 = false).
  { rewrite (add_bit_testbit m i 0 Hn ltac:(lia) ltac:(lia) Ht).
    destruct (Z.testbit m 0) eqn:E0; [pose proof (Hb 0 E0); lia|]. cbn. apply Z.eqb_neq. lia. }
  rewrite E, testbit_mask_upto in T by lia. apply Z.leb_gt in T. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* The model's state updates                                                 *)
(* ------------------------------------------------------------------------- *)

Lemma meta_upd : forall st m f x,
  get_meta_rec (upd_meta m f st) x = if decide (x = m) then f (get_meta_rec st m) else get_meta_rec st x.
Proof.
  intros st m f x. unfold get_meta_rec at 1. unfold upd_meta, put_meta, set_metas. cbn [s_metas].
  destruct (decide (x = m)) as [->|N]; [rewrite lookup_insert_eq| rewrite lookup_insert_ne by congruence]; reflexivity.
Qed.

Lemma meta_upd_eq : forall st m f, get_meta_rec (upd_meta m f st) m = f (get_meta_rec st m).
Proof. intros st m f. rewrite meta_upd. destruct (decide (m = m)) as [_|N]; [reflexivity| exfalso; apply N; reflexivity]. Qed.

Lemma meta_upd_ne : forall st m f x, x <> m -> get_meta_rec (upd_meta m f st) x = get_meta_rec st x.
Proof. intros st m f x N. rewrite meta_upd. destruct (decide (x = m)) as [E|_]; [exfalso; exact (N E)| reflexivity]. Qed.

Lemma active_set_active : forall st sc g sc', active st sc = Some g -> active (set_active sc (Some g) st) sc' = active st sc'.
Proof.
  intros st sc g sc' H. unfold active at 1, set_active, upd_ctx, ctx. cbn [s_ctx c_active set_active_map].
  destruct (decide (sc' = sc)) as [->|N]; [rewrite lookup_insert_eq; symmetry; exact H| rewrite lookup_insert_ne by congruence; reflexivity].
Qed.

Lemma decay_bounces_same : forall sc st,
  (forall x, get_meta_rec (decay_bounces sc st) x = get_meta_rec st x)
  /\ (forall sc', active (decay_bounces sc st) sc' = active st sc')
  /\ (forall b, group_active_idx (decay_bounces sc st) b = group_active_idx st b)
  /\ s_slots (decay_bounces sc st) = s_slots st.
Proof.
  intros sc st. unfold decay_bounces. destruct (sc_in_seq_range sc && negb (bounces st (sc - 7) =? 0)).
  - repeat split; reflexivity.
  - repeat split; reflexivity.
Qed.

(** An update of [g]'s masks only, then [strip]. *)
Lemma same_but_masks : forall g cs f, (forall r, same_shape r (f r)) -> same_but g cs (strip (upd_meta g f cs)).
Proof.
  intros g cs f Hf. split; [intros sc; reflexivity|]. split; [intros b; reflexivity|]. split; [reflexivity|].
  split.
  - intros x N. unfold strip. change (get_meta_rec (upd_meta g f cs) x = get_meta_rec cs x). apply meta_upd_ne. exact N.
  - change (same_shape (get_meta_rec cs g) (get_meta_rec (upd_meta g f cs) g)). rewrite meta_upd_eq. apply Hf.
Qed.

(* ------------------------------------------------------------------------- *)
(* The size classes                                                          *)
(* ------------------------------------------------------------------------- *)

(** [size_to_class] past its first step, which divides by the unit. *)
Definition stc' (n : Z) : Z :=
  if n <? 10 then n else
  let n := n + 1 in
  let i := (28 - clz32 n) * 4 + 8 in
  let i := if size_class (i + 1) <? n then i + 2 else i in
  if size_class i <? n then i + 1 else i.

Lemma size_to_class_stc : forall n, size_to_class n = stc' (Z.shiftr (n + IB - 1) 4).
Proof. intros n. reflexivity. Qed.

Fixpoint stc_chk (f : nat) (m : Z) : bool :=
  match f with
  | O => true
  | S f' => (0 <=? stc' m) && (stc' m <=? WARM_SC) && stc_chk f' (m + 1)
  end.

Lemma stc_chk_sound : forall f m, stc_chk f m = true -> forall x, m <= x < m + Z.of_nat f -> 0 <= stc' x <= WARM_SC.
Proof.
  induction f as [|f IH]; intros m H x Hx; [lia|]. cbn [stc_chk] in H.
  apply andb_prop in H as [H Hr]. apply andb_prop in H as [H1 H2]. apply Z.leb_le in H1, H2.
  destruct (Z.eq_dec x m) as [->|N]; [lia|]. apply (IH (m + 1) Hr). lia.
Qed.

Lemma stc_chk_all : stc_chk 4097 0 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma size_to_class_range : forall n, 1 <= n <= WARM_N -> 0 <= size_to_class n <= WARM_SC.
Proof.
  intros n Hn. rewrite size_to_class_stc. apply (stc_chk_sound 4097 0 stc_chk_all).
  rewrite Z.shiftr_div_pow2 by lia. unfold IB, WARM_N in *. change (2 ^ 4) with 16.
  replace (n + 4 - 1) with (n + 3) by lia. change (0 + Z.of_nat 4097) with 4097.
  split; [apply Z.div_pos; lia|].
  apply Z.div_lt_upper_bound; lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* An allocation from an available slot                                      *)
(* ------------------------------------------------------------------------- *)

Lemma cmalloc_fast : forall cs n g, 1 <= n <= WARM_N -> active cs (size_to_class n) = Some g ->
  0 < m_avail (get_meta_rec cs g) ->
  let A := m_avail (get_meta_rec cs g) in
  let st := upd_meta g (m_set_avail (A - lowbit A)) cs in
  cmalloc cs n = ret (strip st, Some (slot_of st g (ctz32 (lowbit A)))).
Proof.
  intros cs n g Hn Ha HA. cbv zeta. unfold cmalloc, malloc_core.
  replace (size_overflows n) with false by (unfold size_overflows; symmetry; apply Z.leb_gt; unfold WARM_N in Hn; lia).
  replace (MMAP_THRESHOLD <=? n) with false by (symmetry; apply Z.leb_gt; unfold MMAP_THRESHOLD, WARM_N in *; lia).
  unfold malloc_small_ctrl. cbv zeta. repeat (rewrite Ha; cbv beta iota).
  destruct (lowbit_nonzero _ HA) as (k & Hk & E & _).
  replace (negb (lowbit (m_avail (get_meta_rec cs g)) =? 0)) with true
    by (rewrite E; symmetry; apply negb_true_iff, Z.eqb_neq; pose proof (Z.pow_pos_nonneg 2 k ltac:(lia) Hk); lia).
  reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* An allocation that recycles the freed slots                               *)
(* ------------------------------------------------------------------------- *)

Lemma meta_set_active : forall st sc v x, get_meta_rec (set_active sc v st) x = get_meta_rec st x.
Proof. reflexivity. Qed.

Lemma gai_set_active : forall st sc v b, group_active_idx (set_active sc v st) b = group_active_idx st b.
Proof. reflexivity. Qed.

Lemma pow_lowbit_pos : forall F, 0 < F -> 0 < lowbit F.
Proof. intros F HF. destruct (lowbit_nonzero F HF) as (k & Hk & E & _). rewrite E. apply Z.pow_pos_nonneg; lia. Qed.

(** try_avail on a ring of one group with no available slot: the freed slots become available, and the lowest is
    taken (no kernel event, no other group). *)
Lemma try_avail_ring : forall {R} sc (st : mstate) g base L F (k : mstate -> Z -> M R) (bail : M R),
  active st sc = Some g -> m_avail (get_meta_rec st g) = 0 -> m_freed (get_meta_rec st g) = F -> 0 < F ->
  m_next (get_meta_rec st g) = Some g -> m_mem (get_meta_rec st g) = Some base ->
  m_last_idx (get_meta_rec st g) = L -> group_active_idx st base = L -> 0 <= L -> bits_in F 1 L ->
  m_sizeclass (get_meta_rec st g) = sc ->
  try_avail sc st k bail =
  k (upd_meta g (m_set_avail (F - lowbit F))
       (decay_bounces sc (upd_meta g (fun r => m_set_avail F (m_set_freed 0 r)) (set_active sc (Some g) st))))
    (lowbit F).
Proof.
  intros R sc st g base L F k bail Ha Hav Hfr HF Hnx Hmem Hlast Hgai HL Hb Hsc.
  unfold try_avail. rewrite Ha. cbv beta iota zeta.
  rewrite Hav. change (negb (0 =? 0)) with false. cbv iota.
  rewrite Hfr. replace (F =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv iota.
  rewrite Hnx. cbv iota.
  rewrite !meta_set_active, Hfr, Hlast.
  replace (F =? mask_upto L) with false by (symmetry; apply Z.eqb_neq; exact (bits_in_ne_mask F L HL Hb)).
  cbn [andb]. cbv iota.
  rewrite ?meta_set_active, Hmem. cbv iota. change (default (0%N, -1) (Some base)) with base. rewrite gai_set_active, Hgai.
  rewrite (bits_in_land_mask F L HL Hb). replace (F =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv iota.
  unfold activate_group, guard. cbv beta zeta. rewrite !meta_set_active, Hav. change (0 =? 0) with true. cbv iota.
  rewrite ?meta_set_active, Hmem. cbv iota. change (default (0%N, -1) (Some base)) with base. rewrite gai_set_active, Hgai, ?meta_set_active, Hfr.
  rewrite (bits_in_land_mask F L HL Hb), (bits_in_ldiff_mask F L HL Hb).
  replace (negb (F =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; lia). cbv iota.
  rewrite meta_upd_eq. cbn [m_sizeclass m_set_avail m_set_freed]. rewrite meta_set_active, Hsc.
  unfold ta_fin. cbv beta zeta. reflexivity.
Qed.

Lemma alloc_slot_S : forall {R} lay f st sc req (k : mstate -> Z -> M R) bail,
  alloc_slot lay (S f) st sc req k bail =
  try_avail sc st (fun st1 first => if negb (first =? 0) then k st1 (ctz32 first) else
      alloc_group R lay (alloc_slot lay f) st1 sc req (fun st2 go =>
        match go with
        | None => k st2 (-1)
        | Some g =>
          let st3 := upd_meta g (fun r => m_set_avail (m_avail r - 1) r) st2 in
          queue (LActive sc) g st3 (fun st4 => k st4 0) bail
        end) bail) bail.
Proof. reflexivity. Qed.

Lemma cmalloc_recycle : forall cs n g base L F, 1 <= n <= WARM_N ->
  active cs (size_to_class n) = Some g -> m_avail (get_meta_rec cs g) = 0 -> m_freed (get_meta_rec cs g) = F ->
  0 < F -> m_next (get_meta_rec cs g) = Some g -> m_mem (get_meta_rec cs g) = Some base ->
  m_last_idx (get_meta_rec cs g) = L -> group_active_idx cs base = L -> 0 <= L -> bits_in F 1 L ->
  m_sizeclass (get_meta_rec cs g) = size_to_class n ->
  let st := upd_meta g (m_set_avail (F - lowbit F))
              (decay_bounces (size_to_class n)
                 (upd_meta g (fun r => m_set_avail F (m_set_freed 0 r)) (set_active (size_to_class n) (Some g) cs))) in
  cmalloc cs n = ret (strip st, Some (slot_of st g (ctz32 (lowbit F)))).
Proof.
  intros cs n g base L F Hn Ha Hav Hfr HF Hnx Hmem Hlast Hgai HL Hb Hsc. cbv zeta. unfold cmalloc, malloc_core.
  replace (size_overflows n) with false by (unfold size_overflows; symmetry; apply Z.leb_gt; unfold WARM_N in Hn; lia).
  replace (MMAP_THRESHOLD <=? n) with false by (symmetry; apply Z.leb_gt; unfold MMAP_THRESHOLD, WARM_N in *; lia).
  unfold malloc_small_ctrl. cbv zeta. repeat (rewrite Ha; cbv beta iota).
  rewrite Hav. change (lowbit 0) with 0. change (negb (0 =? 0)) with false. cbv iota.
  unfold FUEL. rewrite alloc_slot_S.
  rewrite (try_avail_ring (size_to_class n) cs g base L F _ _ Ha Hav Hfr HF Hnx Hmem Hlast Hgai HL Hb Hsc).
  cbv beta. pose proof (pow_lowbit_pos F HF) as Hl.
  replace (negb (lowbit F =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; lia). cbv iota.
  destruct (lowbit_nonzero F HF) as (k & Hk & E & _). rewrite E, (ctz32_pow2 k Hk).
  replace (k <? 0) with false by (symmetry; apply Z.ltb_ge; exact Hk). cbv iota.
  rewrite <- E. rewrite <- (ctz32_pow2 k Hk), <- E.
  assert (Hact : active (upd_meta g (m_set_avail (F - lowbit F))
                   (decay_bounces (size_to_class n)
                      (upd_meta g (fun r => m_set_avail F (m_set_freed 0 r)) (set_active (size_to_class n) (Some g) cs))))
                   (size_to_class n) = Some g).
  { change (active (decay_bounces (size_to_class n)
                      (upd_meta g (fun r => m_set_avail F (m_set_freed 0 r)) (set_active (size_to_class n) (Some g) cs)))
                   (size_to_class n) = Some g).
    rewrite (proj1 (proj2 (decay_bounces_same _ _))).
    change (active (set_active (size_to_class n) (Some g) cs) (size_to_class n) = Some g).
    rewrite (active_set_active cs (size_to_class n) g (size_to_class n) Ha). exact Ha. }
  rewrite Hact. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* A free                                                                    *)
(* ------------------------------------------------------------------------- *)

Lemma nontrivial_free_S : forall {R} dec f st g i (k : mstate -> mapinfo -> M R) bail,
  nontrivial_free dec (S f) st g i k bail =
  let mr := get_meta_rec st g in
  let self := bit i in
  let sc := m_sizeclass mr in
  let mask := Z.lor (m_freed mr) (m_avail mr) in
  if (mask + self =? mask_upto (m_last_idx mr)) && okay_to_free st g then
    match m_next mr with
    | Some _ =>
      guard 50 (sc <? 48) (
        let activate_new := optr_eqb (active st sc) (Some g) in
        let st1 := dequeue (LActive sc) g st in
        match activate_new, active st1 sc with
        | true, Some a => activate_group a st1 (fun st2 _ => free_group R dec (nontrivial_free dec f) st2 g k bail) bail
        | _, _ => free_group R dec (nontrivial_free dec f) st1 g k bail
        end) bail
    | None => free_group R dec (nontrivial_free dec f) st g k bail
    end
  else if mask =? 0 then
    guard 51 (sc <? 48) (
      let aor (st : mstate) := k (upd_meta g (fun r => m_set_freed (Z.lor (m_freed r) self) r) st) None in
      if negb (optr_eqb (active st sc) (Some g)) then queue (LActive sc) g st aor bail
      else aor st) bail
  else
    k (upd_meta g (fun r => m_set_freed (Z.lor (m_freed r) self) r) st) None.
Proof. reflexivity. Qed.

Lemma aptr_eqb_refl : forall a, aptr_eqb a a = true.
Proof. intros [x y]. unfold aptr_eqb. cbn [fst snd]. rewrite N.eqb_refl, Z.eqb_refl. reflexivity. Qed.

(** A free of an allocated slot of a serving group: its bit joins the freed mask (no kernel event). *)
Lemma cfree_ok : forall cs sc g base i, wgroup cs sc g base -> 0 <= sc <= WARM_SC -> w_alloc cs g i ->
  exists st, cfree cs (Some (slot_of cs g i)) = ret (strip st) /\ same_but g cs st
    /\ m_avail (get_meta_rec st g) = m_avail (get_meta_rec cs g)
    /\ m_freed (get_meta_rec st g) = Z.lor (m_freed (get_meta_rec cs g)) (bit i).
Proof.
  intros cs sc g base i W Hsc (Hi & Ha0 & Hf0).
  pose proof W as [W1 W2 W3 W4 W5 W6 W7 W8 W9 W10].
  pose proof (W10 i ltac:(lia)) as Hs.
  assert (Hm0 : Z.testbit (Z.lor (m_freed (get_meta_rec cs g)) (m_avail (get_meta_rec cs g))) i = false)
    by (rewrite Z.lor_spec, Hf0, Ha0; reflexivity).
  assert (Hne : (Z.lor (m_freed (get_meta_rec cs g)) (m_avail (get_meta_rec cs g)) + bit i
                 =? mask_upto (m_last_idx (get_meta_rec cs g))) = false).
  { apply Z.eqb_neq. apply mask_self_ne_all; [lia | apply bits_in_lor; assumption | lia | exact Hm0]. }
  assert (Hshape : forall f : Z -> Z, forall r, same_shape r (m_set_freed (f (m_freed r)) r)) by (intros; repeat split).
  unfold cfree. cbv beta iota.
  match goal with |- context [@lookup cptr ?A ?Mp ?I ?k ?m] =>
    replace (@lookup cptr A Mp I k m) with (Some (g, i)) by (symmetry; exact Hs) end.
  cbv beta iota. unfold free_tail, guard, Malloc.testbit. cbv zeta.
  rewrite Hm0. cbn [negb]. cbv iota.
  destruct (Z.eqb_spec (m_freed (get_meta_rec cs g)) 0) as [EF|NF].
  - rewrite Hne. cbn [orb negb]. cbv iota. unfold FUEL. rewrite nontrivial_free_S. cbv zeta. rewrite Hne. cbn [andb].
    exists (upd_meta g (fun r => m_set_freed (Z.lor (m_freed r) (bit i)) r) cs).
    split.
    + destruct (Z.lor (m_freed (get_meta_rec cs g)) (m_avail (get_meta_rec cs g)) =? 0).
      * unfold guard. rewrite W3. replace (sc <? 48) with true by (symmetry; apply Z.ltb_lt; unfold WARM_SC in Hsc; lia).
        rewrite W1. cbn [optr_eqb]. rewrite aptr_eqb_refl. reflexivity.
      * reflexivity.
    + split; [|split].
      * split; [intros sc'; reflexivity|]. split; [intros b; reflexivity|]. split; [reflexivity|].
        split; [intros x N; apply meta_upd_ne; exact N|]. rewrite meta_upd_eq. repeat split.
      * rewrite meta_upd_eq. reflexivity.
      * rewrite meta_upd_eq. reflexivity.
  - rewrite Hne. cbn [orb negb]. cbv iota.
    exists (upd_meta g (m_set_freed (m_freed (get_meta_rec cs g) + bit i)) cs).
    split; [reflexivity|]. split; [|split].
    + split; [intros sc'; reflexivity|]. split; [intros b; reflexivity|]. split; [reflexivity|].
      split; [intros x N; apply meta_upd_ne; exact N|]. rewrite meta_upd_eq. repeat split.
    + rewrite meta_upd_eq. reflexivity.
    + rewrite meta_upd_eq. cbn [m_freed m_set_freed]. apply Z.bits_inj'. intros j Hj. unfold bit.
      rewrite (add_bit_testbit _ i j ltac:(exact (proj1 W8)) ltac:(lia) Hj Hf0), Z.lor_spec, Z.pow2_bits_eqb by lia.
      reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* The two laws                                                              *)
(* ------------------------------------------------------------------------- *)

(** Fewer than [WARM_L] slots live: the serving group has a free slot. *)
Lemma warm_capacity : forall R cs sc g base, warm R cs -> 0 <= sc <= WARM_SC -> wgroup cs sc g base ->
  Z.of_nat (length R) < WARM_L -> m_avail (get_meta_rec cs g) <> 0 \/ m_freed (get_meta_rec cs g) <> 0.
Proof.
  intros R cs sc g base (_ & _ & Hc) Hsc W HL.
  destruct (Z.eq_dec (m_avail (get_meta_rec cs g)) 0) as [EA|NA]; [|left; exact NA].
  destruct (Z.eq_dec (m_freed (get_meta_rec cs g)) 0) as [EF|NF]; [|right; exact NF].
  exfalso. pose proof (wg_last _ _ _ _ W) as HLr.
  set (l := map (fun j => slot_of cs g (Z.of_nat j)) (seq 1 (Z.to_nat (m_last_idx (get_meta_rec cs g))))).
  assert (Hnd : List.NoDup l).
  { apply NoDup_map_NoDup_ForallPairs; [|apply seq_NoDup].
    intros a b Ha Hb E. apply in_seq in Ha, Hb.
    pose proof (slot_of_inj cs sc sc g g base base (Z.of_nat a) (Z.of_nat b) W W ltac:(lia) ltac:(lia) E) as [_ Eab].
    lia. }
  assert (Hinc : List.incl l R).
  { intros s Hs. apply in_map_iff in Hs as (j & <- & Hj). apply in_seq in Hj.
    apply (Hc sc g base (Z.of_nat j) Hsc W). unfold w_alloc. rewrite EA, EF, !Z.bits_0.
    split; [lia| split; reflexivity]. }
  pose proof (List.NoDup_incl_length Hnd Hinc) as Hlen. unfold l in Hlen. rewrite length_map, length_seq in Hlen.
  apply Nat2Z.inj_le in Hlen. rewrite Z2Nat.id in Hlen by lia. change (@length aptr R) with (@length cptr R) in Hlen.
  unfold WARM_L in *. lia.
Qed.

Lemma same_but_strip : forall g cs st, same_but g cs st -> same_but g cs (strip st).
Proof. intros g cs st H. exact H. Qed.

Theorem warm_cmalloc : forall R cs n, warm R cs -> 1 <= n <= WARM_N -> Z.of_nat (length R) < WARM_L ->
  exists cs' slot, cmalloc cs n = ret (cs', Some slot) /\ warm (slot :: R) cs' /\ ~ In slot R.
Proof.
  intros R cs n Hw Hn HL. pose proof Hw as (Hgr & HR & Hc). pose proof (size_to_class_range n Hn) as Hsc.
  destruct (Hgr _ Hsc) as (g & base & W).
  pose proof W as [W1 W2 W3 W4 W5 W6 W7 W8 W9 W10].
  destruct (Z.eq_dec (m_avail (get_meta_rec cs g)) 0) as [EA|NA].
  - (* recycle the freed slots *)
    destruct (warm_capacity R cs _ g base Hw Hsc W HL) as [NA|NF]; [exfalso; exact (NA EA)|].
    pose proof (bits_in_nonzero _ _ _ W8 NF) as HF.
    pose proof (cmalloc_recycle cs n g base _ _ Hn W1 EA eq_refl HF W4 W2 eq_refl W6 ltac:(lia) W8 W3) as E.
    cbv zeta in E.
    set (sc := size_to_class n) in *.
    set (F := m_freed (get_meta_rec cs g)) in *.
    set (st := upd_meta g (m_set_avail (F - lowbit F))
                 (decay_bounces sc (upd_meta g (fun r => m_set_avail F (m_set_freed 0 r)) (set_active sc (Some g) cs))))
      in *.
    destruct (lowbit_idiom F HF) as (k & Hk & Elb & Ectz & Htb & Hnn & Hbits).
    assert (Hst : same_but g cs st /\ m_avail (get_meta_rec st g) = F - lowbit F /\ m_freed (get_meta_rec st g) = 0).
    { pose proof (decay_bounces_same sc (upd_meta g (fun r => m_set_avail F (m_set_freed 0 r)) (set_active sc (Some g) cs)))
        as (D1 & D2 & D3 & D4).
      split; [|split].
      - split; [|split; [|split; [|split]]].
        + intros sc'. unfold st. change (active (decay_bounces sc (upd_meta g (fun r => m_set_avail F (m_set_freed 0 r))
                                          (set_active sc (Some g) cs))) sc' = active cs sc').
          rewrite D2. exact (active_set_active cs sc g sc' W1).
        + intros b. unfold st. change (group_active_idx (decay_bounces sc (upd_meta g (fun r => m_set_avail F (m_set_freed 0 r))
                                          (set_active sc (Some g) cs))) b = group_active_idx cs b).
          rewrite D3. reflexivity.
        + unfold st. change (s_slots (decay_bounces sc (upd_meta g (fun r => m_set_avail F (m_set_freed 0 r))
                                (set_active sc (Some g) cs))) = s_slots cs).
          rewrite D4. reflexivity.
        + intros x N. unfold st. rewrite meta_upd_ne, D1, meta_upd_ne by exact N. apply meta_set_active.
        + unfold st. rewrite meta_upd_eq, D1, meta_upd_eq, meta_set_active. repeat split.
      - unfold st. rewrite meta_upd_eq. reflexivity.
      - unfold st. rewrite meta_upd_eq, D1, meta_upd_eq. reflexivity. }
    destruct Hst as (Hs & Ea' & Ef').
    exists (strip st), (slot_of st g (ctz32 (lowbit F))). split; [exact E|].
    rewrite Ectz, (slot_of_same g cs st g k Hs).
    split; [| apply (warm_fresh R cs sc g base k Hw Hsc W); unfold free_bit; fold F; rewrite Htb; apply orb_true_r].
    apply (warm_take R cs (strip st) sc g base k Hw Hsc W (same_but_strip g cs st Hs)).
    + change (bits_in (m_avail (get_meta_rec st g)) 1 (m_last_idx (get_meta_rec cs g))). rewrite Ea', Elb.
      exact (bits_in_take F _ k W8 Hk Htb).
    + change (bits_in (m_freed (get_meta_rec st g)) 1 (m_last_idx (get_meta_rec cs g))). rewrite Ef'.
      split; [lia| intros j Hj; rewrite Z.bits_0 in Hj; discriminate].
    + change (Z.land (m_avail (get_meta_rec st g)) (m_freed (get_meta_rec st g)) = 0). rewrite Ef'. apply Z.land_0_r.
    + unfold free_bit. fold F. rewrite Htb. apply orb_true_r.
    + intros j. change (free_bit (get_meta_rec st g) j = free_bit (get_meta_rec cs g) j && negb (j =? k)).
      unfold free_bit. rewrite Ea', Ef', EA, Z.bits_0, orb_false_r. fold F.
      destruct (Z_lt_le_dec j 0) as [Nj|Pj]; [rewrite !Z.testbit_neg_r by lia; reflexivity|].
      rewrite (Hbits j Pj), orb_false_l, Z.eqb_sym. reflexivity.
  - (* an available slot *)
    pose proof (bits_in_nonzero _ _ _ W7 NA) as HA.
    pose proof (cmalloc_fast cs n g Hn W1 HA) as E. cbv zeta in E.
    set (A := m_avail (get_meta_rec cs g)) in *.
    set (st := upd_meta g (m_set_avail (A - lowbit A)) cs) in *.
    destruct (lowbit_idiom A HA) as (k & Hk & Elb & Ectz & Htb & Hnn & Hbits).
    assert (Hs : same_but g cs st) by (exact (same_but_masks g cs (m_set_avail (A - lowbit A)) ltac:(intros r; repeat split))).
    assert (Ea' : m_avail (get_meta_rec st g) = A - lowbit A) by (unfold st; rewrite meta_upd_eq; reflexivity).
    assert (Ef' : m_freed (get_meta_rec st g) = m_freed (get_meta_rec cs g)) by (unfold st; rewrite meta_upd_eq; reflexivity).
    exists (strip st), (slot_of st g (ctz32 (lowbit A))). split; [exact E|].
    rewrite Ectz, (slot_of_same g cs st g k Hs).
    split; [| apply (warm_fresh R cs _ g base k Hw Hsc W); unfold free_bit; fold A; rewrite Htb; reflexivity].
    apply (warm_take R cs (strip st) _ g base k Hw Hsc W (same_but_strip g cs st Hs)).
    + change (bits_in (m_avail (get_meta_rec st g)) 1 (m_last_idx (get_meta_rec cs g))). rewrite Ea', Elb.
      exact (bits_in_take A _ k W7 Hk Htb).
    + change (bits_in (m_freed (get_meta_rec st g)) 1 (m_last_idx (get_meta_rec cs g))). rewrite Ef'. exact W8.
    + change (Z.land (m_avail (get_meta_rec st g)) (m_freed (get_meta_rec st g)) = 0). rewrite Ea', Ef'.
      apply Z.bits_inj'. intros j Hj. rewrite Z.land_spec, (Hbits j Hj), Z.bits_0.
      pose proof (f_equal (fun x => Z.testbit x j) W9) as T. cbn beta in T. rewrite Z.land_spec, Z.bits_0 in T. fold A in T.
      destruct (Z.testbit A j); cbn in *; [rewrite T|]; destruct (k =? j); reflexivity.
    + unfold free_bit. fold A. rewrite Htb. reflexivity.
    + intros j. change (free_bit (get_meta_rec st g) j = free_bit (get_meta_rec cs g) j && negb (j =? k)).
      unfold free_bit. rewrite Ea', Ef'. fold A.
      destruct (Z_lt_le_dec j 0) as [Nj|Pj]; [rewrite !Z.testbit_neg_r by lia; reflexivity|].
      rewrite (Hbits j Pj), Z.eqb_sym.
      destruct (Z.eqb_spec j k) as [->|Njk]; cbn [negb andb].
      * pose proof (f_equal (fun x => Z.testbit x k) W9) as T. cbn beta in T. rewrite Z.land_spec, Z.bits_0 in T. fold A in T.
        rewrite Htb in T. cbn in T. rewrite T. destruct (Z.testbit A k); reflexivity.
      * rewrite !andb_true_r. reflexivity.
Qed.

Theorem warm_cfree : forall R cs slot, warm R cs -> In slot R ->
  exists cs', cfree cs (Some slot) = ret cs' /\ warm (remove cptr_eq_dec slot R) cs'.
Proof.
  intros R cs slot Hw Hin. pose proof Hw as (Hgr & HR & Hc).
  rewrite List.Forall_forall in HR. destruct (HR slot Hin) as (sc & g & base & i & Hsc & W & Hal & ->).
  pose proof W as [W1 W2 W3 W4 W5 W6 W7 W8 W9 W10].
  pose proof Hal as (Hi & Ha0 & Hf0).
  destruct (cfree_ok cs sc g base i W Hsc Hal) as (st & Ecf & Hs & Ea & Ef).
  exists (strip st). split; [exact Ecf|].
  apply (warm_give R cs (strip st) sc g base i Hw Hsc W (same_but_strip g cs st Hs)).
  - change (bits_in (m_avail (get_meta_rec st g)) 1 (m_last_idx (get_meta_rec cs g))). rewrite Ea. exact W7.
  - change (bits_in (m_freed (get_meta_rec st g)) 1 (m_last_idx (get_meta_rec cs g))). rewrite Ef.
    apply bits_in_lor; [exact W8|]. split; [unfold bit; apply Z.pow_nonneg; lia|].
    intros j Hj. destruct (Z_lt_le_dec j 0) as [Nj|Pj]; [rewrite Z.testbit_neg_r in Hj by lia; discriminate|].
    rewrite testbit_bit in Hj by lia. apply Z.eqb_eq in Hj. lia.
  - change (Z.land (m_avail (get_meta_rec st g)) (m_freed (get_meta_rec st g)) = 0). rewrite Ea, Ef.
    apply Z.bits_inj'. intros j Hj. rewrite Z.land_spec, lor_bit_testbit, Z.bits_0 by lia.
    pose proof (f_equal (fun x => Z.testbit x j) W9) as T. cbn beta in T. rewrite Z.land_spec, Z.bits_0 in T.
    rewrite andb_orb_distrib_r, T. cbn [orb]. destruct (Z.eqb_spec i j) as [<-|N]; [rewrite Ha0; reflexivity| apply andb_false_r].
  - exact Hal.
  - intros j. change (free_bit (get_meta_rec st g) j = free_bit (get_meta_rec cs g) j || (j =? i)).
    unfold free_bit. rewrite Ea, Ef.
    destruct (Z_lt_le_dec j 0) as [Nj|Pj].
    + rewrite !Z.testbit_neg_r by lia. cbn [orb]. symmetry. apply Z.eqb_neq. lia.
    + rewrite lor_bit_testbit by lia. rewrite Z.eqb_sym. apply orb_assoc.
Qed.
