(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.Risk.MsKit — match_start live range, RT side: the hash-chain
    invariant and [longest_match] (group R).

    RT keeps [head]/[prev] as total arrays of positions ([u16]), NIL = 0.
    [chain_below g l b]: every [head] slot of the hash table and every
    [prev] slot of the window is NIL or a position below [b] (all
    non-negative).  The invariant RiskIface names [ms_chain_ok] is
    [chain_below g l (ls_strstart l)].  Here: monotonicity, the effect of
    [insert_string] (adds one position) and of [slide_hash] (shifts every
    bound down by [w_size]), and [longest_match]: when it improves on
    [prev_length] the start it reports is one of the chain positions it
    walked, all in [[strstart - max_dist, strstart - 1]]. *)

From Stdlib Require Import ZArith List Lia Bool.
From Stdlib Require Znumtheory.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.FillWinModel.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(** The configuration facts every deflateInit2 geometry has. *)
(** J2-G2 batch: [w_size] is a power of 2 (the last conjunct), so a window slide keeps every slot. *)
Definition cfg_ok (g : DeflGeom) : Prop :=
  512 <= dg_w_size g <= 32768 /\ dg_max_dist g = dg_w_size g - MIN_LOOKAHEAD
  /\ dg_w_mask g = dg_w_size g - 1 /\ 1 <= dg_hash_size g /\ dg_hash_mask g = dg_hash_size g - 1
  /\ (exists k, 0 <= k /\ dg_w_size g = 2 ^ k).

Definition head_below (g : DeflGeom) (l : LSt) (b : Z) : Prop :=
  forall i, 0 <= i < dg_hash_size g -> 0 <= ls_head l i /\ (ls_head l i = NIL \/ ls_head l i < b).

(** J2-G2 batch (option A): the [prev] half is constrained only on the slots a chain can reach ([WS]: every
    non-NIL head entry's slot, and closed under [prev]); see MsDefs.ms_prev_cl, the same body. *)
Definition prev_cl (g : DeflGeom) (l : LSt) (b : Z) (WS : Z -> Prop) : Prop :=
  (forall i, 0 <= i < dg_hash_size g -> ls_head l i = NIL \/ WS (Z.land (ls_head l i) (dg_w_size g - 1)))
  /\ (forall q, WS q -> 0 <= q < dg_w_size g /\ 0 <= ls_prev l q
        /\ (ls_prev l q = NIL \/ (ls_prev l q < b /\ WS (Z.land (ls_prev l q) (dg_w_size g - 1))))).

Definition prev_below (g : DeflGeom) (l : LSt) (b : Z) : Prop := exists WS, prev_cl g l b WS.

(** A walk's start [cur] is on the reachable slots. *)
Definition prev_at (g : DeflGeom) (l : LSt) (b cur : Z) : Prop :=
  exists WS, prev_cl g l b WS /\ WS (Z.land cur (dg_w_size g - 1)).

Definition chain_below (g : DeflGeom) (l : LSt) (b : Z) : Prop := head_below g l b /\ prev_below g l b.

Lemma below_mono : forall (a : zarr) n b b', b <= b' ->
  (forall i, 0 <= i < n -> 0 <= a i /\ (a i = NIL \/ a i < b)) ->
  (forall i, 0 <= i < n -> 0 <= a i /\ (a i = NIL \/ a i < b')).
Proof. intros a n b b' Hb H i Hi. destruct (H i Hi) as [A [B|B]]; split; auto. right; lia. Qed.

Lemma prev_cl_mono : forall g l b b' WS, b <= b' -> prev_cl g l b WS -> prev_cl g l b' WS.
Proof.
  intros g l b b' WS Hb [H1 H2]. split; [exact H1|].
  intros q Hq. destruct (H2 q Hq) as (A & B & C). split; [exact A|]. split; [exact B|].
  destruct C as [C|[C D]]; [left; exact C | right; split; [lia | exact D]].
Qed.

Lemma chain_mono : forall g l b b', b <= b' -> chain_below g l b -> chain_below g l b'.
Proof.
  intros g l b b' Hb [H1 [WS H2]].
  split; [exact (below_mono _ _ _ _ Hb H1) | exists WS; exact (prev_cl_mono g l b b' WS Hb H2)].
Qed.

Lemma chain_frame : forall g g' l l' b,
  dg_hash_size g' = dg_hash_size g -> dg_w_size g' = dg_w_size g ->
  ls_head l' = ls_head l -> ls_prev l' = ls_prev l -> chain_below g l b -> chain_below g' l' b.
Proof.
  intros g g' l l' b E1 E2 E3 E4 [H1 [WS H2]]. unfold chain_below, head_below, prev_below, prev_cl in *.
  rewrite E1, E2, E3, E4. split; [assumption | exists WS; exact H2].
Qed.

Lemma hash_range : forall g h c, cfg_ok g -> 0 <= update_hash g h c < dg_hash_size g.
Proof.
  intros g h c (_ & _ & _ & Hs & Hm & _). unfold update_hash.
  pose proof (FillWinModel.land_mask_range (Z.lxor (Z.shiftl h (dg_hash_shift g)) c) (dg_hash_mask g) ltac:(lia)). lia.
Qed.

Lemma u16_id : forall v, 0 <= v < 65536 -> u16 v = v.
Proof. intros v H. unfold u16. apply Z.mod_small. exact H. Qed.

(** Everything but [head], [prev] and [ins_h]. *)
Definition LV (l : LSt) :=
  (ls_window l, ls_blockstart l, ls_matchlen l, ls_prevmatch l, ls_matchavail l, ls_strstart l,
   ls_matchstart l, ls_lookahead l, ls_prevlen l, ls_insert l, ls_highwater l, ls_windowsize l).

Lemma LV_insert : forall g str l, LV (snd (insert_string g str l)) = LV l.
Proof. reflexivity. Qed.

(** A position and its [u16] share a slot ([w_size] a power of 2 dividing 65536). *)
Lemma slot_u16 : forall ws v, (exists k, 0 <= k /\ ws = 2 ^ k) -> ws <= 65536 ->
  Z.land (u16 v) (ws - 1) = Z.land v (ws - 1).
Proof.
  intros ws v (k & Hk & ->) Hle.
  assert (Hk16 : k <= 16).
  { change 65536 with (2 ^ 16) in Hle. apply (Z.pow_le_mono_r_iff 2 k 16); lia. }
  replace (2 ^ k - 1) with (Z.ones k) by (rewrite Z.ones_equiv; lia).
  rewrite !Z.land_ones by exact Hk. unfold u16.
  symmetry. apply Znumtheory.Zmod_div_mod; [apply Z.pow_pos_nonneg; lia | lia |].
  exists (2 ^ (16 - k)). rewrite <- Z.pow_add_r by lia. replace (16 - k + k) with 16 by lia. reflexivity.
Qed.

(** J2-G2 batch: an insert adds its own slot to the reachable slots; the new [prev] entry is the old head,
    whose slot is reachable already. *)
Lemma insert_cl : forall g str l b WS, cfg_ok g -> head_below g l b -> prev_cl g l b WS ->
  prev_cl g (snd (insert_string g str l)) b (fun q => WS q \/ q = Z.land str (dg_w_size g - 1)).
Proof.
  intros g str l b WS Hc Hh [Hph Hpq]. pose proof Hc as (Hws & _ & Hwm & _ & _ & Hpow).
  unfold insert_string. cbv zeta. cbn [fst snd].
  set (h := update_hash g (ls_insh l) (ls_window l (str + MIN_MATCH - 1))).
  assert (Hr : 0 <= h < dg_hash_size g) by (apply hash_range; exact Hc).
  destruct (Hh h Hr) as (Hm0 & Hm1).
  split.
  - intros i Hi. cbn [ls_head setL_head setL_prev setL_insh]. unfold zset.
    destruct (Z.eqb_spec i h).
    + right. right. apply slot_u16; [exact Hpow | lia].
    + destruct (Hph i Hi) as [E|W]; [left; exact E | right; left; exact W].
  - intros q Hq. cbn [ls_prev setL_head setL_prev setL_insh]. unfold zset. rewrite Hwm.
    destruct (Z.eqb_spec q (Z.land str (dg_w_size g - 1))) as [Eq|Hne].
    + split; [rewrite Eq; pose proof (FillWinModel.land_mask_range str (dg_w_size g - 1) ltac:(lia)); lia|].
      split; [exact Hm0|].
      destruct (Hph h Hr) as [E|W]; [left; exact E|].
      destruct Hm1 as [E|Lt]; [left; exact E | right; split; [exact Lt | left; exact W]].
    + destruct Hq as [Hq|Hq]; [|contradiction].
      destruct (Hpq q Hq) as (Q1 & Q2 & Q3). split; [exact Q1|]. split; [exact Q2|].
      destruct Q3 as [E|[Lt W]]; [left; exact E | right; split; [exact Lt | left; exact W]].
Qed.

Lemma insert_chain : forall g str l b, cfg_ok g -> chain_below g l b -> 0 <= str < 65536 ->
  chain_below g (snd (insert_string g str l)) (Z.max b (str + 1))
  /\ 0 <= fst (insert_string g str l) /\ (fst (insert_string g str l) = NIL \/ fst (insert_string g str l) < b).
Proof.
  intros g str l b Hc [Hh [WS Hp]] Hs.
  pose proof (insert_cl g str l b WS Hc Hh Hp) as Hcl.
  unfold insert_string in *. cbv zeta in *. cbn [fst snd] in *.
  set (h := update_hash g (ls_insh l) (ls_window l (str + MIN_MATCH - 1))) in *.
  assert (Hr : 0 <= h < dg_hash_size g) by (apply hash_range; exact Hc).
  destruct (Hh h Hr) as (Hm0 & Hm1).
  split; [split|].
  - intros i Hi. cbn [ls_head setL_head setL_prev setL_insh]. unfold zset.
    destruct (Z.eqb_spec i h).
    + rewrite u16_id by lia. split; [lia | right; lia].
    + destruct (Hh i Hi) as (A & B). split; [exact A|]. destruct B; [left; assumption | right; lia].
  - unfold prev_below. eexists. apply (prev_cl_mono _ _ b); [lia | exact Hcl].
  - split; [exact Hm0|]. exact Hm1.
Qed.

(** ... and the old head entry it returns starts a walk on the reachable slots (unless NIL). *)
Lemma insert_at : forall g str l b, cfg_ok g -> chain_below g l b ->
  fst (insert_string g str l) = NIL \/ prev_at g (snd (insert_string g str l)) b (fst (insert_string g str l)).
Proof.
  intros g str l b Hc [Hh [WS Hp]].
  pose proof (insert_cl g str l b WS Hc Hh Hp) as Hcl.
  pose proof Hp as [Hph _].
  unfold insert_string in *. cbv zeta in *. cbn [fst snd] in *.
  set (h := update_hash g (ls_insh l) (ls_window l (str + MIN_MATCH - 1))) in *.
  assert (Hr : 0 <= h < dg_hash_size g) by (apply hash_range; exact Hc).
  destruct (Hph h Hr) as [E|W]; [left; exact E|].
  right. unfold prev_at. eexists. split; [exact Hcl | left; exact W].
Qed.

Lemma slide_range_below : forall (a : zarr) n ws b, 1 <= ws -> ws <= b <= 65536 ->
  (forall i, 0 <= i < n -> 0 <= a i /\ (a i = NIL \/ a i < b)) ->
  (forall i, 0 <= i < n -> 0 <= slide_range n ws a i /\ (slide_range n ws a i = NIL \/ slide_range n ws a i < b - ws)).
Proof.
  intros a n ws b Hw Hb H i Hi. unfold slide_range.
  replace ((0 <=? i) && (i <? n)) with true by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
  destruct (H i Hi) as (A & B). unfold slide_one, NIL in *.
  destruct (Z.leb_spec ws (a i)).
  - rewrite u16_id by lia. split; [lia | right; lia].
  - rewrite u16_id by lia. split; [lia | left; reflexivity].
Qed.

(** A slide by a power-of-2 [w_size] keeps every position's slot. *)
Lemma slot_slide : forall ws v, (exists k, 0 <= k /\ ws = 2 ^ k) -> ws <= v ->
  Z.land (v - ws) (ws - 1) = Z.land v (ws - 1).
Proof.
  intros ws v (k & Hk & ->) Hv.
  replace (2 ^ k - 1) with (Z.ones k) by (rewrite Z.ones_equiv; lia).
  rewrite !Z.land_ones by exact Hk.
  replace (v - 2 ^ k) with (v + (-1) * 2 ^ k) by ring.
  apply Z.mod_add. pose proof (Z.pow_pos_nonneg 2 k ltac:(lia) Hk). lia.
Qed.

Lemma slide_chain : forall g l b, cfg_ok g -> dg_w_size g <= b <= 65536 -> chain_below g l b ->
  chain_below g (slide_hash g l) (b - dg_w_size g).
Proof.
  intros g l b Hc Hb [Hh [WS [Hph Hpq]]]. pose proof Hc as (Hw & _ & _ & _ & _ & Hpow).
  unfold slide_hash, chain_below, head_below, prev_below, prev_cl. cbv zeta.
  cbn [ls_head ls_prev setL_head setL_prev]. split; [apply slide_range_below; [lia | lia | exact Hh]|].
  exists WS. split.
  - intros i Hi. unfold slide_range.
    replace ((0 <=? i) && (i <? dg_hash_size g)) with true
      by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
    unfold slide_one. destruct (Z.leb_spec (dg_w_size g) (ls_head l i)) as [Le|Lt].
    + destruct (Hh i Hi) as (A & _). rewrite u16_id by (destruct (Hh i Hi) as (_ & [E|E]); unfold NIL in *; lia).
      destruct (Hph i Hi) as [E|W]; [exfalso; unfold NIL in E; lia|].
      right. rewrite (slot_slide _ _ Hpow Le). exact W.
    + left. reflexivity.
  - intros q Hq. destruct (Hpq q Hq) as (Q1 & Q2 & Q3). split; [exact Q1|]. unfold slide_range.
    replace ((0 <=? q) && (q <? dg_w_size g)) with true
      by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
    unfold slide_one. destruct (Z.leb_spec (dg_w_size g) (ls_prev l q)) as [Le|Lt].
    + destruct Q3 as [E|[QL QW]]; [exfalso; unfold NIL in E; lia|].
      rewrite u16_id by lia. split; [lia|]. right. split; [lia|]. rewrite (slot_slide _ _ Hpow Le). exact QW.
    + change (u16 NIL) with 0. unfold NIL. split; [lia | left; reflexivity].
Qed.

Lemma LV_slide_hash : forall g l, LV (slide_hash g l) = LV l.
Proof. reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* longest_match                                                             *)
(* ------------------------------------------------------------------------- *)

Section LM.
Variables (g : DeflGeom) (l : LSt) (c : LmCtx) (bl0 : Z) (WS : Z -> Prop).
Hypothesis Hwm : dg_w_mask g = dg_w_size g - 1.
Hypothesis Hws : 1 <= dg_w_size g.
(** J2-G2 batch: the walk stays on the reachable slots [WS] (it starts on one, [lm_live]'s [prev_at]). *)
Hypothesis Hp : prev_cl g l (ls_strstart l) WS.
Hypothesis Hsc : x_scan c = ls_strstart l.
Hypothesis Hpv : x_prev c = ls_prev l.
Hypothesis Hmk : x_wmask c = dg_w_mask g.
Hypothesis Hlim : x_limit c = (if dg_max_dist g <? ls_strstart l then ls_strstart l - dg_max_dist g else NIL).

Definition live (x : Z) : Prop := 1 <= ls_strstart l - x <= dg_max_dist g.

Lemma lm_loop_live : forall f st, 1 <= m_cur st -> live (m_cur st) -> WS (Z.land (m_cur st) (dg_w_size g - 1)) ->
  (bl0 < m_best st -> live (m_start st)) ->
  bl0 < m_best (lm_loop f c st) -> live (m_start (lm_loop f c st)).
Proof using Hwm Hws Hp Hpv Hmk Hlim.
  induction f as [|f IH]; intros st Hc1 Hc2 Hcw Hs; [exact Hs|].
  cbn [lm_loop]. unfold lm_step. cbv zeta.
  assert (S1 : bl0 < m_best (lm_next c st) -> live (m_start (lm_next c st))).
  { unfold lm_next. destruct (lm_hit c st); cbn [m_best m_start]; [intros _; exact Hc2 | exact Hs]. }
  destruct (lm_hit c st && (x_nice c <=? lm_len c st)); [exact S1|].
  set (cm' := x_prev c (Z.land (m_cur st) (x_wmask c))).
  assert (Ecm : cm' = ls_prev l (Z.land (m_cur st) (dg_w_size g - 1))) by (unfold cm'; rewrite Hpv, Hmk, Hwm; reflexivity).
  destruct (proj2 Hp _ Hcw) as (_ & Q2 & Q3).
  destruct ((x_limit c <? cm') && negb (m_chain (lm_next c st) - 1 =? 0)) eqn:E.
  - apply andb_true_iff in E as [E _]. apply Z.ltb_lt in E.
    assert (Hl0 : 0 <= x_limit c) by (rewrite Hlim; destruct (Z.ltb_spec (dg_max_dist g) (ls_strstart l)); unfold NIL; lia).
    destruct Q3 as [QN|[QL QW]]; [exfalso; rewrite Ecm, QN in E; unfold NIL in E; lia|].
    rewrite <- Ecm in QL, QW.
    apply IH; cbn [m_cur m_best m_start]; [| | exact QW | exact S1].
    + lia.
    + unfold live. revert E. rewrite Hlim.
      destruct (Z.ltb_spec (dg_max_dist g) (ls_strstart l)); unfold NIL; intros E; lia.
  - cbn [m_best m_start]. exact S1.
Qed.
End LM.

(** [longest_match] reports a live start whenever it improves on
    [prev_length].  J2-G2 batch: the start [cur] is on the reachable slots ([prev_at]; it is a head entry). *)
Theorem lm_live : forall g l cur,
  dg_w_mask g = dg_w_size g - 1 -> 1 <= dg_w_size g ->
  prev_at g l (ls_strstart l) cur -> NIL < cur < ls_strstart l -> ls_strstart l - cur <= dg_max_dist g ->
  let r := longest_match g l cur in
  ls_prevlen l < fst r -> 1 <= ls_strstart l - snd r <= dg_max_dist g.
Proof.
  intros g l cur Hwm Hws [WS [Hp Hcw]] Hc Hd r. subst r. unfold longest_match. cbv zeta.
  match goal with |- context [lm_loop ?f ?c ?st0] =>
    pose proof (lm_loop_live g l c (ls_prevlen l) WS Hwm Hws Hp eq_refl eq_refl eq_refl f st0) as L;
    destruct (lm_loop f c st0) as [m1 m2 m3 m4 m5 m6] end.
  cbn [m_cur m_best m_start] in L. cbn [fst snd m_best m_start].
  unfold live in L. unfold NIL in Hc.
  destruct (Z.leb_spec m2 (ls_lookahead l)) as [Q|Q]; intros Hpl; apply L; first [exact Hcw | lia].
Qed.
