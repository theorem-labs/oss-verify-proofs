(*                   (zlib 1.4; the HZ restatement, STAGE 1, row 3, part 1): the level-0 clause HZn of the new pair
   (DU/Zd/ZdHzNewU) across what a deflate() call at level 0 does to the fields it reads. Model level, no walk.
   The old clause (ZdDeqU.HZ, over the raw arrays at the bound strstart + matches * w_size) was monotone in that
   bound, so the stored path kept it for free (DU/Zd/ZdDeqDeflate2U.HZK / HZ_step). The new clause is over the arrays
   AFTER the pending slide, in current coordinates, with the sharp bound; its three moves are:
   - a copy: strstart grows, strstart - insert does not shrink: hc_inv is monotone in its bound ([HZn_grow]);
   - the window slide that level 0 leaves pending (matches 0 -> 1): the views become the slid arrays, the inserted
     set moves down by w_size ([hc_inv_pend1], the analogue of ZdDeqBaseU.hc_inv_slide' without wrap16);
   - the head cleared, or a second slide (matches >= 2): the empty set, or nothing to show.
   [HZK14] is the relation between the first state before and after (the twin of ZdDeqDeflate2U.HZK), [HZn_step]
   and [HZ14_step0] its use. A LEAF; nothing that exists is edited. The stored path's own lemmas (the twins of
   HZK_slide_step .. HZK_core0) are part 2. *)
From Stdlib Require Import ZArith Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateInvHash DeflateDeq DeflateDeqLz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdHzNewU.
Local Open Scope Z_scope.

(* ===================================================================== *)
(** ** the view with a slide pending, entry by entry *)

Lemma pend_view_1_get : forall ws n (a : arr) i,
  arr_get (pend_view 1 ws n a) i = if ws <=? arr_get a i then arr_get a i - ws else 0.
Proof. intros ws n a i. unfold pend_view. change (1 =? 1) with true. cbv iota. rewrite arr_get_init. reflexivity. Qed.

(* ===================================================================== *)
(** ** hc_inv: a larger bound, and the pending slide *)

Lemma hc_inv_mono : forall (Ins : Z -> Prop) str str' ws head prev hs,
  hc_inv Ins str ws head prev hs -> str <= str' -> hc_inv Ins str' ws head prev hs.
Proof.
  intros Ins str str' ws head prev hs (H1 & H2 & H3) L. split; [| split].
  - intros p Ip. pose proof (H1 p Ip). lia.
  - exact H2.
  - intros p Ip W. apply (H3 p Ip). lia.
Qed.

Lemma prev_agree_mono' : forall (Ins : Z -> Prop) B B' ws p1 p2,
  prev_agree Ins B ws p1 p2 -> B <= B' -> prev_agree Ins B' ws p1 p2.
Proof. intros Ins B B' ws p1 p2 H L p I P. apply H; [exact I | lia]. Qed.

(** the arrays seen through the pending slide: the inserted set moves down by w_size; position 0 dies (NIL) *)
Lemma hc_inv_pend1 : forall (Ins : Z -> Prop) str ws head prev hs,
  hc_inv Ins str ws head prev hs -> 0 < ws ->
  hc_inv (fun p => Ins (p + ws) /\ 0 < p) (str - ws) ws (pend_view 1 ws hs head) (pend_view 1 ws ws prev) hs.
Proof.
  intros Ins str ws head prev hs (H1 & H2 & H3) Wp.
  assert (SL : forall v, v = 0 \/ Ins v ->
            (if ws <=? v then v - ws else 0) = 0
            \/ (Ins ((if ws <=? v then v - ws else 0) + ws) /\ 0 < (if ws <=? v then v - ws else 0))).
  { intros v [V0 | Iv].
    - subst v. left. destruct (Z.leb_spec ws 0); [lia | reflexivity].
    - destruct (Z.leb_spec ws v) as [E | E]; [| left; reflexivity].
      destruct (Z.eq_dec (v - ws) 0) as [Z0 | NZ]; [left; exact Z0 | right].
      replace (v - ws + ws) with v by lia. split; [exact Iv | lia]. }
  split; [| split].
  - intros p [Ip Pp]. pose proof (H1 _ Ip). lia.
  - intros h Hh. rewrite pend_view_1_get. exact (SL _ (H2 h Hh)).
  - intros p [Ip Pp] Win. rewrite pend_view_1_get.
    assert (E : (p + ws) mod ws = p mod ws).
    { rewrite <- Z.add_mod_idemp_r by lia. rewrite Z.mod_same by lia. rewrite Z.add_0_r. reflexivity. }
    pose proof (H3 (p + ws) Ip ltac:(lia)) as Q. rewrite E in Q.
    exact (SL _ Q).
Qed.

(* ===================================================================== *)
(** ** HZn across the moves *)

(** nothing to show once two slides are pending *)
Lemma HZn_m2 : forall t1 t2, 2 <= ds_matches t1 -> HZn t1 t2.
Proof. intros t1 t2 M _ R. exfalso. lia. Qed.

(** a cleared head: the empty set, slide pending or not *)
Lemma HZn_zero : forall t1 t2, 0 < ds_w_size t1 ->
  (forall h, 0 <= h < ds_hash_size t1 -> arr_get (ds_head t1) h = 0) -> HZn t1 t2.
Proof.
  intros t1 t2 Hws Z0 _ _. exists (fun _ : Z => False). split; [| split; [| split]].
  - apply hc_inv_empty. exact (pend_view_zero _ _ _ _ Hws Z0).
  - intros p [].
  - intros p [].
  - intros p [].
Qed.

(** the boundary fact asks nothing at level 0 *)
Lemma PH_lv0 : forall s, ds_level s = 0 -> PH s.
Proof. intros s L N. exfalso. exact (N L). Qed.

(** a copy: the arrays and the slide counter stay, strstart grows, strstart - insert does not shrink *)
Lemma HZn_grow : forall s1 s2 t1 t2, HZn s1 s2 ->
  ds_level t1 = ds_level s1 -> ds_matches t1 = ds_matches s1 -> ds_w_size t1 = ds_w_size s1 ->
  ds_hash_size t1 = ds_hash_size s1 -> ds_head t1 = ds_head s1 -> ds_prev t1 = ds_prev s1 -> ds_prev t2 = ds_prev s2 ->
  ds_lookahead t1 = ds_lookahead s1 ->
  ds_strstart s1 <= ds_strstart t1 -> ds_strstart s1 - ds_insert s1 <= ds_strstart t1 - ds_insert t1 ->
  HZn t1 t2.
Proof.
  intros s1 s2 t1 t2 H El Em Ew Ehs Eh Ep Ep2 Ek Gs Gb. unfold HZn in *.
  rewrite El, Em, Ew, Ehs, Eh, Ep, Ep2, Ek. intros L M.
  destruct (H L M) as (Ins & HC & HB & HE & PA). exists Ins. split; [| split; [| split]].
  - exact (hc_inv_mono _ _ _ _ _ _ _ HC Gs).
  - intros p Ip. pose proof (HB p Ip). lia.
  - intros p Ip. pose proof (HE p Ip). lia.
  - exact (prev_agree_mono' _ _ _ _ _ _ PA Gs).
Qed.

(** the window slide (matches 0 -> 1), with any copies before and after it folded into the two inequalities *)
Lemma HZn_slide : forall s1 s2 t1 t2, HZn s1 s2 -> 0 < ds_w_size s1 ->
  ds_level t1 = ds_level s1 -> ds_matches s1 = 0 -> ds_matches t1 = 1 -> ds_w_size t1 = ds_w_size s1 ->
  ds_hash_size t1 = ds_hash_size s1 -> ds_head t1 = ds_head s1 -> ds_prev t1 = ds_prev s1 -> ds_prev t2 = ds_prev s2 ->
  ds_lookahead t1 = ds_lookahead s1 ->
  ds_strstart s1 - ds_w_size s1 <= ds_strstart t1 ->
  ds_strstart s1 - ds_insert s1 - ds_w_size s1 <= ds_strstart t1 - ds_insert t1 ->
  HZn t1 t2.
Proof.
  intros s1 s2 t1 t2 H Hws El M0 M1 Ew Ehs Eh Ep Ep2 Ek Gs Gb. unfold HZn in *.
  rewrite El, M1, Ew, Ehs, Eh, Ep, Ep2, Ek. intros L _.
  destruct (H L ltac:(rewrite M0; lia)) as (Ins & HC & HB & HE & PA).
  rewrite M0, !pend_view_0 in HC.
  exists (fun p => Ins (p + ds_w_size s1) /\ 0 < p). split; [| split; [| split]].
  - exact (hc_inv_mono _ _ _ _ _ _ _ (hc_inv_pend1 _ _ _ _ _ _ HC Hws) Gs).
  - intros p [Ip Pp]. pose proof (HB _ Ip). lia.
  - intros p [Ip Pp]. pose proof (HE _ Ip). lia.
  - (* the raw prevs: position p now is position p + w_size before the slide, the same cell *)
    intros p [Ip Pp] W.
    assert (E : (p + ds_w_size s1) mod ds_w_size s1 = p mod ds_w_size s1).
    { rewrite <- Z.add_mod_idemp_r by lia. rewrite Z.mod_same by lia. rewrite Z.add_0_r. reflexivity. }
    pose proof (PA (p + ds_w_size s1) Ip ltac:(lia)) as Q. rewrite E in Q. exact Q.
Qed.

(* ===================================================================== *)
(** ** the relation between the first state before and after a level-0 call (ZdDeqDeflate2U.HZK's twin) *)

Definition HZK14 (s t : deflate_state) : Prop :=
  ds_prev t = ds_prev s /\ ds_w_size t = ds_w_size s /\ ds_hash_size t = ds_hash_size s /\ ds_level t = ds_level s
  /\ arr_len (ds_head t) = arr_len (ds_head s) /\ ds_lookahead t = ds_lookahead s
  /\ ((ds_head t = ds_head s /\ ds_matches t = ds_matches s
       /\ ds_strstart s <= ds_strstart t /\ ds_strstart s - ds_insert s <= ds_strstart t - ds_insert t)
      \/ (ds_head t = ds_head s /\ ds_matches s = 0 /\ ds_matches t = 1
          /\ ds_strstart s - ds_w_size s <= ds_strstart t
          /\ ds_strstart s - ds_insert s - ds_w_size s <= ds_strstart t - ds_insert t)
      \/ (forall h, 0 <= h < ds_hash_size t -> arr_get (ds_head t) h = 0)
      \/ 2 <= ds_matches t).

Lemma HZK14_refl : forall s, HZK14 s s.
Proof. intros s. unfold HZK14. repeat split; try reflexivity. left. repeat split; lia. Qed.

Lemma HZK14_trans : forall s t u, HZK14 s t -> HZK14 t u -> HZK14 s u.
Proof.
  intros s t u (P1 & W1 & H1 & L1 & N1 & A1 & K1) (P2 & W2 & H2 & L2 & N2 & A2 & K2). unfold HZK14.
  split; [congruence|]. split; [congruence|]. split; [congruence|]. split; [congruence|]. split; [congruence|].
  split; [congruence|].
  destruct K2 as [(Hd2 & M2 & S2 & B2) | [(Hd2 & M2a & M2b & S2 & B2) | [C2 | M2]]];
    [| | right; right; left; exact C2 | right; right; right; exact M2].
  - destruct K1 as [(Hd1 & M1 & S1 & B1) | [(Hd1 & M1a & M1b & S1 & B1) | [C1 | M1]]].
    + left. split; [congruence|]. split; [congruence|]. split; lia.
    + right; left. split; [congruence|]. split; [exact M1a|]. split; [congruence|]. split; lia.
    + right; right; left. intros h Hh. rewrite Hd2. apply C1. lia.
    + right; right; right. lia.
  - destruct K1 as [(Hd1 & M1 & S1 & B1) | [(Hd1 & M1a & M1b & S1 & B1) | [C1 | M1]]].
    + right; left. split; [congruence|]. split; [congruence|]. split; [exact M2b|]. rewrite W1 in S2, B2. split; lia.
    + exfalso. lia.
    + right; right; left. intros h Hh. rewrite Hd2. apply C1. lia.
    + exfalso. lia.
Qed.

Lemma HZn_step : forall s1 s2 t1 t2, HZn s1 s2 -> 0 < ds_w_size s1 -> HZK14 s1 t1 -> ds_prev t2 = ds_prev s2 ->
  HZn t1 t2.
Proof.
  intros s1 s2 t1 t2 H Hws (Ep & Ew & Ehs & El & _ & Ek & K) Ep2.
  destruct K as [(Eh & Em & Gs & Gb) | [(Eh & M0 & M1 & Gs & Gb) | [C | M]]].
  - exact (HZn_grow s1 s2 t1 t2 H El Em Ew Ehs Eh Ep Ep2 Ek Gs Gb).
  - exact (HZn_slide s1 s2 t1 t2 H Hws El M0 M1 Ew Ehs Eh Ep Ep2 Ek Gs Gb).
  - apply HZn_zero; [rewrite Ew; exact Hws | exact C].
  - exact (HZn_m2 t1 t2 M).
Qed.

(** the pair across a level-0 call *)
Lemma HZ14_step0 : forall s1 s2 t1 t2, HZ14 s1 s2 -> ds_level s1 = 0 -> 0 < ds_w_size s1 -> HZK14 s1 t1 ->
  ds_prev t2 = ds_prev s2 -> HZ14 t1 t2.
Proof.
  intros s1 s2 t1 t2 [HN _] L0 Hws K Ep2. apply HZ14_z.
  - destruct K as (_ & _ & _ & El & _). rewrite El. exact L0.
  - exact (HZn_step s1 s2 t1 t2 HN Hws K Ep2).
Qed.
