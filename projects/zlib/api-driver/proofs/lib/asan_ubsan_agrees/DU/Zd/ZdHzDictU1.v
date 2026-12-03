(*                   (zlib 1.4; the HZ restatement, STAGE 1, row 5, part 1 of 2): deflateSetDictionary's hash
   clause, carried in the coordinates the new pair ZdHzNewU.HZ14 reads.
   FIRST EDITION (04:xxZ): level 0 with one slide pending (matches = 1). The old rows (ZdDeqDictU1 .. U4) carry the
   hash clause in the old coordinates (the raw arrays, bound strstart + w_size). The new clause ZdHzNewU.HZn reads the
   arrays through the pending slide (pend_view 1), and the old form cannot be had from it: entries below w_size are
   dead in the view and say nothing about the raw arrays (after zlib 1.4's deflateCopy they are whatever malloc
   left). So the clause is carried again, in the view's coordinates (HCV): hc_inv over the two views at strstart,
   and the agreement of the two RAW prevs. What setdict does to the arrays, seen through the view:
   - an insert of position q >= w_size is an insert of q - w_size; an insert of q < w_size stores a dead entry;
   - a slide of the arrays is a slide of the views (ZdHzSwitchU.hc_inv_view_slide, then ZdHzDefl0U.hc_inv_pend1);
   - CLEAR_HASH leaves the empty set.
   SECOND EDITION (      , THE THIRD BOUND): HCV takes the number m of pending slides (0 or 1; `MSH m sh ws`: the
   shift sh is 0 or w_size) and carries `Ins p -> p + MIN_MATCH <= strstart + lookahead`. With m = 0 the view is
   the array itself, and the clause is the one a level <> 0 and level 0 without a pending slide need: the old rows'
   HCB 0 has no slot for the third bound, so the walk is done here for both m. Why the bound holds: every insert
   is of a position str with str + MIN_MATCH <= strstart + lookahead (fill_window's insert loop: lookahead + insert
   >= MIN_MATCH; setdict's own loop: part 2); a read only adds lookahead; a slide moves strstart and the set alike.
   Every other fact of the walk (DRELx, WAG, SDI, the frame) comes from the old rows, called with Q := (m = 0) and
   the clause HCB 0 that HCV 0 gives. No sharp bound is carried: setdict ends with strstart += lookahead; insert =
   lookahead, so the bound strstart - insert of the result is the loop's strstart, which hc_inv bounds by itself
   (part 2).
   Here: HCV, the array lemmas, hash_ins, fill_window_insert, the read, the slide, the body, the loop, fill_window.
   A LEAF; nothing that exists is edited. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees DeflateLz Deflate DeflateInvHash DeflateSetters.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateDeq DeflateDeqLz DeflateDeqCore DeflateDeqBits
  DeflateDeqLz2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqU ZdDeqBaseU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqDictU1 ZdDeqDictU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdHzNewU ZdHzDefl0U ZdHzSwitchU.
#[local] Opaque arr_fill arr_blit arr_upd arr_slice arr_init arr_of_list.
Import ListNotations.
Local Open Scope Z_scope.

(** the hash clause with m slides pending (m = 0: the arrays themselves): hc_inv over the views, the third bound,
    the agreement of the raw prevs *)
Definition HCV (m : Z) (s1 s2 : deflate_state) : Prop :=
  exists Ins,
    hc_inv Ins (ds_strstart s1) (ds_w_size s1)
      (pend_view m (ds_w_size s1) (ds_hash_size s1) (ds_head s1))
      (pend_view m (ds_w_size s1) (ds_w_size s1) (ds_prev s1)) (ds_hash_size s1)
    /\ (forall p, Ins p -> p + MIN_MATCH <= ds_strstart s1 + ds_lookahead s1)
    /\ prev_agree Ins (ds_strstart s1) (ds_w_size s1) (ds_prev s1) (ds_prev s2).

(** m and the shift of the view's coordinates *)
Definition MSH (m sh ws : Z) : Prop := (m = 0 /\ sh = 0) \/ (m = 1 /\ sh = ws).

(** the frame: the fields HCV reads, with strstart and strstart + lookahead free to grow *)
Definition hcvk (s : deflate_state) := (ds_w_size s, ds_hash_size s, ds_head s, ds_prev s).

Lemma HCV_by : forall m s1 s2 t1 t2, HCV m s1 s2 -> hcvk t1 = hcvk s1 -> ds_prev t2 = ds_prev s2 ->
  ds_strstart s1 <= ds_strstart t1 -> ds_strstart s1 + ds_lookahead s1 <= ds_strstart t1 + ds_lookahead t1 ->
  HCV m t1 t2.
Proof.
  intros m s1 s2 t1 t2 (Ins & HC & HE & PA) K E2 G GE. unfold hcvk in K. injection K as K1 K2 K3 K4.
  exists Ins. rewrite K1, K2, K3, K4, E2. split; [| split].
  - apply (hc_inv_mono _ _ _ _ _ _ _ HC). exact G.
  - intros p Ip. pose proof (HE p Ip). lia.
  - apply (prev_agree_mono' _ _ _ _ _ _ PA). exact G.
Qed.

(** a cleared head: the empty set *)
Lemma HCV_zero : forall m s1 s2, 0 < ds_w_size s1 ->
  (forall h, 0 <= h < ds_hash_size s1 -> arr_get (ds_head s1) h = 0) -> HCV m s1 s2.
Proof.
  intros m s1 s2 Hws Z0. exists (fun _ : Z => False). split; [| split; intros p []].
  apply hc_inv_empty. exact (pend_view_zero _ _ _ _ Hws Z0).
Qed.

(** with no slide pending the clause is the old rows' HCB 0 (and more) *)
Lemma HCB_of_HCV0 : forall s1 s2, HCV 0 s1 s2 -> HCB 0 s1 s2.
Proof.
  intros s1 s2 (Ins & HC & _ & PA). rewrite !pend_view_0 in HC.
  exists Ins. rewrite Z.add_0_r. exact (conj HC PA).
Qed.

(* ===================================================================== *)
(** ** one insert, at the level of the arrays *)

(** position q goes into head[h], the old head[h] into prev[q mod ws]. Through the view of one pending slide: an
    insert of q - ws when ws < q; a dead entry otherwise. With no slide pending: an insert of q (q = 0 reads as
    NIL) *)
Lemma hcv_ins_arr : forall m sh (Ins : Z -> Prop) X X' ws hs (head prev : arr) h q, MSH m sh ws ->
  hc_inv Ins X ws (pend_view m ws hs head) (pend_view m ws ws prev) hs ->
  X <= X' -> 0 <= q -> q - sh < X' -> 0 < ws -> 0 <= h < hs -> ws <= arr_len prev ->
  hc_inv (fun p => Ins p \/ (sh < q /\ p = q - sh)) X' ws
    (pend_view m ws hs (arr_set head h q))
    (pend_view m ws ws (arr_set prev (q mod ws) (arr_get head h))) hs.
Proof.
  intros m sh Ins X X' ws hs head prev h q MS HC HX Hq QX Wp Hh Lp.
  assert (Mq : 0 <= q mod ws < ws) by (apply Z.mod_pos_bound; lia).
  destruct MS as [[-> ->] | [-> ->]].
  - (* no slide pending *)
    rewrite !pend_view_0 in HC |- *. destruct HC as (H1 & H2 & H3).
    split; [| split].
    + intros p [Ip | [Wq ->]]; [pose proof (H1 p Ip); lia | lia].
    + intros h' Hh'. rewrite arr_get_set.
      destruct ((h =? h') && arr_inb head h) eqn:E; cbv iota.
      * destruct (Z.eq_dec q 0) as [Q0 | NQ]; [left; exact Q0 | right; right; split; lia].
      * destruct (H2 h' Hh') as [Q | Q]; [left; exact Q | right; left; exact Q].
    + intros p Ip Win. rewrite arr_get_set.
      assert (IB : arr_inb prev (q mod ws) = true)
        by (unfold arr_inb; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
      rewrite IB, andb_true_r.
      destruct (Z.eqb_spec (q mod ws) (p mod ws)) as [E | E].
      * destruct (H2 h Hh) as [Q | Q]; [left; exact Q | right; left; exact Q].
      * destruct Ip as [Ip | [Wq EP]].
        -- destruct (H3 p Ip ltac:(lia)) as [Q | Q]; [left; exact Q | right; left; exact Q].
        -- exfalso. apply E. rewrite EP, Z.sub_0_r. reflexivity.
  - (* one slide pending *)
    destruct HC as (H1 & H2 & H3).
    split; [| split].
    + intros p [Ip | [Wq ->]]; [pose proof (H1 p Ip); lia | lia].
    + intros h' Hh'. rewrite pend_view_1_get, arr_get_set.
      destruct ((h =? h') && arr_inb head h) eqn:E; cbv iota.
      * destruct (Z.leb_spec ws q) as [L | L]; [| left; reflexivity].
        destruct (Z.eq_dec q ws) as [EQ | N].
        -- left. cbv iota. lia.
        -- right. right. split; [lia | reflexivity].
      * pose proof (H2 h' Hh') as Q. rewrite pend_view_1_get in Q.
        destruct Q as [Q | Q]; [left; exact Q | right; left; exact Q].
    + intros p Ip Win. rewrite pend_view_1_get, arr_get_set.
      assert (IB : arr_inb prev (q mod ws) = true)
        by (unfold arr_inb; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
      rewrite IB, andb_true_r.
      destruct (Z.eqb_spec (q mod ws) (p mod ws)) as [E | E].
      * (* the written cell: the old head entry, seen through the view *)
        pose proof (H2 h Hh) as Q. rewrite pend_view_1_get in Q.
        destruct Q as [Q | Q]; [left; exact Q | right; left; exact Q].
      * destruct Ip as [Ip | [Wq EP]].
        -- pose proof (H3 p Ip ltac:(lia)) as Q. rewrite pend_view_1_get in Q.
           destruct Q as [Q | Q]; [left; exact Q | right; left; exact Q].
        -- exfalso. apply E. rewrite EP. replace (q - ws) with (q + (-1) * ws) by lia.
           rewrite Z.mod_add by lia. reflexivity.
Qed.

(** the two raw prevs after the same insert *)
Lemma hcv_ins_agree : forall (Ins : Z -> Prop) X X' ws sh (p1 p2 : arr) q v,
  prev_agree Ins X ws p1 p2 -> X <= X' -> 0 < ws -> ws <= arr_len p1 -> ws <= arr_len p2 -> sh = 0 \/ sh = ws ->
  prev_agree (fun p => Ins p \/ (sh < q /\ p = q - sh)) X' ws
    (arr_set p1 (q mod ws) v) (arr_set p2 (q mod ws) v).
Proof.
  intros Ins X X' ws sh p1 p2 q v PA HX Wp L1 L2 SH p Ip Win.
  assert (Mq : 0 <= q mod ws < ws) by (apply Z.mod_pos_bound; lia).
  rewrite !arr_get_set.
  assert (I1 : arr_inb p1 (q mod ws) = true)
    by (unfold arr_inb; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
  assert (I2 : arr_inb p2 (q mod ws) = true)
    by (unfold arr_inb; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
  rewrite I1, I2, !andb_true_r.
  destruct (Z.eqb_spec (q mod ws) (p mod ws)) as [E | E]; [reflexivity |].
  destruct Ip as [Ip | [Wq EP]].
  - apply PA; [exact Ip | lia].
  - exfalso. apply E. rewrite EP. destruct SH as [-> | ->].
    + rewrite Z.sub_0_r. reflexivity.
    + replace (q - ws) with (q + (-1) * ws) by lia. rewrite Z.mod_add by lia. reflexivity.
Qed.

(* ===================================================================== *)
(** ** hash_ins (ZdDeqDictU1.hash_ins_hcw's twin) *)
Lemma hash_ins_hcv : forall m sh ws hs s1 s2 p Ins X X', MSH m sh ws ->
  DRELx s1 s2 -> HCF ws hs s1 ->
  arr_get (ds_window s2) (p + (MIN_MATCH - 1)) = arr_get (ds_window s1) (p + (MIN_MATCH - 1)) ->
  0 <= p < 65536 -> p - sh < X' -> X <= X' ->
  hc_inv Ins X ws (pend_view m ws hs (ds_head s1)) (pend_view m ws ws (ds_prev s1)) hs ->
  prev_agree Ins X ws (ds_prev s1) (ds_prev s2) ->
  hc_inv (fun q => Ins q \/ (sh < p /\ q = p - sh)) X' ws
    (pend_view m ws hs (ds_head (hash_ins s1 p))) (pend_view m ws ws (ds_prev (hash_ins s1 p))) hs
  /\ prev_agree (fun q => Ins q \/ (sh < p /\ q = p - sh)) X' ws (ds_prev (hash_ins s1 p)) (ds_prev (hash_ins s2 p)).
Proof.
  intros m sh ws hs s1 s2 p Ins X X' MS DX HF EW Hp HpX HX HC PA.
  destruct (hash_ins_x s1 s2 p DX EW) as (Eh & _).
  pose proof DX as (C & _ & _ & L & HD & _).
  destruct L as (_ & Lp & Lh & _).
  pose proof C as C'. unfold dcoreq in C'. injection C'; intros.
  destruct HF as [Hws Hpow Hwm Hpl Hhs Hhsr Hhm Hhl].
  assert (Hws0 : 0 < ws) by (destruct Hpow as (k & Hk & ->); apply Z.pow_pos_nonneg; lia).
  assert (Ewm2 : ds_w_mask s2 = ds_w_mask s1) by congruence.
  unfold hash_ins. cbv zeta. pj.
  rewrite Eh, Ewm2, Hwm, (land_wmask_mod p ws ltac:(lia) Hpow), (wrap16_id_small p Hp).
  set (h := update_hash s1 (ds_ins_h s1) (arr_get (ds_window s1) (p + (MIN_MATCH - 1)))) in *.
  assert (Hh : 0 <= h < hs) by (apply update_hash_lt; [exact Hhm | exact Hhsr]).
  assert (EH : arr_get (ds_head s2) h = arr_get (ds_head s1) h) by (apply HD; lia).
  rewrite EH.
  split.
  - apply (hcv_ins_arr m sh Ins X X' ws hs (ds_head s1) (ds_prev s1) h p MS HC HX);
      [lia | exact HpX | exact Hws0 | exact Hh | lia].
  - apply (hcv_ins_agree Ins X X' ws sh (ds_prev s1) (ds_prev s2) p _ PA HX Hws0);
      [lia | lia | destruct MS as [[_ E] | [_ E]]; [left | right]; exact E].
Qed.

(* ===================================================================== *)
(** ** fill_window_insert (ZdDeqDictU1.fwi_rel_q's twin) *)
Lemma fwi_hcv : forall f m sh ws hs s1 s2 str, MSH m sh ws ->
  DRELx s1 s2 -> WAG s1 s2 -> HCF ws hs s1 -> ds_strstart s1 <= 65536 ->
  0 <= ds_insert s1 <= ds_strstart s1 -> str = ds_strstart s1 - ds_insert s1 ->
  (ds_insert s1 <> 0 -> 3 <= ds_lookahead s1 + ds_insert s1) ->
  HCV m s1 s2 -> HCV m (fill_window_insert f s1 str) (fill_window_insert f s2 str).
Proof.
  induction f as [| f IH]; intros m sh ws hs s1 s2 str MS DX WG HF SB IR Estr IL HV.
  - exact HV.
  - rewrite !fwi_step_eq.
    pose proof (proj1 DX) as C. unfold dcoreq in C. injection C; intros.
    replace (ds_insert s2) with (ds_insert s1) by congruence.
    destruct (negb (ds_insert s1 =? 0)) eqn:NZ; [| exact HV].
    apply negb_true_iff, Z.eqb_neq in NZ. specialize (IL NZ).
    assert (EW : arr_get (ds_window s2) (str + (MIN_MATCH - 1)) = arr_get (ds_window s1) (str + (MIN_MATCH - 1)))
      by (apply WG; unfold MIN_MATCH; lia).
    destruct (hash_ins_x s1 s2 str DX EW) as (_ & DX3).
    cbv zeta.
    set (s3 := hash_ins s1 str) in *. set (t3 := hash_ins s2 str) in *.
    assert (HV3 : HCV m s3 t3).
    { destruct HV as (Ins & HCi & HE & PA).
      pose proof HF as [Hws Hpow _ _ Hhs _ _ _]. rewrite Hws, Hhs in HCi. rewrite Hws in PA.
      assert (Hws0 : 0 < ws) by (destruct Hpow as (k & Hk & E); rewrite E; apply Z.pow_pos_nonneg; lia).
      assert (Sh0 : 0 <= sh) by (destruct MS as [[_ E] | [_ E]]; lia).
      destruct (hash_ins_hcv m sh ws hs s1 s2 str Ins (ds_strstart s1) (ds_strstart s1) MS DX HF EW
                  ltac:(lia) ltac:(lia) ltac:(lia) HCi PA) as (HCi' & PA').
      exists (fun q => Ins q \/ (sh < str /\ q = str - sh)). unfold s3, t3.
      change (ds_strstart (hash_ins s1 str)) with (ds_strstart s1).
      change (ds_lookahead (hash_ins s1 str)) with (ds_lookahead s1).
      change (ds_w_size (hash_ins s1 str)) with (ds_w_size s1).
      change (ds_hash_size (hash_ins s1 str)) with (ds_hash_size s1).
      rewrite Hws, Hhs. split; [exact HCi' | split; [| exact PA']].
      (* the third bound: the old positions as before; the new one because lookahead + insert >= MIN_MATCH *)
      intros q [Iq | [_ ->]]; [exact (HE q Iq) | unfold MIN_MATCH; lia]. }
    assert (HF3 : HCF ws hs s3) by exact (HCF_hash_ins ws hs s1 str HF).
    set (s4 := set_insert s3 (ds_insert s3 - 1)). set (t4 := set_insert t3 (ds_insert t3 - 1)).
    pose proof (proj1 DX3) as C3. unfold dcoreq in C3. injection C3; intros.
    assert (EI : ds_insert t3 = ds_insert s3) by congruence.
    assert (DX4 : DRELx s4 t4) by (unfold s4, t4; rewrite EI; apply DRELx_set_insert; exact DX3).
    pose proof (proj1 DX4) as C4. unfold dcoreq in C4. injection C4; intros.
    assert (HV4 : HCV m s4 t4) by exact HV3.
    assert (WG4 : WAG s4 t4) by exact WG.
    assert (HF4 : HCF ws hs s4) by exact (HCF_set_insert _ _ _ _ HF3).
    assert (Sx4 : ds_strstart s4 = ds_strstart s1) by reflexivity.
    assert (Lx4 : ds_lookahead s4 = ds_lookahead s1) by reflexivity.
    assert (Ix4 : ds_insert s4 = ds_insert s1 - 1) by reflexivity.
    replace (ds_lookahead t4) with (ds_lookahead s4) by congruence.
    replace (ds_insert t4) with (ds_insert s4) by congruence.
    destruct (ds_lookahead s4 + ds_insert s4 <? MIN_MATCH) eqn:ST; [exact HV4 |].
    apply Z.ltb_ge in ST. unfold MIN_MATCH in ST.
    apply (IH m sh ws hs s4 t4 (str + 1) MS DX4 WG4 HF4); [lia | lia | lia | intros _; lia | exact HV4].
Qed.

(* ===================================================================== *)
(** ** the insert's start and the read (ZdDeqDictU2.fwb_ins_rel / fwb_read_rel's twins) *)
Lemma fwb_ins_hcv : forall m sh ws hs s1 s2, MSH m sh ws ->
  DRELx s1 s2 -> WAG s1 s2 -> SDI ws hs s1 -> MIN_MATCH <= ds_lookahead s1 + ds_insert s1 ->
  HCV m s1 s2 -> HCV m (fwb_ins s1) (fwb_ins s2).
Proof.
  intros m sh ws hs s1 s2 MS DX WG SD IC HV.
  pose proof SD as [HF B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 B13].
  pose proof (hc_ws _ _ _ HF) as Hws.
  pose proof (proj1 DX) as C. unfold dcoreq in C. injection C; intros.
  unfold MIN_MATCH in IC.
  unfold fwb_ins. cbv zeta.
  replace (ds_strstart s2 - ds_insert s2) with (ds_strstart s1 - ds_insert s1) by congruence.
  set (str := ds_strstart s1 - ds_insert s1) in *.
  assert (E0 : arr_get (ds_window s2) str = arr_get (ds_window s1) str) by (apply WG; lia).
  rewrite E0. set (a := arr_get (ds_window s1) str) in *.
  assert (E1 : update_hash (set_ins_h s2 a) (ds_ins_h (set_ins_h s2 a)) (arr_get (ds_window (set_ins_h s2 a)) (str + 1))
             = update_hash (set_ins_h s1 a) (ds_ins_h (set_ins_h s1 a)) (arr_get (ds_window (set_ins_h s1 a)) (str + 1))).
  { unfold update_hash. pj. rewrite (WG (str + 1) ltac:(lia)).
    replace (ds_hash_shift s2) with (ds_hash_shift s1) by congruence.
    replace (ds_hash_mask s2) with (ds_hash_mask s1) by congruence. reflexivity. }
  rewrite E1.
  set (b := update_hash (set_ins_h s1 a) (ds_ins_h (set_ins_h s1 a)) (arr_get (ds_window (set_ins_h s1 a)) (str + 1))) in *.
  assert (Ei : ds_insert (set_ins_h (set_ins_h s2 a) b) = ds_insert (set_ins_h (set_ins_h s1 a) b)) by (pj; congruence).
  rewrite Ei.
  set (v1 := set_ins_h (set_ins_h s1 a) b). set (v2 := set_ins_h (set_ins_h s2 a) b).
  assert (DXv : DRELx v1 v2) by (apply DRELx_set_ins_h, DRELx_set_ins_h; exact DX).
  assert (SDv : SDI ws hs v1) by (apply SDI_set_ins_h, SDI_set_ins_h; exact SD).
  assert (HFv : HCF ws hs v1) by exact (sd_hcf _ _ _ SDv).
  assert (HVv : HCV m v1 v2) by exact HV.
  assert (Sv : ds_strstart v1 = ds_strstart s1) by reflexivity.
  assert (Iv : ds_insert v1 = ds_insert s1) by reflexivity.
  assert (Lv : ds_lookahead v1 = ds_lookahead s1) by reflexivity.
  apply (fwi_hcv (Z.to_nat (ds_insert v1)) m sh ws hs v1 v2 str MS DXv WG HFv);
    [lia | lia | lia | intros _; lia | exact HVv].
Qed.

Lemma fwb_read_hcv : forall m sh ws hs s1 s2 more, MSH m sh ws ->
  DRELx s1 s2 -> WAG s1 s2 -> SDI ws hs s1 -> (ds_level s1 <> 0 -> m = 0) ->
  0 <= more -> ds_strstart s1 + ds_lookahead s1 + more <= 2 * ws ->
  HCV m s1 s2 -> HCV m (fst (fwb_read s1 more)) (fst (fwb_read s2 more)).
Proof.
  intros m sh ws hs s1 s2 more MS DX WG SD LM M0 SM HV. rewrite !fwb_read_eq.
  pose proof (proj1 DX) as C. unfold dcoreq in C. injection C; intros.
  pose proof SD as [HF B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 B13].
  replace (cs_avail_in (ds_strm s2)) with (cs_avail_in (ds_strm s1)) by congruence.
  destruct (cs_avail_in (ds_strm s1) =? 0) eqn:A0; [exact HV |].
  cbv zeta. cbn [fst snd].
  (* DREL: at a level <> 0 no slide is pending, and the clause is HCB 0 *)
  assert (HCn : ds_level s1 <> 0 -> HCB 0 s1 s2).
  { intros N. pose proof (LM N) as E. clear - E HV. subst m. exact (HCB_of_HCV0 _ _ HV). }
  assert (DR : DREL s1 s2) by (apply DRELh_of_x; [exact DX | exact HCn]).
  destruct (read_buf_window_rel s1 s2 more DR WG M0 ltac:(lia) ltac:(lia) B11) as (Esn & DR1 & WG1 & Rn).
  destruct (SDI_read ws hs s1 more SD M0 SM) as (SD1 & SF1 & S1 & L1 & I1 & HW1 & Rn').
  assert (Hai2 : 0 <= cs_avail_in (ds_strm s2)) by (replace (ds_strm s2) with (ds_strm s1) by congruence; exact B11).
  destruct (read_buf_win s1 (ds_strstart s1 + ds_lookahead s1) more M0 B11) as (_ & _ & _ & _ & _ & (W1 & st1 & ES1)).
  destruct (read_buf_win s2 (ds_strstart s2 + ds_lookahead s2) more M0 Hai2) as (_ & _ & _ & _ & _ & (W2 & st2 & ES2)).
  cbv zeta in Esn, DR1, WG1, Rn, SD1, SF1, S1, L1, I1, HW1, Rn', ES1, ES2.
  set (rb1 := read_buf s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) more) in *.
  set (rb2 := read_buf s2 (RB_window (ds_strstart s2 + ds_lookahead s2)) more) in *.
  set (u1 := set_lookahead (fst rb1) (ds_lookahead (fst rb1) + snd rb1)) in *.
  set (u2 := set_lookahead (fst rb2) (ds_lookahead (fst rb2) + snd rb2)) in *.
  pose proof (proj1 DR1) as C1. unfold dcoreq in C1. injection C1; intros.
  assert (EC : ds_lookahead u2 + ds_insert u2 = ds_lookahead u1 + ds_insert u1) by congruence.
  rewrite EC.
  (* the read keeps the arrays and strstart, and adds to lookahead *)
  assert (HVu : HCV m u1 u2).
  { apply (HCV_by m s1 s2 u1 u2 HV).
    - unfold u1. rewrite ES1. reflexivity.
    - unfold u2. rewrite ES2. reflexivity.
    - unfold u1. rewrite ES1. pj. lia.
    - unfold u1. rewrite ES1. pj. lia. }
  assert (DXu : DRELx u1 u2) by exact (DRELx_of _ _ _ DR1).
  destruct (MIN_MATCH <=? ds_lookahead u1 + ds_insert u1) eqn:IC; [| exact HVu].
  apply Z.leb_le in IC.
  exact (fwb_ins_hcv m sh ws hs u1 u2 MS DXu WG1 SD1 IC HVu).
Qed.

(* ===================================================================== *)
(** ** the slide (ZdDeqDictU1.fwb_slide_rel's twin) *)

(** the fields HCV reads, after the slide *)
Lemma fwb_slide_hk : forall s w more,
  ds_w_size (fwb_slide s w more) = ds_w_size s /\ ds_hash_size (fwb_slide s w more) = ds_hash_size s
  /\ ds_strstart (fwb_slide s w more) = ds_strstart s - w
  /\ ds_head (fwb_slide s w more)
     = slide_hash_loop (Z.to_nat (ds_hash_size s)) (ds_head s) (ds_hash_size s) (ds_w_size s)
  /\ ds_prev (fwb_slide s w more)
     = slide_hash_loop (Z.to_nat (ds_w_size s)) (ds_prev s) (ds_w_size s) (ds_w_size s)
  /\ ds_lookahead (fwb_slide s w more) = ds_lookahead s.
Proof.
  intros s w more. unfold fwb_slide. cbv zeta.
  destruct (_ <? _);
    (split; [reflexivity | split; [reflexivity | split; [reflexivity | split; [reflexivity | split; reflexivity]]]]).
Qed.

(** a slide of the arrays is a slide of the views: the inserted set moves down by w_size (once more, with one
    slide pending already) *)
Lemma fwb_slide_hcv : forall m sh s1 s2 w more, MSH m sh w ->
  DRELx s1 s2 -> w = ds_w_size s1 -> 0 < w -> ds_strstart s1 <= 65536 ->
  0 <= ds_hash_size s1 <= arr_len (ds_head s1) -> w <= arr_len (ds_prev s1) ->
  HCV m s1 s2 -> HCV m (fwb_slide s1 w more) (fwb_slide s2 w more).
Proof.
  intros m sh s1 s2 w more MS DX Ew Wp Str Hs Lp (Ins & HC & HE & PA). subst w.
  pose proof DX as (_ & _ & _ & L & _).
  destruct L as (_ & Lpp & _).
  destruct (DRELx_eqs _ _ DX) as (_ & _ & _ & Q4 & _).
  destruct (fwb_slide_hk s1 (ds_w_size s1) more) as (K1 & K2 & K3 & K4 & K5 & K6).
  destruct (fwb_slide_hk s2 (ds_w_size s1) more) as (_ & _ & _ & _ & J5 & _).
  exists (fun p => Ins (p + ds_w_size s1) /\ 0 < p).
  rewrite K1, K2, K3, K4, K5, K6, J5, Q4. split; [| split].
  - destruct MS as [[-> _] | [-> _]].
    + (* no slide was pending: the slid arrays themselves carry the moved set *)
      rewrite !pend_view_0 in HC |- *.
      apply hc_inv_view_slide; [| exact Wp | lia | exact Hs | exact Lp].
      exact (hc_inv_pend1 Ins _ _ _ _ _ HC Wp).
    + apply (hc_inv_pend1 Ins); [| exact Wp].
      apply hc_inv_view_slide; [exact HC | exact Wp | exact Str | exact Hs | exact Lp].
  - intros p [Ip Pp]. pose proof (HE _ Ip). lia.
  - intros p [Ip Pp] Win.
    pose proof (prev_agree_raw_slide Ins (ds_strstart s1) (ds_w_size s1) (ds_prev s1) (ds_prev s2) PA Wp Lp
                  ltac:(lia)) as PS.
    assert (E : (p + ds_w_size s1) mod ds_w_size s1 = p mod ds_w_size s1).
    { rewrite <- Z.add_mod_idemp_r by lia. rewrite Z.mod_same by lia. rewrite Z.add_0_r. reflexivity. }
    pose proof (PS (p + ds_w_size s1) Ip ltac:(lia)) as Q. rewrite E in Q. exact Q.
Qed.

(* ===================================================================== *)
(** ** fill_window_body, the loop, fill_window_high, fill_window *)
Lemma fwb_body_hcv : forall m sh ws hs s1 s2, MSH m sh ws ->
  DRELx s1 s2 -> WAG s1 s2 -> SDI ws hs s1 -> (ds_level s1 <> 0 -> m = 0) ->
  HCV m s1 s2 -> HCV m (fst (fill_window_body s1 ws)) (fst (fill_window_body s2 ws)).
Proof.
  intros m sh ws hs s1 s2 MS DX WG SD LM HV. rewrite !fwb_eq.
  pose proof SD as [HF B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 B13].
  pose proof HF as [Hws Hpow Hwm Hpl Hhs Hhsr Hhm Hhl].
  destruct (DRELx_eqs _ _ DX) as (Q1 & Q2 & Q3 & Q4 & _).
  rewrite Q1, Q2, Q3, Q4. clear Q1 Q2 Q3 Q4.
  cbv zeta.
  destruct (ws + (ds_w_size s1 - MIN_LOOKAHEAD) <=? ds_strstart s1) eqn:SL.
  - apply Z.leb_le in SL. rewrite Hws in SL.
    pose proof SL as SL'. unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in SL'.
    destruct (fwb_slide_rel 0 s1 s2 ws DX WG (eq_sym Hws) B1 B2 B5 ltac:(lia) SL ltac:(lia) ltac:(lia))
      as (DXs & WGs & _).
    destruct (SDI_slide ws hs s1 SD Hws SL) as (SDs & SFs & HWs & Ss & Ls & Emore).
    cbv zeta in DXs, WGs, SDs, SFs, HWs, Ss, Ls, Emore.
    set (more := wrap32 (ds_window_size s1 - ds_lookahead s1 - ds_strstart s1)) in *.
    assert (Em2 : wrap32 (more + ws) = 2 * ws - ds_lookahead s1 - (ds_strstart s1 - ws))
      by (rewrite Emore, wrap32_id by lia; lia).
    assert (LMs : ds_level (fwb_slide s1 ws more) <> 0 -> m = 0) by (rewrite (sdf_level _ _ SFs); exact LM).
    assert (HVs : HCV m (fwb_slide s1 ws more) (fwb_slide s2 ws more))
      by (apply (fwb_slide_hcv m sh s1 s2 ws more MS DX (eq_sym Hws)); [lia | lia | lia | lia | exact HV]).
    apply (fwb_read_hcv m sh ws hs _ _ (wrap32 (more + ws)) MS DXs WGs SDs LMs);
      [lia | rewrite Ss, Ls, Em2; lia | exact HVs].
  - set (more := wrap32 (ds_window_size s1 - ds_lookahead s1 - ds_strstart s1)).
    assert (Emore : more = 2 * ws - ds_lookahead s1 - ds_strstart s1) by (unfold more; rewrite B2; apply wrap32_id; lia).
    apply (fwb_read_hcv m sh ws hs s1 s2 more MS DX WG SD LM); [lia | lia | exact HV].
Qed.

Lemma fwl_hcv : forall f m sh ws hs s1 s2, MSH m sh ws ->
  DRELx s1 s2 -> WAG s1 s2 -> SDI ws hs s1 -> (ds_level s1 <> 0 -> m = 0) ->
  HCV m s1 s2 -> HCV m (fill_window_loop f s1 ws) (fill_window_loop f s2 ws).
Proof.
  induction f as [| f IH]; intros m sh ws hs s1 s2 MS DX WG SD LM HV.
  - exact HV.
  - cbn [fill_window_loop].
    pose proof (sd_ws _ _ _ SD) as B1.
    (* the walk's other facts, from the old row: with a slide pending no hash clause is carried there (level 0);
       with none, the clause HCB 0 that HCV 0 holds *)
    assert (HCq : m = 0 -> HCB 0 s1 s2).
    { intros E. clear - E HV. subst m. exact (HCB_of_HCV0 _ _ HV). }
    assert (LQ : ds_level s1 <> 0 -> m = 0 /\ 0 = 0) by (intros N; split; [exact (LM N) | reflexivity]).
    pose proof (fwb_body_rel (m = 0) 0 ws hs s1 s2 DX HCq WG SD ltac:(lia) LQ) as X.
    cbv zeta in X.
    pose proof (fwb_body_hcv m sh ws hs s1 s2 MS DX WG SD LM HV) as Y.
    destruct (fill_window_body s1 ws) as [t1 b1] eqn:E1, (fill_window_body s2 ws) as [t2 b2] eqn:E2.
    cbn [fst snd] in X, Y. destruct X as (Eb & DXb & _ & WGb & SDb & SFb & Hb). subst b2.
    destruct b1; [exact Y |].
    destruct (DRELx_eqs _ _ DXb) as (_ & Q2 & _ & _ & Q5 & _).
    rewrite Q2, Q5. clear Q2 Q5.
    destruct (_ && _); [| exact Y].
    assert (LMb : ds_level t1 <> 0 -> m = 0) by (rewrite (sdf_level _ _ SFb); exact LM).
    exact (IH m sh ws hs t1 t2 MS DXb WGb SDb LMb Y).
Qed.

Lemma fwh_keep : forall s, hcvk (fill_window_high s) = hcvk s /\ ds_strstart (fill_window_high s) = ds_strstart s
  /\ ds_lookahead (fill_window_high s) = ds_lookahead s.
Proof.
  intros s. unfold fill_window_high. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; (split; [reflexivity | split; reflexivity]).
Qed.

Lemma fwh_hcv : forall m s1 s2, HCV m s1 s2 -> HCV m (fill_window_high s1) (fill_window_high s2).
Proof.
  intros m s1 s2 HV. destruct (fwh_keep s1) as (K & S & L). destruct (fwh_keep s2) as (K2 & _).
  apply (HCV_by m s1 s2); [exact HV | exact K | | rewrite S; lia | rewrite S, L; lia].
  unfold hcvk in K2. injection K2; intros; assumption.
Qed.

(** fill_window keeps the clause (ZdDeqDictU2.fw_rel's twin) *)
Lemma fw_hcv : forall m sh ws hs s1 s2, MSH m sh ws ->
  DRELx s1 s2 -> WAG s1 s2 -> SDI ws hs s1 -> (ds_level s1 <> 0 -> m = 0) ->
  HCV m s1 s2 -> HCV m (fill_window s1) (fill_window s2).
Proof.
  intros m sh ws hs s1 s2 MS DX WG SD LM HV. unfold fill_window. cbv zeta.
  pose proof (hc_ws _ _ _ (sd_hcf _ _ _ SD)) as Hws.
  destruct (DRELx_eqs _ _ DX) as (_ & _ & _ & Q4 & _). rewrite Q4, Hws. clear Q4.
  apply fwh_hcv. exact (fwl_hcv 263 m sh ws hs s1 s2 MS DX WG SD LM HV).
Qed.
