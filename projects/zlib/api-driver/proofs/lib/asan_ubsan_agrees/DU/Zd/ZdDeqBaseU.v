(*         (Part D unit E, cell E17,           ): the twin-relation toolkit the deflate E17 rows share (DREL / HWI /
   DEQs pieces, model level, no machine walks).
   - DREL (efl's DeflateDeq) relates the scalars of [dcoreq] by equality and a list of arrays by [agree] over ranges that
     some scalars of the first state bound. [drelh_frame]: a pair of new states is related again when their [dcoreq]
     are equal and the arrays and bounding scalars did not move. The setter lemmas below are its instances.
   - [DEQs_by]: DEQs (            's ZdDeqU) of a new pair from the old pair's DEQs, when DREL holds again and the fields
     that HZ / po0 / dcells and the other single-state conjuncts read did not move (r3: ZdDeqU r3's DEQs). *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees DeflateLz Deflate DeflateInvHash DeflateSetters.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateDeq DeflateDeqLz DeflateDeqCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqU.
#[local] Opaque arr_fill arr_blit arr_upd arr_slice arr_init arr_of_list.
Import ListNotations.
Local Open Scope Z_scope.

(** a field of a state built by setters, read lazily (cbn): unfolding nested setters with cbv copies the inner state into
    each of the 65 fields at every level, and the term explodes *)
Ltac pj := cbn [ds_status ds_pending_buf ds_pending_buf_size ds_pending_out ds_pending ds_wrap ds_gzhead ds_gzindex ds_method
  ds_last_flush ds_w_size ds_w_bits ds_w_mask ds_window ds_window_size ds_prev ds_head ds_ins_h ds_hash_size ds_hash_bits
  ds_hash_mask ds_hash_shift ds_block_start ds_match_length ds_prev_match ds_match_available ds_strstart ds_match_start
  ds_lookahead ds_prev_length ds_max_chain_length ds_max_lazy_match ds_level ds_strategy ds_good_match ds_nice_match
  ds_dyn_ltree_fc ds_dyn_ltree_dl ds_dyn_dtree_fc ds_dyn_dtree_dl ds_bl_tree_fc ds_bl_tree_dl ds_l_max_code ds_d_max_code
  ds_bl_max_code ds_bl_count ds_heap ds_heap_len ds_heap_max ds_depth ds_lit_bufsize ds_sym_next ds_sym_end ds_opt_len
  ds_static_len ds_matches ds_insert ds_bi_buf ds_bi_valid ds_high_water ds_self_blk ds_window_blk ds_prev_blk ds_head_blk
  ds_pending_buf_blk ds_strm ds_slid
  set_status set_pending_buf set_pending_buf_size set_pending_out set_pending set_wrap set_gzhead set_gzindex set_method
  set_last_flush set_w_size set_w_bits set_w_mask set_window set_window_size set_prev set_head set_ins_h set_hash_size
  set_hash_bits set_hash_mask set_hash_shift set_block_start set_match_length set_prev_match set_match_available
  set_strstart set_match_start set_lookahead set_prev_length set_max_chain_length set_max_lazy_match set_level
  set_strategy set_good_match set_nice_match set_dyn_ltree_fc set_dyn_ltree_dl set_dyn_dtree_fc set_dyn_dtree_dl
  set_bl_tree_fc set_bl_tree_dl set_l_max_code set_d_max_code set_bl_max_code set_bl_count set_heap set_heap_len
  set_heap_max set_depth set_lit_bufsize set_sym_next set_sym_end set_opt_len set_static_len set_matches set_insert
  set_bi_buf set_bi_valid set_high_water set_self_blk set_window_blk set_prev_blk set_head_blk set_pending_buf_blk set_strm
  set_slid].
Ltac pj_in H := cbn [ds_status ds_pending_buf ds_pending_buf_size ds_pending_out ds_pending ds_wrap ds_gzhead ds_gzindex
  ds_method ds_last_flush ds_w_size ds_w_bits ds_w_mask ds_window ds_window_size ds_prev ds_head ds_ins_h ds_hash_size
  ds_hash_bits ds_hash_mask ds_hash_shift ds_block_start ds_match_length ds_prev_match ds_match_available ds_strstart
  ds_match_start ds_lookahead ds_prev_length ds_max_chain_length ds_max_lazy_match ds_level ds_strategy ds_good_match
  ds_nice_match ds_dyn_ltree_fc ds_dyn_ltree_dl ds_dyn_dtree_fc ds_dyn_dtree_dl ds_bl_tree_fc ds_bl_tree_dl ds_l_max_code
  ds_d_max_code ds_bl_max_code ds_bl_count ds_heap ds_heap_len ds_heap_max ds_depth ds_lit_bufsize ds_sym_next ds_sym_end
  ds_opt_len ds_static_len ds_matches ds_insert ds_bi_buf ds_bi_valid ds_high_water ds_self_blk ds_window_blk ds_prev_blk
  ds_head_blk ds_pending_buf_blk ds_strm ds_slid
  set_status set_pending_buf set_pending_buf_size set_pending_out set_pending set_wrap set_gzhead set_gzindex set_method
  set_last_flush set_w_size set_w_bits set_w_mask set_window set_window_size set_prev set_head set_ins_h set_hash_size
  set_hash_bits set_hash_mask set_hash_shift set_block_start set_match_length set_prev_match set_match_available
  set_strstart set_match_start set_lookahead set_prev_length set_max_chain_length set_max_lazy_match set_level
  set_strategy set_good_match set_nice_match set_dyn_ltree_fc set_dyn_ltree_dl set_dyn_dtree_fc set_dyn_dtree_dl
  set_bl_tree_fc set_bl_tree_dl set_l_max_code set_d_max_code set_bl_max_code set_bl_count set_heap set_heap_len
  set_heap_max set_depth set_lit_bufsize set_sym_next set_sym_end set_opt_len set_static_len set_matches set_insert
  set_bi_buf set_bi_valid set_high_water set_self_blk set_window_blk set_prev_blk set_head_blk set_pending_buf_blk set_strm
  set_slid]
  in H.

(** ** DREL's frame *)

(** the fields DRELh reads besides [dcoreq]'s equality: the related arrays / match fields of either side, and the
    scalars of the first side that bound them *)
Definition dside (s : deflate_state) :=
  (ds_match_start s, ds_prev_match s, ds_window s, ds_prev s, ds_head s, ds_pending_buf s,
   ds_dyn_ltree_fc s, ds_dyn_ltree_dl s, ds_dyn_dtree_fc s, ds_dyn_dtree_dl s, ds_bl_tree_fc s, ds_bl_tree_dl s,
   ds_bl_count s, ds_heap s, ds_depth s).
Definition drd (s : deflate_state) :=
  (ds_match_length s, ds_prev_length s, ds_hash_size s, ds_high_water s, ds_pending_out s, ds_pending s,
   ds_lit_bufsize s, ds_sym_next s, ds_level s, ds_strstart s, ds_w_size s).

Lemma drelh_frame : forall hb s1 s2 t1 t2, DRELh hb s1 s2 ->
  dcoreq t2 = dcoreq t1 -> dside t1 = dside s1 -> dside t2 = dside s2 -> drd t1 = drd s1 -> DRELh hb t1 t2.
Proof.
  intros hb s1 s2 t1 t2 (C & MS & PM & L & HD & W & PB & SB & FL & FD & FB & PR) C' S1 S2 R1.
  unfold dside, drd in *.
  injection S1 as a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15.
  injection S2 as b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15.
  injection R1 as r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11.
  unfold DRELh.
  rewrite ?a1, ?a2, ?a3, ?a4, ?a5, ?a6, ?a7, ?a8, ?a9, ?a10, ?a11, ?a12, ?a13, ?a14, ?a15,
    ?b1, ?b2, ?b3, ?b4, ?b5, ?b6, ?b7, ?b8, ?b9, ?b10, ?b11, ?b12, ?b13, ?b14, ?b15,
    ?r1, ?r2, ?r3, ?r4, ?r5, ?r6, ?r7, ?r8, ?r9, ?r10, ?r11.
  exact (conj C' (conj MS (conj PM (conj L (conj HD (conj W (conj PB (conj SB (conj FL (conj FD (conj FB PR))))))))))).
Qed.

(** a setter of a field that only [dcoreq] reads keeps DRELh *)
Ltac core_set :=
  let hb := fresh "hb" in let s1 := fresh "s1" in let s2 := fresh "s2" in let v := fresh "v" in
  let DR := fresh "DR" in
  intros hb s1 s2 v DR;
  apply (drelh_frame hb s1 s2); [exact DR | | reflexivity | reflexivity | reflexivity];
  pose proof (proj1 DR) as C; unfold dcoreq in C |- *;
  cbv beta delta [set_good_match set_max_lazy_match set_nice_match set_max_chain_length set_gzhead set_strategy
                  set_matches set_bi_buf set_bi_valid set_opt_len set_static_len set_window_size set_match_available];
  dproj_cbn; injection C; intros; congruence.

Lemma set_good_match_relh : forall hb s1 s2 v, DRELh hb s1 s2 -> DRELh hb (set_good_match s1 v) (set_good_match s2 v).
Proof. core_set. Qed.
Lemma set_max_lazy_match_relh : forall hb s1 s2 v, DRELh hb s1 s2 -> DRELh hb (set_max_lazy_match s1 v) (set_max_lazy_match s2 v).
Proof. core_set. Qed.
Lemma set_nice_match_relh : forall hb s1 s2 v, DRELh hb s1 s2 -> DRELh hb (set_nice_match s1 v) (set_nice_match s2 v).
Proof. core_set. Qed.
Lemma set_max_chain_length_relh : forall hb s1 s2 v, DRELh hb s1 s2 -> DRELh hb (set_max_chain_length s1 v) (set_max_chain_length s2 v).
Proof. core_set. Qed.
Lemma set_gzhead_relh : forall hb s1 s2 v, DRELh hb s1 s2 -> DRELh hb (set_gzhead s1 v) (set_gzhead s2 v).
Proof. core_set. Qed.
Lemma set_strategy_relh : forall hb s1 s2 v, DRELh hb s1 s2 -> DRELh hb (set_strategy s1 v) (set_strategy s2 v).
Proof. core_set. Qed.
Lemma set_matches_relh : forall hb s1 s2 v, DRELh hb s1 s2 -> DRELh hb (set_matches s1 v) (set_matches s2 v).
Proof. core_set. Qed.
Lemma set_bi_buf_relh : forall hb s1 s2 v, DRELh hb s1 s2 -> DRELh hb (set_bi_buf s1 v) (set_bi_buf s2 v).
Proof. core_set. Qed.
Lemma set_bi_valid_relh : forall hb s1 s2 v, DRELh hb s1 s2 -> DRELh hb (set_bi_valid s1 v) (set_bi_valid s2 v).
Proof. core_set. Qed.
Lemma set_opt_len_relh : forall hb s1 s2 v, DRELh hb s1 s2 -> DRELh hb (set_opt_len s1 v) (set_opt_len s2 v).
Proof. core_set. Qed.
Lemma set_static_len_relh : forall hb s1 s2 v, DRELh hb s1 s2 -> DRELh hb (set_static_len s1 v) (set_static_len s2 v).
Proof. core_set. Qed.
Lemma set_window_size_relh : forall hb s1 s2 v, DRELh hb s1 s2 -> DRELh hb (set_window_size s1 v) (set_window_size s2 v).
Proof. core_set. Qed.
Lemma set_matchav_relh : forall hb s1 s2 v, DRELh hb s1 s2 -> DRELh hb (set_match_available s1 v) (set_match_available s2 v).
Proof. core_set. Qed.
(*                   (zlib 1.4, the slid landing): slid is read by nothing in DRELh (dcoreq does not carry it) *)
Lemma set_slid_relh : forall hb s1 s2 v, DRELh hb s1 s2 -> DRELh hb (set_slid s1 v) (set_slid s2 v).
Proof.
  intros hb s1 s2 v DR.
  apply (drelh_frame hb s1 s2); [exact DR | | reflexivity | reflexivity | reflexivity].
  pose proof (proj1 DR) as C. unfold dcoreq in C |- *.
  cbv beta delta [set_slid]. dproj_cbn. injection C; intros; congruence.
Qed.

(** the scalars a twin pair shares that the E17 rows branch on *)
Lemma core_eqs : forall hb s1 s2, DRELh hb s1 s2 ->
  ds_level s2 = ds_level s1 /\ ds_matches s2 = ds_matches s1 /\ ds_hash_size s2 = ds_hash_size s1
  /\ ds_w_size s2 = ds_w_size s1 /\ ds_strstart s2 = ds_strstart s1.
Proof. intros hb s1 s2 DR. pose proof (proj1 DR) as C. unfold dcoreq in C. injection C; intros. repeat split; congruence. Qed.

Lemma strm_eq : forall hb s1 s2, DRELh hb s1 s2 -> ds_strm s2 = ds_strm s1.
Proof. intros hb s1 s2 DR. pose proof (proj1 DR) as C. unfold dcoreq in C. injection C; intros. congruence. Qed.

(** ** setters of the scalars DRELh's ranges read *)

(** the pending bytes emptied: the related range of pending_buf becomes empty *)
Lemma pend0_relh : forall hb s1 s2, DRELh hb s1 s2 ->
  DRELh hb (set_pending_out (set_pending s1 0) 0) (set_pending_out (set_pending s2 0) 0).
Proof.
  intros hb s1 s2 (C & MS & PM & L & HD & W & PB & SB & FL & FD & FB & PR).
  unfold DRELh, dcoreq in *. cbv beta delta [set_pending_out set_pending]. dproj_cbn.
  split; [injection C; intros; congruence |].
  refine (conj MS (conj PM (conj L (conj HD (conj W (conj _ (conj SB (conj FL (conj FD (conj FB PR)))))))))).
  apply agree_nil. lia.
Qed.

(** a match length / previous length below MIN_MATCH asks nothing of match_start / prev_match *)
Lemma set_prev_length_small_relh : forall hb s1 s2 v, DRELh hb s1 s2 -> v < MIN_MATCH ->
  DRELh hb (set_prev_length s1 v) (set_prev_length s2 v).
Proof.
  intros hb s1 s2 v (C & MS & PM & L & HD & W & PB & SB & FL & FD & FB & PR) Hv.
  unfold DRELh, dcoreq in *. cbv beta delta [set_prev_length]. dproj_cbn.
  split; [injection C; intros; congruence |].
  refine (conj _ (conj _ (conj L (conj HD (conj W (conj PB (conj SB (conj FL (conj FD (conj FB PR)))))))))).
  - intros [A | A]; [apply MS; left; exact A | lia].
  - intros A. lia.
Qed.

Lemma set_match_length_small_relh : forall hb s1 s2 v, DRELh hb s1 s2 -> v < MIN_MATCH ->
  DRELh hb (set_match_length s1 v) (set_match_length s2 v).
Proof.
  intros hb s1 s2 v (C & MS & PM & L & HD & W & PB & SB & FL & FD & FB & PR) Hv.
  unfold DRELh, dcoreq in *. cbv beta delta [set_match_length]. dproj_cbn.
  split; [injection C; intros; congruence |].
  refine (conj _ (conj PM (conj L (conj HD (conj W (conj PB (conj SB (conj FL (conj FD (conj FB PR)))))))))).
  intros [A | A]; [lia | apply MS; right; exact A].
Qed.

(** a new strstart over an empty hash: the empty insertion set satisfies the hash clause at any bound *)
Lemma set_strstart_clear_relh : forall hb s1 s2 v, DRELh hb s1 s2 ->
  (forall h, 0 <= h < ds_hash_size s1 -> arr_get (ds_head s1) h = 0) ->
  DRELh hb (set_strstart s1 v) (set_strstart s2 v).
Proof.
  intros hb s1 s2 v (C & MS & PM & L & HD & W & PB & SB & FL & FD & FB & PR) Z0.
  unfold DRELh, dcoreq in *. cbv beta delta [set_strstart]. dproj_cbn.
  split; [injection C; intros; congruence |].
  refine (conj MS (conj PM (conj L (conj HD (conj W (conj PB (conj SB (conj FL (conj FD (conj FB _)))))))))).
  intros _. exists (fun _ => False). split; [apply hc_inv_empty; exact Z0 | intros p []].
Qed.

(** set_level keeps DRELh when the new level is 0, or when the hash clause holds *)
Lemma set_level_relh : forall hb s1 s2 v, DRELh hb s1 s2 ->
  (v <> 0 -> exists Ins, hc_inv Ins (ds_strstart s1 + hb) (ds_w_size s1) (ds_head s1) (ds_prev s1) (ds_hash_size s1)
                         /\ prev_agree Ins (ds_strstart s1 + hb) (ds_w_size s1) (ds_prev s1) (ds_prev s2)) ->
  DRELh hb (set_level s1 v) (set_level s2 v).
Proof.
  intros hb s1 s2 v (C & MS & PM & L & HD & W & PB & SB & FL & FD & FB & PR) HC.
  unfold DRELh, dcoreq in *. cbv beta delta [set_level]. dproj_cbn.
  split; [injection C; intros; congruence |].
  exact (conj MS (conj PM (conj L (conj HD (conj W (conj PB (conj SB (conj FL (conj FD (conj FB HC)))))))))).
Qed.

(** ** the hash: clear and slide *)

(*                   (the slid landing, board        pattern (c)): zlib 1.4's clear_hash ends with `set_slid .. 0`.
   s6            (the same statement, a new proof): clear_hash is three nested setters (set_head, set_head, set_slid);
   the proof before this one unfolded all three with cbv, which writes the inner state into each of the 65 fields at
   every level (the warning at [pj] above), and the kernel check of this one constant took 8 GiB. DRELh reads nothing
   that the last setter (slid) writes, so `DRELh hb (clear_hash s1) (clear_hash s2)` is CONVERTIBLE to DRELh of ONE
   set_head on each side: one `change` says so, and only that single setter is unfolded, as in the lemmas above.
   The dcoreq conjunct is the hypothesis itself (dcoreq reads no head). *)
Lemma clear_hash_relh : forall hb s1 s2, DRELh hb s1 s2 -> arr_len (ds_head s1) = ds_hash_size s1 ->
  DRELh hb (clear_hash s1) (clear_hash s2)
  /\ (forall h, 0 <= h < ds_hash_size s1 -> arr_get (ds_head (clear_hash s1)) h = 0).
Proof.
  intros hb s1 s2 DR Lh.
  destruct (core_eqs _ _ _ DR) as (_ & _ & Hs & _ & _).
  assert (Lh2 : arr_len (ds_head s2) = ds_hash_size s1)
    by (destruct DR as (_ & _ & _ & (_ & _ & L & _) & _); lia).
  assert (Z1 : forall h, 0 <= h < ds_hash_size s1 ->
            arr_get (arr_fill (arr_set (ds_head s1) (ds_hash_size s1 - 1) NIL) 0 (ds_hash_size s1 - 1) 0) h = 0).
  { intros h Hh. apply clear_cells; assumption. }
  split; [| exact Z1].
  change (DRELh hb (set_head s1 (arr_fill (arr_set (ds_head s1) (ds_hash_size s1 - 1) NIL) 0 (ds_hash_size s1 - 1) 0))
                   (set_head s2 (arr_fill (arr_set (ds_head s2) (ds_hash_size s2 - 1) NIL) 0 (ds_hash_size s2 - 1) 0))).
  destruct DR as (C & MS & PM & L & HD & W & PB & SB & FL & FD & FB & PR).
  unfold DRELh. split; [exact C |].
  cbv beta delta [set_head]. dproj_cbn. rewrite Hs.
  destruct L as (Lw & Lp & Lhh & Lb & Llf & Lld & Ldf & Ldd & Lbf & Lbd & Lbc & Lhp & Ldp).
  refine (conj MS (conj PM (conj (conj Lw (conj Lp (conj _ (conj Lb (conj Llf (conj Lld (conj Ldf (conj Ldd (conj Lbf
    (conj Lbd (conj Lbc (conj Lhp Ldp)))))))))))) (conj _ (conj W (conj PB (conj SB (conj FL (conj FD (conj FB _)))))))))).
  - rewrite !arr_len_fill2, !arr_len_set2. exact Lhh.
  - intros i Hi. rewrite (clear_cells _ _ i Lh2 Hi), (clear_cells _ _ i Lh Hi). reflexivity.
  - intros _. exists (fun _ => False). split; [apply hc_inv_empty; exact Z1 | intros p []].
Qed.

Lemma wrap16_id_small : forall v, 0 <= v < 65536 -> wrap16 v = v.
Proof.
  intros v H. unfold wrap16. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia.
  apply Z.mod_small. lia.
Qed.

Lemma prev_agree_mono : forall Ins B B' ws p1 p2, prev_agree Ins B ws p1 p2 -> B <= B' -> prev_agree Ins B' ws p1 p2.
Proof. intros Ins B B' ws p1 p2 H L p I P. apply H; [exact I | lia]. Qed.

(** hc_inv_slide without the u16 range of every cell: hc_inv reads only entries that are 0 or inserted positions, and
    those lie below [str <= 2^16 + ws] *)
Lemma hc_inv_slide' : forall Ins str ws head prev hs,
  hc_inv Ins str ws head prev hs -> 0 < ws -> ws <= str <= 65536 + ws -> 0 <= hs ->
  hs <= arr_len head -> ws <= arr_len prev ->
  hc_inv (fun p => Ins (p + ws) /\ 0 < p) (str - ws) ws
         (slide_hash_loop (Z.to_nat hs) head hs ws) (slide_hash_loop (Z.to_nat ws) prev ws ws) hs.
Proof.
  intros Ins str ws head prev hs (H1 & H2 & H3) Wp Str Hs Lh Lp.
  assert (SL : forall v, v = 0 \/ Ins v ->
            wrap16 (if ws <=? v then v - ws else NIL) = 0 \/ (Ins (wrap16 (if ws <=? v then v - ws else NIL) + ws)
                                                             /\ 0 < wrap16 (if ws <=? v then v - ws else NIL))).
  { intros v [V0 | Iv].
    - subst v. left. destruct (ws <=? 0) eqn:E; [apply Z.leb_le in E; lia | reflexivity].
    - pose proof (H1 v Iv) as Rv. destruct (ws <=? v) eqn:E.
      + apply Z.leb_le in E. rewrite wrap16_id_small by lia.
        destruct (Z.eq_dec (v - ws) 0) as [Z0 | NZ]; [left; exact Z0 | right].
        replace (v - ws + ws) with v by lia. split; [exact Iv | lia].
      + left. reflexivity. }
  split; [| split].
  - intros p [Ip Pp]. pose proof (H1 _ Ip). lia.
  - intros h Hh. rewrite slide_hash_loop_cell by lia.
    replace ((0 <=? h) && (h <? hs)) with true by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
    exact (SL _ (H2 h Hh)).
  - intros p [Ip Pp] Win.
    assert (Mi : 0 <= p mod ws < ws) by (apply Z.mod_pos_bound; lia).
    rewrite slide_hash_loop_cell by lia.
    replace ((0 <=? p mod ws) && (p mod ws <? ws)) with true
      by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
    assert (E : (p + ws) mod ws = p mod ws).
    { rewrite <- Z.add_mod_idemp_r by lia. rewrite Z.mod_same by lia. rewrite Z.add_0_r. reflexivity. }
    pose proof (H3 (p + ws) Ip ltac:(lia)) as Q. rewrite E in Q.
    exact (SL _ Q).
Qed.

(** replacing head and prev keeps DRELh at level 0 when the heads agree and the lengths match *)
Lemma set_hp_relh : forall hb s1 s2 h1 h2 p1 p2, DRELh hb s1 s2 -> ds_level s1 = 0 ->
  arr_len h2 = arr_len h1 -> arr_len p2 = arr_len p1 -> agree 0 (ds_hash_size s1) h1 h2 ->
  DRELh hb (set_prev (set_head s1 h1) p1) (set_prev (set_head s2 h2) p2).
Proof.
  intros hb s1 s2 h1 h2 p1 p2 (C & MS & PM & L & HD & W & PB & SB & FL & FD & FB & PR) L0 Lh Lp AH.
  unfold DRELh, dcoreq in *. cbv beta delta [set_prev set_head]. dproj_cbn.
  split; [injection C; intros; congruence |].
  destruct L as (Lw & _ & _ & Lb & Llf & Lld & Ldf & Ldd & Lbf & Lbd & Lbc & Lhp & Ldp).
  refine (conj MS (conj PM (conj (conj Lw (conj Lp (conj Lh (conj Lb (conj Llf (conj Lld (conj Ldf (conj Ldd (conj Lbf
    (conj Lbd (conj Lbc (conj Lhp Ldp)))))))))))) (conj AH (conj W (conj PB (conj SB (conj FL (conj FD (conj FB _)))))))))).
  intros N. exfalso. exact (N L0).
Qed.

(*                   (zlib 1.4, the slid landing): slide_hash ends with `s->slid = 1` *)
Lemma slide_hash_eq : forall s, slide_hash s =
  set_slid
    (set_prev (set_head s (slide_hash_loop (Z.to_nat (ds_hash_size s)) (ds_head s) (ds_hash_size s) (ds_w_size s)))
              (slide_hash_loop (Z.to_nat (ds_w_size s)) (ds_prev s) (ds_w_size s) (ds_w_size s))) 1.
Proof. reflexivity. Qed.

(** a slide at level 0 (no hash clause to keep) *)
Lemma slide_hash_relh0 : forall hb s1 s2, DRELh hb s1 s2 -> ds_level s1 = 0 -> 0 <= ds_hash_size s1 <= arr_len (ds_head s1) ->
  DRELh hb (slide_hash s1) (slide_hash s2).
Proof.
  intros hb s1 s2 DR L0 Hs0.
  destruct (core_eqs _ _ _ DR) as (_ & _ & Hs & Ws & _).
  assert (Lh2 : arr_len (ds_head s2) = arr_len (ds_head s1)) by (destruct DR as (_ & _ & _ & (_ & _ & L & _) & _); exact L).
  assert (Lp2 : arr_len (ds_prev s2) = arr_len (ds_prev s1)) by (destruct DR as (_ & _ & _ & (_ & L & _) & _); exact L).
  rewrite !slide_hash_eq, Hs, Ws. apply set_slid_relh.
  apply set_hp_relh; [exact DR | exact L0 | rewrite !slide_hash_loop_len; exact Lh2 | rewrite !slide_hash_loop_len; exact Lp2 |].
  apply slide_hash_loop_agree; [rewrite Z2Nat.id; lia | lia | exact Lh2 |].
  destruct DR as (_ & _ & _ & _ & HD & _). exact HD.
Qed.

(** ** DEQs of a new pair *)

(** the fields HZ, dcells and DEQs' single-state conjuncts read on the first side (ZdDeqU r3) *)
Definition sfs (s : deflate_state) :=
  (ds_level s, ds_matches s, ds_strstart s, ds_w_size s, ds_head s, ds_prev s, ds_hash_size s,
   ds_lookahead s, ds_pending s, ds_pending_out s, ds_high_water s, ds_window s, ds_block_start s,
   ds_insert s).   (* zlib 1.4 (                 ): the pair HZ14 reads insert *)

(** r16 (GZE in DEQs,                    ): the new pair's gzindex agreement is one more premise; the two ways callers
    give it: the status ends outside EXTRA / NAME / COMMENT ([deq_gze_vac]), or status and both gzindex are the source
    pair's ([deq_gze_keep]) *)
Lemma deq_gze_vac : forall t1 t2, ds_status t1 <> EXTRA_STATE -> ds_status t1 <> NAME_STATE ->
  ds_status t1 <> COMMENT_STATE -> deq_gze t1 t2.
Proof. intros t1 t2 N1 N2 N3 [E|[E|E]]; contradiction. Qed.

Lemma deq_gze_keep : forall s1 s2 t1 t2, deq_gze s1 s2 -> ds_status t1 = ds_status s1 ->
  ds_gzindex t1 = ds_gzindex s1 -> ds_gzindex t2 = ds_gzindex s2 -> deq_gze t1 t2.
Proof. intros s1 s2 t1 t2 G ES E1 E2 H. rewrite ES in H. rewrite E1, E2. exact (G H). Qed.

Lemma DEQs_by : forall s1 s2 t1 t2, DEQs s1 s2 -> DREL t1 t2 -> sfs t1 = sfs s1 -> ds_prev t2 = ds_prev s2 ->
  deq_gze t1 t2 -> DEQs t1 t2.
Proof.
  intros s1 s2 t1 t2 (DR & HZ0 & P0 & BS & LA & DC & SH & _) DR' E P2 GZ.
  unfold sfs in E. injection E; intros.
  unfold DEQs, HZ14, HZn, PH, FWQ14, dcells in *.
  repeat match goal with H : ?a = ?b |- _ => match a with context [t1] => rewrite H; clear H end end.
  rewrite ?P2.
  exact (conj DR' (conj HZ0 (conj P0 (conj BS (conj LA (conj DC (conj SH GZ))))))).
Qed.

(** ** dcells (ZdDeqU r3) through the hash's slide and clear *)
Lemma slide_hash_dcells : forall s, dcells s -> 0 <= ds_hash_size s <= arr_len (ds_head s) ->
  0 <= ds_w_size s <= arr_len (ds_prev s) -> dcells (slide_hash s).
Proof.
  intros s (DW & DP & DH) Hs Ws. rewrite slide_hash_eq. unfold dcells. pj.
  split; [exact DW | split].
  - intros i Hi. rewrite slide_hash_loop_cell by (try rewrite Z2Nat.id by lia; lia).
    destruct (_ && _); [exact (wrap16_range _) | exact (DP i Hi)].
  - intros i Hi. rewrite slide_hash_loop_cell by (try rewrite Z2Nat.id by lia; lia).
    destruct (_ && _); [exact (wrap16_range _) | exact (DH i Hi)].
Qed.

Lemma clear_hash_dcells : forall s, dcells s -> arr_len (ds_head s) = ds_hash_size s -> dcells (clear_hash s).
Proof.
  intros s (DW & DP & DH) Lh.
  assert (Z1 : forall h, 0 <= h < ds_hash_size s -> arr_get (ds_head (clear_hash s)) h = 0).
  { intros h Hh. cbv beta zeta delta [clear_hash set_head set_slid]. dproj_cbn. apply clear_cells; assumption. }
  split; [exact DW | split; [exact DP |]].
  intros i Hi. rewrite (Z1 i Hi). lia.
Qed.
