(*         (E1b(2) S6.1,           ): the twin lemmas (DRELh) for deflate_core_g's gzip header states (DeflateGz:
   GZIP with the header record, EXTRA / NAME / COMMENT / HCRC). Both twins read the same record [gzh].
   - [GHR]: the single-state facts the header states keep on the first twin (pending inside the buffer, the bit buffer
     below a byte, room for the 12-byte header).
   - [GZE]: the twins agree on [gzindex] in the three states that read it.
   - [hdr_g]: the header states of one call, as deflate_core_g runs them after the zlib header (the tail of
            's f3g_spec); [hdr_g_rel] relates the two twins' runs. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvHash DeflateSetters DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import RefDeflateHdr4 DeflateDeq DeflateDeqSend DeflateDeqCore.
Import ListNotations.
Local Open Scope Z_scope.
(* DeflateDeq makes arr_slice opaque globally; the slice lemma below unfolds it *)
Local Transparent arr_slice.

(* ===================================================================== *)
(** ** The single-state facts and the gzindex agreement *)
(* ===================================================================== *)

(** the first twin during the header states: the pending bytes inside the buffer, a bit buffer below one byte (the
    header states run before any block; deflatePrime leaves fewer than 8 bits), and room for the 12 header bytes *)
Definition GHR (s : deflate_state) : Prop :=
  0 <= ds_pending_out s /\ 0 <= ds_pending s /\ ds_pending_out s + ds_pending s <= ds_pending_buf_size s
  /\ ds_pending_buf_size s = arr_len (ds_pending_buf s) /\ 16 <= ds_pending_buf_size s < 2 ^ 32
  /\ 0 <= ds_bi_valid s < 8 /\ 0 <= cs_avail_out (ds_strm s)
  /\ (ds_pending s = 0 -> ds_pending_out s = 0).

(** the twins agree on [gzindex] where it is read: EXTRA / NAME / COMMENT *)
Definition GZE (s1 s2 : deflate_state) : Prop :=
  ds_status s1 = EXTRA_STATE \/ ds_status s1 = NAME_STATE \/ ds_status s1 = COMMENT_STATE ->
  ds_gzindex s2 = ds_gzindex s1.

(** the post of one header step: the same return code, the twins related, the first twin's facts kept, and its
    hash / window fields ([SF6]) untouched; a step that goes on leaves no partly flushed buffer *)
Definition RQg (hb : Z) (s0 : deflate_state) (r1 r2 : deflate_state * option Z) : Prop :=
  snd r2 = snd r1 /\ DRELh hb (fst r1) (fst r2) /\ GZE (fst r1) (fst r2) /\ GHR (fst r1)
  /\ SF6 (fst r1) = SF6 s0 /\ (snd r1 = None -> ds_pending_out (fst r1) = 0).

(* ===================================================================== *)
(** ** Fields the relation fixes *)
(* ===================================================================== *)

Lemma DRELh_strm : forall hb s1 s2, DRELh hb s1 s2 -> ds_strm s2 = ds_strm s1.
Proof. intros hb s1 s2 [CORE _]. unfold dcoreq in CORE. injection CORE. intros. assumption. Qed.
Lemma DRELh_gzhead : forall hb s1 s2, DRELh hb s1 s2 -> ds_gzhead s2 = ds_gzhead s1.
Proof. intros hb s1 s2 [CORE _]. unfold dcoreq in CORE. injection CORE. intros. assumption. Qed.
Lemma DRELh_level : forall hb s1 s2, DRELh hb s1 s2 -> ds_level s2 = ds_level s1.
Proof. intros hb s1 s2 [CORE _]. unfold dcoreq in CORE. injection CORE. intros. assumption. Qed.
Lemma DRELh_strategy : forall hb s1 s2, DRELh hb s1 s2 -> ds_strategy s2 = ds_strategy s1.
Proof. intros hb s1 s2 [CORE _]. unfold dcoreq in CORE. injection CORE. intros. assumption. Qed.
Lemma DRELh_pblen : forall hb s1 s2, DRELh hb s1 s2 -> arr_len (ds_pending_buf s2) = arr_len (ds_pending_buf s1).
Proof. intros hb s1 s2 (_ & _ & _ & (_ & _ & _ & L & _) & _). exact L. Qed.
Lemma DRELh_pb : forall hb s1 s2, DRELh hb s1 s2 ->
  agree (ds_pending_out s1) (ds_pending_out s1 + ds_pending s1) (ds_pending_buf s1) (ds_pending_buf s2).
Proof. intros hb s1 s2 (_ & _ & _ & _ & _ & _ & P & _). exact P. Qed.

(* ===================================================================== *)
(** ** One step at a time *)
(* ===================================================================== *)

(** projections through the setters the header steps use. The setters are never unfolded wholesale: three nested
    setters unfolded at once make a term of 66^3 fields (a 20 s Qed) *)
Ltac dsc := cbn [ds_status ds_pending_buf ds_pending_buf_size ds_pending_out ds_pending ds_wrap ds_gzhead ds_gzindex
  ds_method ds_last_flush ds_w_size ds_w_bits ds_w_mask ds_window ds_window_size ds_prev ds_head ds_ins_h ds_hash_size
  ds_hash_bits ds_hash_mask ds_hash_shift ds_block_start ds_match_length ds_prev_match ds_match_available ds_strstart
  ds_match_start ds_lookahead ds_prev_length ds_max_chain_length ds_max_lazy_match ds_level ds_strategy ds_good_match
  ds_nice_match ds_dyn_ltree_fc ds_dyn_ltree_dl ds_dyn_dtree_fc ds_dyn_dtree_dl ds_bl_tree_fc ds_bl_tree_dl ds_l_max_code
  ds_d_max_code ds_bl_max_code ds_bl_count ds_heap ds_heap_len ds_heap_max ds_depth ds_lit_bufsize ds_sym_next ds_sym_end
  ds_opt_len ds_static_len ds_matches ds_insert ds_bi_buf ds_bi_valid ds_high_water ds_self_blk ds_window_blk
  ds_prev_blk ds_head_blk ds_pending_buf_blk ds_strm
  set_pending set_pending_buf set_pending_out set_strm set_gzindex set_status set_last_flush].
Tactic Notation "dsc" "in" hyp(H) := cbn [ds_status ds_pending_buf ds_pending_buf_size ds_pending_out ds_pending ds_wrap
  ds_gzhead ds_gzindex ds_method ds_last_flush ds_w_size ds_w_bits ds_w_mask ds_window ds_window_size ds_prev ds_head
  ds_ins_h ds_hash_size ds_hash_bits ds_hash_mask ds_hash_shift ds_block_start ds_match_length ds_prev_match
  ds_match_available ds_strstart ds_match_start ds_lookahead ds_prev_length ds_max_chain_length ds_max_lazy_match ds_level
  ds_strategy ds_good_match ds_nice_match ds_dyn_ltree_fc ds_dyn_ltree_dl ds_dyn_dtree_fc ds_dyn_dtree_dl ds_bl_tree_fc
  ds_bl_tree_dl ds_l_max_code ds_d_max_code ds_bl_max_code ds_bl_count ds_heap ds_heap_len ds_heap_max ds_depth
  ds_lit_bufsize ds_sym_next ds_sym_end ds_opt_len ds_static_len ds_matches ds_insert ds_bi_buf ds_bi_valid
  ds_high_water ds_self_blk ds_window_blk ds_prev_blk ds_head_blk ds_pending_buf_blk ds_strm
  set_pending set_pending_buf set_pending_out set_strm set_gzindex set_status set_last_flush] in H.

Lemma set_gzindex_relh : forall hb s1 s2 a b, DRELh hb s1 s2 -> DRELh hb (set_gzindex s1 a) (set_gzindex s2 b).
Proof. intros hb s1 s2 a b DR. exact DR. Qed.

(** identical writes keep an agreement *)
Lemma agree_upd_same : forall l lo hi a b o, agree lo hi a b -> arr_len b = arr_len a ->
  agree lo hi (arr_upd a o l) (arr_upd b o l).
Proof.
  intros l lo hi a b o AG L i Hi. rewrite !(arr_get_upd l _ o i 0). unfold arr_inb. rewrite L.
  destruct ((o <=? i) && (i <? o + zlength l) && ((0 <=? i) && (i <? arr_len a))); [reflexivity |]. apply AG. exact Hi.
Qed.

(** a write right after an agreed prefix extends it *)
Lemma agree_upd_grow : forall l a b p, agree 0 p a b -> arr_len b = arr_len a -> 0 <= p ->
  p + zlength l <= arr_len a -> agree 0 (p + zlength l) (arr_upd a p l) (arr_upd b p l).
Proof.
  intros l a b p AG L Hp Hr i Hi. rewrite !(arr_get_upd l _ p i 0). unfold arr_inb. rewrite L.
  destruct (Z.ltb_spec i p) as [Lt | Ge].
  - assert (E : (p <=? i) = false) by (apply Z.leb_gt; exact Lt). rewrite E. cbn [andb]. apply AG. lia.
  - assert (E : (p <=? i) && (i <? p + zlength l) && ((0 <=? i) && (i <? arr_len a)) = true).
    { apply andb_true_iff; split; [apply andb_true_iff; split|apply andb_true_iff; split];
        [apply Z.leb_le | apply Z.ltb_lt | apply Z.leb_le | apply Z.ltb_lt]; lia. }
    rewrite E. reflexivity.
Qed.

(** new pending-buffer contents and a new pending count, abstractly: the relation needs the same length and the two
    agreed ranges (the pending bytes, the symbol buffer) *)
Lemma pbuf_relh : forall hb s1 s2 a1 a2 v, DRELh hb s1 s2 ->
  arr_len a1 = arr_len (ds_pending_buf s1) -> arr_len a2 = arr_len a1 ->
  agree (ds_pending_out s1) (ds_pending_out s1 + v) a1 a2 ->
  agree (ds_lit_bufsize s1) (ds_lit_bufsize s1 + ds_sym_next s1) a1 a2 ->
  DRELh hb (set_pending (set_pending_buf s1 a1) v) (set_pending (set_pending_buf s2 a2) v).
Proof.
  intros hb s1 s2 a1 a2 v DR L1 L2 A1 A2.
  destruct DR as (CORE & MS & PM & LENS & HD & WIN & PB & SB & FL & FD & FB & PRV).
  destruct LENS as (Lw & Lp & Lh & Lb & Llf & Lld & Ldf & Ldd & Lbf & Lbd & Lbc & Lhp & Ldp).
  unfold dcoreq in CORE. unfold DRELh, dcoreq. dsc.
  split; [injection CORE; intros; congruence |].
  repeat split; assumption.
Qed.

(** writing [l] at [pending] (zmemcpy into the pending buffer), then the new pending count *)
Lemma write_relh : forall hb s1 s2 l v, DRELh hb s1 s2 -> ds_pending_out s1 = 0 -> 0 <= ds_pending s1 ->
  ds_pending s1 + zlength l <= arr_len (ds_pending_buf s1) -> v = ds_pending s1 + zlength l ->
  DRELh hb (set_pending (set_pending_buf s1 (arr_upd (ds_pending_buf s1) (ds_pending s1) l)) v)
           (set_pending (set_pending_buf s2 (arr_upd (ds_pending_buf s2) (ds_pending s2) l)) v).
Proof.
  intros hb s1 s2 l v DR Hpo Hp Hr Hv. subst v.
  pose proof (DRELh_eq2 _ _ _ DR) as (_ & _ & Ep & _). rewrite Ep.
  pose proof (DRELh_pblen _ _ _ DR) as L.
  apply pbuf_relh; [exact DR | apply arr_len_upd | rewrite !arr_len_upd; exact L | |].
  - rewrite Hpo, Z.add_0_l. apply agree_upd_grow; [| exact L | exact Hp | exact Hr].
    pose proof (DRELh_pb _ _ _ DR) as P. rewrite Hpo, Z.add_0_l in P. exact P.
  - apply agree_upd_same; [| exact L]. destruct DR as (_ & _ & _ & _ & _ & _ & _ & SB & _). exact SB.
Qed.

(** one [put_byte] (efl's [puts_rel] on one byte) *)
Lemma put_byte_relh : forall hb s1 s2 c, DRELh hb s1 s2 -> ds_pending_out s1 = 0 -> 0 <= ds_pending s1 ->
  ds_pending s1 + 1 <= arr_len (ds_pending_buf s1) -> DRELh hb (put_byte s1 c) (put_byte s2 c).
Proof.
  intros hb s1 s2 c DR Hpo Hp Hr.
  destruct (puts_rel [c] hb s1 s2 DR (conj Hpo Hp) ltac:(rewrite zlength_cons, zlength_nil; lia)) as (R & _).
  exact R.
Qed.

(** a slice of two arrays that agree on it *)
Lemma arr_slice_nat_agree : forall n (a b : arr) o, (forall i, o <= i < o + Z.of_nat n -> arr_get b i = arr_get a i) ->
  arr_slice_nat b o n = arr_slice_nat a o n.
Proof.
  induction n as [|n IH]; intros a b o H; [reflexivity |]. cbn [arr_slice_nat].
  rewrite (H o) by lia. f_equal. apply IH. intros i Hi. apply H. lia.
Qed.

Lemma arr_slice_agree : forall (a b : arr) lo hi o n, agree lo hi a b -> lo <= o -> o + n <= hi ->
  arr_slice b o n = arr_slice a o n.
Proof.
  intros a b lo hi o n AG Ho Hn. unfold arr_slice. apply arr_slice_nat_agree. intros i Hi. apply AG. lia.
Qed.

(** [crc_pending] / [HCRC_UPDATE]: the crc of pending bytes both twins hold *)
Lemma crc_pending_relh : forall hb s1 s2 beg, DRELh hb s1 s2 -> ds_pending_out s1 = 0 -> 0 <= beg ->
  DRELh hb (crc_pending s1 beg) (crc_pending s2 beg).
Proof.
  intros hb s1 s2 beg DR Hpo Hb. unfold crc_pending.
  pose proof (DRELh_eq2 _ _ _ DR) as (_ & _ & Ep & _).
  rewrite (DRELh_strm _ _ _ DR), Ep.
  destruct (Z.leb_spec (ds_pending s1 - beg) 0) as [Le | Gt].
  - unfold arr_slice. replace (Z.to_nat (ds_pending s1 - beg)) with O by lia. cbn [arr_slice_nat].
    apply set_strm_relh. exact DR.
  - rewrite (arr_slice_agree (ds_pending_buf s1) (ds_pending_buf s2) 0 (ds_pending s1) beg (ds_pending s1 - beg)).
    + apply set_strm_relh. exact DR.
    + pose proof (DRELh_pb _ _ _ DR) as P. rewrite Hpo, Z.add_0_l in P. exact P.
    + exact Hb.
    + lia.
Qed.

Lemma hcrc_update_relh : forall gzh hb s1 s2 beg, DRELh hb s1 s2 -> ds_pending_out s1 = 0 -> 0 <= beg ->
  DRELh hb (hcrc_update gzh s1 beg) (hcrc_update gzh s2 beg).
Proof.
  intros gzh hb s1 s2 beg DR Hpo Hb. unfold hcrc_update.
  pose proof (DRELh_eq2 _ _ _ DR) as (_ & _ & Ep & _). rewrite Ep.
  destruct (negb (gzh_hcrc gzh =? 0) && (beg <? ds_pending s1)); [apply crc_pending_relh; assumption | exact DR].
Qed.

(* ===================================================================== *)
(** ** flush_pending with fewer than 8 bits in the bit buffer *)
(* ===================================================================== *)

Lemma ds_pending_set_pending : forall s v, ds_pending (set_pending s v) = v.
Proof. reflexivity. Qed.
Lemma po_norm : forall s q st p r,
  set_pending_out (set_pending (set_strm (set_pending_out s q) st) p) r = set_pending (set_strm (set_pending_out s r) st) p.
Proof. reflexivity. Qed.

(** a new output stream, pending_out and pending count, abstractly *)
Lemma pout_relh : forall hb s1 s2 q p st, DRELh hb s1 s2 -> agree q (q + p) (ds_pending_buf s1) (ds_pending_buf s2) ->
  DRELh hb (set_pending (set_strm (set_pending_out s1 q) st) p) (set_pending (set_strm (set_pending_out s2 q) st) p).
Proof.
  intros hb s1 s2 q p st DR A.
  destruct DR as (CORE & MS & PM & LENS & HD & WIN & PB & SB & FL & FD & FB & PRV).
  destruct LENS as (Lw & Lp & Lh & Lb & Llf & Lld & Ldf & Ldd & Lbf & Lbd & Lbc & Lhp & Ldp).
  unfold dcoreq in CORE. unfold DRELh, dcoreq. dsc.
  split; [injection CORE; intros; congruence |].
  repeat split; assumption.
Qed.

(** efl's flush_pending_relG asks [8 * (pending_out + pending) + bi_valid <= 8 * buffer length], which a full
    buffer with a few bits breaks; below one byte bi_flush writes nothing, so the pending bytes alone must fit *)
Lemma flush_pending_relh : forall hb s1 s2, DRELh hb s1 s2 -> 0 <= ds_pending_out s1 -> 0 <= ds_pending s1 < 2 ^ 32 ->
  0 <= ds_bi_valid s1 < 8 -> 0 <= cs_avail_out (ds_strm s1) -> DRELh hb (flush_pending s1) (flush_pending s2).
Proof.
  intros hb s1 s2 DR Hpo Hp Hb Ho.
  pose proof (DRELh_eq2 _ _ _ DR) as (_ & _ & Ep & Epo & _ & _ & Ebv & _).
  pose proof (DRELh_strm _ _ _ DR) as Est. pose proof (DRELh_pb _ _ _ DR) as PB.
  unfold flush_pending, tr_flush_bits.
  rewrite (bi_flush_small s1) by lia. rewrite (bi_flush_small s2) by lia.
  cbv zeta. dsc. rewrite Ep, Epo, Est. rewrite (wrap32_id (ds_pending s1)) by lia.
  set (len := if cs_avail_out (ds_strm s1) <? ds_pending s1 then cs_avail_out (ds_strm s1) else ds_pending s1).
  assert (Hl : 0 <= len <= ds_pending s1) by (subst len; destruct (Z.ltb_spec (cs_avail_out (ds_strm s1)) (ds_pending s1)); lia).
  destruct (Z.eqb_spec len 0) as [L0 | L0]; [exact DR |].
  rewrite (arr_slice_agree (ds_pending_buf s1) (ds_pending_buf s2) (ds_pending_out s1)
             (ds_pending_out s1 + ds_pending s1) (ds_pending_out s1) len PB) by lia.
  destruct (Z.eqb_spec (ds_pending s1 - len) 0) as [Z0 | Z0].
  - rewrite !po_norm. apply pout_relh; [exact DR |]. intros i Hi. lia.
  - apply pout_relh; [exact DR |]. apply (agree_mono _ _ _ _ _ _ PB); lia.
Qed.

(** the first twin's facts after flush_pending *)
Lemma flush_pending_ghr : forall s, GHR s ->
  GHR (flush_pending s) /\ ds_pending_buf_size (flush_pending s) = ds_pending_buf_size s
  /\ ds_status (flush_pending s) = ds_status s /\ ds_gzindex (flush_pending s) = ds_gzindex s
  /\ ds_last_flush (flush_pending s) = ds_last_flush s /\ SF6 (flush_pending s) = SF6 s.
Proof.
  intros s G. pose proof G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  rewrite SF6_flush_pending.
  unfold flush_pending, tr_flush_bits. rewrite (bi_flush_small s) by lia. cbv zeta. dsc.
  rewrite (wrap32_id (ds_pending s)) by lia.
  destruct (Z.ltb_spec (cs_avail_out (ds_strm s)) (ds_pending s)) as [Lt | Ge].
  - destruct (Z.eqb_spec (cs_avail_out (ds_strm s)) 0) as [A0 | A0]; [repeat split; first [assumption | reflexivity | lia] |].
    destruct (Z.eqb_spec (ds_pending s - cs_avail_out (ds_strm s)) 0) as [Z0 | Z0];
      unfold GHR, cs_emit; dsc; cbn [cs_avail_out cset_avail_out cset_total_out cset_out_rev];
      repeat split; first [reflexivity | lia].
  - destruct (Z.eqb_spec (ds_pending s) 0) as [P0 | P0]; [repeat split; first [assumption | reflexivity | lia] |].
    destruct (Z.eqb_spec (ds_pending s - ds_pending s) 0) as [Z0 | Z0]; [| lia].
    unfold GHR, cs_emit; dsc; cbn [cs_avail_out cset_avail_out cset_total_out cset_out_rev];
    repeat split; first [reflexivity | lia].
Qed.

(* ===================================================================== *)
(** ** The other header steps on the first twin *)
(* ===================================================================== *)

(** HCRC_UPDATE changes only the stream's check value *)
Lemma hcrc_update_fields : forall gzh s beg,
  ds_pending (hcrc_update gzh s beg) = ds_pending s /\ ds_pending_out (hcrc_update gzh s beg) = ds_pending_out s
  /\ ds_pending_buf_size (hcrc_update gzh s beg) = ds_pending_buf_size s
  /\ ds_status (hcrc_update gzh s beg) = ds_status s /\ ds_gzindex (hcrc_update gzh s beg) = ds_gzindex s
  /\ ds_last_flush (hcrc_update gzh s beg) = ds_last_flush s /\ SF6 (hcrc_update gzh s beg) = SF6 s.
Proof.
  intros gzh s beg. unfold hcrc_update, crc_pending.
  destruct (negb (gzh_hcrc gzh =? 0) && (beg <? ds_pending s)); [rewrite SF6_set_strm |]; repeat split; reflexivity.
Qed.

Lemma GHR_hcrc_update : forall gzh s beg, GHR s -> GHR (hcrc_update gzh s beg).
Proof.
  intros gzh s beg G. unfold hcrc_update, crc_pending.
  destruct (negb (gzh_hcrc gzh =? 0) && (beg <? ds_pending s)); exact G.
Qed.

(** flush_pending never touches gzindex *)
Lemma flush_pending_gzindex : forall s, ds_gzindex (flush_pending s) = ds_gzindex s.
Proof.
  intros s. assert (B : ds_gzindex (bi_flush s) = ds_gzindex s).
  { unfold bi_flush. destruct (ds_bi_valid s =? 16); [reflexivity |]. destruct (8 <=? ds_bi_valid s); reflexivity. }
  unfold flush_pending, tr_flush_bits. cbv zeta.
  destruct (_ =? 0); [exact B |]. destruct (_ =? 0); dsc; exact B.
Qed.

Lemma GHR_set_strm_adler : forall s a, GHR s -> GHR (set_strm s (cset_adler (ds_strm s) a)).
Proof. intros s a G. exact G. Qed.
Lemma GHR_set_strm : forall s st, GHR s -> cs_avail_out st = cs_avail_out (ds_strm s) -> GHR (set_strm s st).
Proof.
  intros s st G E. pose proof G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  unfold GHR. dsc. rewrite E. repeat split; first [assumption | lia].
Qed.
Lemma GHR_set_gzindex : forall s v, GHR s -> GHR (set_gzindex s v).
Proof. intros s v G. exact G. Qed.
Lemma GHR_set_last_flush : forall s v, GHR s -> GHR (set_last_flush s v).
Proof. intros s v G. exact G. Qed.
Lemma GHR_set_status : forall s v, GHR s -> GHR (set_status s v).
Proof. intros s v G. exact G. Qed.

(** a write of [n] bytes at pending with room for them *)
Lemma GHR_write : forall s l v, GHR s -> ds_pending_out s = 0 -> v = ds_pending s + zlength l ->
  v <= ds_pending_buf_size s -> GHR (set_pending (set_pending_buf s (arr_upd (ds_pending_buf s) (ds_pending s) l)) v).
Proof.
  intros s l v G Hpo Hv Hr. pose proof G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  assert (0 <= zlength l) by (unfold zlength; lia).
  unfold GHR. cbn [ds_pending_out ds_pending ds_pending_buf_size ds_pending_buf ds_bi_valid ds_strm set_pending set_pending_buf].
  rewrite arr_len_upd. repeat split; lia.
Qed.

Lemma zlength_buf_take : forall l i n, 0 <= n -> zlength (buf_take l i n) = n.
Proof. intros l i n Hn. unfold buf_take, zlength. rewrite length_map, length_seq. lia. Qed.

(* ===================================================================== *)
(** ** EXTRA_STATE's copy loop *)
(* ===================================================================== *)

(** one trip of the loop that does not return: fill the buffer from the extra field, HCRC_UPDATE, advance gzindex,
    flush *)
Definition xtrip (gzh : gz_header) (s : deflate_state) (beg c : Z) : deflate_state :=
  let s := copy_extra gzh s c in
  let s := set_pending s (ds_pending_buf_size s) in
  let s := hcrc_update gzh s beg in
  let s := set_gzindex s (ds_gzindex s + c) in
  flush_pending s.

(** one trip, without let-ins (a [cbv zeta] of the let form cost its user a 9 s Qed) *)
Lemma extra_loop_S : forall f gzh s beg lft, extra_loop (S f) gzh s beg lft =
  if ds_pending_buf_size s <? ds_pending s + lft then
    if negb (ds_pending (xtrip gzh s beg (wrap32 (ds_pending_buf_size s - ds_pending s))) =? 0)
    then inr (set_last_flush (xtrip gzh s beg (wrap32 (ds_pending_buf_size s - ds_pending s))) (-1))
    else extra_loop f gzh (xtrip gzh s beg (wrap32 (ds_pending_buf_size s - ds_pending s))) 0
           (wrap32 (lft - wrap32 (ds_pending_buf_size s - ds_pending s)))
  else inl (s, beg, lft).
Proof. intros. unfold xtrip. reflexivity. Qed.   (* unfold first: a bare reflexivity takes 10 s, its Qed 9 s *)

Lemma xtrip_rel : forall gzh hb s1 s2 beg c, DRELh hb s1 s2 -> ds_gzindex s2 = ds_gzindex s1 -> GHR s1 ->
  ds_pending_out s1 = 0 -> 0 <= beg <= ds_pending s1 -> c = ds_pending_buf_size s1 - ds_pending s1 ->
  DRELh hb (xtrip gzh s1 beg c) (xtrip gzh s2 beg c) /\ ds_gzindex (xtrip gzh s2 beg c) = ds_gzindex (xtrip gzh s1 beg c)
  /\ GHR (xtrip gzh s1 beg c) /\ ds_status (xtrip gzh s1 beg c) = ds_status s1 /\ SF6 (xtrip gzh s1 beg c) = SF6 s1
  /\ ds_pending_buf_size (xtrip gzh s1 beg c) = ds_pending_buf_size s1.
Proof.
  intros gzh hb s1 s2 beg c DR Gz G Hpo Hbeg Hc.
  pose proof (DRELh_eq2 _ _ _ DR) as (_ & _ & Ep & _ & _ & _ & _ & Epbs & _).
  pose proof G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  unfold xtrip, copy_extra. cbv zeta. dsc. rewrite Ep, Epbs, Gz.
  set (l := buf_take (match gzh_extra gzh with Some l => l | None => [] end) (ds_gzindex s1) c).
  assert (Hl : zlength l = c) by (apply zlength_buf_take; lia).
  set (w1 := set_pending (set_pending_buf s1 (arr_upd (ds_pending_buf s1) (ds_pending s1) l)) (ds_pending_buf_size s1)).
  set (w2 := set_pending (set_pending_buf s2 (arr_upd (ds_pending_buf s2) (ds_pending s1) l)) (ds_pending_buf_size s1)).
  assert (DW : DRELh hb w1 w2).
  { pose proof (write_relh hb s1 s2 l (ds_pending_buf_size s1) DR Hpo G2 ltac:(lia) ltac:(lia)) as W.
    rewrite Ep in W. exact W. }
  assert (GW : GHR w1) by (apply GHR_write; [exact G | exact Hpo | lia | lia]).
  pose proof (hcrc_update_relh gzh hb w1 w2 beg DW Hpo ltac:(lia)) as DH.
  destruct (hcrc_update_fields gzh w1 beg) as (_ & _ & H1sz & H1st & H1gz & _ & H1sf).
  destruct (hcrc_update_fields gzh w2 beg) as (_ & _ & _ & _ & H2gz & _).
  rewrite H1gz, H2gz.
  change (ds_gzindex w1) with (ds_gzindex s1). change (ds_gzindex w2) with (ds_gzindex s2). rewrite Gz.
  set (g1 := set_gzindex (hcrc_update gzh w1 beg) (ds_gzindex s1 + c)).
  set (g2 := set_gzindex (hcrc_update gzh w2 beg) (ds_gzindex s1 + c)).
  assert (DG : DRELh hb g1 g2) by (apply set_gzindex_relh; exact DH).
  assert (GG : GHR g1) by (apply GHR_set_gzindex, GHR_hcrc_update; exact GW).
  pose proof GG as (GG1 & GG2 & GG3 & GG4 & GG5 & GG6 & GG7 & GG8).
  pose proof (flush_pending_relh hb g1 g2 DG GG1 ltac:(lia) GG6 GG7) as DF.
  destruct (flush_pending_ghr g1 GG) as (GF & Fsz & Fst & _ & _ & Fsf).
  split; [exact DF |]. split; [rewrite !flush_pending_gzindex; reflexivity |].
  split; [exact GF |]. split; [rewrite Fst; exact H1st |]. split; [rewrite Fsf; exact H1sf |].
  rewrite Fsz. exact H1sz.
Qed.

(** the loop: the twins take the same trips; a loop that ends leaves room for the rest of the field. Fuel: a trip
    from a full buffer copies nothing, every other trip at least one byte (the buffer holds 16 or more) *)
Lemma extra_loop_rel : forall f gzh hb s1 s2 beg lft,
  DRELh hb s1 s2 -> ds_gzindex s2 = ds_gzindex s1 -> GHR s1 -> ds_pending_out s1 = 0 ->
  0 <= beg <= ds_pending s1 -> 0 <= lft < 2 ^ 32 ->
  lft + 2 <= Z.of_nat f \/ (ds_pending s1 < ds_pending_buf_size s1 /\ lft + 1 <= Z.of_nat f) ->
  match extra_loop f gzh s1 beg lft, extra_loop f gzh s2 beg lft with
  | inl (t1, b1, l1), inl (t2, b2, l2) =>
      b2 = b1 /\ l2 = l1 /\ DRELh hb t1 t2 /\ ds_gzindex t2 = ds_gzindex t1 /\ GHR t1 /\ ds_pending_out t1 = 0
      /\ 0 <= b1 <= ds_pending t1 /\ 0 <= l1 < 2 ^ 32 /\ ds_pending t1 + l1 <= ds_pending_buf_size t1
      /\ ds_status t1 = ds_status s1 /\ SF6 t1 = SF6 s1
  | inr t1, inr t2 =>
      DRELh hb t1 t2 /\ ds_gzindex t2 = ds_gzindex t1 /\ GHR t1 /\ ds_status t1 = ds_status s1 /\ SF6 t1 = SF6 s1
  | _, _ => False
  end.
Proof.
  induction f as [|f IH]; intros gzh hb s1 s2 beg lft DR Gz G Hpo Hbeg Hlft Hf.
  - exfalso. cbn [Z.of_nat] in Hf. lia.
  - pose proof (DRELh_eq2 _ _ _ DR) as (_ & _ & Ep & _ & _ & _ & _ & Epbs & _).
    pose proof G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
    rewrite !extra_loop_S. rewrite Ep, Epbs.
    destruct (Z.ltb_spec (ds_pending_buf_size s1) (ds_pending s1 + lft)) as [Lt | Ge].
    2: { clear IH Hf. abstract (refine (conj eq_refl (conj eq_refl (conj DR (conj Gz (conj G (conj Hpo _))))));
         repeat split; first [reflexivity | lia]). }
    rewrite (wrap32_id (ds_pending_buf_size s1 - ds_pending s1)) by lia.
    set (c := ds_pending_buf_size s1 - ds_pending s1).
    (* the next trip's fuel, in a small context: every lia that sees the disjunction Hf splits on it *)
    assert (Hf' : 1 <= c -> lft - c + 1 <= Z.of_nat f) by (clear - Hf G2 G3; subst c; rewrite Nat2Z.inj_succ in Hf; lia).
    assert (Hf0 : c = 0 -> lft + 1 <= Z.of_nat f) by (clear - Hf G2 G3; subst c; rewrite Nat2Z.inj_succ in Hf; lia).
    clear Hf.
    destruct (xtrip_rel gzh hb s1 s2 beg c DR Gz G Hpo Hbeg eq_refl) as (DT & Tgz & GT & Tst & Tsf & Tsz).
    set (t1 := xtrip gzh s1 beg c) in *. set (t2 := xtrip gzh s2 beg c) in *. clearbody t1 t2.
    pose proof (DRELh_eq2 _ _ _ DT) as (_ & _ & Etp & _).
    pose proof GT as (T1 & T2 & T3 & T4 & T5 & T6 & T7 & T8).
    rewrite Etp.
    destruct (Z.eqb_spec (ds_pending t1) 0) as [P0 | P0]; cbn [negb].
    + rewrite (wrap32_id (lft - c)) by lia.
      assert (Hfn : lft - c + 2 <= Z.of_nat f \/ (ds_pending t1 < ds_pending_buf_size t1 /\ lft - c + 1 <= Z.of_nat f)).
      { right. split; [lia |]. destruct (Z.eq_dec c 0) as [C0 | C0]; [rewrite C0; specialize (Hf0 C0); lia | apply Hf'; lia]. }
      specialize (IH gzh hb t1 t2 0 (lft - c) DT Tgz GT (T8 P0) ltac:(lia) ltac:(lia) Hfn).
      destruct (extra_loop f gzh t1 0 (lft - c)) as [[[u1 b1] l1] | u1];
        destruct (extra_loop f gzh t2 0 (lft - c)) as [[[u2 b2] l2] | u2]; try contradiction.
      * destruct IH as (Eb & El & DU & Ugz & GU & Upo & Ub & Ul & Ur & Ust & Usf).
        refine (conj Eb (conj El (conj DU (conj Ugz (conj GU (conj Upo (conj Ub (conj Ul (conj Ur (conj _ _))))))))));
          [rewrite Ust; exact Tst | rewrite Usf; exact Tsf].
      * destruct IH as (DU & Ugz & GU & Ust & Usf).
        refine (conj DU (conj Ugz (conj GU (conj _ _)))); [rewrite Ust; exact Tst | rewrite Usf; exact Tsf].
    + abstract (split; [apply set_last_flush_relh; exact DT |]; split; [exact Tgz |];
      split; [apply GHR_set_last_flush; exact GT |]; split; [exact Tst |]; rewrite SF6_set_last_flush; exact Tsf).
Qed.
(* the two [abstract]s: without them this Qed took 9 s (the kernel's conversions on the unreduced two-way match of the
   statement); with them it is instant *)

(* ===================================================================== *)
(** ** NAME_STATE / COMMENT_STATE's string loop *)
(* ===================================================================== *)

Lemma GHR_put_byte : forall s c, GHR s -> ds_pending_out s = 0 -> ds_pending s + 1 <= ds_pending_buf_size s ->
  GHR (put_byte s c).
Proof.
  intros s c G Hpo Hr. pose proof G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  unfold GHR, put_byte. dsc. rewrite arr_len_set. repeat split; lia.
Qed.

(** the head of one trip: flush a full buffer first ([true]: it did not drain, return) *)
Definition str_pre (gzh : gz_header) (s : deflate_state) (beg : Z) : deflate_state * Z * bool :=
  if ds_pending s =? ds_pending_buf_size s then
    if negb (ds_pending (flush_pending (hcrc_update gzh s beg)) =? 0)
    then (set_last_flush (flush_pending (hcrc_update gzh s beg)) (-1), beg, true)
    else (flush_pending (hcrc_update gzh s beg), 0, false)
  else (s, beg, false).

Lemma str_loop_S : forall f gzh str s beg, str_loop (S f) gzh str s beg =
  match str_pre gzh s beg with
  | (s1, beg1, stop) =>
    if stop then inr s1
    else if buf_get str (ds_gzindex s1) =? 0
         then inl (put_byte (set_gzindex s1 (ds_gzindex s1 + 1)) (buf_get str (ds_gzindex s1)), beg1)
         else str_loop f gzh str (put_byte (set_gzindex s1 (ds_gzindex s1 + 1)) (buf_get str (ds_gzindex s1))) beg1
  end.
Proof. intros. unfold str_pre. reflexivity. Qed.

Lemma str_pre_rel : forall gzh hb s1 s2 beg, DRELh hb s1 s2 -> ds_gzindex s2 = ds_gzindex s1 -> GHR s1 ->
  ds_pending_out s1 = 0 -> 0 <= beg <= ds_pending s1 ->
  snd (fst (str_pre gzh s2 beg)) = snd (fst (str_pre gzh s1 beg)) /\ snd (str_pre gzh s2 beg) = snd (str_pre gzh s1 beg)
  /\ DRELh hb (fst (fst (str_pre gzh s1 beg))) (fst (fst (str_pre gzh s2 beg)))
  /\ ds_gzindex (fst (fst (str_pre gzh s2 beg))) = ds_gzindex (fst (fst (str_pre gzh s1 beg)))
  /\ GHR (fst (fst (str_pre gzh s1 beg))) /\ ds_status (fst (fst (str_pre gzh s1 beg))) = ds_status s1
  /\ SF6 (fst (fst (str_pre gzh s1 beg))) = SF6 s1 /\ ds_gzindex (fst (fst (str_pre gzh s1 beg))) = ds_gzindex s1
  /\ ds_pending_buf_size (fst (fst (str_pre gzh s1 beg))) = ds_pending_buf_size s1
  /\ (snd (str_pre gzh s1 beg) = false ->
      ds_pending_out (fst (fst (str_pre gzh s1 beg))) = 0
      /\ ds_pending (fst (fst (str_pre gzh s1 beg))) < ds_pending_buf_size (fst (fst (str_pre gzh s1 beg)))
      /\ 0 <= snd (fst (str_pre gzh s1 beg)) <= ds_pending (fst (fst (str_pre gzh s1 beg)))).
Proof.
  intros gzh hb s1 s2 beg DR Gz G Hpo Hbeg.
  pose proof (DRELh_eq2 _ _ _ DR) as (_ & _ & Ep & _ & _ & _ & _ & Epbs & _).
  pose proof G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  unfold str_pre. rewrite Ep, Epbs.
  destruct (Z.eqb_spec (ds_pending s1) (ds_pending_buf_size s1)) as [Full | NFull].
  - pose proof (hcrc_update_relh gzh hb s1 s2 beg DR Hpo ltac:(lia)) as DH.
    pose proof (GHR_hcrc_update gzh s1 beg G) as GH.
    destruct (hcrc_update_fields gzh s1 beg) as (_ & _ & H1sz & H1st & H1gz & _ & H1sf).
    destruct (hcrc_update_fields gzh s2 beg) as (_ & _ & _ & _ & H2gz & _).
    set (h1 := hcrc_update gzh s1 beg) in *. set (h2 := hcrc_update gzh s2 beg) in *.
    pose proof GH as (GH1 & GH2 & GH3 & GH4 & GH5 & GH6 & GH7 & GH8).
    pose proof (flush_pending_relh hb h1 h2 DH GH1 ltac:(lia) GH6 GH7) as DF.
    destruct (flush_pending_ghr h1 GH) as (GF & Fsz & Fst & Fgz & _ & Fsf).
    assert (Fgz2 : ds_gzindex (flush_pending h2) = ds_gzindex (flush_pending h1))
      by (rewrite !flush_pending_gzindex, H1gz, H2gz; exact Gz).
    pose proof (DRELh_eq2 _ _ _ DF) as (_ & _ & Efp & _).
    rewrite Efp.
    pose proof GF as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
    destruct (Z.eqb_spec (ds_pending (flush_pending h1)) 0) as [P0 | P0]; cbn [negb fst snd].
    + refine (conj eq_refl (conj eq_refl (conj DF (conj Fgz2 (conj GF _))))).
      split; [exact (eq_trans Fst H1st) |]. split; [exact (eq_trans Fsf H1sf) |].
      split; [exact (eq_trans Fgz H1gz) |]. split; [exact (eq_trans Fsz H1sz) |].
      intros _. split; [exact (F8 P0) |]. lia.
    + refine (conj eq_refl (conj eq_refl (conj (set_last_flush_relh _ _ _ _ DF) (conj Fgz2
               (conj (GHR_set_last_flush _ _ GF) _))))).
      split; [exact (eq_trans Fst H1st) |].
      split; [exact (eq_trans (SF6_set_last_flush _ _) (eq_trans Fsf H1sf)) |].
      split; [exact (eq_trans Fgz H1gz) |]. split; [exact (eq_trans Fsz H1sz) |].
      intros E; discriminate E.
  - cbn [fst snd]. refine (conj eq_refl (conj eq_refl (conj DR (conj Gz (conj G _))))).
    split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
    intros _. split; [exact Hpo |]. lia.
Qed.

(** the loop: the twins read the same bytes (the same gzindex) and take the same trips *)
Lemma str_loop_rel : forall f gzh str hb s1 s2 beg,
  DRELh hb s1 s2 -> ds_gzindex s2 = ds_gzindex s1 -> GHR s1 -> ds_pending_out s1 = 0 -> 0 <= beg <= ds_pending s1 ->
  match str_loop f gzh str s1 beg, str_loop f gzh str s2 beg with
  | inl (t1, b1), inl (t2, b2) =>
      b2 = b1 /\ DRELh hb t1 t2 /\ ds_gzindex t2 = ds_gzindex t1 /\ GHR t1 /\ ds_pending_out t1 = 0
      /\ 0 <= b1 <= ds_pending t1 /\ ds_status t1 = ds_status s1 /\ SF6 t1 = SF6 s1
  | inr t1, inr t2 =>
      DRELh hb t1 t2 /\ ds_gzindex t2 = ds_gzindex t1 /\ GHR t1 /\ ds_status t1 = ds_status s1 /\ SF6 t1 = SF6 s1
  | _, _ => False
  end.
Proof.
  induction f as [|f IH]; intros gzh str hb s1 s2 beg DR Gz G Hpo Hbeg.
  - cbn [str_loop]. abstract (exact (conj eq_refl (conj DR (conj Gz (conj G (conj Hpo (conj Hbeg (conj eq_refl eq_refl)))))))).
  - rewrite !str_loop_S.
    pose proof (str_pre_rel gzh hb s1 s2 beg DR Gz G Hpo Hbeg) as SP.
    destruct (str_pre gzh s1 beg) as [[a1 b1] c1]. destruct (str_pre gzh s2 beg) as [[a2 b2] c2]. cbn [fst snd] in SP.
    destruct SP as (Eb & Ec & DA & Agz & GA & Ast & Asf & _ & Asz & Hc). subst b2 c2.
    destruct c1.
    + abstract (exact (conj DA (conj Agz (conj GA (conj Ast Asf))))).
    + destruct (Hc eq_refl) as (Apo & Ap & Ab). clear Hc.
      pose proof GA as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8).
      rewrite Agz.
      set (v := buf_get str (ds_gzindex a1)).
      assert (DN : DRELh hb (put_byte (set_gzindex a1 (ds_gzindex a1 + 1)) v) (put_byte (set_gzindex a2 (ds_gzindex a1 + 1)) v)).
      { apply put_byte_relh; [apply set_gzindex_relh; exact DA | exact Apo | exact A2 | dsc; lia]. }
      assert (GN : GHR (put_byte (set_gzindex a1 (ds_gzindex a1 + 1)) v)).
      { apply GHR_put_byte; [apply GHR_set_gzindex; exact GA | exact Apo | dsc; lia]. }
      set (n1 := put_byte (set_gzindex a1 (ds_gzindex a1 + 1)) v) in *.
      set (n2 := put_byte (set_gzindex a2 (ds_gzindex a1 + 1)) v) in *.
      assert (Ngz : ds_gzindex n2 = ds_gzindex n1) by reflexivity.
      assert (Npo : ds_pending_out n1 = 0) by exact Apo.
      assert (Np : ds_pending n1 = ds_pending a1 + 1) by reflexivity.
      assert (Nst : ds_status n1 = ds_status s1) by exact Ast.
      assert (Nsf : SF6 n1 = SF6 s1) by exact Asf.
      clearbody n1 n2.
      destruct (Z.eqb_spec v 0) as [V0 | V0].
      * abstract (refine (conj eq_refl (conj DN (conj Ngz (conj GN (conj Npo (conj _ (conj Nst Nsf))))))); lia).
      * specialize (IH gzh str hb n1 n2 b1 DN Ngz GN Npo ltac:(lia)).
        destruct (str_loop f gzh str n1 b1) as [[u1 e1] | u1];
          destruct (str_loop f gzh str n2 b1) as [[u2 e2] | u2]; try contradiction.
        -- destruct IH as (Ee & DU & Ugz & GU & Upo & Ue & Ust & Usf).
           abstract (refine (conj Ee (conj DU (conj Ugz (conj GU (conj Upo (conj Ue (conj _ _)))))));
             [rewrite Ust; exact Nst | rewrite Usf; exact Nsf]).
        -- destruct IH as (DU & Ugz & GU & Ust & Usf).
           abstract (refine (conj DU (conj Ugz (conj GU (conj _ _)))); [rewrite Ust; exact Nst | rewrite Usf; exact Nsf]).
Qed.

(* ===================================================================== *)
(** ** The header states *)
(* ===================================================================== *)

Lemma RQg_none : forall hb s1 s2, DRELh hb s1 s2 -> GZE s1 s2 -> GHR s1 -> ds_pending_out s1 = 0 ->
  RQg hb s1 (s1, None) (s2, None).
Proof. intros hb s1 s2 DR GE G Hpo. exact (conj eq_refl (conj DR (conj GE (conj G (conj eq_refl (fun _ => Hpo)))))). Qed.

Lemma RQg_sf6 : forall hb s0 t r1 r2, RQg hb t r1 r2 -> SF6 t = SF6 s0 -> RQg hb s0 r1 r2.
Proof. intros hb s0 t r1 r2 (E & D & GE & G & S & P) H. exact (conj E (conj D (conj GE (conj G (conj (eq_trans S H) P))))). Qed.

(** a status that does not read gzindex *)
Lemma GZE_other : forall s1 s2, ds_status s1 <> EXTRA_STATE -> ds_status s1 <> NAME_STATE -> ds_status s1 <> COMMENT_STATE ->
  GZE s1 s2.
Proof. intros s1 s2 H1 H2 H3 [E | [E | E]]; contradiction. Qed.

Lemma puts_fields : forall l s,
  ds_bi_valid (puts s l) = ds_bi_valid s /\ ds_pending_buf_size (puts s l) = ds_pending_buf_size s
  /\ ds_status (puts s l) = ds_status s /\ ds_gzindex (puts s l) = ds_gzindex s /\ ds_last_flush (puts s l) = ds_last_flush s.
Proof.
  induction l as [|c l IH]; intros s; [repeat split; reflexivity |]. cbn [puts].
  destruct (IH (put_byte s c)) as (B & Z & St & Gz & Lf). repeat split; [exact B | exact Z | exact St | exact Gz | exact Lf].
Qed.

(** the GZIP_STATE bytes from the header record (deflate.c 980-1001) *)
Definition gzg_bytes (gzh : gz_header) (s : deflate_state) : list Z :=
  [31; 139; 8;
   (if negb (gzh_text gzh =? 0) then 1 else 0) + (if negb (gzh_hcrc gzh =? 0) then 2 else 0)
     + (match gzh_extra gzh with Some _ => 4 | None => 0 end) + (match gzh_name gzh with Some _ => 8 | None => 0 end)
     + (match gzh_comment gzh with Some _ => 16 | None => 0 end);
   Z.land (gzh_time gzh) 255; Z.land (Z.shiftr (gzh_time gzh) 8) 255; Z.land (Z.shiftr (gzh_time gzh) 16) 255;
   Z.land (Z.shiftr (gzh_time gzh) 24) 255; gz_xfl s; Z.land (gzh_os gzh) 255]
  ++ match gzh_extra gzh with
     | Some _ => [Z.land (gzh_extra_len gzh) 255; Z.land (Z.shiftr (gzh_extra_len gzh) 8) 255]
     | None => []
     end.

Definition hcrc0 (gzh : gz_header) (s : deflate_state) : deflate_state :=
  if negb (gzh_hcrc gzh =? 0) then crc_pending s 0 else s.

Lemma gzip_header_g_eq : forall gzh s, ds_gzhead s <> 0 ->
  deflate_gzip_header_g gzh s =
    (set_status (set_gzindex (hcrc0 gzh (puts (set_strm s (cset_adler (ds_strm s) crc32_init)) (gzg_bytes gzh s))) 0)
       EXTRA_STATE, None).
Proof.
  intros gzh s H. unfold deflate_gzip_header_g. destruct (Z.eqb_spec (ds_gzhead s) 0) as [E | _]; [contradiction |].
  unfold hcrc0, gzg_bytes. destruct (gzh_extra gzh); reflexivity.
Qed.

Lemma zlength_gzg_bytes : forall gzh s, zlength (gzg_bytes gzh s) <= 12.
Proof. intros gzh s. unfold gzg_bytes, zlength. destruct (gzh_extra gzh); cbn [length app]; lia. Qed.

(** GZIP_STATE without a header record: efl's gzip_s3_spec, then a flush *)
Lemma gzip_header_null_rel : forall hb s1 s2, DRELh hb s1 s2 -> GHR s1 -> ds_pending_out s1 = 0 -> ds_pending s1 = 0 ->
  RQg hb s1 (deflate_gzip_header s1) (deflate_gzip_header s2).
Proof.
  intros hb s1 s2 DR G Hpo Hp. pose proof G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  - rewrite !deflate_gzip_header_spec.
    destruct (gzip_s3_rel hb s1 s2 DR Hp Hpo ltac:(lia)) as (D3 & P3 & PO3 & L3 & A3 & S3).
    (* rewrite with these, never [change] then rewrite: that order made this Qed run past 10 minutes in the kernel *)
    assert (Z1 : ds_pending_buf_size (gzip_s3_spec s1) = ds_pending_buf_size s1) by reflexivity.
    assert (Z2 : ds_bi_valid (gzip_s3_spec s1) = ds_bi_valid s1) by reflexivity.
    assert (G3' : GHR (gzip_s3_spec s1)) by (unfold GHR; rewrite Z1, Z2, P3, PO3, L3, A3; lia).
    assert (St3 : ds_status (gzip_s3_spec s1) = BUSY_STATE) by reflexivity.
    set (g1 := gzip_s3_spec s1) in *. set (g2 := gzip_s3_spec s2) in *. clearbody g1 g2.
    pose proof G3' as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8).
    pose proof (flush_pending_relh hb g1 g2 D3 H1 ltac:(lia) H6 H7) as DF.
    destruct (flush_pending_ghr g1 G3') as (GF & Fsz & Fst & _ & _ & Fsf).
    pose proof (DRELh_eq2 _ _ _ DF) as (_ & _ & Efp & _).
    assert (GE : forall t1 t2, ds_status t1 = BUSY_STATE -> GZE t1 t2)
      by (intros t1 t2 E; apply GZE_other; rewrite E; discriminate).
    cbv zeta. rewrite Efp.
    destruct (Z.eqb_spec (ds_pending (flush_pending g1)) 0) as [P0 | P0]; cbn [negb].
    + abstract (refine (conj eq_refl (conj DF (conj (GE _ _ (eq_trans Fst St3)) (conj GF (conj (eq_trans Fsf S3) _)))));
      intros _; exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 GF)))))) P0)).
    + abstract (refine (conj eq_refl (conj (set_last_flush_relh _ _ _ _ DF) (conj (GE _ _ (eq_trans Fst St3))
               (conj (GHR_set_last_flush _ _ GF) (conj (eq_trans (SF6_set_last_flush _ _) (eq_trans Fsf S3)) _)))));
      intros E; discriminate E).
Qed.

(** GZIP_STATE with a header record *)
Lemma gzip_header_rec_rel : forall gzh hb s1 s2, DRELh hb s1 s2 -> GHR s1 -> ds_pending_out s1 = 0 -> ds_pending s1 = 0 ->
  ds_gzhead s1 <> 0 -> RQg hb s1 (deflate_gzip_header_g gzh s1) (deflate_gzip_header_g gzh s2).
Proof.
  intros gzh hb s1 s2 DR G Hpo Hp H0. pose proof G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  pose proof (DRELh_gzhead _ _ _ DR) as Egh. pose proof (DRELh_strm _ _ _ DR) as Est.
  - rewrite !gzip_header_g_eq by (try rewrite Egh; exact H0).
    assert (EB : gzg_bytes gzh s2 = gzg_bytes gzh s1)
      by (unfold gzg_bytes, gz_xfl; rewrite (DRELh_level _ _ _ DR), (DRELh_strategy _ _ _ DR); reflexivity).
    rewrite EB, Est. pose proof (zlength_gzg_bytes gzh s1) as HL.
    assert (0 <= zlength (gzg_bytes gzh s1)) by (unfold zlength; lia).
    set (L := gzg_bytes gzh s1) in *. clearbody L.
    pose proof (set_strm_relh hb s1 s2 (cset_adler (ds_strm s1) crc32_init) DR) as D1.
    assert (RL : ds_pending (set_strm s1 (cset_adler (ds_strm s1) crc32_init)) + zlength L
                 <= arr_len (ds_pending_buf (set_strm s1 (cset_adler (ds_strm s1) crc32_init)))) by (dsc; lia).
    destruct (puts_rel L hb _ _ D1 (conj Hpo G2) RL) as (DP & POp & Pp & HFp).
    destruct (puts_fields L (set_strm s1 (cset_adler (ds_strm s1) crc32_init))) as (Bp & Zp & Stp & _ & _).
    set (u1 := puts (set_strm s1 (cset_adler (ds_strm s1) crc32_init)) L) in *.
    set (u2 := puts (set_strm s2 (cset_adler (ds_strm s1) crc32_init)) L) in *. clearbody u1 u2.
    assert (Usf : SF6 u1 = SF6 s1) by exact (f_equal snd HFp).
    unfold HF in HFp. dsc in HFp. dsc in Pp. dsc in Bp. dsc in Zp. injection HFp as Upo Ulen Ust _ _ _ _ _ _.
    destruct POp as (POu & _).
    assert (GU : GHR u1).
    { unfold GHR. rewrite Bp, Zp, Ulen, Ust, POu, Pp. cbn [cs_avail_out cset_adler]. lia. }
    assert (DH : DRELh hb (hcrc0 gzh u1) (hcrc0 gzh u2)).
    { unfold hcrc0. destruct (negb (gzh_hcrc gzh =? 0)); [apply crc_pending_relh; [exact DP | exact POu | lia] | exact DP]. }
    assert (GH : GHR (hcrc0 gzh u1)) by (unfold hcrc0, crc_pending; destruct (negb (gzh_hcrc gzh =? 0)); exact GU).
    assert (SH : SF6 (hcrc0 gzh u1) = SF6 u1) by (unfold hcrc0, crc_pending; destruct (negb (gzh_hcrc gzh =? 0)); reflexivity).
    assert (PH : ds_pending_out (hcrc0 gzh u1) = 0) by (unfold hcrc0, crc_pending; destruct (negb (gzh_hcrc gzh =? 0)); exact POu).
    abstract (refine (conj eq_refl (conj (set_status_relh _ _ _ _ (set_gzindex_relh _ _ _ _ _ DH)) (conj (fun _ => eq_refl)
             (conj (GHR_set_status _ _ (GHR_set_gzindex _ _ GH)) (conj _ (fun _ => PH))))));
    exact (eq_trans SH Usf)).
Qed.

(** GZIP_STATE (deflate_core_g reaches it with an empty buffer: dinv's di_init) *)
Lemma gzip_header_g_rel : forall gzh hb s1 s2, DRELh hb s1 s2 -> GHR s1 -> ds_pending_out s1 = 0 -> ds_pending s1 = 0 ->
  RQg hb s1 (deflate_gzip_header_g gzh s1) (deflate_gzip_header_g gzh s2).
Proof.
  intros gzh hb s1 s2 DR G Hpo Hp. pose proof (DRELh_gzhead _ _ _ DR) as Egh.
  destruct (Z.eq_dec (ds_gzhead s1) 0) as [H0 | H0]; [| exact (gzip_header_rec_rel gzh hb s1 s2 DR G Hpo Hp H0)].
  rewrite !deflate_gzip_header_g_null by (try rewrite Egh; exact H0).
  exact (gzip_header_null_rel hb s1 s2 DR G Hpo Hp).
Qed.

(** EXTRA_STATE *)
Lemma extra_state_rel : forall gzh hb s1 s2, DRELh hb s1 s2 -> GZE s1 s2 -> GHR s1 -> ds_pending_out s1 = 0 ->
  RQg hb s1 (deflate_extra_state gzh s1) (deflate_extra_state gzh s2).
Proof.
  intros gzh hb s1 s2 DR GE G Hpo. pose proof G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  pose proof (DRELh_eq2 _ _ _ DR) as (Es & _ & Ep & _ & _ & _ & _ & Epbs & _).
  unfold deflate_extra_state. rewrite Es.
  destruct (Z.eqb_spec (ds_status s1) EXTRA_STATE) as [EX | NEX]; cbn [negb]; [| exact (RQg_none hb s1 s2 DR GE G Hpo)].
  assert (Gz : ds_gzindex s2 = ds_gzindex s1) by (apply GE; left; exact EX).
  destruct (gzh_extra gzh) as [ex |] eqn:EXT.
  2: { refine (conj eq_refl (conj (set_status_relh _ _ _ _ DR) (conj (fun _ => Gz) (conj (GHR_set_status _ _ G)
               (conj (SF6_set_status _ _) (fun _ => Hpo)))))). }
  rewrite Gz, Ep.
  set (lft := wrap32 (Z.land (gzh_extra_len gzh) 65535 - ds_gzindex s1)).
  pose proof (wrap32_range (Z.land (gzh_extra_len gzh) 65535 - ds_gzindex s1)) as Hlft. fold lft in Hlft.
  pose proof (extra_loop_rel (S (S (Z.to_nat lft))) gzh hb s1 s2 (ds_pending s1) lft DR Gz G Hpo ltac:(lia) Hlft
                ltac:(left; rewrite !Nat2Z.inj_succ, Z2Nat.id by lia; lia)) as XL.
  destruct (extra_loop (S (S (Z.to_nat lft))) gzh s1 (ds_pending s1) lft) as [[[t1 b1] l1] | t1];
    destruct (extra_loop (S (S (Z.to_nat lft))) gzh s2 (ds_pending s1) lft) as [[[t2 b2] l2] | t2]; try contradiction.
  - destruct XL as (Eb & El & DT & Tgz & GT & Tpo & Tb & Tl & Tr & Tst & Tsf). subst b2 l2.
    pose proof GT as (T1 & T2 & T3 & T4 & T5 & T6 & T7 & T8).
    pose proof (DRELh_eq2 _ _ _ DT) as (_ & _ & Etp & _).
    unfold copy_extra. rewrite EXT, Tgz, Etp. dsc. rewrite ?Etp.
    set (l := buf_take ex (ds_gzindex t1) l1).
    assert (Hl : zlength l = l1) by (apply zlength_buf_take; lia).
    assert (DW : DRELh hb (set_pending (set_pending_buf t1 (arr_upd (ds_pending_buf t1) (ds_pending t1) l)) (ds_pending t1 + l1))
                          (set_pending (set_pending_buf t2 (arr_upd (ds_pending_buf t2) (ds_pending t1) l)) (ds_pending t1 + l1))).
    { pose proof (write_relh hb t1 t2 l (ds_pending t1 + l1) DT Tpo T2 ltac:(lia) ltac:(lia)) as W. rewrite Etp in W. exact W. }
    assert (GW : GHR (set_pending (set_pending_buf t1 (arr_upd (ds_pending_buf t1) (ds_pending t1) l)) (ds_pending t1 + l1)))
      by (apply GHR_write; [exact GT | exact Tpo | lia | lia]).
    set (w1 := set_pending (set_pending_buf t1 (arr_upd (ds_pending_buf t1) (ds_pending t1) l)) (ds_pending t1 + l1)) in *.
    set (w2 := set_pending (set_pending_buf t2 (arr_upd (ds_pending_buf t2) (ds_pending t1) l)) (ds_pending t1 + l1)) in *.
    assert (Wpo : ds_pending_out w1 = 0) by exact Tpo.
    assert (Wst : ds_status w1 = ds_status s1) by exact Tst.
    assert (Wsf : SF6 w1 = SF6 s1) by exact Tsf.
    assert (Wp : ds_pending w1 = ds_pending t1 + l1) by reflexivity.
    clearbody w1 w2.
    pose proof (hcrc_update_relh gzh hb w1 w2 b1 DW Wpo ltac:(lia)) as DH.
    pose proof (GHR_hcrc_update gzh w1 b1 GW) as GH.
    destruct (hcrc_update_fields gzh w1 b1) as (_ & Hpo1 & _ & Hst & _ & _ & Hsf).
    refine (conj eq_refl (conj (set_status_relh _ _ _ _ (set_gzindex_relh _ _ _ _ _ DH)) (conj (fun _ => eq_refl)
             (conj (GHR_set_status _ _ (GHR_set_gzindex _ _ GH)) (conj _ (fun _ => eq_trans Hpo1 Wpo)))))).
    exact (eq_trans Hsf Wsf).
  - destruct XL as (DT & Tgz & GT & Tst & Tsf).
    refine (conj eq_refl (conj DT (conj (fun _ => Tgz) (conj GT (conj Tsf _))))). intros E; discriminate E.
Qed.

Lemma GZE_hcrc : forall t1 t2, ds_status t1 = HCRC_STATE -> GZE t1 t2.
Proof. intros t1 t2 E. apply GZE_other; rewrite E; discriminate. Qed.
Lemma GZE_busy : forall t1 t2, ds_status t1 = BUSY_STATE -> GZE t1 t2.
Proof. intros t1 t2 E. apply GZE_other; rewrite E; discriminate. Qed.

(** NAME_STATE *)
Lemma name_state_rel : forall gzh hb s1 s2, DRELh hb s1 s2 -> GZE s1 s2 -> GHR s1 -> ds_pending_out s1 = 0 ->
  RQg hb s1 (deflate_name_state gzh s1) (deflate_name_state gzh s2).
Proof.
  intros gzh hb s1 s2 DR GE G Hpo. pose proof G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  pose proof (DRELh_eq2 _ _ _ DR) as (Es & _ & Ep & _).
  unfold deflate_name_state. rewrite Es.
  destruct (Z.eqb_spec (ds_status s1) NAME_STATE) as [NM | NNM]; cbn [negb]; [| exact (RQg_none hb s1 s2 DR GE G Hpo)].
  assert (Gz : ds_gzindex s2 = ds_gzindex s1) by (apply GE; right; left; exact NM).
  destruct (gzh_name gzh) as [nm |].
  2: { refine (conj eq_refl (conj (set_status_relh _ _ _ _ DR) (conj (fun _ => Gz) (conj (GHR_set_status _ _ G)
               (conj (SF6_set_status _ _) (fun _ => Hpo)))))). }
  rewrite Ep.
  pose proof (str_loop_rel (S (length (gz_str (Some nm)))) gzh (gz_str (Some nm)) hb s1 s2 (ds_pending s1) DR Gz G Hpo
                ltac:(lia)) as SL.
  destruct (str_loop (S (length (gz_str (Some nm)))) gzh (gz_str (Some nm)) s1 (ds_pending s1)) as [[t1 b1] | t1];
    destruct (str_loop (S (length (gz_str (Some nm)))) gzh (gz_str (Some nm)) s2 (ds_pending s1)) as [[t2 b2] | t2];
    try contradiction.
  - destruct SL as (Eb & DT & Tgz & GT & Tpo & Tb & Tst & Tsf). subst b2.
    pose proof (hcrc_update_relh gzh hb t1 t2 b1 DT Tpo ltac:(lia)) as DH.
    pose proof (GHR_hcrc_update gzh t1 b1 GT) as GH.
    destruct (hcrc_update_fields gzh t1 b1) as (_ & Hpo1 & _ & _ & _ & _ & Hsf).
    exact (conj eq_refl (conj (set_status_relh _ _ _ _ (set_gzindex_relh _ _ _ _ _ DH)) (conj (fun _ => eq_refl)
             (conj (GHR_set_status _ _ (GHR_set_gzindex _ _ GH)) (conj (eq_trans Hsf Tsf) (fun _ => eq_trans Hpo1 Tpo)))))).
  - destruct SL as (DT & Tgz & GT & Tst & Tsf).
    refine (conj eq_refl (conj DT (conj (fun _ => Tgz) (conj GT (conj Tsf _))))). intros E; discriminate E.
Qed.

(** COMMENT_STATE *)
Lemma comment_state_rel : forall gzh hb s1 s2, DRELh hb s1 s2 -> GZE s1 s2 -> GHR s1 -> ds_pending_out s1 = 0 ->
  RQg hb s1 (deflate_comment_state gzh s1) (deflate_comment_state gzh s2).
Proof.
  intros gzh hb s1 s2 DR GE G Hpo. pose proof G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  pose proof (DRELh_eq2 _ _ _ DR) as (Es & _ & Ep & _).
  unfold deflate_comment_state. rewrite Es.
  destruct (Z.eqb_spec (ds_status s1) COMMENT_STATE) as [CM | NCM]; cbn [negb]; [| exact (RQg_none hb s1 s2 DR GE G Hpo)].
  assert (Gz : ds_gzindex s2 = ds_gzindex s1) by (apply GE; right; right; exact CM).
  destruct (gzh_comment gzh) as [cm |].
  2: { exact (conj eq_refl (conj (set_status_relh _ _ _ _ DR)
               (conj (GZE_hcrc (set_status s1 HCRC_STATE) (set_status s2 HCRC_STATE) eq_refl) (conj (GHR_set_status _ _ G)
               (conj (SF6_set_status _ _) (fun _ => Hpo)))))). }
  rewrite Ep.
  pose proof (str_loop_rel (S (length (gz_str (Some cm)))) gzh (gz_str (Some cm)) hb s1 s2 (ds_pending s1) DR Gz G Hpo
                ltac:(lia)) as SL.
  destruct (str_loop (S (length (gz_str (Some cm)))) gzh (gz_str (Some cm)) s1 (ds_pending s1)) as [[t1 b1] | t1];
    destruct (str_loop (S (length (gz_str (Some cm)))) gzh (gz_str (Some cm)) s2 (ds_pending s1)) as [[t2 b2] | t2];
    try contradiction.
  - destruct SL as (Eb & DT & Tgz & GT & Tpo & Tb & Tst & Tsf). subst b2.
    pose proof (hcrc_update_relh gzh hb t1 t2 b1 DT Tpo ltac:(lia)) as DH.
    pose proof (GHR_hcrc_update gzh t1 b1 GT) as GH.
    destruct (hcrc_update_fields gzh t1 b1) as (_ & Hpo1 & _ & _ & _ & _ & Hsf).
    exact (conj eq_refl (conj (set_status_relh _ _ _ _ DH)
             (conj (GZE_hcrc (set_status (hcrc_update gzh t1 b1) HCRC_STATE) (set_status (hcrc_update gzh t2 b1) HCRC_STATE) eq_refl)
             (conj (GHR_set_status _ _ GH) (conj (eq_trans Hsf Tsf) (fun _ => eq_trans Hpo1 Tpo)))))).
  - destruct SL as (DT & Tgz & GT & Tst & Tsf).
    refine (conj eq_refl (conj DT (conj (fun _ => Tgz) (conj GT (conj Tsf _))))). intros E; discriminate E.
Qed.

(** HCRC_STATE, in three steps: room for the two CRC bytes, the bytes, then BUSY and a flush that must drain *)
Definition hcrc_room (s : deflate_state) : deflate_state * option Z :=
  if ds_pending_buf_size s <? ds_pending s + 2 then
    if negb (ds_pending (flush_pending s) =? 0) then need_room (flush_pending s) else (flush_pending s, None)
  else (s, None).
Definition hcrc_put (s : deflate_state) : deflate_state :=
  set_strm (put_byte (put_byte s (Z.land (cs_adler (ds_strm s)) 255)) (Z.land (Z.shiftr (cs_adler (ds_strm s)) 8) 255))
           (cset_adler (ds_strm s) crc32_init).
Definition hcrc_ph1 (gzh : gz_header) (s : deflate_state) : deflate_state * option Z :=
  if negb (gzh_hcrc gzh =? 0) then
    match hcrc_room s with (s3, Some rc) => (s3, Some rc) | (s3, None) => (hcrc_put s3, None) end
  else (s, None).
Definition hcrc_ph2 (s : deflate_state) : deflate_state * option Z :=
  if negb (ds_pending (flush_pending (set_status s BUSY_STATE)) =? 0)
  then need_room (flush_pending (set_status s BUSY_STATE))
  else (flush_pending (set_status s BUSY_STATE), None).

Lemma hcrc_state_other : forall gzh s, ds_status s <> HCRC_STATE -> deflate_hcrc_state gzh s = (s, None).
Proof.
  intros gzh s H. unfold deflate_hcrc_state. destruct (Z.eqb_spec (ds_status s) HCRC_STATE); [contradiction | reflexivity].
Qed.

Lemma hcrc_state_eq : forall gzh s, ds_status s = HCRC_STATE ->
  deflate_hcrc_state gzh s = match hcrc_ph1 gzh s with (s2, Some rc) => (s2, Some rc) | (s2, None) => hcrc_ph2 s2 end.
Proof.
  intros gzh s H. unfold deflate_hcrc_state. destruct (Z.eqb_spec (ds_status s) HCRC_STATE) as [_ | N]; [| contradiction].
  cbn [negb]. unfold hcrc_ph1, hcrc_room, hcrc_put, hcrc_ph2.
  destruct (negb (gzh_hcrc gzh =? 0)); [| reflexivity].
  destruct (ds_pending_buf_size s <? ds_pending s + 2); [destruct (negb (ds_pending (flush_pending s) =? 0)) |]; reflexivity.
Qed.

Lemma hcrc_room_rel : forall hb s1 s2, DRELh hb s1 s2 -> GHR s1 -> ds_pending_out s1 = 0 ->
  snd (hcrc_room s2) = snd (hcrc_room s1) /\ DRELh hb (fst (hcrc_room s1)) (fst (hcrc_room s2))
  /\ GHR (fst (hcrc_room s1)) /\ ds_status (fst (hcrc_room s1)) = ds_status s1 /\ SF6 (fst (hcrc_room s1)) = SF6 s1
  /\ (snd (hcrc_room s1) = None ->
      ds_pending_out (fst (hcrc_room s1)) = 0 /\ ds_pending (fst (hcrc_room s1)) + 2 <= ds_pending_buf_size (fst (hcrc_room s1))).
Proof.
  intros hb s1 s2 DR G Hpo. pose proof G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  pose proof (DRELh_eq2 _ _ _ DR) as (_ & _ & Ep & _ & _ & _ & _ & Epbs & _).
  unfold hcrc_room. rewrite Ep, Epbs.
  destruct (Z.ltb_spec (ds_pending_buf_size s1) (ds_pending s1 + 2)) as [Lt | Ge].
  - pose proof (flush_pending_relh hb s1 s2 DR G1 ltac:(lia) G6 G7) as DF.
    destruct (flush_pending_ghr s1 G) as (GF & Fsz & Fst & _ & _ & Fsf).
    pose proof (DRELh_eq2 _ _ _ DF) as (_ & _ & Efp & _). rewrite Efp.
    pose proof GF as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
    destruct (Z.eqb_spec (ds_pending (flush_pending s1)) 0) as [P0 | P0]; cbn [negb fst snd]; unfold need_room; cbn [fst snd].
    + refine (conj eq_refl (conj DF (conj GF (conj Fst (conj Fsf _))))). intros _. split; [exact (F8 P0) | lia].
    + refine (conj eq_refl (conj (set_last_flush_relh _ _ _ _ DF) (conj (GHR_set_last_flush _ _ GF)
               (conj Fst (conj (eq_trans (SF6_set_last_flush _ _) Fsf) _))))). intros E; discriminate E.
  - cbn [fst snd]. refine (conj eq_refl (conj DR (conj G (conj eq_refl (conj eq_refl _))))). intros _. split; [exact Hpo | lia].
Qed.

Lemma hcrc_put_rel : forall hb s1 s2, DRELh hb s1 s2 -> GHR s1 -> ds_pending_out s1 = 0 ->
  ds_pending s1 + 2 <= ds_pending_buf_size s1 ->
  DRELh hb (hcrc_put s1) (hcrc_put s2) /\ GHR (hcrc_put s1) /\ ds_status (hcrc_put s1) = ds_status s1
  /\ SF6 (hcrc_put s1) = SF6 s1 /\ ds_pending_out (hcrc_put s1) = 0.
Proof.
  intros hb s1 s2 DR G Hpo Hr. pose proof G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  pose proof (DRELh_strm _ _ _ DR) as Est.
  unfold hcrc_put. rewrite Est.
  set (a := cs_adler (ds_strm s1)).
  assert (D1 : DRELh hb (put_byte s1 (Z.land a 255)) (put_byte s2 (Z.land a 255)))
    by (apply put_byte_relh; [exact DR | exact Hpo | exact G2 | lia]).
  assert (G1' : GHR (put_byte s1 (Z.land a 255))) by (apply GHR_put_byte; [exact G | exact Hpo | lia]).
  assert (D2 : DRELh hb (put_byte (put_byte s1 (Z.land a 255)) (Z.land (Z.shiftr a 8) 255))
                        (put_byte (put_byte s2 (Z.land a 255)) (Z.land (Z.shiftr a 8) 255))).
  { apply put_byte_relh; [exact D1 | exact Hpo | unfold put_byte; dsc; lia | unfold put_byte; dsc; rewrite arr_len_set; lia]. }
  assert (G2' : GHR (put_byte (put_byte s1 (Z.land a 255)) (Z.land (Z.shiftr a 8) 255)))
    by (apply GHR_put_byte; [exact G1' | exact Hpo | unfold put_byte; dsc; lia]).
  split; [apply set_strm_relh; exact D2 |].
  (* through GHR_set_strm, not [exact G2']: that conversion took 74 s, its Qed 72 s *)
  split; [apply GHR_set_strm; [exact G2' | reflexivity] |]. split; [reflexivity |]. split; [reflexivity | exact Hpo].
Qed.

Lemma hcrc_ph2_rel : forall hb s1 s2, DRELh hb s1 s2 -> GHR s1 ->
  RQg hb s1 (hcrc_ph2 s1) (hcrc_ph2 s2).
Proof.
  intros hb s1 s2 DR G. unfold hcrc_ph2.
  pose proof (set_status_relh hb s1 s2 BUSY_STATE DR) as D1.
  pose proof (GHR_set_status s1 BUSY_STATE G) as G1.
  assert (Bst : ds_status (set_status s1 BUSY_STATE) = BUSY_STATE) by reflexivity.
  pose proof (SF6_set_status s1 BUSY_STATE) as Bsf.
  set (b1 := set_status s1 BUSY_STATE) in *. set (b2 := set_status s2 BUSY_STATE) in *. clearbody b1 b2.
  pose proof G1 as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8).
  pose proof (flush_pending_relh hb _ _ D1 H1 ltac:(lia) H6 H7) as DF.
  destruct (flush_pending_ghr _ G1) as (GF & Fsz & Fst & _ & _ & Fsf).
  pose proof (DRELh_eq2 _ _ _ DF) as (_ & _ & Efp & _). rewrite Efp.
  pose proof GF as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  assert (GEb : forall t2, GZE (flush_pending b1) t2) by (intros t2; apply GZE_busy; rewrite Fst; exact Bst).
  destruct (Z.eqb_spec (ds_pending (flush_pending b1)) 0) as [P0 | P0]; cbn [negb]; unfold need_room.
  - exact (conj eq_refl (conj DF (conj (GEb _) (conj GF (conj (eq_trans Fsf Bsf) (fun _ => F8 P0)))))).
  - refine (conj eq_refl (conj (set_last_flush_relh _ _ _ _ DF) (conj (GEb _) (conj (GHR_set_last_flush _ _ GF)
             (conj (eq_trans (SF6_set_last_flush _ _) (eq_trans Fsf Bsf)) _))))). intros E; discriminate E.
Qed.

(** HCRC_STATE *)
Lemma hcrc_state_rel : forall gzh hb s1 s2, DRELh hb s1 s2 -> GZE s1 s2 -> GHR s1 -> ds_pending_out s1 = 0 ->
  RQg hb s1 (deflate_hcrc_state gzh s1) (deflate_hcrc_state gzh s2).
Proof.
  intros gzh hb s1 s2 DR GE G Hpo.
  pose proof (DRELh_eq2 _ _ _ DR) as (Es & _).
  destruct (Z.eq_dec (ds_status s1) HCRC_STATE) as [HC | NHC].
  2: { rewrite !hcrc_state_other by (try rewrite Es; exact NHC). exact (RQg_none hb s1 s2 DR GE G Hpo). }
  rewrite !hcrc_state_eq by (try rewrite Es; exact HC).
  unfold hcrc_ph1. destruct (negb (gzh_hcrc gzh =? 0)).
  2: { apply (RQg_sf6 hb s1 s1); [apply hcrc_ph2_rel; assumption | reflexivity]. }
  destruct (hcrc_room_rel hb s1 s2 DR G Hpo) as (Er & DR1 & GR & Rst & Rsf & Rn).
  destruct (hcrc_room s1) as [r1 [rc1 |]]; destruct (hcrc_room s2) as [r2 [rc2 |]]; cbn [fst snd] in *; try discriminate.
  - injection Er as ->. refine (conj eq_refl (conj DR1 (conj (GZE_hcrc _ _ (eq_trans Rst HC)) (conj GR (conj Rsf _))))).
    intros E; discriminate E.
  - destruct (Rn eq_refl) as (Rpo & Rr).
    destruct (hcrc_put_rel hb r1 r2 DR1 GR Rpo Rr) as (DP & GP & Pst & Psf & Ppo).
    apply (RQg_sf6 hb s1 (hcrc_put r1)); [apply hcrc_ph2_rel; assumption | exact (eq_trans Psf Rsf)].
Qed.

(* ===================================================================== *)
(** ** The header states of one call *)
(* ===================================================================== *)

(** deflate_core_g's header states after the zlib header: the tail of        's f3g_spec *)
Definition hdr_g (gzh : gz_header) (s : deflate_state) : deflate_state * option Z :=
  let '(s, r) := if Z.eqb (ds_status s) GZIP_STATE then deflate_gzip_header_g gzh s else (s, None) in
  match r with Some rc => (s, Some rc) | None =>
  let '(s, r) := deflate_extra_state gzh s in
  match r with Some rc => (s, Some rc) | None =>
  let '(s, r) := deflate_name_state gzh s in
  match r with Some rc => (s, Some rc) | None =>
  let '(s, r) := deflate_comment_state gzh s in
  match r with Some rc => (s, Some rc) | None =>
  deflate_hcrc_state gzh s
  end end end end.

(** one step of the chain: a step that returns ends it, one that goes on hands the next step its premises *)
Lemma RQg_bind : forall hb s0 (X : deflate_state -> deflate_state * option Z)
                   (K : deflate_state -> deflate_state * option Z) s1 s2,
  RQg hb s0 (X s1) (X s2) ->
  (forall t1 t2, DRELh hb t1 t2 -> GZE t1 t2 -> GHR t1 -> ds_pending_out t1 = 0 -> SF6 t1 = SF6 s0 ->
     RQg hb s0 (K t1) (K t2)) ->
  RQg hb s0 (match X s1 with (s, Some rc) => (s, Some rc) | (s, None) => K s end)
            (match X s2 with (s, Some rc) => (s, Some rc) | (s, None) => K s end).
Proof.
  intros hb s0 X K s1 s2 R KR.
  destruct (X s1) as [a1 [rc1 |]]; destruct (X s2) as [a2 [rc2 |]];
    destruct R as (Er & DA & GA & HA & SA & PA); cbn [fst snd] in *; try discriminate.
  - injection Er as ->. exact (conj eq_refl (conj DA (conj GA (conj HA (conj SA PA))))).
  - exact (KR a1 a2 DA GA HA (PA eq_refl) SA).
Qed.

Lemma hdr_g_eq : forall gzh s, hdr_g gzh s =
  match (if Z.eqb (ds_status s) GZIP_STATE then deflate_gzip_header_g gzh s else (s, None)) with
  | (s, Some rc) => (s, Some rc)
  | (s, None) =>
    match deflate_extra_state gzh s with
    | (s, Some rc) => (s, Some rc)
    | (s, None) =>
      match deflate_name_state gzh s with
      | (s, Some rc) => (s, Some rc)
      | (s, None) =>
        match deflate_comment_state gzh s with
        | (s, Some rc) => (s, Some rc)
        | (s, None) => deflate_hcrc_state gzh s
        end
      end
    end
  end.
Proof.
  intros gzh s. unfold hdr_g.
  destruct (if Z.eqb (ds_status s) GZIP_STATE then deflate_gzip_header_g gzh s else (s, None)) as [a [rc |]]; [reflexivity |].
  destruct (deflate_extra_state gzh a) as [b [rc |]]; [reflexivity |].
  destruct (deflate_name_state gzh b) as [c [rc |]]; [reflexivity |].
  destruct (deflate_comment_state gzh c) as [d [rc |]]; reflexivity.
Qed.

(** S6.1: the gzip header states of one deflate call keep the twins related. Premises on the first twin: [GHR], an
    empty-from-the-front buffer, and at GZIP_STATE no pending bytes (dinv's di_init); the twins agree on gzindex where
    it is read *)
Theorem hdr_g_rel : forall gzh hb s1 s2, DRELh hb s1 s2 -> GZE s1 s2 -> GHR s1 -> ds_pending_out s1 = 0 ->
  (ds_status s1 = GZIP_STATE -> ds_pending s1 = 0) ->
  RQg hb s1 (hdr_g gzh s1) (hdr_g gzh s2).
Proof.
  intros gzh hb s1 s2 DR GE G Hpo HG.
  pose proof (DRELh_eq2 _ _ _ DR) as (Es & _).
  rewrite !hdr_g_eq. rewrite Es.
  refine (RQg_bind hb s1 (fun s => if Z.eqb (ds_status s1) GZIP_STATE then deflate_gzip_header_g gzh s else (s, None))
            _ s1 s2 _ _).
  - destruct (Z.eqb_spec (ds_status s1) GZIP_STATE) as [GZ | NGZ].
    + exact (gzip_header_g_rel gzh hb s1 s2 DR G Hpo (HG GZ)).
    + exact (RQg_none hb s1 s2 DR GE G Hpo).
  - intros t1 t2 DT GT HT PT ST.
    refine (RQg_bind hb s1 (deflate_extra_state gzh) _ t1 t2 _ _).
    { apply (RQg_sf6 hb s1 t1); [apply extra_state_rel; assumption | exact ST]. }
    intros u1 u2 DU GU HU PU SU.
    refine (RQg_bind hb s1 (deflate_name_state gzh) _ u1 u2 _ _).
    { apply (RQg_sf6 hb s1 u1); [apply name_state_rel; assumption | exact SU]. }
    intros v1 v2 DV GV HV PV SV.
    refine (RQg_bind hb s1 (deflate_comment_state gzh) _ v1 v2 _ _).
    { apply (RQg_sf6 hb s1 v1); [apply comment_state_rel; assumption | exact SV]. }
    intros w1 w2 DW GW HW PW SW.
    apply (RQg_sf6 hb s1 w1); [apply hcrc_state_rel; assumption | exact SW].
Qed.

(** the same in efl's terms (DREL, HWL, RQo), with the facts the next call needs *)
Corollary hdr_g_RQo : forall gzh s1 s2, DREL s1 s2 -> HWL s1 -> GZE s1 s2 -> GHR s1 -> ds_pending_out s1 = 0 ->
  (ds_status s1 = GZIP_STATE -> ds_pending s1 = 0) ->
  RQo (hdr_g gzh s1) (hdr_g gzh s2) /\ GZE (fst (hdr_g gzh s1)) (fst (hdr_g gzh s2)) /\ GHR (fst (hdr_g gzh s1))
  /\ (snd (hdr_g gzh s1) = None -> ds_pending_out (fst (hdr_g gzh s1)) = 0).
Proof.
  intros gzh s1 s2 DR HW GE G Hpo HG.
  destruct (hdr_g_rel gzh 0 s1 s2 DR GE G Hpo HG) as (E & D & GE' & G' & S & P).
  exact (conj (conj E (conj D (HWL_by _ _ HW S))) (conj GE' (conj G' P))).
Qed.
