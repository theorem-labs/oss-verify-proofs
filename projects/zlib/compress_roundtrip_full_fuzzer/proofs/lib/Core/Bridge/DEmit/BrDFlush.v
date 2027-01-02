(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.DEmit.BrDFlush — [flush_pending] (pair D10) lifted from [fp_rel] to the whole [dst_rel].

    [BrFlush.br_flush_pending] relates the bit writer and the output side of
    the stream.  The callers in group D (the block flushes, the zlib header
    and trailer, the stored-block path) need the whole deflate relation
    afterwards, so this file adds the frame: [flush_pending] changes only
    [pending_buf], [pending], [pending_out], [bi_buf], [bi_valid] and the
    stream's output fields on S5's side ([flush_pending_shape]), and only
    the bit writer and the stream's output fields on RT's.

    The lifting is stated for an empty symbol buffer ([sym_next = 0]): every
    group D caller flushes between blocks or around the header/trailer,
    where no symbol is live (with live symbols the queue would also have to
    stay below the symbol area, which [sym_rel] tracks). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees
  ubsan_halts.Z.DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields Core.Bridge.BrFlush.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(* ------------------------------------------------------------------------- *)
(* 1.  S5's frame                                                            *)
(* ------------------------------------------------------------------------- *)

(** [s] with the six fields [flush_pending] writes taken from [x]. *)
Definition bw6 (s x : ubsan_halts.Z.DeflateState.deflate_state) : ubsan_halts.Z.DeflateState.deflate_state :=
  ubsan_halts.Z.DeflateState.set_strm
    (ubsan_halts.Z.DeflateState.set_pending_out
       (ubsan_halts.Z.DeflateState.set_pending
          (ubsan_halts.Z.DeflateState.set_bi_valid (ubsan_halts.Z.DeflateState.set_bi_buf
            (ubsan_halts.Z.DeflateState.set_pending_buf s (ubsan_halts.Z.DeflateState.ds_pending_buf x))
            (ubsan_halts.Z.DeflateState.ds_bi_buf x))
                           (ubsan_halts.Z.DeflateState.ds_bi_valid x))
          (ubsan_halts.Z.DeflateState.ds_pending x))
       (ubsan_halts.Z.DeflateState.ds_pending_out x))
    (ubsan_halts.Z.DeflateState.ds_strm x).

(** The fields of an updated state by [cbn]; [autorewrite] with the lemmas of [S5Fields] goes through the whole goal
    once for each lemma. *)
Ltac drain_cbn :=
  cbn [ubsan_halts.Z.DeflateState.ds_strm ubsan_halts.Z.DeflateState.ds_pending_out
    ubsan_halts.Z.DeflateState.ds_pending ubsan_halts.Z.DeflateState.ds_bi_valid ubsan_halts.Z.DeflateState.ds_bi_buf
    ubsan_halts.Z.DeflateState.ds_pending_buf ubsan_halts.Z.DeflateState.ds_sym_next
       ubsan_halts.Z.DeflateState.set_strm ubsan_halts.Z.DeflateState.set_pending_out
         ubsan_halts.Z.DeflateState.set_pending ubsan_halts.Z.DeflateState.set_bi_valid
         ubsan_halts.Z.DeflateState.set_bi_buf ubsan_halts.Z.DeflateState.set_pending_buf
       ubsan_halts.Z.DeflateState.cs_emit ubsan_halts.Z.DeflateState.cs_input ubsan_halts.Z.DeflateState.cs_next_in
         ubsan_halts.Z.DeflateState.cs_avail_in ubsan_halts.Z.DeflateState.cs_out_rev
         ubsan_halts.Z.DeflateState.cs_avail_out ubsan_halts.Z.DeflateState.cs_total_in
       ubsan_halts.Z.DeflateState.cs_total_out ubsan_halts.Z.DeflateState.cs_data_type
         ubsan_halts.Z.DeflateState.cs_adler ubsan_halts.Z.DeflateState.cset_out_rev
         ubsan_halts.Z.DeflateState.cset_avail_out ubsan_halts.Z.DeflateState.cset_total_out].

Ltac split_ifs := repeat match goal with |- context [if ?c then _ else _] => destruct c end.

Lemma flush_pending_shape : forall s, ubsan_halts.Z.DeflateLz.flush_pending s = bw6 s
  (ubsan_halts.Z.DeflateLz.flush_pending s).
Proof.
  intros s. unfold ubsan_halts.Z.DeflateLz.flush_pending, ubsan_halts.Z.Trees.tr_flush_bits,
    ubsan_halts.Z.Trees.bi_flush, bw6. cbv zeta.
  split_ifs; first [reflexivity | destruct s; reflexivity].
Qed.

Ltac bw6_fields :=
  unfold bw6;
  cbn [ubsan_halts.Z.DeflateState.ds_status ubsan_halts.Z.DeflateState.ds_pending_buf
    ubsan_halts.Z.DeflateState.ds_pending_buf_size ubsan_halts.Z.DeflateState.ds_pending_out
    ubsan_halts.Z.DeflateState.ds_pending ubsan_halts.Z.DeflateState.ds_wrap
       ubsan_halts.Z.DeflateState.ds_gzhead ubsan_halts.Z.DeflateState.ds_gzindex ubsan_halts.Z.DeflateState.ds_method
         ubsan_halts.Z.DeflateState.ds_last_flush ubsan_halts.Z.DeflateState.ds_w_size
         ubsan_halts.Z.DeflateState.ds_w_bits ubsan_halts.Z.DeflateState.ds_w_mask
       ubsan_halts.Z.DeflateState.ds_window ubsan_halts.Z.DeflateState.ds_window_size ubsan_halts.Z.DeflateState.ds_prev
         ubsan_halts.Z.DeflateState.ds_head ubsan_halts.Z.DeflateState.ds_ins_h ubsan_halts.Z.DeflateState.ds_hash_size
         ubsan_halts.Z.DeflateState.ds_hash_bits
       ubsan_halts.Z.DeflateState.ds_hash_mask ubsan_halts.Z.DeflateState.ds_hash_shift
         ubsan_halts.Z.DeflateState.ds_block_start ubsan_halts.Z.DeflateState.ds_match_length
         ubsan_halts.Z.DeflateState.ds_prev_match
       ubsan_halts.Z.DeflateState.ds_match_available ubsan_halts.Z.DeflateState.ds_strstart
         ubsan_halts.Z.DeflateState.ds_match_start ubsan_halts.Z.DeflateState.ds_lookahead
         ubsan_halts.Z.DeflateState.ds_prev_length
       ubsan_halts.Z.DeflateState.ds_max_chain_length ubsan_halts.Z.DeflateState.ds_max_lazy_match
         ubsan_halts.Z.DeflateState.ds_level ubsan_halts.Z.DeflateState.ds_strategy
         ubsan_halts.Z.DeflateState.ds_good_match
       ubsan_halts.Z.DeflateState.ds_nice_match ubsan_halts.Z.DeflateState.ds_dyn_ltree_fc
         ubsan_halts.Z.DeflateState.ds_dyn_ltree_dl ubsan_halts.Z.DeflateState.ds_dyn_dtree_fc
         ubsan_halts.Z.DeflateState.ds_dyn_dtree_dl
       ubsan_halts.Z.DeflateState.ds_bl_tree_fc ubsan_halts.Z.DeflateState.ds_bl_tree_dl
         ubsan_halts.Z.DeflateState.ds_l_max_code ubsan_halts.Z.DeflateState.ds_d_max_code
         ubsan_halts.Z.DeflateState.ds_bl_max_code ubsan_halts.Z.DeflateState.ds_bl_count
       ubsan_halts.Z.DeflateState.ds_heap ubsan_halts.Z.DeflateState.ds_heap_len ubsan_halts.Z.DeflateState.ds_heap_max
         ubsan_halts.Z.DeflateState.ds_depth ubsan_halts.Z.DeflateState.ds_lit_bufsize
         ubsan_halts.Z.DeflateState.ds_sym_next ubsan_halts.Z.DeflateState.ds_sym_end
       ubsan_halts.Z.DeflateState.ds_opt_len ubsan_halts.Z.DeflateState.ds_static_len
         ubsan_halts.Z.DeflateState.ds_matches ubsan_halts.Z.DeflateState.ds_insert ubsan_halts.Z.DeflateState.ds_bi_buf
         ubsan_halts.Z.DeflateState.ds_bi_valid
       ubsan_halts.Z.DeflateState.ds_high_water ubsan_halts.Z.DeflateState.ds_self_blk
         ubsan_halts.Z.DeflateState.ds_window_blk ubsan_halts.Z.DeflateState.ds_prev_blk
         ubsan_halts.Z.DeflateState.ds_head_blk ubsan_halts.Z.DeflateState.ds_pending_buf_blk
       ubsan_halts.Z.DeflateState.ds_strm ubsan_halts.Z.DeflateState.set_strm ubsan_halts.Z.DeflateState.set_pending_out
         ubsan_halts.Z.DeflateState.set_pending ubsan_halts.Z.DeflateState.set_bi_valid
         ubsan_halts.Z.DeflateState.set_bi_buf
       ubsan_halts.Z.DeflateState.set_pending_buf].

Lemma bi_flush_len_strm : forall s,
  arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf (ubsan_halts.Z.Trees.bi_flush s)) = arr_len
    (ubsan_halts.Z.DeflateState.ds_pending_buf s)
  /\ ubsan_halts.Z.DeflateState.ds_strm (ubsan_halts.Z.Trees.bi_flush s) = ubsan_halts.Z.DeflateState.ds_strm s.
Proof.
  intros s. unfold ubsan_halts.Z.Trees.bi_flush, ubsan_halts.Z.Trees.put_short, ubsan_halts.Z.DeflateState.put_byte. cbv
    zeta.
  split_ifs; bw6_fields; rewrite ?arr_len_set; split; reflexivity.
Qed.

Ltac fp_split s :=
  unfold ubsan_halts.Z.DeflateLz.flush_pending, ubsan_halts.Z.Trees.tr_flush_bits; cbv zeta;
  destruct (bi_flush_len_strm s) as [L1 S1]; revert L1 S1;
  generalize (ubsan_halts.Z.Trees.bi_flush s) as s1; intros s1 L1 S1;
  split_ifs;
  drain_cbn.

Lemma flush_pending_pb_len : forall s,
  arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf (ubsan_halts.Z.DeflateLz.flush_pending s)) = arr_len
    (ubsan_halts.Z.DeflateState.ds_pending_buf s).
Proof. intros s. fp_split s; exact L1. Qed.

Lemma flush_pending_strm_in : forall s,
  let st := ubsan_halts.Z.DeflateState.ds_strm (ubsan_halts.Z.DeflateLz.flush_pending s) in let st0 :=
    ubsan_halts.Z.DeflateState.ds_strm s in
  ubsan_halts.Z.DeflateState.cs_input st = ubsan_halts.Z.DeflateState.cs_input st0 /\
    ubsan_halts.Z.DeflateState.cs_next_in st = ubsan_halts.Z.DeflateState.cs_next_in st0
  /\ ubsan_halts.Z.DeflateState.cs_avail_in st = ubsan_halts.Z.DeflateState.cs_avail_in st0 /\
    ubsan_halts.Z.DeflateState.cs_total_in st = ubsan_halts.Z.DeflateState.cs_total_in st0
  /\ ubsan_halts.Z.DeflateState.cs_adler st = ubsan_halts.Z.DeflateState.cs_adler st0 /\
    ubsan_halts.Z.DeflateState.cs_data_type st = ubsan_halts.Z.DeflateState.cs_data_type st0.
Proof.
  intros s. cbv zeta. fp_split s; rewrite S1; repeat split; reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  RT's frame                                                            *)
(* ------------------------------------------------------------------------- *)

Lemma rt_flush_pending_frame : forall t,
  let t' := RtDeflate14.flush_pending t in
  RtDeflate14.d_cfg t' = RtDeflate14.d_cfg t /\ RtDeflate14.d_status t' = RtDeflate14.d_status t /\
    RtDeflate14.d_lastflush t' = RtDeflate14.d_lastflush t
  /\ RtDeflate14.d_wrap t' = RtDeflate14.d_wrap t /\ RtDeflate14.d_ls t' = RtDeflate14.d_ls t
  /\ RtDeflate14.zs_in (RtDeflate14.d_strm t') = RtDeflate14.zs_in (RtDeflate14.d_strm t) /\ RtDeflate14.zs_done
    (RtDeflate14.d_strm t') = RtDeflate14.zs_done (RtDeflate14.d_strm t)
  /\ RtDeflate14.zs_totalin (RtDeflate14.d_strm t') = RtDeflate14.zs_totalin (RtDeflate14.d_strm t)
  /\ RtDeflate14.zs_adler (RtDeflate14.d_strm t') = RtDeflate14.zs_adler (RtDeflate14.d_strm t)
  /\ RtDeflate14.zs_datatype (RtDeflate14.d_strm t') = RtDeflate14.zs_datatype (RtDeflate14.d_strm t)
  /\ PngModel.Trees.ts_trees (RtDeflate14.d_ts t') = PngModel.Trees.ts_trees (RtDeflate14.d_ts t) /\
    PngModel.Trees.ts_maxcode (RtDeflate14.d_ts t') = PngModel.Trees.ts_maxcode (RtDeflate14.d_ts t)
  /\ PngModel.Trees.ts_blcount (RtDeflate14.d_ts t') = PngModel.Trees.ts_blcount (RtDeflate14.d_ts t) /\
    PngModel.Trees.ts_heap (RtDeflate14.d_ts t') = PngModel.Trees.ts_heap (RtDeflate14.d_ts t)
  /\ PngModel.Trees.ts_heaplen (RtDeflate14.d_ts t') = PngModel.Trees.ts_heaplen (RtDeflate14.d_ts t) /\
    PngModel.Trees.ts_heapmax (RtDeflate14.d_ts t') = PngModel.Trees.ts_heapmax (RtDeflate14.d_ts t)
  /\ PngModel.Trees.ts_depth (RtDeflate14.d_ts t') = PngModel.Trees.ts_depth (RtDeflate14.d_ts t) /\
    PngModel.Trees.ts_symbuf (RtDeflate14.d_ts t') = PngModel.Trees.ts_symbuf (RtDeflate14.d_ts t)
  /\ PngModel.Trees.ts_symnext (RtDeflate14.d_ts t') = PngModel.Trees.ts_symnext (RtDeflate14.d_ts t) /\
    PngModel.Trees.ts_optlen (RtDeflate14.d_ts t') = PngModel.Trees.ts_optlen (RtDeflate14.d_ts t)
  /\ PngModel.Trees.ts_statlen (RtDeflate14.d_ts t') = PngModel.Trees.ts_statlen (RtDeflate14.d_ts t) /\
    PngModel.Trees.ts_matches (RtDeflate14.d_ts t') = PngModel.Trees.ts_matches (RtDeflate14.d_ts t).
Proof.
  intros t. unfold RtDeflate14.flush_pending, PngModel.Trees.tr_flush_bits. cbv zeta. split_ifs; repeat split;
    reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  The lifted pair                                                       *)
(* ------------------------------------------------------------------------- *)

Theorem dst_flush_pending : forall s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> ubsan_halts.Z.DeflateState.ds_sym_next s = 0 -> flush_room s -> fp_ok s ->
  dst_rel (ubsan_halts.Z.DeflateLz.flush_pending s) (RtDeflate14.flush_pending t) pre_out pre_in.
Proof.
  intros s t pre_out pre_in Hrel Hsn Hfr Hok.
  pose proof Hrel as (Hg & Hl & Hb & Hs & Ht & Hm).
  pose proof Hm as Hm'. unfold strm_rel in Hm'. cbv zeta in Hm'.
  destruct Hm' as (_ & _ & _ & _ & _ & _ & Hout & Hav & _ & Htot & _).
  destruct (br_flush_pending s t pre_out (conj Hb (conj Hout (conj Hav Htot))) Hfr Hok)
    as (Hb' & Hout' & Hav' & Htot').
  destruct (rt_flush_pending_frame t) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 &
                                          F15 & F16 & F17 & F18 & F19 & F20 & F21 & F22).
  pose proof (flush_pending_pb_len s) as PL.
  destruct (flush_pending_strm_in s) as (S1 & S2 & S3 & S4 & S5' & S6).
  unfold dst_rel. split; [|split; [|split; [|split; [|split]]]].
  - unfold geom_rel in *. cbv zeta in *. rewrite F1, F2, F3, F4, PL.
    rewrite flush_pending_shape. bw6_fields. exact Hg.
  - unfold lz_rel in *. cbv zeta in *. rewrite F5. rewrite flush_pending_shape. bw6_fields. exact Hl.
  - exact Hb'.
  - destruct Hs as (Hsn0 & Hsr & _ & Hsz & _). unfold sym_rel. cbv zeta.
    rewrite F19, PL. rewrite (flush_pending_shape s). bw6_fields.
    split; [exact Hsn0|]. split; [lia|]. split; [intros i Hi; lia|]. split; [exact Hsz|]. intros; lia.
  - unfold tree_rel in *. cbv zeta in *.
    rewrite F11, F12, F13, F14, F15, F16, F17, F20, F21, F22.
    rewrite flush_pending_shape. bw6_fields. exact Ht.
  - unfold strm_rel in *. cbv zeta in *.
    destruct Hm as (M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8 & M9 & M10 & M11 & M12).
    rewrite S1, S2, S3, S4, S5', S6, F6, F7, F8, F9, F10.
    split; [exact M1|]. split; [exact M2|]. split; [exact M3|]. split; [exact M4|].
    repeat split; assumption.
Qed.

(** After a flush that leaves room in the output, the queue is empty and
    starts at 0 again (S5 resets [pending_out] once [pending] reaches 0). *)
Lemma bi_flush_facts : forall s, 0 <= ubsan_halts.Z.DeflateState.ds_bi_valid s <= 16 ->
  ubsan_halts.Z.DeflateState.ds_pending s <= ubsan_halts.Z.DeflateState.ds_pending (ubsan_halts.Z.Trees.bi_flush s) <=
    ubsan_halts.Z.DeflateState.ds_pending s + 2
  /\ ubsan_halts.Z.DeflateState.ds_pending_out (ubsan_halts.Z.Trees.bi_flush s) =
    ubsan_halts.Z.DeflateState.ds_pending_out s
  /\ ubsan_halts.Z.DeflateState.ds_strm (ubsan_halts.Z.Trees.bi_flush s) = ubsan_halts.Z.DeflateState.ds_strm s
  /\ 0 <= ubsan_halts.Z.DeflateState.ds_bi_valid (ubsan_halts.Z.Trees.bi_flush s) <= 7.
Proof.
  intros s Hbv. unfold ubsan_halts.Z.Trees.bi_flush, ubsan_halts.Z.Trees.put_short, ubsan_halts.Z.DeflateState.put_byte.
    cbv zeta.
  destruct (Z.eqb_spec (ubsan_halts.Z.DeflateState.ds_bi_valid s) 16); [|destruct (Z.leb_spec 8
    (ubsan_halts.Z.DeflateState.ds_bi_valid s))];
    bw6_fields; (split; [lia|]); (split; [reflexivity|]); (split; [reflexivity|]); lia.
Qed.

Lemma flush_pending_drained : forall s,
  ubsan_halts.Z.DeflateState.ds_pending_out s = 0 -> 0 <= ubsan_halts.Z.DeflateState.ds_pending s ->
    ubsan_halts.Z.DeflateState.ds_pending s + 2 < 2 ^ 32 ->
  0 <= ubsan_halts.Z.DeflateState.ds_bi_valid s <= 16 ->
  ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm (ubsan_halts.Z.DeflateLz.flush_pending s))
    <> 0 ->
  ubsan_halts.Z.DeflateState.ds_pending (ubsan_halts.Z.DeflateLz.flush_pending s) = 0 /\
    ubsan_halts.Z.DeflateState.ds_pending_out (ubsan_halts.Z.DeflateLz.flush_pending s) = 0
  /\ 0 <= ubsan_halts.Z.DeflateState.ds_bi_valid (ubsan_halts.Z.DeflateLz.flush_pending s) <= 7.
Proof.
  intros s Hpo Hp Hp32 Hbv. destruct (bi_flush_facts s Hbv) as (P1 & P2 & P3 & P4).
  unfold ubsan_halts.Z.DeflateLz.flush_pending, ubsan_halts.Z.Trees.tr_flush_bits. cbv zeta.
  revert P1 P2 P3 P4. generalize (ubsan_halts.Z.Trees.bi_flush s) as s1. intros s1 P1 P2 P3 P4.
  rewrite (wrap32_id (ubsan_halts.Z.DeflateState.ds_pending s1)) by lia. rewrite P3.
  destruct (Z.ltb_spec (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s))
    (ubsan_halts.Z.DeflateState.ds_pending s1)) as [Hlt|Hge].
  - destruct (Z.eqb_spec (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s)) 0) as [E0|E0].
    + rewrite P3. intros H. exfalso. exact (H E0).
    + split_ifs; drain_cbn;
        intros H; exfalso; apply H; rewrite ?P3; lia.
  - destruct (Z.eqb_spec (ubsan_halts.Z.DeflateState.ds_pending s1) 0) as [E0|E0].
    + intros _. rewrite P2, Hpo. split; [exact E0|]. split; [reflexivity | exact P4].
    + drain_cbn.
      replace (ubsan_halts.Z.DeflateState.ds_pending s1 - ubsan_halts.Z.DeflateState.ds_pending s1) with 0 by lia. cbn
        [Z.eqb].
      drain_cbn. intros _. split; [reflexivity|]. split; [reflexivity|].
      drain_cbn. exact P4.
Qed.

(** [flush_pending] stores only bytes ([bi_flush]'s [put_byte]s are [wrap8]). *)
Lemma bi_flush_pbb : forall s,
  (forall i, 0 <= i < arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf s) -> 0 <= arr_get
    (ubsan_halts.Z.DeflateState.ds_pending_buf s) i < 256) ->
  forall i, 0 <= i < arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf (ubsan_halts.Z.Trees.bi_flush s)) ->
  0 <= arr_get (ubsan_halts.Z.DeflateState.ds_pending_buf (ubsan_halts.Z.Trees.bi_flush s)) i < 256.
Proof.
  intros s H. unfold ubsan_halts.Z.Trees.bi_flush, ubsan_halts.Z.Trees.put_short, ubsan_halts.Z.DeflateState.put_byte.
    cbv zeta.
  split_ifs; bw6_fields; rewrite ?arr_len_set; intros i Hi; rewrite ?arr_get_set;
    repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    first [apply wrap8_range | apply H; exact Hi].
Qed.

Lemma flush_pending_pbb : forall s,
  (forall i, 0 <= i < arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf s) -> 0 <= arr_get
    (ubsan_halts.Z.DeflateState.ds_pending_buf s) i < 256) ->
  forall i, 0 <= i < arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf (ubsan_halts.Z.DeflateLz.flush_pending s)) ->
  0 <= arr_get (ubsan_halts.Z.DeflateState.ds_pending_buf (ubsan_halts.Z.DeflateLz.flush_pending s)) i < 256.
Proof.
  intros s H. pose proof (bi_flush_pbb s H) as Q.
  unfold ubsan_halts.Z.DeflateLz.flush_pending, ubsan_halts.Z.Trees.tr_flush_bits. cbv zeta.
  revert Q. generalize (ubsan_halts.Z.Trees.bi_flush s) as s1. intros s1 Q.
  split_ifs; drain_cbn; exact Q.
Qed.

(** RT moves bytes from the queue to the output without changing
    [total_out + avail_out]. *)
Lemma rt_flush_pending_out : forall t, 0 <= RtDeflate14.zs_availout (RtDeflate14.d_strm t) ->
  0 <= RtDeflate14.zs_availout (RtDeflate14.d_strm (RtDeflate14.flush_pending t))
  /\ RtDeflate14.zs_totalout (RtDeflate14.d_strm (RtDeflate14.flush_pending t)) + RtDeflate14.zs_availout
    (RtDeflate14.d_strm (RtDeflate14.flush_pending t))
     = RtDeflate14.zs_totalout (RtDeflate14.d_strm t) + RtDeflate14.zs_availout (RtDeflate14.d_strm t)
  /\ RtDeflate14.zs_totalout (RtDeflate14.d_strm t) <= RtDeflate14.zs_totalout (RtDeflate14.d_strm
    (RtDeflate14.flush_pending t)).
Proof.
  intros t H. unfold RtDeflate14.flush_pending. cbv zeta.
  set (n := Chunk.zlen (ZBitsOut.bw_out (PngModel.Trees.ts_bw (PngModel.Trees.tr_flush_bits (RtDeflate14.d_ts t))))).
  assert (Hn : 0 <= n) by (subst n; unfold Chunk.zlen; lia). clearbody n.
  destruct (Z.ltb_spec (RtDeflate14.zs_availout (RtDeflate14.d_strm t)) n);
    match goal with |- context [if ?c then _ else _] => destruct c eqn:E end;
    cbn [RtDeflate14.d_strm RtDeflate14.setD_strm RtDeflate14.setD_ts RtDeflate14.setZ_out RtDeflate14.setZ_availout
      RtDeflate14.setZ_totalout
         RtDeflate14.zs_availout RtDeflate14.zs_totalout]; lia.
Qed.
