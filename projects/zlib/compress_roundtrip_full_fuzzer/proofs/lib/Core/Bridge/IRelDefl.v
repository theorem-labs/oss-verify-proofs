(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.IRelDefl — INTERFACE (part C lead): the deflate state relation, S5 vs RT.

    S5 keeps one 66-field [deflate_state] ([Z/DeflateState.v:224]).  RT keeps
    [DSt] = config [DeflGeom] + status/lastflush/wrap + trees [TSt] (with the
    bit writer [BW]) + window/match [LSt] + stream [ZStrm]
    ([Spec/PngModel/Deflate.v:153]).  The relation is one conjunct per
    cluster, so a pair lemma states and re-establishes only the clusters its
    function touches and frames the rest:

      [geom_rel]  configuration, status, wrap, last_flush
      [lz_rel]    window / prev / head and the match scalars
      [bw_rel]    the pending queue and the bit buffer (with [pend_rel], [room])
      [sym_rel]   the symbol buffer (aliased into pending_buf in S5) and the
                  boundary no-overlap fact
      [tree_rel]  the three dynamic trees, heap, depth, bl_count, lengths
      [strm_rel]  the stream: input array vs unread/consumed lists, output
                  vs cumulative output, totals, adler

    [pre_out]/[pre_in] are RT's output/input from EARLIER calls ([] for
    compress_fuzzer's one-call compress): S5 rebuilds its stream record per
    call, RT's is cumulative.

    Every cluster has a boolean checker (for computed        and for
    checking a relation on states the two models reach on test inputs) with
    a soundness lemma.

    Ownership: the part C lead.  Groups import this file and do not edit it;
    an interface change goes through the lead (              ). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState
  ubsan_halts.Z.DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtDeflate14.   (* [fb14] *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(* ------------------------------------------------------------------------- *)
(* 1.  Pending queue and bit buffer (moved here from BrBits)                 *)
(* ------------------------------------------------------------------------- *)

(** RT's pending list is S5's slice [[pending_out, pending_out + pending)],
    which lies inside the array.  As in the C, [pending] is a COUNT from
    [pending_out]; [put_byte] writes at [pending_buf[pending]]. *)
Definition pend_rel (s : ubsan_halts.Z.DeflateState.deflate_state) (out : list Z) : Prop :=
  0 <= ubsan_halts.Z.DeflateState.ds_pending_out s /\ 0 <= ubsan_halts.Z.DeflateState.ds_pending s
  /\ ubsan_halts.Z.DeflateState.ds_pending_out s + ubsan_halts.Z.DeflateState.ds_pending s <= arr_len
    (ubsan_halts.Z.DeflateState.ds_pending_buf s)
  /\ arr_slice (ubsan_halts.Z.DeflateState.ds_pending_buf s) (ubsan_halts.Z.DeflateState.ds_pending_out s)
    (ubsan_halts.Z.DeflateState.ds_pending s) = out.

Definition bw_rel (s : ubsan_halts.Z.DeflateState.deflate_state) (b : ZBitsOut.BW) : Prop :=
  pend_rel s (ZBitsOut.bw_out b)
  /\ ubsan_halts.Z.DeflateState.ds_bi_buf s = ZBitsOut.bw_buf b
  /\ ubsan_halts.Z.DeflateState.ds_bi_valid s = ZBitsOut.bw_valid b.

(** Room to append [k] bytes: the queue starts at 0 (so [pending] is the
    tail) and the array has [k] more slots. *)
Definition room (s : ubsan_halts.Z.DeflateState.deflate_state) (k : Z) : Prop :=
  ubsan_halts.Z.DeflateState.ds_pending_out s = 0 /\ ubsan_halts.Z.DeflateState.ds_pending s + k <= arr_len
    (ubsan_halts.Z.DeflateState.ds_pending_buf s).

(** [bi_flush] needs room only when it emits, i.e. when [bi_valid >= 8]. *)
Definition flush_room (s : ubsan_halts.Z.DeflateState.deflate_state) : Prop :=
  ubsan_halts.Z.DeflateState.ds_bi_valid s < 8 \/ room s 2.

(* ------------------------------------------------------------------------- *)
(* 2.  The clusters                                                          *)
(* ------------------------------------------------------------------------- *)

Definition geom_rel (s : ubsan_halts.Z.DeflateState.deflate_state) (t : RtDeflate14.DSt) : Prop :=
  let g := RtDeflate14.d_cfg t in
  ubsan_halts.Z.DeflateState.ds_level s = Chunk.dg_level g /\ ubsan_halts.Z.DeflateState.ds_strategy s =
    Chunk.dg_strategy g
  /\ ubsan_halts.Z.DeflateState.ds_w_bits s = Chunk.dg_w_bits g /\ ubsan_halts.Z.DeflateState.ds_w_size s =
    Chunk.dg_w_size g
  /\ ubsan_halts.Z.DeflateState.ds_w_mask s = Chunk.dg_w_mask g
  /\ ubsan_halts.Z.DeflateState.ds_hash_bits s = Chunk.dg_hash_bits g /\ ubsan_halts.Z.DeflateState.ds_hash_size s =
    Chunk.dg_hash_size g
  /\ ubsan_halts.Z.DeflateState.ds_hash_mask s = Chunk.dg_hash_mask g /\ ubsan_halts.Z.DeflateState.ds_hash_shift s =
    Chunk.dg_hash_shift g
  /\ ubsan_halts.Z.DeflateState.ds_lit_bufsize s = Chunk.dg_lit_bufsize g
  /\ ubsan_halts.Z.DeflateState.ds_pending_buf_size s = Chunk.dg_pending_buf_size g
  /\ ubsan_halts.Z.DeflateState.ds_sym_end s = Chunk.dg_sym_end g
  /\ ubsan_halts.Z.DeflateState.ds_good_match s = Chunk.dg_good_match g /\ ubsan_halts.Z.DeflateState.ds_max_lazy_match
    s = Chunk.dg_max_lazy_match g
  /\ ubsan_halts.Z.DeflateState.ds_nice_match s = Chunk.dg_nice_match g /\
    ubsan_halts.Z.DeflateState.ds_max_chain_length s = Chunk.dg_max_chain_length g
  /\ ubsan_halts.Z.DeflateState.ds_status s = RtDeflate14.d_status t /\ ubsan_halts.Z.DeflateState.ds_wrap s =
    RtDeflate14.d_wrap t
  /\ ubsan_halts.Z.DeflateState.ds_last_flush s = RtDeflate14.d_lastflush t
  /\ arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf s) = Chunk.dg_pending_buf_size g.

(** [match_start]: S5 stores [wrap32 (ms - wsize)] after a window slide
    where RT lets it go negative, so the two agree mod 2^32 only (risk item;
    a pair that USES match_start must show the live value is in range).
    [prev_match] is copied from [match_start] on every deflate_slow trip, so
    it too agrees mod 2^32 only (pc-match,             a level 4-9 input over
    65274 bytes with no 3-byte repeat slides with match_start = 0, giving RT
    -32768 and S5 4294934528). *)
Definition lz_rel (s : ubsan_halts.Z.DeflateState.deflate_state) (t : RtDeflate14.DSt) : Prop :=
  let l := RtDeflate14.d_ls t in
  arr_len (ubsan_halts.Z.DeflateState.ds_window s) = RtDeflate14.ls_windowsize l
  /\ arr_len (ubsan_halts.Z.DeflateState.ds_prev s) = ubsan_halts.Z.DeflateState.ds_w_size s
  /\ arr_len (ubsan_halts.Z.DeflateState.ds_head s) = ubsan_halts.Z.DeflateState.ds_hash_size s
  /\ arr_rel (ubsan_halts.Z.DeflateState.ds_window s) (RtDeflate14.ls_window l) 0 (RtDeflate14.ls_windowsize l)
  /\ arr_rel (ubsan_halts.Z.DeflateState.ds_prev s) (RtDeflate14.ls_prev l) 0 (ubsan_halts.Z.DeflateState.ds_w_size s)
  /\ arr_rel (ubsan_halts.Z.DeflateState.ds_head s) (RtDeflate14.ls_head l) 0 (ubsan_halts.Z.DeflateState.ds_hash_size
    s)
  /\ ubsan_halts.Z.DeflateState.ds_window_size s = RtDeflate14.ls_windowsize l
  /\ ubsan_halts.Z.DeflateState.ds_ins_h s = RtDeflate14.ls_insh l /\ ubsan_halts.Z.DeflateState.ds_block_start s =
    RtDeflate14.ls_blockstart l
  /\ ubsan_halts.Z.DeflateState.ds_match_length s = RtDeflate14.ls_matchlen l /\
    ubsan_halts.Z.DeflateState.ds_prev_match s = wrap32 (RtDeflate14.ls_prevmatch l)
  /\ ubsan_halts.Z.DeflateState.ds_match_available s = RtDeflate14.ls_matchavail l /\
    ubsan_halts.Z.DeflateState.ds_strstart s = RtDeflate14.ls_strstart l
  /\ ubsan_halts.Z.DeflateState.ds_match_start s = wrap32 (RtDeflate14.ls_matchstart l)
  /\ ubsan_halts.Z.DeflateState.ds_lookahead s = RtDeflate14.ls_lookahead l /\ ubsan_halts.Z.DeflateState.ds_prev_length
    s = RtDeflate14.ls_prevlen l
  /\ ubsan_halts.Z.DeflateState.ds_insert s = RtDeflate14.ls_insert l /\ ubsan_halts.Z.DeflateState.ds_high_water s =
    RtDeflate14.ls_highwater l.

(** The symbols written so far agree, and at a pair boundary the pending
    queue stays below the symbol area while symbols are live (zlib's
    sym_buf overlay argument; inside [compress_block] the risk group owns
    the stronger running invariant). *)
Definition sym_rel (s : ubsan_halts.Z.DeflateState.deflate_state) (t : RtDeflate14.DSt) : Prop :=
  let ts := RtDeflate14.d_ts t in
  ubsan_halts.Z.DeflateState.ds_sym_next s = PngModel.Trees.ts_symnext ts
  /\ 0 <= ubsan_halts.Z.DeflateState.ds_sym_next s <= ubsan_halts.Z.DeflateState.ds_sym_end s
  /\ (forall i, 0 <= i < ubsan_halts.Z.DeflateState.ds_sym_next s -> ubsan_halts.Z.DeflateState.sym_buf_get s i =
    PngModel.Trees.ts_symbuf ts i)
  /\ ubsan_halts.Z.DeflateState.ds_lit_bufsize s + ubsan_halts.Z.DeflateState.ds_sym_end s + 3 <= arr_len
    (ubsan_halts.Z.DeflateState.ds_pending_buf s)
  /\ (0 < ubsan_halts.Z.DeflateState.ds_sym_next s -> ubsan_halts.Z.DeflateState.ds_pending_out s +
    ubsan_halts.Z.DeflateState.ds_pending s <= ubsan_halts.Z.DeflateState.ds_lit_bufsize s).

Definition tree_rel (s : ubsan_halts.Z.DeflateState.deflate_state) (t : RtDeflate14.DSt) : Prop :=
  let ts := RtDeflate14.d_ts t in
  let L := PngModel.Trees.ts_trees ts PngModel.Trees.TK_L in
  let D := PngModel.Trees.ts_trees ts PngModel.Trees.TK_D in
  let B := PngModel.Trees.ts_trees ts PngModel.Trees.TK_BL in
  arr_rel (ubsan_halts.Z.DeflateState.ds_dyn_ltree_fc s) (PngModel.Trees.tr_fc L) 0 ubsan_halts.Z.DeflateState.HEAP_SIZE
  /\ arr_rel (ubsan_halts.Z.DeflateState.ds_dyn_ltree_dl s) (PngModel.Trees.tr_dl L) 0
    ubsan_halts.Z.DeflateState.HEAP_SIZE
  /\ arr_rel (ubsan_halts.Z.DeflateState.ds_dyn_dtree_fc s) (PngModel.Trees.tr_fc D) 0 (2 *
    ubsan_halts.Z.DeflateState.D_CODES + 1)
  /\ arr_rel (ubsan_halts.Z.DeflateState.ds_dyn_dtree_dl s) (PngModel.Trees.tr_dl D) 0 (2 *
    ubsan_halts.Z.DeflateState.D_CODES + 1)
  /\ arr_rel (ubsan_halts.Z.DeflateState.ds_bl_tree_fc s) (PngModel.Trees.tr_fc B) 0 (2 *
    ubsan_halts.Z.DeflateState.BL_CODES + 1)
  /\ arr_rel (ubsan_halts.Z.DeflateState.ds_bl_tree_dl s) (PngModel.Trees.tr_dl B) 0 (2 *
    ubsan_halts.Z.DeflateState.BL_CODES + 1)
  /\ arr_rel (ubsan_halts.Z.DeflateState.ds_bl_count s) (PngModel.Trees.ts_blcount ts) 0
    (ubsan_halts.Z.DeflateState.MAX_BITS + 1)
  /\ arr_rel (ubsan_halts.Z.DeflateState.ds_heap s) (PngModel.Trees.ts_heap ts) 0 ubsan_halts.Z.DeflateState.HEAP_SIZE
  /\ arr_rel (ubsan_halts.Z.DeflateState.ds_depth s) (PngModel.Trees.ts_depth ts) 0 ubsan_halts.Z.DeflateState.HEAP_SIZE
  /\ ubsan_halts.Z.DeflateState.ds_l_max_code s = PngModel.Trees.ts_maxcode ts PngModel.Trees.TK_L
  /\ ubsan_halts.Z.DeflateState.ds_d_max_code s = PngModel.Trees.ts_maxcode ts PngModel.Trees.TK_D
  /\ ubsan_halts.Z.DeflateState.ds_bl_max_code s = PngModel.Trees.ts_maxcode ts PngModel.Trees.TK_BL
  /\ ubsan_halts.Z.DeflateState.ds_heap_len s = PngModel.Trees.ts_heaplen ts /\ ubsan_halts.Z.DeflateState.ds_heap_max s
    = PngModel.Trees.ts_heapmax ts
  /\ ubsan_halts.Z.DeflateState.ds_opt_len s = PngModel.Trees.ts_optlen ts /\ ubsan_halts.Z.DeflateState.ds_static_len s
    = PngModel.Trees.ts_statlen ts
  /\ ubsan_halts.Z.DeflateState.ds_matches s = PngModel.Trees.ts_matches ts.

(** The stream.  Input: S5's call array from [next_in] on is RT's unread
    list, and its consumed prefix is the tail of RT's consumed list; input
    values are bytes (S5's [read_buf] does not mask, RT's does).  Output:
    RT's cumulative output is [pre_out] followed by this call's S5 output. *)
Definition strm_rel (s : ubsan_halts.Z.DeflateState.deflate_state) (t : RtDeflate14.DSt) (pre_out pre_in : list Z) :
  Prop :=
  let st := ubsan_halts.Z.DeflateState.ds_strm s in
  let z := RtDeflate14.d_strm t in
  0 <= ubsan_halts.Z.DeflateState.cs_next_in st /\ 0 <= ubsan_halts.Z.DeflateState.cs_avail_in st
  /\ ubsan_halts.Z.DeflateState.cs_next_in st + ubsan_halts.Z.DeflateState.cs_avail_in st <= arr_len
    (ubsan_halts.Z.DeflateState.cs_input st)
  /\ (forall i, 0 <= i < arr_len (ubsan_halts.Z.DeflateState.cs_input st) -> 0 <= arr_get
    (ubsan_halts.Z.DeflateState.cs_input st) i < 256)
  /\ arr_slice (ubsan_halts.Z.DeflateState.cs_input st) (ubsan_halts.Z.DeflateState.cs_next_in st)
    (ubsan_halts.Z.DeflateState.cs_avail_in st) = RtDeflate14.zs_in z
  /\ RtDeflate14.zs_done z = pre_in ++ arr_slice (ubsan_halts.Z.DeflateState.cs_input st) 0
    (ubsan_halts.Z.DeflateState.cs_next_in st)
  /\ RtDeflate14.zs_out z = pre_out ++ ubsan_halts.Z.DeflateState.cs_output st
  /\ RtDeflate14.zs_availout z = ubsan_halts.Z.DeflateState.cs_avail_out st
  /\ RtDeflate14.zs_totalin z = ubsan_halts.Z.DeflateState.cs_total_in st /\ RtDeflate14.zs_totalout z =
    ubsan_halts.Z.DeflateState.cs_total_out st
  /\ RtDeflate14.zs_adler z = ubsan_halts.Z.DeflateState.cs_adler st /\ RtDeflate14.zs_datatype z =
    ubsan_halts.Z.DeflateState.cs_data_type st.

Definition dst_rel (s : ubsan_halts.Z.DeflateState.deflate_state) (t : RtDeflate14.DSt) (pre_out pre_in : list Z) : Prop
  :=
  geom_rel s t /\ lz_rel s t /\ bw_rel s (PngModel.Trees.ts_bw (RtDeflate14.d_ts t)) /\ sym_rel s t
  /\ tree_rel s t /\ strm_rel s t pre_out pre_in.

(** The two models' block-state results, one shared map (D and M). *)
Definition bs_of (b : ubsan_halts.Z.DeflateLz.block_state) : RtDeflate14.BlockState :=
  match b with
  | ubsan_halts.Z.DeflateLz.need_more => RtDeflate14.NeedMore
  | ubsan_halts.Z.DeflateLz.block_done => RtDeflate14.BlockDone
  | ubsan_halts.Z.DeflateLz.finish_started => RtDeflate14.FinishStarted
  | ubsan_halts.Z.DeflateLz.finish_done => RtDeflate14.FinishDone
  end.

(* ------------------------------------------------------------------------- *)
(* 3.  Checkers and their soundness                                          *)
(* ------------------------------------------------------------------------- *)

Definition zrange_forallb (lo hi : Z) (p : Z -> bool) : bool := zall lo hi p.

Lemma zrange_forallb_sound : forall lo hi p,
  zrange_forallb lo hi p = true -> forall i, lo <= i < hi -> p i = true.
Proof. exact zall_sound. Qed.

Definition pend_relb (s : ubsan_halts.Z.DeflateState.deflate_state) (out : list Z) : bool :=
  (0 <=? ubsan_halts.Z.DeflateState.ds_pending_out s) && (0 <=? ubsan_halts.Z.DeflateState.ds_pending s)
  && (ubsan_halts.Z.DeflateState.ds_pending_out s + ubsan_halts.Z.DeflateState.ds_pending s <=? arr_len
    (ubsan_halts.Z.DeflateState.ds_pending_buf s))
  && zlist_eqb (arr_slice (ubsan_halts.Z.DeflateState.ds_pending_buf s) (ubsan_halts.Z.DeflateState.ds_pending_out s)
    (ubsan_halts.Z.DeflateState.ds_pending s)) out.

Definition bw_relb (s : ubsan_halts.Z.DeflateState.deflate_state) (b : ZBitsOut.BW) : bool :=
  pend_relb s (ZBitsOut.bw_out b) && (ubsan_halts.Z.DeflateState.ds_bi_buf s =? ZBitsOut.bw_buf b)
  && (ubsan_halts.Z.DeflateState.ds_bi_valid s =? ZBitsOut.bw_valid b).

Definition geom_relb (s : ubsan_halts.Z.DeflateState.deflate_state) (t : RtDeflate14.DSt) : bool :=
  let g := RtDeflate14.d_cfg t in
  (ubsan_halts.Z.DeflateState.ds_level s =? Chunk.dg_level g) && (ubsan_halts.Z.DeflateState.ds_strategy s =?
    Chunk.dg_strategy g)
  && (ubsan_halts.Z.DeflateState.ds_w_bits s =? Chunk.dg_w_bits g) && (ubsan_halts.Z.DeflateState.ds_w_size s =?
    Chunk.dg_w_size g)
  && (ubsan_halts.Z.DeflateState.ds_w_mask s =? Chunk.dg_w_mask g)
  && (ubsan_halts.Z.DeflateState.ds_hash_bits s =? Chunk.dg_hash_bits g) && (ubsan_halts.Z.DeflateState.ds_hash_size s
    =? Chunk.dg_hash_size g)
  && (ubsan_halts.Z.DeflateState.ds_hash_mask s =? Chunk.dg_hash_mask g) && (ubsan_halts.Z.DeflateState.ds_hash_shift s
    =? Chunk.dg_hash_shift g)
  && (ubsan_halts.Z.DeflateState.ds_lit_bufsize s =? Chunk.dg_lit_bufsize g)
  && (ubsan_halts.Z.DeflateState.ds_pending_buf_size s =? Chunk.dg_pending_buf_size g)
  && (ubsan_halts.Z.DeflateState.ds_sym_end s =? Chunk.dg_sym_end g)
  && (ubsan_halts.Z.DeflateState.ds_good_match s =? Chunk.dg_good_match g) &&
    (ubsan_halts.Z.DeflateState.ds_max_lazy_match s =? Chunk.dg_max_lazy_match g)
  && (ubsan_halts.Z.DeflateState.ds_nice_match s =? Chunk.dg_nice_match g) &&
    (ubsan_halts.Z.DeflateState.ds_max_chain_length s =? Chunk.dg_max_chain_length g)
  && (ubsan_halts.Z.DeflateState.ds_status s =? RtDeflate14.d_status t) && (ubsan_halts.Z.DeflateState.ds_wrap s =?
    RtDeflate14.d_wrap t)
  && (ubsan_halts.Z.DeflateState.ds_last_flush s =? RtDeflate14.d_lastflush t)
  && (arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf s) =? Chunk.dg_pending_buf_size g).

Definition lz_relb (s : ubsan_halts.Z.DeflateState.deflate_state) (t : RtDeflate14.DSt) : bool :=
  let l := RtDeflate14.d_ls t in
  (arr_len (ubsan_halts.Z.DeflateState.ds_window s) =? RtDeflate14.ls_windowsize l)
  && (arr_len (ubsan_halts.Z.DeflateState.ds_prev s) =? ubsan_halts.Z.DeflateState.ds_w_size s)
  && (arr_len (ubsan_halts.Z.DeflateState.ds_head s) =? ubsan_halts.Z.DeflateState.ds_hash_size s)
  && arr_relb (ubsan_halts.Z.DeflateState.ds_window s) (RtDeflate14.ls_window l) 0 (RtDeflate14.ls_windowsize l)
  && arr_relb (ubsan_halts.Z.DeflateState.ds_prev s) (RtDeflate14.ls_prev l) 0 (ubsan_halts.Z.DeflateState.ds_w_size s)
  && arr_relb (ubsan_halts.Z.DeflateState.ds_head s) (RtDeflate14.ls_head l) 0 (ubsan_halts.Z.DeflateState.ds_hash_size
    s)
  && (ubsan_halts.Z.DeflateState.ds_window_size s =? RtDeflate14.ls_windowsize l)
  && (ubsan_halts.Z.DeflateState.ds_ins_h s =? RtDeflate14.ls_insh l) && (ubsan_halts.Z.DeflateState.ds_block_start s =?
    RtDeflate14.ls_blockstart l)
  && (ubsan_halts.Z.DeflateState.ds_match_length s =? RtDeflate14.ls_matchlen l) &&
    (ubsan_halts.Z.DeflateState.ds_prev_match s =? wrap32 (RtDeflate14.ls_prevmatch l))
  && (ubsan_halts.Z.DeflateState.ds_match_available s =? RtDeflate14.ls_matchavail l) &&
    (ubsan_halts.Z.DeflateState.ds_strstart s =? RtDeflate14.ls_strstart l)
  && (ubsan_halts.Z.DeflateState.ds_match_start s =? wrap32 (RtDeflate14.ls_matchstart l))
  && (ubsan_halts.Z.DeflateState.ds_lookahead s =? RtDeflate14.ls_lookahead l) &&
    (ubsan_halts.Z.DeflateState.ds_prev_length s =? RtDeflate14.ls_prevlen l)
  && (ubsan_halts.Z.DeflateState.ds_insert s =? RtDeflate14.ls_insert l) && (ubsan_halts.Z.DeflateState.ds_high_water s
    =? RtDeflate14.ls_highwater l).

Definition sym_relb (s : ubsan_halts.Z.DeflateState.deflate_state) (t : RtDeflate14.DSt) : bool :=
  let ts := RtDeflate14.d_ts t in
  (ubsan_halts.Z.DeflateState.ds_sym_next s =? PngModel.Trees.ts_symnext ts)
  && (0 <=? ubsan_halts.Z.DeflateState.ds_sym_next s) && (ubsan_halts.Z.DeflateState.ds_sym_next s <=?
    ubsan_halts.Z.DeflateState.ds_sym_end s)
  && zrange_forallb 0 (ubsan_halts.Z.DeflateState.ds_sym_next s) (fun i => ubsan_halts.Z.DeflateState.sym_buf_get s i =?
    PngModel.Trees.ts_symbuf ts i)
  && (ubsan_halts.Z.DeflateState.ds_lit_bufsize s + ubsan_halts.Z.DeflateState.ds_sym_end s + 3 <=? arr_len
    (ubsan_halts.Z.DeflateState.ds_pending_buf s))
  && (negb (0 <? ubsan_halts.Z.DeflateState.ds_sym_next s) || (ubsan_halts.Z.DeflateState.ds_pending_out s +
    ubsan_halts.Z.DeflateState.ds_pending s <=? ubsan_halts.Z.DeflateState.ds_lit_bufsize s)).

Definition tree_relb (s : ubsan_halts.Z.DeflateState.deflate_state) (t : RtDeflate14.DSt) : bool :=
  let ts := RtDeflate14.d_ts t in
  let L := PngModel.Trees.ts_trees ts PngModel.Trees.TK_L in
  let D := PngModel.Trees.ts_trees ts PngModel.Trees.TK_D in
  let B := PngModel.Trees.ts_trees ts PngModel.Trees.TK_BL in
  arr_relb (ubsan_halts.Z.DeflateState.ds_dyn_ltree_fc s) (PngModel.Trees.tr_fc L) 0
    ubsan_halts.Z.DeflateState.HEAP_SIZE
  && arr_relb (ubsan_halts.Z.DeflateState.ds_dyn_ltree_dl s) (PngModel.Trees.tr_dl L) 0
    ubsan_halts.Z.DeflateState.HEAP_SIZE
  && arr_relb (ubsan_halts.Z.DeflateState.ds_dyn_dtree_fc s) (PngModel.Trees.tr_fc D) 0 (2 *
    ubsan_halts.Z.DeflateState.D_CODES + 1)
  && arr_relb (ubsan_halts.Z.DeflateState.ds_dyn_dtree_dl s) (PngModel.Trees.tr_dl D) 0 (2 *
    ubsan_halts.Z.DeflateState.D_CODES + 1)
  && arr_relb (ubsan_halts.Z.DeflateState.ds_bl_tree_fc s) (PngModel.Trees.tr_fc B) 0 (2 *
    ubsan_halts.Z.DeflateState.BL_CODES + 1)
  && arr_relb (ubsan_halts.Z.DeflateState.ds_bl_tree_dl s) (PngModel.Trees.tr_dl B) 0 (2 *
    ubsan_halts.Z.DeflateState.BL_CODES + 1)
  && arr_relb (ubsan_halts.Z.DeflateState.ds_bl_count s) (PngModel.Trees.ts_blcount ts) 0
    (ubsan_halts.Z.DeflateState.MAX_BITS + 1)
  && arr_relb (ubsan_halts.Z.DeflateState.ds_heap s) (PngModel.Trees.ts_heap ts) 0 ubsan_halts.Z.DeflateState.HEAP_SIZE
  && arr_relb (ubsan_halts.Z.DeflateState.ds_depth s) (PngModel.Trees.ts_depth ts) 0
    ubsan_halts.Z.DeflateState.HEAP_SIZE
  && (ubsan_halts.Z.DeflateState.ds_l_max_code s =? PngModel.Trees.ts_maxcode ts PngModel.Trees.TK_L)
  && (ubsan_halts.Z.DeflateState.ds_d_max_code s =? PngModel.Trees.ts_maxcode ts PngModel.Trees.TK_D)
  && (ubsan_halts.Z.DeflateState.ds_bl_max_code s =? PngModel.Trees.ts_maxcode ts PngModel.Trees.TK_BL)
  && (ubsan_halts.Z.DeflateState.ds_heap_len s =? PngModel.Trees.ts_heaplen ts) &&
    (ubsan_halts.Z.DeflateState.ds_heap_max s =? PngModel.Trees.ts_heapmax ts)
  && (ubsan_halts.Z.DeflateState.ds_opt_len s =? PngModel.Trees.ts_optlen ts) &&
    (ubsan_halts.Z.DeflateState.ds_static_len s =? PngModel.Trees.ts_statlen ts)
  && (ubsan_halts.Z.DeflateState.ds_matches s =? PngModel.Trees.ts_matches ts).

Definition strm_relb (s : ubsan_halts.Z.DeflateState.deflate_state) (t : RtDeflate14.DSt) (pre_out pre_in : list Z) :
  bool :=
  let st := ubsan_halts.Z.DeflateState.ds_strm s in
  let z := RtDeflate14.d_strm t in
  (0 <=? ubsan_halts.Z.DeflateState.cs_next_in st) && (0 <=? ubsan_halts.Z.DeflateState.cs_avail_in st)
  && (ubsan_halts.Z.DeflateState.cs_next_in st + ubsan_halts.Z.DeflateState.cs_avail_in st <=? arr_len
    (ubsan_halts.Z.DeflateState.cs_input st))
  && zrange_forallb 0 (arr_len (ubsan_halts.Z.DeflateState.cs_input st))
       (fun i => (0 <=? arr_get (ubsan_halts.Z.DeflateState.cs_input st) i) && (arr_get
         (ubsan_halts.Z.DeflateState.cs_input st) i <? 256))
  && zlist_eqb (arr_slice (ubsan_halts.Z.DeflateState.cs_input st) (ubsan_halts.Z.DeflateState.cs_next_in st)
    (ubsan_halts.Z.DeflateState.cs_avail_in st)) (RtDeflate14.zs_in z)
  && zlist_eqb (RtDeflate14.zs_done z) (pre_in ++ arr_slice (ubsan_halts.Z.DeflateState.cs_input st) 0
    (ubsan_halts.Z.DeflateState.cs_next_in st))
  && zlist_eqb (RtDeflate14.zs_out z) (pre_out ++ ubsan_halts.Z.DeflateState.cs_output st)
  && (RtDeflate14.zs_availout z =? ubsan_halts.Z.DeflateState.cs_avail_out st)
  && (RtDeflate14.zs_totalin z =? ubsan_halts.Z.DeflateState.cs_total_in st) && (RtDeflate14.zs_totalout z =?
    ubsan_halts.Z.DeflateState.cs_total_out st)
  && (RtDeflate14.zs_adler z =? ubsan_halts.Z.DeflateState.cs_adler st) && (RtDeflate14.zs_datatype z =?
    ubsan_halts.Z.DeflateState.cs_data_type st).

Definition dst_relb (s : ubsan_halts.Z.DeflateState.deflate_state) (t : RtDeflate14.DSt) (pre_out pre_in : list Z) :
  bool :=
  geom_relb s t && lz_relb s t && bw_relb s (PngModel.Trees.ts_bw (RtDeflate14.d_ts t)) && sym_relb s t
  && tree_relb s t && strm_relb s t pre_out pre_in.

(** Split [&&]-chains and decide the comparison atoms. *)
Ltac relb_split H :=
  repeat match type of H with
  | _ && _ = true => apply andb_prop in H; destruct H as [H ?H]
  end.

Ltac relb_atoms :=
  repeat match goal with
  | H : (_ =? _) = true |- _ => apply Z.eqb_eq in H
  | H : (_ <=? _) = true |- _ => apply Z.leb_le in H
  | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
  | H : zlist_eqb _ _ = true |- _ => apply zlist_eqb_eq in H
  | H : arr_relb _ _ _ _ = true |- _ => apply arr_relb_sound in H
  end.

Lemma pend_relb_sound : forall s out, pend_relb s out = true -> pend_rel s out.
Proof.
  intros s out H. unfold pend_relb in H. unfold pend_rel. relb_split H. relb_atoms.
  repeat split; assumption.
Qed.

Lemma bw_relb_sound : forall s b, bw_relb s b = true -> bw_rel s b.
Proof.
  intros s b H. unfold bw_relb in H. relb_split H. apply pend_relb_sound in H. relb_atoms.
  split; [exact H|]. split; assumption.
Qed.

Lemma geom_relb_sound : forall s t, geom_relb s t = true -> geom_rel s t.
Proof.
  intros s t H. unfold geom_relb in H. unfold geom_rel. cbv zeta in H |- *.
  relb_split H. relb_atoms. repeat split; assumption.
Qed.

Lemma lz_relb_sound : forall s t, lz_relb s t = true -> lz_rel s t.
Proof.
  intros s t H. unfold lz_relb in H. unfold lz_rel. cbv zeta in H |- *.
  relb_split H. relb_atoms. repeat split; assumption.
Qed.

Lemma sym_relb_sound : forall s t, sym_relb s t = true -> sym_rel s t.
Proof.
  intros s t H. unfold sym_relb in H. cbv zeta in H. relb_split H.
  match goal with Hf : zrange_forallb _ _ _ = true |- _ => pose proof (zrange_forallb_sound _ _ _ Hf) as Hall; clear Hf end.
  match goal with Hn : negb _ || _ = true |- _ => apply orb_prop in Hn; rename Hn into Hov end.
  relb_atoms.
  unfold sym_rel. cbv zeta. split; [assumption|]. split; [lia|]. split.
  - intros i Hi. apply Z.eqb_eq, Hall, Hi.
  - split; [assumption|]. intros Hpos. destruct Hov as [Hn|Hle].
    + apply negb_true_iff, Z.ltb_ge in Hn. lia.
    + apply Z.leb_le in Hle. exact Hle.
Qed.

Lemma tree_relb_sound : forall s t, tree_relb s t = true -> tree_rel s t.
Proof.
  intros s t H. unfold tree_relb in H. unfold tree_rel. cbv zeta in H |- *.
  relb_split H. relb_atoms. repeat split; assumption.
Qed.

Lemma strm_relb_sound : forall s t pre_out pre_in, strm_relb s t pre_out pre_in = true -> strm_rel s t pre_out pre_in.
Proof.
  intros s t pre_out pre_in H. unfold strm_relb in H. cbv zeta in H. relb_split H.
  match goal with Hf : zrange_forallb _ _ _ = true |- _ => pose proof (zrange_forallb_sound _ _ _ Hf) as Hall; clear Hf end.
  relb_atoms.
  unfold strm_rel. cbv zeta. split; [assumption|]. split; [assumption|]. split; [assumption|]. split.
  - intros i Hi. specialize (Hall i Hi). apply andb_prop in Hall as [Hlo Hhi].
    apply Z.leb_le in Hlo. apply Z.ltb_lt in Hhi. lia.
  - repeat split; assumption.
Qed.

Lemma dst_relb_sound : forall s t pre_out pre_in, dst_relb s t pre_out pre_in = true -> dst_rel s t pre_out pre_in.
Proof.
  intros s t pre_out pre_in H. unfold dst_relb in H. relb_split H.
  unfold dst_rel.
  split; [apply geom_relb_sound; assumption|].
  split; [apply lz_relb_sound; assumption|].
  split; [apply bw_relb_sound; assumption|].
  split; [apply sym_relb_sound; assumption|].
  split; [apply tree_relb_sound; assumption|].
  apply strm_relb_sound; assumption.
Qed.

(** [fp_rel] of [BrFlush] (the bit writer plus the output side of the
    stream) is a projection of [dst_rel]. *)
Lemma dst_rel_bw : forall s t pre_out pre_in, dst_rel s t pre_out pre_in -> bw_rel s (PngModel.Trees.ts_bw
  (RtDeflate14.d_ts t)).
Proof. intros s t pre_out pre_in (_ & _ & H & _). exact H. Qed.
