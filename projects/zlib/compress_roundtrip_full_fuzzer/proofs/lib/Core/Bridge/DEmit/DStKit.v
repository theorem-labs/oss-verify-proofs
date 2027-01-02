(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.DEmit.DStKit — pair D13 ([deflate_stored]), part 1: the invariant and the kit.

    [sti s t]: what holds at the top of every trip of the two stored loops,
    and after them: the deflate relation, S5's queue empty and starting at 0
    with no bits pending and no symbol, the output counters in range, and on
    RT's side compress_fuzzer's geometry ([cfg_facts]), the [read_buf]
    premises ([rb_ok]), the window and its positions.

    The kit, each piece stated once for the trip and the tail files:
    - [dst_rel_frame4]: a write to S5's queue fields against a [set_bw] on
      RT, no symbol pending (the four-byte patch rewrites bytes below
      [pending], which [bw4] does not allow);
    - the dummy stored block's header on an empty queue is five bytes and
      leaves no bit pending ([tsb_hdr]);
    - the patch of its four length bytes ([dst_patch], S5's [sb_patch]
      against RT's [patch_len4]);
    - [flush_pending] on a queue the output can take whole ([s5_flush_all]);
    - the output counters ([dst_counters]) and the direct copy from the
      window ([dst_lcopy], S5's [st_lcopy]).

    Ownership: port-small (group D,                         ).  Reviewer: pc-deflate. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelCallC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk ubsan_halts.Z.RefDeflStored2 ubsan_halts.Z.RefDeflStored4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields Core.Bridge.BrBits Core.Bridge.BrFlush.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.BrDFlush
  Core.Bridge.DEmit.DTrStored Core.Bridge.DEmit.DZHeader.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs
  Core.Bridge.DMatch.MLz.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(* ------------------------------------------------------------------------- *)
(* 1.  The invariant                                                         *)
(* ------------------------------------------------------------------------- *)

Record sti_g (gw gm : Z) (s : ubsan_halts.Z.DeflateState.deflate_state) (t : RtDeflate14.DSt) (pre_out pre_in : list Z)
  : Prop := mkSti_g  {
  si_rel_g : dst_rel s t pre_out pre_in;
  si_pend_g : ubsan_halts.Z.DeflateState.ds_pending s = 0;
  si_pout_g : ubsan_halts.Z.DeflateState.ds_pending_out s = 0;
  (* J2-M6 (pc-inflate,           , r4 (3)): up to 7 bits pending, as a level-k Z_BLOCK leaves them before
     deflateParams switches to level 0 (was [= 0]); the first stored block's header takes them *)
  si_biv_g : 0 <= ubsan_halts.Z.DeflateState.ds_bi_valid s <= 7;
  si_sym_g : ubsan_halts.Z.DeflateState.ds_sym_next s = 0;
  si_aout_g : 0 <= ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) < 2 ^ 32;
  si_tout_g : 0 <= ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s);
  si_room_g : ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) +
    ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s)
            + arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf s) < 2 ^ 64;
  si_cfg_g : cfg_facts_g gw gm (RtDeflate14.d_cfg t);
  si_rb_g : rb_ok t;
  si_wsz_g : RtDeflate14.ls_windowsize (RtDeflate14.d_ls t) = (2 * 2 ^ gw);
  si_bs_g : 0 <= RtDeflate14.ls_blockstart (RtDeflate14.d_ls t) <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t);
  si_ss_g : RtDeflate14.ls_strstart (RtDeflate14.d_ls t) <= (2 * 2 ^ gw);
  si_done_g : RtDeflate14.ls_strstart (RtDeflate14.d_ls t) <= Chunk.zlen (RtDeflate14.zs_done (RtDeflate14.d_strm t));
  (* B4 (                    , the PER-CALL form): this call's input below 2^32 - 2^16, which is what keeps
     deflate_stored's 32-bit [left + avail_in] exact (left <= 2^16); was the whole input, done + in < 2^32 *)
  si_inlen_g : Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t)) + 2 ^ 16 < 2 ^ 32;
  si_win_g : forall i, 0 <= i < (2 * 2 ^ gw) -> 0 <= RtDeflate14.ls_window (RtDeflate14.d_ls t) i < 256;
  si_ins_g : 0 <= RtDeflate14.ls_insert (RtDeflate14.d_ls t) <= (2 ^ gw)
}.

Record sti (s : ubsan_halts.Z.DeflateState.deflate_state) (t : RtDeflate14.DSt) (pre_out pre_in : list Z) : Prop :=
  mkSti {
  si_rel : dst_rel s t pre_out pre_in;
  si_pend : ubsan_halts.Z.DeflateState.ds_pending s = 0;
  si_pout : ubsan_halts.Z.DeflateState.ds_pending_out s = 0;
  (* J2-M6 (pc-inflate,           , r4 (3)): up to 7 bits pending, as a level-k Z_BLOCK leaves them before
     deflateParams switches to level 0 (was [= 0]); the first stored block's header takes them *)
  si_biv : 0 <= ubsan_halts.Z.DeflateState.ds_bi_valid s <= 7;
  si_sym : ubsan_halts.Z.DeflateState.ds_sym_next s = 0;
  si_aout : 0 <= ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) < 2 ^ 32;
  si_tout : 0 <= ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s);
  si_room : ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) +
    ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s)
            + arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf s) < 2 ^ 64;
  si_cfg : cfg_facts (RtDeflate14.d_cfg t);
  si_rb : rb_ok t;
  si_wsz : RtDeflate14.ls_windowsize (RtDeflate14.d_ls t) = 65536;
  si_bs : 0 <= RtDeflate14.ls_blockstart (RtDeflate14.d_ls t) <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t);
  si_ss : RtDeflate14.ls_strstart (RtDeflate14.d_ls t) <= 65536;
  si_done : RtDeflate14.ls_strstart (RtDeflate14.d_ls t) <= Chunk.zlen (RtDeflate14.zs_done (RtDeflate14.d_strm t));
  si_inlen : Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t)) + 2 ^ 16 < 2 ^ 32;   (* B4: per call, as si_inlen_g
    *)
  si_win : forall i, 0 <= i < 65536 -> 0 <= RtDeflate14.ls_window (RtDeflate14.d_ls t) i < 256;
  si_ins : 0 <= RtDeflate14.ls_insert (RtDeflate14.d_ls t) <= 32768
}.

(** The S5 fields the stored code reads, through [dst_rel] and [cfg_facts]. *)
(** The S5 fields the stored code reads, through [dst_rel] and [cfg_facts_g gw gm]. *)
Lemma rel_view_g : forall gw gm s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> cfg_facts_g gw gm (RtDeflate14.d_cfg t) ->
  ubsan_halts.Z.DeflateState.ds_w_size s = (2 ^ gw) /\ ubsan_halts.Z.DeflateState.ds_pending_buf_size s = 2 ^ (gm + 6) *
    4 /\ arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf s) = 2 ^ (gm + 6) * 4
  /\ ubsan_halts.Z.DeflateState.ds_window_size s = RtDeflate14.ls_windowsize (RtDeflate14.d_ls t) /\ arr_len
    (ubsan_halts.Z.DeflateState.ds_window s) = RtDeflate14.ls_windowsize (RtDeflate14.d_ls t)
  /\ ubsan_halts.Z.DeflateState.ds_strstart s = RtDeflate14.ls_strstart (RtDeflate14.d_ls t) /\
    ubsan_halts.Z.DeflateState.ds_block_start s = RtDeflate14.ls_blockstart (RtDeflate14.d_ls t)
  /\ ubsan_halts.Z.DeflateState.ds_wrap s = RtDeflate14.d_wrap t
  /\ ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s) = Chunk.zlen (RtDeflate14.zs_in
    (RtDeflate14.d_strm t))
  /\ ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) = RtDeflate14.zs_availout
    (RtDeflate14.d_strm t)
  /\ ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) = RtDeflate14.zs_totalout
    (RtDeflate14.d_strm t)
  /\ ubsan_halts.Z.DeflateState.ds_insert s = RtDeflate14.ls_insert (RtDeflate14.d_ls t) /\
    ubsan_halts.Z.DeflateState.ds_high_water s = RtDeflate14.ls_highwater (RtDeflate14.d_ls t)
  /\ ubsan_halts.Z.DeflateState.ds_matches s = PngModel.Trees.ts_matches (RtDeflate14.d_ts t)
  /\ ubsan_halts.Z.DeflateState.ds_bi_valid s = ZBitsOut.bw_valid (PngModel.Trees.ts_bw (RtDeflate14.d_ts t)).
Proof.
  intros gw gm s t pre_out pre_in (Hg & Hlz & Hbw & _ & Htr & Hst) Hc.
  destruct Hg as (_ & _ & _ & Gws & _ & _ & _ & _ & _ & _ & Gpbs & _ & _ & _ & _ & _ & _ & Gwr & _ & Gpbl).
  destruct Hlz as (Lwl & _ & _ & _ & _ & _ & Lwsz & _ & Lbs & _ & _ & _ & Lss & _ & _ & _ & Lins & Lhw).
  destruct Hst as (Hni & Hai & Hfit & _ & Hin & _ & _ & Hao & _ & Hto & _).
  destruct Htr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tm).
  destruct Hbw as (_ & _ & Bv).
  destruct Hc.
  assert (Hzl : Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t)) = ubsan_halts.Z.DeflateState.cs_avail_in
    (ubsan_halts.Z.DeflateState.ds_strm s)).
  { rewrite <- Hin. change Chunk.zlen with (@zlength Z). rewrite arr_slice_length. lia. }
  and_goal; congruence.
Qed.
(** [spow]: MLzG's [gpow] (the window and memory-level power bounds, for [lia]), also from an [sti_g] fact. *)
Ltac spow :=
  first [ match goal with H : sti_g ?w ?m _ _ _ _ |- _ => gpow_of w m (cfg_geom _ _ _ (si_cfg_g _ _ _ _ _ _ H)) end
        | gpow ].

(** Today's invariant is the case (15, 8). *)
Lemma sti_to_g : forall s t pre_out pre_in, sti s t pre_out pre_in -> sti_g 15 8 s t pre_out pre_in.
Proof.
  intros s t pre_out pre_in H. destruct H. constructor; try assumption. apply cfg_facts_to_g. assumption.
Qed.
(** The original statements, as the [15] / [8] instances (corollary checks). *)
Local Ltac via_g_close := first [ eassumption | lia | reflexivity
  | (apply s5_geom_to_g; eassumption)
  | (apply cfg_facts_to_g; eassumption)
  | (apply mt_inv_to_g; eassumption)
  | (apply em_inv_w_of; eassumption)
  | (apply em_core_b_to_w; eassumption)
  | (apply sti_to_g; eassumption)
  | (apply em_inv_to_g8; [assumption | apply sg_lit_bufsize; assumption]) ].

Lemma rel_view : forall s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> cfg_facts (RtDeflate14.d_cfg t) ->
  ubsan_halts.Z.DeflateState.ds_w_size s = 32768 /\ ubsan_halts.Z.DeflateState.ds_pending_buf_size s = 65536 /\ arr_len
    (ubsan_halts.Z.DeflateState.ds_pending_buf s) = 65536
  /\ ubsan_halts.Z.DeflateState.ds_window_size s = RtDeflate14.ls_windowsize (RtDeflate14.d_ls t) /\ arr_len
    (ubsan_halts.Z.DeflateState.ds_window s) = RtDeflate14.ls_windowsize (RtDeflate14.d_ls t)
  /\ ubsan_halts.Z.DeflateState.ds_strstart s = RtDeflate14.ls_strstart (RtDeflate14.d_ls t) /\
    ubsan_halts.Z.DeflateState.ds_block_start s = RtDeflate14.ls_blockstart (RtDeflate14.d_ls t)
  /\ ubsan_halts.Z.DeflateState.ds_wrap s = RtDeflate14.d_wrap t
  /\ ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s) = Chunk.zlen (RtDeflate14.zs_in
    (RtDeflate14.d_strm t))
  /\ ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) = RtDeflate14.zs_availout
    (RtDeflate14.d_strm t)
  /\ ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) = RtDeflate14.zs_totalout
    (RtDeflate14.d_strm t)
  /\ ubsan_halts.Z.DeflateState.ds_insert s = RtDeflate14.ls_insert (RtDeflate14.d_ls t) /\
    ubsan_halts.Z.DeflateState.ds_high_water s = RtDeflate14.ls_highwater (RtDeflate14.d_ls t)
  /\ ubsan_halts.Z.DeflateState.ds_matches s = PngModel.Trees.ts_matches (RtDeflate14.d_ts t)
  /\ ubsan_halts.Z.DeflateState.ds_bi_valid s = ZBitsOut.bw_valid (PngModel.Trees.ts_bw (RtDeflate14.d_ts t)).
Proof.
  intros. first [ eapply (rel_view_g 15 8); via_g_close
    | apply s5_geom_of_g; eapply (rel_view_g 15 8); via_g_close ].
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  A write to S5's queue fields against [set_bw]                         *)
(* ------------------------------------------------------------------------- *)

Lemma rt_setD_ts_ts : forall a b t, RtDeflate14.setD_ts a (RtDeflate14.setD_ts b t) = RtDeflate14.setD_ts a t.
Proof. intros a b t. destruct t. reflexivity. Qed.

Lemma tbw_set_bw : forall ts x, tbw ts (PngModel.Trees.set_bw x ts).
Proof. intros ts x. reflexivity. Qed.

Lemma dst_rel_frame4 : forall s s' t ts' pre_out pre_in,
  dst_rel s t pre_out pre_in -> ubsan_halts.Z.DeflateState.ds_sym_next s = 0 ->
  s' = set4 s (ubsan_halts.Z.DeflateState.ds_pending_buf s') (ubsan_halts.Z.DeflateState.ds_pending s')
    (ubsan_halts.Z.DeflateState.ds_bi_buf s') (ubsan_halts.Z.DeflateState.ds_bi_valid s') ->
  arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf s') = arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf s) ->
  tbw (RtDeflate14.d_ts t) ts' -> bw_rel s' (PngModel.Trees.ts_bw ts') ->
  dst_rel s' (RtDeflate14.setD_ts ts' t) pre_out pre_in.
Proof.
  intros s s' t ts' pre_out pre_in (Hg & Hlz & Hbw & Hsym & Htr & Hst) Hsn E Lpb T Hb.
  assert (Est : ubsan_halts.Z.DeflateState.ds_strm s' = ubsan_halts.Z.DeflateState.ds_strm s) by (rewrite E; unfold
    set4; s5bw; reflexivity).
  unfold tbw in T. rewrite T.
  revert Hb. generalize (PngModel.Trees.ts_bw ts'). intros b Hb.
  unfold dst_rel. cbn [RtDeflate14.d_ts RtDeflate14.d_cfg RtDeflate14.d_ls RtDeflate14.d_strm RtDeflate14.d_status
    RtDeflate14.d_wrap RtDeflate14.d_lastflush RtDeflate14.setD_ts].
  split; [|split; [|split; [cbn [PngModel.Trees.ts_bw PngModel.Trees.set_bw]; exact Hb|split; [|split]]]].
  - revert Hg. unfold geom_rel. cbn [RtDeflate14.d_cfg RtDeflate14.d_status RtDeflate14.d_wrap RtDeflate14.d_lastflush
    RtDeflate14.setD_ts].
    rewrite E. unfold set4. s5bw. rewrite Lpb. exact (fun H => H).
  - revert Hlz. unfold lz_rel. cbn [RtDeflate14.d_ls RtDeflate14.setD_ts]. rewrite E. unfold set4. s5bw. exact (fun H =>
    H).
  - revert Hsym. unfold sym_rel. cbn [RtDeflate14.d_ts RtDeflate14.setD_ts PngModel.Trees.ts_symnext
    PngModel.Trees.ts_symbuf PngModel.Trees.set_bw].
    rewrite E. unfold set4. s5bw. rewrite Lpb, Hsn.
    intros (H1 & H2 & H3 & H4 & H5). split; [exact H1|]. split; [exact H2|]. split; [intros i Hi; lia|].
    split; [exact H4 | intros Hc; lia].
  - revert Htr. unfold tree_rel.
    cbn [RtDeflate14.d_ts RtDeflate14.setD_ts PngModel.Trees.ts_trees PngModel.Trees.ts_blcount PngModel.Trees.ts_heap
      PngModel.Trees.ts_depth PngModel.Trees.ts_maxcode PngModel.Trees.ts_heaplen
         PngModel.Trees.ts_heapmax PngModel.Trees.ts_optlen PngModel.Trees.ts_statlen PngModel.Trees.ts_matches
           PngModel.Trees.set_bw].
    rewrite E. unfold set4. s5bw. exact (fun H => H).
  - revert Hst. unfold strm_rel. cbn [RtDeflate14.d_strm RtDeflate14.setD_ts]. rewrite Est. exact (fun H => H).
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  The dummy stored block on an empty queue                              *)
(* ------------------------------------------------------------------------- *)

Lemma send_bits3_0 : forall s v, ubsan_halts.Z.DeflateState.ds_bi_valid s = 0 ->
  ubsan_halts.Z.DeflateState.ds_pending (ubsan_halts.Z.Trees.send_bits s v 3) = ubsan_halts.Z.DeflateState.ds_pending s
    /\ ubsan_halts.Z.DeflateState.ds_bi_valid (ubsan_halts.Z.Trees.send_bits s v 3) = 3.
Proof.
  intros s v H. unfold ubsan_halts.Z.Trees.send_bits. cbv zeta. rewrite H.
  replace (ubsan_halts.Z.DeflateState.Buf_size - 3 <? 0) with false by reflexivity. cbv beta iota.
  s5bw. rewrite H. split; reflexivity.
Qed.

Lemma bi_windup3 : forall s, ubsan_halts.Z.DeflateState.ds_bi_valid s = 3 ->
  ubsan_halts.Z.DeflateState.ds_pending (ubsan_halts.Z.Trees.bi_windup s) = ubsan_halts.Z.DeflateState.ds_pending s + 1
    /\ ubsan_halts.Z.DeflateState.ds_bi_valid (ubsan_halts.Z.Trees.bi_windup s) = 0.
Proof.
  intros s H. unfold ubsan_halts.Z.Trees.bi_windup. cbv zeta. rewrite H.
  replace (8 <? 3) with false by reflexivity. replace (0 <? 3) with true by reflexivity. cbv beta iota.
  unfold ubsan_halts.Z.DeflateState.put_byte. cbv zeta. s5bw. split; reflexivity.
Qed.

Lemma biv_put_short : forall s w, ubsan_halts.Z.DeflateState.ds_bi_valid (ubsan_halts.Z.Trees.put_short s w) =
  ubsan_halts.Z.DeflateState.ds_bi_valid s.
Proof. intros s w. unfold ubsan_halts.Z.Trees.put_short, ubsan_halts.Z.DeflateState.put_byte. cbv zeta. s5bw.
  reflexivity. Qed.

Lemma tsb_hdr : forall s last, ubsan_halts.Z.DeflateState.ds_bi_valid s = 0 -> ubsan_halts.Z.DeflateState.ds_pending s =
  0 ->
  ubsan_halts.Z.DeflateState.ds_pending (ubsan_halts.Z.Trees.tr_stored_block s None 0 last) = 5
  /\ ubsan_halts.Z.DeflateState.ds_bi_valid (ubsan_halts.Z.Trees.tr_stored_block s None 0 last) = 0.
Proof.
  intros s last Hbv Hp.
  destruct (send_bits3_0 s (Z.shiftl ubsan_halts.Z.DeflateState.STORED_BLOCK 1 + last) Hbv) as (P1 & V1).
  destruct (bi_windup3 _ V1) as (P2 & V2).
  split; [rewrite tsb_pending; lia|].
  rewrite tsb_unfold. cbv zeta. unfold tsb_copy. cbn [negb Z.eqb]. s5bw.
  rewrite !biv_put_short. exact V2.
Qed.

(** J2-M6: the same header with [b] bits pending (0 <= b <= 7): [(b + 42) >> 3] bytes, 5 or 6. *)
Definition hb (b : Z) : Z := Z.shiftr (b + 42) 3.

Lemma hb_range : forall b, 0 <= b <= 7 -> 5 <= hb b <= 6.
Proof.
  intros b H. unfold hb.
  assert (E : b = 0 \/ b = 1 \/ b = 2 \/ b = 3 \/ b = 4 \/ b = 5 \/ b = 6 \/ b = 7) by lia.
  destruct E as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; cbv; split; discriminate.
Qed.

Lemma hb_0 : hb 0 = 5. Proof. reflexivity. Qed.

Lemma send_bits3_b : forall s v, 0 <= ubsan_halts.Z.DeflateState.ds_bi_valid s <= 7 ->
  ubsan_halts.Z.DeflateState.ds_pending (ubsan_halts.Z.Trees.send_bits s v 3) = ubsan_halts.Z.DeflateState.ds_pending s
  /\ ubsan_halts.Z.DeflateState.ds_bi_valid (ubsan_halts.Z.Trees.send_bits s v 3) =
    ubsan_halts.Z.DeflateState.ds_bi_valid s + 3.
Proof.
  intros s v H. unfold ubsan_halts.Z.Trees.send_bits. cbv zeta.
  replace (ubsan_halts.Z.DeflateState.Buf_size - 3 <? ubsan_halts.Z.DeflateState.ds_bi_valid s) with false
    by (symmetry; apply Z.ltb_ge; unfold ubsan_halts.Z.DeflateState.Buf_size; lia).
  cbv beta iota. s5bw. split; reflexivity.
Qed.

Lemma bi_windup_b : forall s, 3 <= ubsan_halts.Z.DeflateState.ds_bi_valid s <= 10 ->
  ubsan_halts.Z.DeflateState.ds_pending (ubsan_halts.Z.Trees.bi_windup s) = ubsan_halts.Z.DeflateState.ds_pending s +
    (if 8 <? ubsan_halts.Z.DeflateState.ds_bi_valid s then 2 else 1)
  /\ ubsan_halts.Z.DeflateState.ds_bi_valid (ubsan_halts.Z.Trees.bi_windup s) = 0.
Proof.
  intros s H. unfold ubsan_halts.Z.Trees.bi_windup. cbv zeta.
  destruct (Z.ltb_spec 8 (ubsan_halts.Z.DeflateState.ds_bi_valid s)) as [H8|H8].
  - unfold ubsan_halts.Z.Trees.put_short, ubsan_halts.Z.DeflateState.put_byte. cbv zeta. s5bw. split; [lia |
    reflexivity].
  - replace (0 <? ubsan_halts.Z.DeflateState.ds_bi_valid s) with true by (symmetry; apply Z.ltb_lt; lia). cbv beta iota.
    unfold ubsan_halts.Z.DeflateState.put_byte. cbv zeta. s5bw. split; [lia | reflexivity].
Qed.

Lemma hb_split : forall b, 0 <= b <= 7 -> (if 8 <? b + 3 then 2 else 1) + 4 = hb b.
Proof.
  intros b H. unfold hb.
  assert (E : b = 0 \/ b = 1 \/ b = 2 \/ b = 3 \/ b = 4 \/ b = 5 \/ b = 6 \/ b = 7) by lia.
  destruct E as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; reflexivity.
Qed.

Lemma tsb_hdr_b : forall s last, 0 <= ubsan_halts.Z.DeflateState.ds_bi_valid s <= 7 ->
  ubsan_halts.Z.DeflateState.ds_pending s = 0 ->
  ubsan_halts.Z.DeflateState.ds_pending (ubsan_halts.Z.Trees.tr_stored_block s None 0 last) = hb
    (ubsan_halts.Z.DeflateState.ds_bi_valid s)
  /\ ubsan_halts.Z.DeflateState.ds_bi_valid (ubsan_halts.Z.Trees.tr_stored_block s None 0 last) = 0.
Proof.
  intros s last Hbv Hp.
  destruct (send_bits3_b s (Z.shiftl ubsan_halts.Z.DeflateState.STORED_BLOCK 1 + last) Hbv) as (P1 & V1).
  destruct (bi_windup_b (ubsan_halts.Z.Trees.send_bits s (Z.shiftl ubsan_halts.Z.DeflateState.STORED_BLOCK 1 + last) 3)
    ltac:(lia)) as (P2 & V2).
  split.
  - rewrite tsb_pending, P2, P1, V1, Hp. unfold hb.
    assert (E : ubsan_halts.Z.DeflateState.ds_bi_valid s = 0 \/ ubsan_halts.Z.DeflateState.ds_bi_valid s = 1 \/
      ubsan_halts.Z.DeflateState.ds_bi_valid s = 2 \/ ubsan_halts.Z.DeflateState.ds_bi_valid s = 3
                \/ ubsan_halts.Z.DeflateState.ds_bi_valid s = 4 \/ ubsan_halts.Z.DeflateState.ds_bi_valid s = 5 \/
                  ubsan_halts.Z.DeflateState.ds_bi_valid s = 6 \/ ubsan_halts.Z.DeflateState.ds_bi_valid s = 7)
      by lia.
    destruct E as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; rewrite E; reflexivity.
  - rewrite tsb_unfold. cbv zeta. unfold tsb_copy. cbn [negb Z.eqb]. s5bw.
    rewrite !biv_put_short. exact V2.
Qed.

(* ------------------------------------------------------------------------- *)
(* 4.  The four length bytes                                                 *)
(* ------------------------------------------------------------------------- *)

Lemma slice_patch4 : forall (a : arr) p v0 v1 v2 v3, 4 <= p <= arr_len a ->
  arr_slice (arr_set (arr_set (arr_set (arr_set a (p - 4) v0) (p - 3) v1) (p - 2) v2) (p - 1) v3) 0 p
  = firstn (Z.to_nat (p - 4)) (arr_slice a 0 p) ++ [v0; v1; v2; v3].
Proof.
  intros a p v0 v1 v2 v3 Hp.
  set (b := arr_set (arr_set (arr_set (arr_set a (p - 4) v0) (p - 3) v1) (p - 2) v2) (p - 1) v3).
  assert (Lb : arr_len b = arr_len a) by (unfold b; rewrite !arr_len_set; reflexivity).
  assert (E0 : arr_get b (p - 4) = v0).
  { unfold b. rewrite !arr_get_set_other by lia. apply arr_get_set_same. lia. }
  assert (E1 : arr_get b (p - 3) = v1).
  { unfold b. rewrite !arr_get_set_other by lia. apply arr_get_set_same. rewrite arr_len_set. lia. }
  assert (E2 : arr_get b (p - 2) = v2).
  { unfold b. rewrite !arr_get_set_other by lia. apply arr_get_set_same. rewrite !arr_len_set. lia. }
  assert (E3 : arr_get b (p - 1) = v3).
  { unfold b. apply arr_get_set_same. rewrite !arr_len_set. lia. }
  assert (Pre : forall k, (k < Z.to_nat (p - 4))%nat -> arr_get b (0 + Z.of_nat k) = arr_get a (0 + Z.of_nat k)).
  { intros k Hk. unfold b. rewrite !arr_get_set_other by lia. reflexivity. }
  clearbody b.
  unfold arr_slice. replace (Z.to_nat p) with (Z.to_nat (p - 4) + 4)%nat by lia.
  rewrite !slice_nat_app.
  rewrite firstn_app, arr_slice_nat_length, Nat.sub_diag, firstn_O, app_nil_r.
  rewrite firstn_all2 by (rewrite arr_slice_nat_length; lia).
  f_equal.
  - apply slice_nat_ext. exact Pre.
  - cbn [arr_slice_nat]. rewrite Z2Nat.id by lia.
    replace (0 + (p - 4)) with (p - 4) by lia. replace (p - 4 + 1) with (p - 3) by lia.
    replace (p - 3 + 1) with (p - 2) by lia. replace (p - 2 + 1) with (p - 1) by lia.
    rewrite E0, E1, E2, E3. reflexivity.
Qed.

Lemma br_patch : forall x b len, bw_rel x b -> ubsan_halts.Z.DeflateState.ds_pending_out x = 0 -> 4 <=
  ubsan_halts.Z.DeflateState.ds_pending x ->
  bw_rel (ubsan_halts.Z.RefDeflStored2.sb_patch x len)
    {| ZBitsOut.bw_out := RtDeflate14.patch_len4 len (ZBitsOut.bw_out b); ZBitsOut.bw_buf := ZBitsOut.bw_buf b;
       ZBitsOut.bw_valid := ZBitsOut.bw_valid b |}.
Proof.
  intros x b len ((Hpo & Hp & Hin & Hsl) & Hbb & Hbv) Hpo0 H4.
  rewrite Hpo0 in Hsl, Hin.
  unfold ubsan_halts.Z.RefDeflStored2.sb_patch. cbv zeta. unfold bw_rel, pend_rel.
  cbn [ZBitsOut.bw_out ZBitsOut.bw_buf ZBitsOut.bw_valid].
  autorewrite with s5f_pending_buf. rewrite !arr_len_set. rewrite Hpo0.
  split; [split; [lia|split; [lia|split; [lia|]]]|split; assumption].
  rewrite slice_patch4 by lia. rewrite Hsl. unfold RtDeflate14.patch_len4. cbv zeta.
  replace (length (ZBitsOut.bw_out b)) with (Z.to_nat (ubsan_halts.Z.DeflateState.ds_pending x))
    by (rewrite <- Hsl; unfold arr_slice; symmetry; apply arr_slice_nat_length).
  replace (Z.to_nat (ubsan_halts.Z.DeflateState.ds_pending x) - 4)%nat with (Z.to_nat
    (ubsan_halts.Z.DeflateState.ds_pending x - 4)) by lia.
  f_equal. rewrite !wrap8_u8. rewrite wrap32_mod. reflexivity.
Qed.

Lemma dst_patch : forall x t ts1 len pre_out pre_in,
  dst_rel x (RtDeflate14.setD_ts ts1 t) pre_out pre_in -> ubsan_halts.Z.DeflateState.ds_sym_next x = 0 ->
    ubsan_halts.Z.DeflateState.ds_pending_out x = 0 ->
  4 <= ubsan_halts.Z.DeflateState.ds_pending x ->
  dst_rel (ubsan_halts.Z.RefDeflStored2.sb_patch x len)
    (RtDeflate14.setD_ts (PngModel.Trees.set_bw {| ZBitsOut.bw_out := RtDeflate14.patch_len4 len (ZBitsOut.bw_out
      (PngModel.Trees.ts_bw ts1));
                              ZBitsOut.bw_buf := ZBitsOut.bw_buf (PngModel.Trees.ts_bw ts1);
                              ZBitsOut.bw_valid := ZBitsOut.bw_valid (PngModel.Trees.ts_bw ts1) |} ts1) t)
    pre_out pre_in.
Proof.
  intros x t ts1 len pre_out pre_in H Hsn Hpo H4.
  rewrite <- (rt_setD_ts_ts _ ts1 t).
  apply (dst_rel_frame4 x).
  - exact H.
  - exact Hsn.
  - unfold ubsan_halts.Z.RefDeflStored2.sb_patch, set4. cbv zeta. s5bw. destruct x; reflexivity.
  - unfold ubsan_halts.Z.RefDeflStored2.sb_patch. cbv zeta. s5bw. rewrite !arr_len_set. reflexivity.
  - cbn [RtDeflate14.d_ts RtDeflate14.setD_ts]. apply tbw_set_bw.
  - cbn [PngModel.Trees.ts_bw PngModel.Trees.set_bw]. apply br_patch; [|exact Hpo|exact H4].
    apply dst_rel_bw in H. cbn [RtDeflate14.d_ts RtDeflate14.setD_ts] in H. exact H.
Qed.

Lemma patch_frame : forall x len,
  ubsan_halts.Z.DeflateState.ds_pending (ubsan_halts.Z.RefDeflStored2.sb_patch x len) =
    ubsan_halts.Z.DeflateState.ds_pending x
  /\ ubsan_halts.Z.DeflateState.ds_pending_out (ubsan_halts.Z.RefDeflStored2.sb_patch x len) =
    ubsan_halts.Z.DeflateState.ds_pending_out x
  /\ ubsan_halts.Z.DeflateState.ds_bi_valid (ubsan_halts.Z.RefDeflStored2.sb_patch x len) =
    ubsan_halts.Z.DeflateState.ds_bi_valid x
  /\ ubsan_halts.Z.DeflateState.ds_sym_next (ubsan_halts.Z.RefDeflStored2.sb_patch x len) =
    ubsan_halts.Z.DeflateState.ds_sym_next x
  /\ ubsan_halts.Z.DeflateState.ds_strm (ubsan_halts.Z.RefDeflStored2.sb_patch x len) =
    ubsan_halts.Z.DeflateState.ds_strm x
  /\ arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf (ubsan_halts.Z.RefDeflStored2.sb_patch x len)) = arr_len
    (ubsan_halts.Z.DeflateState.ds_pending_buf x).
Proof.
  intros x len. unfold ubsan_halts.Z.RefDeflStored2.sb_patch. cbv zeta. s5bw. rewrite !arr_len_set.
  repeat split; reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 5.  [flush_pending] when the output takes the whole queue                 *)
(* ------------------------------------------------------------------------- *)

(** The fields of an updated state by [cbn]; [autorewrite] with the lemmas of [S5Fields] goes through the whole goal
    once for each lemma. *)
Local Ltac drain_cbn :=
  cbn [ubsan_halts.Z.DeflateState.ds_strm ubsan_halts.Z.DeflateState.ds_pending_out
    ubsan_halts.Z.DeflateState.ds_pending ubsan_halts.Z.DeflateState.ds_bi_valid ubsan_halts.Z.DeflateState.ds_bi_buf
    ubsan_halts.Z.DeflateState.ds_pending_buf ubsan_halts.Z.DeflateState.ds_sym_next
       ubsan_halts.Z.DeflateState.ds_block_start ubsan_halts.Z.DeflateState.set_strm
         ubsan_halts.Z.DeflateState.set_pending_out ubsan_halts.Z.DeflateState.set_pending
         ubsan_halts.Z.DeflateState.set_bi_valid ubsan_halts.Z.DeflateState.set_bi_buf
         ubsan_halts.Z.DeflateState.set_pending_buf
       ubsan_halts.Z.DeflateState.set_block_start
       ubsan_halts.Z.DeflateState.cs_emit ubsan_halts.Z.DeflateState.cs_input ubsan_halts.Z.DeflateState.cs_next_in
         ubsan_halts.Z.DeflateState.cs_avail_in ubsan_halts.Z.DeflateState.cs_out_rev
         ubsan_halts.Z.DeflateState.cs_avail_out ubsan_halts.Z.DeflateState.cs_total_in
       ubsan_halts.Z.DeflateState.cs_total_out ubsan_halts.Z.DeflateState.cs_data_type
         ubsan_halts.Z.DeflateState.cs_adler ubsan_halts.Z.DeflateState.cset_out_rev
         ubsan_halts.Z.DeflateState.cset_avail_out ubsan_halts.Z.DeflateState.cset_total_out].

Lemma s5_flush_all : forall s, 0 <= ubsan_halts.Z.DeflateState.ds_bi_valid s < 8 ->
  ubsan_halts.Z.DeflateState.ds_pending_out s = 0 ->
  0 < ubsan_halts.Z.DeflateState.ds_pending s < 2 ^ 32 -> ubsan_halts.Z.DeflateState.ds_pending s <=
    ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) ->
  let s' := ubsan_halts.Z.DeflateLz.flush_pending s in
  ubsan_halts.Z.DeflateState.ds_pending s' = 0 /\ ubsan_halts.Z.DeflateState.ds_pending_out s' = 0 /\
    ubsan_halts.Z.DeflateState.ds_bi_valid s' = ubsan_halts.Z.DeflateState.ds_bi_valid s
  /\ ubsan_halts.Z.DeflateState.ds_sym_next s' = ubsan_halts.Z.DeflateState.ds_sym_next s
  /\ ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s') =
    ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) -
    ubsan_halts.Z.DeflateState.ds_pending s
  /\ ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s') = wrap64
    (ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) +
    ubsan_halts.Z.DeflateState.ds_pending s)
  /\ arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf s') = arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf s).
Proof.
  intros s Hbv Hpo Hp Ha. cbv zeta.
  unfold ubsan_halts.Z.DeflateLz.flush_pending, ubsan_halts.Z.Trees.tr_flush_bits, ubsan_halts.Z.Trees.bi_flush. cbv
    zeta.
  replace (ubsan_halts.Z.DeflateState.ds_bi_valid s =? 16) with false by (symmetry; apply Z.eqb_neq; lia).
  replace (8 <=? ubsan_halts.Z.DeflateState.ds_bi_valid s) with false by (symmetry; apply Z.leb_gt; lia).
  cbv beta iota.
  rewrite (wrap32_id (ubsan_halts.Z.DeflateState.ds_pending s)) by lia.
  replace (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) <?
    ubsan_halts.Z.DeflateState.ds_pending s) with false by (symmetry; apply Z.ltb_ge; lia).
  replace (ubsan_halts.Z.DeflateState.ds_pending s =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  cbv beta iota.
  drain_cbn. rewrite Z.sub_diag. cbn [Z.eqb].
  drain_cbn.
  repeat split; reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 6.  Output counters and the direct copy                                   *)
(* ------------------------------------------------------------------------- *)

Lemma dst_counters : forall s t pre_out pre_in k, dst_rel s t pre_out pre_in ->
  0 <= ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) + k < 2 ^ 64 ->
  dst_rel (ubsan_halts.Z.DeflateState.set_strm s (ubsan_halts.Z.DeflateState.cset_total_out
    (ubsan_halts.Z.DeflateState.cset_avail_out (ubsan_halts.Z.DeflateState.ds_strm s)
    (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) - k))
                                            (wrap64 (ubsan_halts.Z.DeflateState.cs_total_out
                                              (ubsan_halts.Z.DeflateState.ds_strm s) + k))))
          (RtDeflate14.setD_strm (RtDeflate14.setZ_availout (RtDeflate14.zs_availout (RtDeflate14.d_strm t) - k)
                           (RtDeflate14.setZ_totalout (RtDeflate14.zs_totalout (RtDeflate14.d_strm t) + k)
                             (RtDeflate14.d_strm t))) t) pre_out pre_in.
Proof.
  intros s t pre_out pre_in k H Hk. rewrite wrap64_id by exact Hk.
  rel_unfold. rt_proj. cbn [RtDeflate14.setZ_availout RtDeflate14.setZ_totalout RtDeflate14.zs_in RtDeflate14.zs_done
    RtDeflate14.zs_out RtDeflate14.zs_availout
                            RtDeflate14.zs_totalin RtDeflate14.zs_totalout RtDeflate14.zs_adler
                              RtDeflate14.zs_datatype].
  drain_cbn.
  and_hyps. and_goal; first [assumption | congruence].
Qed.

Lemma dst_lcopy : forall s t pre_out pre_in k, dst_rel s t pre_out pre_in ->
  0 <= k -> 0 <= RtDeflate14.ls_blockstart (RtDeflate14.d_ls t) -> RtDeflate14.ls_blockstart (RtDeflate14.d_ls t) + k <=
    RtDeflate14.ls_windowsize (RtDeflate14.d_ls t) ->
  0 <= ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) + k < 2 ^ 64 ->
  dst_rel (ubsan_halts.Z.RefDeflStored4.st_lcopy s k)
    (RtDeflate14.setD_ls (RtDeflate14.setL_blockstart (RtDeflate14.ls_blockstart (RtDeflate14.d_ls t) + k)
      (RtDeflate14.d_ls t))
       (RtDeflate14.setD_strm (RtDeflate14.setZ_out (RtDeflate14.zs_out (RtDeflate14.d_strm t)
                                   ++ RtDeflate14.win_take (RtDeflate14.ls_window (RtDeflate14.d_ls t))
                                     (RtDeflate14.ls_blockstart (RtDeflate14.d_ls t)) k)
                        (RtDeflate14.setZ_availout (RtDeflate14.zs_availout (RtDeflate14.d_strm t) - k)
                           (RtDeflate14.setZ_totalout (RtDeflate14.zs_totalout (RtDeflate14.d_strm t) + k)
                             (RtDeflate14.d_strm t)))) t))
    pre_out pre_in.
Proof.
  intros s t pre_out pre_in k H Hk Hb0 Hbk Htk.
  assert (Hsl : arr_slice (ubsan_halts.Z.DeflateState.ds_window s) (ubsan_halts.Z.DeflateState.ds_block_start s) k
                = RtDeflate14.win_take (RtDeflate14.ls_window (RtDeflate14.d_ls t)) (RtDeflate14.ls_blockstart
                  (RtDeflate14.d_ls t)) k).
  { pose proof H as (_ & Hlz & _). pose proof (lzr_win _ _ Hlz) as Rw. rewrite (lzr_bs _ _ Hlz).
    rewrite (arr_rel_slice _ _ _ _ _ k Rw) by lia. reflexivity. }
  unfold ubsan_halts.Z.RefDeflStored4.st_lcopy. rewrite wrap64_id by exact Htk. revert Hsl.
  rel_unfold. intros Hsl. rt_proj.
  cbn [RtDeflate14.d_cfg RtDeflate14.d_status RtDeflate14.d_wrap RtDeflate14.d_lastflush RtDeflate14.d_ts
    RtDeflate14.d_ls RtDeflate14.setD_ls RtDeflate14.d_strm RtDeflate14.setD_strm
       RtDeflate14.setZ_out RtDeflate14.setZ_availout RtDeflate14.setZ_totalout RtDeflate14.zs_in RtDeflate14.zs_done
         RtDeflate14.zs_out RtDeflate14.zs_availout
       RtDeflate14.zs_totalin RtDeflate14.zs_totalout RtDeflate14.zs_adler RtDeflate14.zs_datatype
         RtDeflate14.setL_blockstart RtDeflate14.ls_window RtDeflate14.ls_prev
       RtDeflate14.ls_head RtDeflate14.ls_insh RtDeflate14.ls_blockstart RtDeflate14.ls_matchlen
         RtDeflate14.ls_prevmatch RtDeflate14.ls_matchavail
       RtDeflate14.ls_strstart RtDeflate14.ls_matchstart RtDeflate14.ls_lookahead RtDeflate14.ls_prevlen
         RtDeflate14.ls_insert RtDeflate14.ls_highwater
       RtDeflate14.ls_windowsize].
  drain_cbn.
  and_hyps. and_goal; try first [assumption | congruence].
  match goal with H : RtDeflate14.zs_out (RtDeflate14.d_strm t) = _ |- _ => rewrite H end.
  rewrite <- Hsl. rewrite !rev_append_rev, !app_nil_r, rev_app_distr, rev_involutive.
  rewrite <- app_assoc. reflexivity.
Qed.
