(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.DEmit.DStTail — pair D13 ([deflate_stored]), part 4: the tail ([deflate.c:1757-1798]).

    When the loop stops without having written the last block, both models
    slide the window if the input would not fit ([st_slide3] / the triple [p]
    of [dst_tail]), refill it from the input ([st_fillw] / [read_buf] into the
    window, group M's [dm_read_buf_window]), update [high_water], and emit one
    more stored block from the window if enough is there ([st_final] / the
    last [if] of [dst_tail]).

    RT's [dst_tail] is a single let-tower; [rt_tail_eq] splits it at the same
    seams as S5's own [post_hw_eq] / [post_slide_eq] ([rt_t_slide],
    [rt_t_fill], [RtDeflate14.dst_highwater], [rt_tail_final]), by conversion only.

    Ownership: port-small (group D,                         ).  Reviewer: pc-deflate. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefsG
  Core.Bridge.DMatch.MChainW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelCallC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk ubsan_halts.Z.RefDeflStored5 ubsan_halts.Z.RefDeflStored6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields Core.Bridge.BrBits Core.Bridge.BrFlush.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs
  Core.Bridge.DEmit.BrDFlush Core.Bridge.DEmit.DTrStored Core.Bridge.DEmit.DZHeader Core.Bridge.DEmit.DStKit
  Core.Bridge.DEmit.DStTrip Core.Bridge.DEmit.DStWin.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs
  Core.Bridge.DMatch.MLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DMatch.MReadBuf
  Core.Bridge.DMatch.DMatchIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.LetStep.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(* ------------------------------------------------------------------------- *)
(* 1.  RT's tail at its seams                                                *)
(* ------------------------------------------------------------------------- *)

Definition rt_t_slide (g : Chunk.DeflGeom) (s3 : RtDeflate14.DSt) : RtDeflate14.DSt * Z :=
  let ws := Chunk.dg_w_size g in
  let l3 := RtDeflate14.d_ls s3 in
  let havea := RtDeflate14.ls_windowsize l3 - RtDeflate14.ls_strstart l3 in
  let p := if (Z.ltb havea (Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm s3)))) && (Z.leb ws
    (RtDeflate14.ls_blockstart l3))
           then let ss := RtDeflate14.ls_strstart l3 - ws in
                let l4 := RtDeflate14.setL_strstart ss
                            (RtDeflate14.setL_blockstart (RtDeflate14.ls_blockstart l3 - ws)
                              (RtDeflate14.setL_window (RtDeflate14.win_move 0 ws ss (RtDeflate14.ls_window l3)) l3)) in
                let l5 := if Z.ltb ss (RtDeflate14.ls_insert l4) then RtDeflate14.setL_insert ss l4 else l4 in
                (l5, havea + ws, true)
           else (l3, havea, false) in
  let l6 := fst (fst p) in
  let haveb := snd (fst p) in
  let bumped := snd p in
  let ts6 := if bumped && Z.ltb (PngModel.Trees.ts_matches (RtDeflate14.d_ts s3)) 2
             then PngModel.Trees.set_matches (PngModel.Trees.ts_matches (RtDeflate14.d_ts s3) + 1) (RtDeflate14.d_ts s3)
               else RtDeflate14.d_ts s3 in
  (RtDeflate14.setD_ts ts6 (RtDeflate14.setD_ls l6 s3), haveb).

Definition rt_t_fill (g : Chunk.DeflGeom) (s4 : RtDeflate14.DSt) (haveb : Z) : RtDeflate14.DSt :=
  let ws := Chunk.dg_w_size g in
  let l6 := RtDeflate14.d_ls s4 in
  let have := RtDeflate14.zmin haveb (Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm s4))) in
  if Z.eqb have 0 then s4
  else
    let r2 := RtDeflate14.read_buf (RtDeflate14.d_wrap s4) have (RtDeflate14.d_strm s4) in
    let dat := fst r2 in
    let l7 := RtDeflate14.setL_window (RtDeflate14.win_blit dat (RtDeflate14.ls_strstart l6) (RtDeflate14.ls_window l6))
      l6 in
    let l8 := RtDeflate14.setL_insert (RtDeflate14.ls_insert l7 + RtDeflate14.zmin have (ws - RtDeflate14.ls_insert l7))
                (RtDeflate14.setL_strstart (RtDeflate14.ls_strstart l7 + have) l7) in
    RtDeflate14.setD_ls l8 (RtDeflate14.setD_strm (snd r2) s4).

Definition rt_tail_final (g : Chunk.DeflGeom) (s6 : RtDeflate14.DSt) : RtDeflate14.BlockState * RtDeflate14.DSt :=
  let have2a := Z.shiftr (ZBitsOut.bw_valid (PngModel.Trees.ts_bw (RtDeflate14.d_ts s6)) + 42) 3 in
  let have2 := RtDeflate14.zmin (Chunk.dg_pending_buf_size g - have2a) RtDeflate14.MAX_STORED in
  let mb2 := RtDeflate14.zmin have2 (Chunk.dg_w_size g) in
  let left := RtDeflate14.ls_strstart (RtDeflate14.d_ls s6) - RtDeflate14.ls_blockstart (RtDeflate14.d_ls s6) in
  if (Z.leb mb2 left)
     || ((negb (Z.eqb left 0) || Z.eqb Z_FINISH Base.Z_FINISH) && negb (Z.eqb Z_FINISH Base.Z_NO_FLUSH)
         && (Z.eqb (Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm s6))) 0) && (Z.leb left have2))
  then
    let len := RtDeflate14.zmin left have2 in
    let last := if (Z.eqb Z_FINISH Base.Z_FINISH) && (Z.eqb (Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm s6))) 0)
                   && (Z.eqb len left) then 1 else 0 in
    let dat := RtDeflate14.win_take (RtDeflate14.ls_window (RtDeflate14.d_ls s6)) (RtDeflate14.ls_blockstart
      (RtDeflate14.d_ls s6)) len in
    let s7 := RtDeflate14.setD_ts (PngModel.Trees.tr_stored_block dat len last (RtDeflate14.d_ts s6))
                (RtDeflate14.setD_ls (RtDeflate14.setL_blockstart (RtDeflate14.ls_blockstart (RtDeflate14.d_ls s6) +
                  len) (RtDeflate14.d_ls s6)) s6) in
    let s8 := RtDeflate14.flush_pending s7 in
    (if Z.eqb last 0 then RtDeflate14.NeedMore else RtDeflate14.FinishStarted, s8)
  else (RtDeflate14.NeedMore, s6).

Lemma rt_tail_eq : forall g s3,
  RtDeflate14.dst_tail Z_FINISH g s3
  = rt_tail_final g (RtDeflate14.dst_highwater (rt_t_fill g (fst (rt_t_slide g s3)) (snd (rt_t_slide g s3)))).
Proof.
  intros g s3. cbv beta delta [RtDeflate14.dst_tail].
  lazymatch goal with |- (if ?c then _ else _) = _ => change c with false end. cbv iota.
  (* the slide: both sides hold the same test, so a variable stands for it *)
  do 3 LetStep.drop_let.
  lazymatch goal with |- (let p := ?P in @?b p) = _ =>
    assert (ES : rt_t_slide g s3
      = (RtDeflate14.setD_ts (if snd P && Z.ltb (PngModel.Trees.ts_matches (RtDeflate14.d_ts s3)) 2
                     then PngModel.Trees.set_matches (PngModel.Trees.ts_matches (RtDeflate14.d_ts s3) + 1)
                       (RtDeflate14.d_ts s3) else RtDeflate14.d_ts s3)
           (RtDeflate14.setD_ls (fst (fst P)) s3), snd (fst P))) by reflexivity;
    rewrite ES; clear ES; generalize P end.
  intros p. cbv beta iota delta [fst snd]. do 7 LetStep.drop_let.
  (* the refill and the high-water mark *)
  lazymatch goal with |- _ = ?F (RtDeflate14.dst_highwater ?f) => LetStep.meet_let f end.
  lazymatch goal with |- _ = ?F ?f => LetStep.meet_let f end.
  reflexivity.
Qed.

Lemma cfg_slide : forall g t, RtDeflate14.d_cfg (fst (rt_t_slide g t)) = RtDeflate14.d_cfg t.
Proof. intros g t. reflexivity. Qed.

Lemma cfg_fill : forall g t h, RtDeflate14.d_cfg (rt_t_fill g t h) = RtDeflate14.d_cfg t.
Proof. intros g t h. unfold rt_t_fill. cbv zeta. destruct (_ =? 0); reflexivity. Qed.

Lemma cfg_hw : forall t, RtDeflate14.d_cfg (RtDeflate14.dst_highwater t) = RtDeflate14.d_cfg t.
Proof. intros t. unfold RtDeflate14.dst_highwater. destruct (_ <? _); reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  Small kit                                                             *)
(* ------------------------------------------------------------------------- *)

(** What the trailer pair (D9) needs after the block function. *)
Definition post_ok (s : ubsan_halts.Z.DeflateState.deflate_state) : Prop :=
  ubsan_halts.Z.DeflateState.ds_sym_next s = 0 /\ fp_ok s /\ (ubsan_halts.Z.DeflateState.cs_avail_out
    (ubsan_halts.Z.DeflateState.ds_strm s) <> 0 -> room s 10).

Lemma sti_post_ok_w : forall gw gm s t pre_out pre_in, (sti_g gw gm) s t pre_out pre_in -> post_ok s.
Proof.
  intros gw gm s t pre_out pre_in Si.
  spow.
  pose proof Si as [Hrel Hp Hpo Hbv Hsn Hao Hto Hroom Hc _ _ _ _ _ _ _ _].
  destruct ((rel_view_g gw gm) _ _ _ _ Hrel Hc) as (_ & _ & Epbl & _).
  split; [exact Hsn|]. split; [unfold fp_ok; lia|]. intros _. split; [exact Hpo | lia].
Qed.
(** The original statements, as the [15] / [8] instances (corollary checks). *)
Local Ltac via_g_close := first [ eassumption | lia | reflexivity
  | (apply s5_geom_to_g; eassumption)
  | (apply cfg_facts_to_g; eassumption)
  | (apply mt_inv_to_g; eassumption)
  | (apply (proj1 (pv_cl_is_g _ _ _)); eassumption)
  | (apply em_inv_w_of; eassumption)
  | (apply em_core_b_to_w; eassumption)
  | (apply sti_to_g; eassumption)
  | (apply em_inv_to_g8; [assumption | apply sg_lit_bufsize; assumption]) ].

Lemma sti_post_ok : forall s t pre_out pre_in, sti s t pre_out pre_in -> post_ok s.
Proof.
  intros. first [ eapply (sti_post_ok_w 15 8); via_g_close
    | apply s5_geom_of_g; eapply (sti_post_ok_w 15 8); via_g_close ].
Qed.

Lemma arr_rel_move : forall (a : arr) w n src cnt,
  arr_rel a w 0 n -> arr_len a = n -> 0 <= src -> 0 <= cnt -> src + cnt <= n ->
  arr_rel (arr_blit a 0 a src cnt) (RtDeflate14.win_move 0 src cnt w) 0 n.
Proof.
  intros a w n src cnt H La Hs Hc Hn i Hi.
  rewrite arr_get_blit. unfold RtDeflate14.win_move, arr_inb. cbv beta. rewrite La.
  replace (Z.max 0 cnt) with cnt by lia.
  destruct (Z.leb_spec 0 i); destruct (Z.ltb_spec i (0 + cnt)); destruct (Z.ltb_spec i n); cbn [andb]; try lia.
  - rewrite H by lia. f_equal. lia.
  - apply H. lia.
Qed.

Lemma rt_ts_ls_eta : forall t, RtDeflate14.setD_ts (RtDeflate14.d_ts t) (RtDeflate14.setD_ls (RtDeflate14.d_ls t) t) =
  t.
Proof. intros t. destruct t. reflexivity. Qed.

Lemma rt_ss_bs_win : forall a b w l,
  RtDeflate14.setL_strstart a (RtDeflate14.setL_blockstart b (RtDeflate14.setL_window w l))
  = RtDeflate14.setL_window w (RtDeflate14.setL_strstart a (RtDeflate14.setL_blockstart b l)).
Proof. intros a b w l. destruct l. reflexivity. Qed.

Lemma rt_ls_strm_ls : forall a z b t,
  RtDeflate14.setD_ls a (RtDeflate14.setD_strm z (RtDeflate14.setD_ls b t)) = RtDeflate14.setD_ls a
    (RtDeflate14.setD_strm z t).
Proof. intros a z b t. destruct t. reflexivity. Qed.

Lemma lz_rel_same : forall s t l, RtDeflate14.d_ls t = l -> lz_rel s t -> lz_rel s (RtDeflate14.setD_ls l t).
Proof. intros s t l E H. subst l. rewrite rt_setD_ls_eta. exact H. Qed.

Lemma nonlz_ins_ss : forall X a b, nonlz_view (ubsan_halts.Z.DeflateState.set_insert
  (ubsan_halts.Z.DeflateState.set_strstart X a) b) = nonlz_view X.
Proof. intros. destruct X; reflexivity. Qed.

Lemma nonlz_bs : forall X b, nonlz_view (ubsan_halts.Z.DeflateState.set_block_start X b) = nonlz_view X.
Proof. intros. destruct X; reflexivity. Qed.

Lemma rt_read_buf_bytes : forall w n st x, In x (fst (RtDeflate14.read_buf w n st)) -> 0 <= x < 256.
Proof.
  intros w n st x Hx. unfold RtDeflate14.read_buf in Hx. cbv zeta in Hx.
  match type of Hx with context [if ?c then _ else _] => destruct c end.
  - cbn [fst In] in Hx. contradiction.
  - cbn [fst] in Hx. apply in_map_iff in Hx as (y & <- & _). unfold Base.u8. apply Z.mod_pos_bound. lia.
Qed.

Lemma tsb_biv : forall s buf len last, ubsan_halts.Z.DeflateState.ds_bi_valid (ubsan_halts.Z.Trees.tr_stored_block s buf
  len last) = 0.
Proof.
  intros s buf len last. rewrite tsb_unfold. cbv zeta. unfold tsb_copy.
  destruct (negb (len =? 0)); [destruct buf|]; s5bw; rewrite !biv_put_short;
    unfold ubsan_halts.Z.Trees.bi_windup; cbv zeta; s5bw; reflexivity.
Qed.

(* by [cbn]: [autorewrite] with the lemmas of [S5Fields] goes through the whole goal once for each lemma *)
Ltac s5_lzs :=
  cbn [ubsan_halts.Z.DeflateState.ds_status ubsan_halts.Z.DeflateState.ds_pending_buf
    ubsan_halts.Z.DeflateState.ds_pending_buf_size ubsan_halts.Z.DeflateState.ds_pending_out
    ubsan_halts.Z.DeflateState.ds_pending ubsan_halts.Z.DeflateState.ds_wrap ubsan_halts.Z.DeflateState.ds_gzhead
       ubsan_halts.Z.DeflateState.ds_gzindex ubsan_halts.Z.DeflateState.ds_method
         ubsan_halts.Z.DeflateState.ds_last_flush ubsan_halts.Z.DeflateState.ds_w_size
         ubsan_halts.Z.DeflateState.ds_w_bits ubsan_halts.Z.DeflateState.ds_w_mask ubsan_halts.Z.DeflateState.ds_window
       ubsan_halts.Z.DeflateState.ds_window_size ubsan_halts.Z.DeflateState.ds_prev ubsan_halts.Z.DeflateState.ds_head
         ubsan_halts.Z.DeflateState.ds_ins_h ubsan_halts.Z.DeflateState.ds_hash_size
         ubsan_halts.Z.DeflateState.ds_hash_bits ubsan_halts.Z.DeflateState.ds_hash_mask
       ubsan_halts.Z.DeflateState.ds_hash_shift ubsan_halts.Z.DeflateState.ds_block_start
         ubsan_halts.Z.DeflateState.ds_match_length ubsan_halts.Z.DeflateState.ds_prev_match
         ubsan_halts.Z.DeflateState.ds_match_available
       ubsan_halts.Z.DeflateState.ds_strstart ubsan_halts.Z.DeflateState.ds_match_start
         ubsan_halts.Z.DeflateState.ds_lookahead ubsan_halts.Z.DeflateState.ds_prev_length
         ubsan_halts.Z.DeflateState.ds_max_chain_length
       ubsan_halts.Z.DeflateState.ds_max_lazy_match ubsan_halts.Z.DeflateState.ds_level
         ubsan_halts.Z.DeflateState.ds_strategy ubsan_halts.Z.DeflateState.ds_good_match
         ubsan_halts.Z.DeflateState.ds_nice_match ubsan_halts.Z.DeflateState.ds_dyn_ltree_fc
       ubsan_halts.Z.DeflateState.ds_dyn_ltree_dl ubsan_halts.Z.DeflateState.ds_dyn_dtree_fc
         ubsan_halts.Z.DeflateState.ds_dyn_dtree_dl ubsan_halts.Z.DeflateState.ds_bl_tree_fc
         ubsan_halts.Z.DeflateState.ds_bl_tree_dl
       ubsan_halts.Z.DeflateState.ds_l_max_code ubsan_halts.Z.DeflateState.ds_d_max_code
         ubsan_halts.Z.DeflateState.ds_bl_max_code ubsan_halts.Z.DeflateState.ds_bl_count
         ubsan_halts.Z.DeflateState.ds_heap ubsan_halts.Z.DeflateState.ds_heap_len
       ubsan_halts.Z.DeflateState.ds_heap_max ubsan_halts.Z.DeflateState.ds_depth
         ubsan_halts.Z.DeflateState.ds_lit_bufsize ubsan_halts.Z.DeflateState.ds_sym_next
         ubsan_halts.Z.DeflateState.ds_sym_end ubsan_halts.Z.DeflateState.ds_opt_len
       ubsan_halts.Z.DeflateState.ds_static_len ubsan_halts.Z.DeflateState.ds_matches
         ubsan_halts.Z.DeflateState.ds_insert ubsan_halts.Z.DeflateState.ds_bi_buf
         ubsan_halts.Z.DeflateState.ds_bi_valid ubsan_halts.Z.DeflateState.ds_high_water
         ubsan_halts.Z.DeflateState.ds_self_blk
       ubsan_halts.Z.DeflateState.ds_window_blk ubsan_halts.Z.DeflateState.ds_prev_blk
         ubsan_halts.Z.DeflateState.ds_head_blk ubsan_halts.Z.DeflateState.ds_pending_buf_blk
         ubsan_halts.Z.DeflateState.ds_strm ubsan_halts.Z.DeflateState.set_block_start
       ubsan_halts.Z.DeflateState.set_insert ubsan_halts.Z.DeflateState.set_strstart
         ubsan_halts.Z.DeflateState.set_window ubsan_halts.Z.DeflateState.set_matches
         ubsan_halts.Z.DeflateState.set_strm].

(* ------------------------------------------------------------------------- *)
(* 3.  The slide                                                             *)
(* ------------------------------------------------------------------------- *)

Lemma pair_t_slide_w : forall gw gm s t pre_out pre_in g, (sti_g gw gm) s t pre_out pre_in -> cfg_facts_g gw gm g ->
  let h := wrap32 (ubsan_halts.Z.DeflateState.ds_window_size s - ubsan_halts.Z.DeflateState.ds_strstart s) in
  (sti_g gw gm) (fst (ubsan_halts.Z.RefDeflStored6.st_slide3 s h)) (fst (rt_t_slide g t)) pre_out pre_in
  /\ snd (ubsan_halts.Z.RefDeflStored6.st_slide3 s h) = snd (rt_t_slide g t)
  /\ RtDeflate14.ls_strstart (RtDeflate14.d_ls (fst (rt_t_slide g t))) + snd (rt_t_slide g t) = (2 * 2 ^ gw).
Proof.
  intros gw gm s t pre_out pre_in g Si Hg. cbv zeta.
  spow.
  pose proof Si as [Hrel Hp Hpo Hbv Hsn Hao Hto Hroom Hc Hrb Hwsz Hbs Hss Hdone Hinl Hwin Hins].
  destruct ((rel_view_g gw gm) _ _ _ _ Hrel Hc)
    as (Ews & _ & _ & Ewsz & Ewl & Ess & Ebs & _ & Eai & _ & _ & Eins & _ & Emt & _).
  pose proof ((cfg_w_size _ _) _ Hg) as Cws.
  pose proof Hrel as (_ & Hlz & _). pose proof (lzr_win _ _ Hlz) as Rw. pose proof (lzr_wlen _ _ Hlz) as Lw.
  pose proof (proj1 (m_dst_split _ _ _ _) Hrel) as [_ Hnl].
  unfold ubsan_halts.Z.RefDeflStored6.st_slide3, rt_t_slide. cbv zeta. rewrite Ewsz, Ess, Ews, Ebs, Eai, Cws, Hwsz.
  rewrite (wrap32_id ((2 * 2 ^ gw) - RtDeflate14.ls_strstart (RtDeflate14.d_ls t))) by lia.
  destruct (((2 * 2 ^ gw) - RtDeflate14.ls_strstart (RtDeflate14.d_ls t) <? Chunk.zlen (RtDeflate14.zs_in
    (RtDeflate14.d_strm t)))
            && ((2 ^ gw) <=? RtDeflate14.ls_blockstart (RtDeflate14.d_ls t))) eqn:C.
  2: { cbn [fst snd andb]. rewrite rt_ts_ls_eta. split; [exact Si|]. split; [reflexivity|]. lia. }
  apply andb_true_iff in C as [C1 C2]. apply Z.ltb_lt in C1. apply Z.leb_le in C2.
  cbn [fst snd andb].
  match goal with |- context [ubsan_halts.Z.DeflateState.set_window ?A ?W] => remember
    (ubsan_halts.Z.DeflateState.set_window A W) as X3 eqn:EX3 end.
  assert (FX : ubsan_halts.Z.DeflateState.ds_matches X3 = PngModel.Trees.ts_matches (RtDeflate14.d_ts t)
               /\ ubsan_halts.Z.DeflateState.ds_strstart X3 = RtDeflate14.ls_strstart (RtDeflate14.d_ls t) - (2 ^ gw)
               /\ ubsan_halts.Z.DeflateState.ds_insert X3 = RtDeflate14.ls_insert (RtDeflate14.d_ls t) /\
                 ubsan_halts.Z.DeflateState.ds_w_size X3 = (2 ^ gw)).
  { subst X3. s5_lzs. rewrite ?Ess, ?Ews. split; [exact Emt|]. split; [reflexivity|]. split; [exact Eins | reflexivity]. }
  destruct FX as (FXm & FXs & FXi & FXw).
  assert (Fr : ubsan_halts.Z.DeflateState.ds_pending X3 = 0 /\ ubsan_halts.Z.DeflateState.ds_pending_out X3 = 0 /\
    ubsan_halts.Z.DeflateState.ds_bi_valid X3 = ubsan_halts.Z.DeflateState.ds_bi_valid s
               /\ ubsan_halts.Z.DeflateState.ds_sym_next X3 = 0 /\ ubsan_halts.Z.DeflateState.ds_strm X3 =
                 ubsan_halts.Z.DeflateState.ds_strm s
               /\ arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf X3) = arr_len
                 (ubsan_halts.Z.DeflateState.ds_pending_buf s)).
  { subst X3. s5_lzs. repeat split; first [assumption | reflexivity]. }
  destruct Fr as (P1 & P2 & P3 & P4 & P5 & P6).
  assert (Hlz3 : lz_rel X3 (RtDeflate14.setD_ls (RtDeflate14.setL_strstart (RtDeflate14.ls_strstart (RtDeflate14.d_ls t)
    - (2 ^ gw))
                    (RtDeflate14.setL_blockstart (RtDeflate14.ls_blockstart (RtDeflate14.d_ls t) - (2 ^ gw))
                       (RtDeflate14.setL_window (RtDeflate14.win_move 0 (2 ^ gw) (RtDeflate14.ls_strstart
                         (RtDeflate14.d_ls t) - (2 ^ gw))
                          (RtDeflate14.ls_window (RtDeflate14.d_ls t))) (RtDeflate14.d_ls t)))) t)).
  { subst X3. rewrite rt_ss_bs_win.
    apply lz_set_window.
    - apply lz_set_strstart; [|s5_lzs; rewrite ?Ess, ?Ews; reflexivity].
      apply lz_set_block_start; [rewrite rt_setD_ls_eta; exact Hlz | reflexivity].
    - rewrite arr_len_blit. s5_lzs. reflexivity.
    - s5_lzs. rewrite ?Ess, ?Ews. rt_lz. rewrite Hwsz in Rw |- *.
      apply arr_rel_move; [exact Rw | rewrite Lw; exact Hwsz | lia | lia | lia]. }
  assert (Eli : RtDeflate14.ls_insert (RtDeflate14.setL_strstart (RtDeflate14.ls_strstart (RtDeflate14.d_ls t) - (2 ^
    gw))
                  (RtDeflate14.setL_blockstart (RtDeflate14.ls_blockstart (RtDeflate14.d_ls t) - (2 ^ gw))
                     (RtDeflate14.setL_window (RtDeflate14.win_move 0 (2 ^ gw) (RtDeflate14.ls_strstart
                       (RtDeflate14.d_ls t) - (2 ^ gw))
                        (RtDeflate14.ls_window (RtDeflate14.d_ls t))) (RtDeflate14.d_ls t))))
                = RtDeflate14.ls_insert (RtDeflate14.d_ls t)) by reflexivity.
  rewrite Eli. rewrite FXm.
  destruct (Z.ltb_spec (PngModel.Trees.ts_matches (RtDeflate14.d_ts t)) 2) as [M|M]; cbv beta iota; s5_lzs; rewrite
    ?FXs, ?FXi;
    destruct (Z.ltb_spec (RtDeflate14.ls_strstart (RtDeflate14.d_ls t) - (2 ^ gw)) (RtDeflate14.ls_insert
      (RtDeflate14.d_ls t))) as [I|I];
    cbv beta iota; s5_lzs; rewrite ?FXw;
    (split; [|split; [rewrite wrap32_id by lia; reflexivity | rt_lz; lia]]);
    (apply (mkSti_g gw gm);
     [ first [apply (dst_step_0 s) | apply (dst_step_m s)];
       [ exact Hrel
       | rewrite EX3; destruct s; reflexivity
       | first [ apply lz_set_insert; [apply lz_rel_matches; exact Hlz3 | reflexivity]
               | apply lz_rel_matches; exact Hlz3
               | apply lz_set_insert; [exact Hlz3 | reflexivity]
               | exact Hlz3 ] ]
     | s5_lzs; rewrite ?P5, ?P6; rt_lz;
       try first [assumption | lia | eapply rb_ok_frame; [| | | eassumption]; reflexivity
                 | intros i Hi; apply (win_move_bytes_w gw); [exact Hwin | lia | lia | exact Hi]] ..]).
Qed.
(* Corollary of the general lemma above. *)
Lemma pair_t_slide : forall s t pre_out pre_in g, sti s t pre_out pre_in -> cfg_facts g ->
  let h := wrap32 (ubsan_halts.Z.DeflateState.ds_window_size s - ubsan_halts.Z.DeflateState.ds_strstart s) in
  sti (fst (ubsan_halts.Z.RefDeflStored6.st_slide3 s h)) (fst (rt_t_slide g t)) pre_out pre_in
  /\ snd (ubsan_halts.Z.RefDeflStored6.st_slide3 s h) = snd (rt_t_slide g t)
  /\ RtDeflate14.ls_strstart (RtDeflate14.d_ls (fst (rt_t_slide g t))) + snd (rt_t_slide g t) = 65536.
Proof.
  intros s t pre_out pre_in g Si Hg. cbv zeta.
  destruct (pair_t_slide_w 15 8 s t pre_out pre_in g (sti_to_g _ _ _ _ Si) (cfg_facts_to_g g Hg)) as (S & E1 & E2).
  split; [|split; [exact E1 | exact E2]].
  destruct S. constructor; try assumption.
  apply cfg_facts_of_g; [assumption|]. rewrite cfg_slide. exact (cf_wrap _ (si_cfg _ _ _ _ Si)).
Qed.

(* ------------------------------------------------------------------------- *)
(* 4.  The refill                                                            *)
(* ------------------------------------------------------------------------- *)

Lemma pair_fill_w : forall gw gm s t pre_out pre_in n, (sti_g gw gm) s t pre_out pre_in ->
  0 < n <= ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s) -> RtDeflate14.ls_strstart
    (RtDeflate14.d_ls t) + n <= (2 * 2 ^ gw) ->
  let r := RtDeflate14.read_buf (RtDeflate14.d_wrap t) n (RtDeflate14.d_strm t) in
  let l7 := RtDeflate14.setL_window (RtDeflate14.win_blit (fst r) (RtDeflate14.ls_strstart (RtDeflate14.d_ls t))
    (RtDeflate14.ls_window (RtDeflate14.d_ls t)))
              (RtDeflate14.d_ls t) in
  let l8 := RtDeflate14.setL_insert (RtDeflate14.ls_insert l7 + RtDeflate14.zmin n ((2 ^ gw) - RtDeflate14.ls_insert
    l7))
              (RtDeflate14.setL_strstart (RtDeflate14.ls_strstart l7 + n) l7) in
  (sti_g gw gm) (ubsan_halts.Z.RefDeflStored6.st_fillw s n) (RtDeflate14.setD_ls l8 (RtDeflate14.setD_strm (snd r)
    (RtDeflate14.setD_ls l7 t))) pre_out pre_in.
Proof.
  intros gw gm s t pre_out pre_in n Si Hn Hsn. cbv zeta.
  spow.
  pose proof Si as [Hrel Hp Hpo Hbv Hsn0 Hao Hto Hroom Hc Hrb Hwsz Hbs Hss Hdone Hinl Hwin Hins].
  destruct ((rel_view_g gw gm) _ _ _ _ Hrel Hc)
    as (Ews & _ & Epbl & _ & _ & Ess & _ & _ & Eai & _ & _ & Eins & _ & _ & _).
  pose proof (zlen_done_rel _ _ _ _ Hrel) as D0.
  destruct (DMatchIface.dm_read_buf_window s t pre_out pre_in (RtDeflate14.ls_strstart (RtDeflate14.d_ls t)) n Hrel Hrb
              ltac:(lia) ltac:(lia) ltac:(rewrite Hwsz; lia)) as (_ & A2 & A3 & _).
  pose proof (MReadBuf.m_s5_read_buf_window_eq s (RtDeflate14.ls_strstart (RtDeflate14.d_ls t)) n) as E5. cbv zeta in
    E5.
  replace (Z.min n (ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s))) with n in E5 by lia.
    specialize (E5 ltac:(lia)).
  rewrite E5 in A2. cbn [fst] in A2.
  destruct (MReadBuf.m_s5_rb_strm_fields (ubsan_halts.Z.DeflateState.ds_strm s) (ubsan_halts.Z.DeflateState.ds_wrap s) n
    []) as (R1 & R2 & R3 & _ & R5 & _ & R7 & _).
  unfold ubsan_halts.Z.RefDeflStored6.st_fillw. replace (negb (n =? 0)) with true by (symmetry; apply negb_true_iff,
    Z.eqb_neq; lia).
  rewrite Ess, E5. cbv beta iota zeta. s5_lzs. rewrite ?Ess, ?Ews, ?Eins.
  assert (H6 : dst_rel
     (ubsan_halts.Z.DeflateState.set_insert
        (ubsan_halts.Z.DeflateState.set_strstart (ubsan_halts.Z.DeflateState.set_strm
          (ubsan_halts.Z.DeflateState.set_window s (arr_upd (ubsan_halts.Z.DeflateState.ds_window s)
          (RtDeflate14.ls_strstart (RtDeflate14.d_ls t))
                                (arr_slice (ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm s))
                                  (ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm s)) n)))
                          (MReadBuf.s5_rb_strm (ubsan_halts.Z.DeflateState.ds_strm s)
                            (ubsan_halts.Z.DeflateState.ds_wrap s) n []))
           (RtDeflate14.ls_strstart (RtDeflate14.d_ls t) + n))
        (RtDeflate14.ls_insert (RtDeflate14.d_ls t) + ubsan_halts.Z.DeflateBlk.MIN n (wrap32 ((2 ^ gw) -
          RtDeflate14.ls_insert (RtDeflate14.d_ls t)))))
     (RtDeflate14.setD_ls
        (RtDeflate14.setL_insert
           (RtDeflate14.ls_insert (RtDeflate14.setL_window (RtDeflate14.win_blit (fst (RtDeflate14.read_buf
             (RtDeflate14.d_wrap t) n (RtDeflate14.d_strm t)))
                 (RtDeflate14.ls_strstart (RtDeflate14.d_ls t)) (RtDeflate14.ls_window (RtDeflate14.d_ls t)))
                   (RtDeflate14.d_ls t))
            + RtDeflate14.zmin n ((2 ^ gw) - RtDeflate14.ls_insert (RtDeflate14.setL_window (RtDeflate14.win_blit (fst
              (RtDeflate14.read_buf (RtDeflate14.d_wrap t) n (RtDeflate14.d_strm t)))
                 (RtDeflate14.ls_strstart (RtDeflate14.d_ls t)) (RtDeflate14.ls_window (RtDeflate14.d_ls t)))
                   (RtDeflate14.d_ls t))))
           (RtDeflate14.setL_strstart
              (RtDeflate14.ls_strstart (RtDeflate14.setL_window (RtDeflate14.win_blit (fst (RtDeflate14.read_buf
                (RtDeflate14.d_wrap t) n (RtDeflate14.d_strm t)))
                 (RtDeflate14.ls_strstart (RtDeflate14.d_ls t)) (RtDeflate14.ls_window (RtDeflate14.d_ls t)))
                   (RtDeflate14.d_ls t)) + n)
              (RtDeflate14.setL_window (RtDeflate14.win_blit (fst (RtDeflate14.read_buf (RtDeflate14.d_wrap t) n
                (RtDeflate14.d_strm t)))
                 (RtDeflate14.ls_strstart (RtDeflate14.d_ls t)) (RtDeflate14.ls_window (RtDeflate14.d_ls t)))
                   (RtDeflate14.d_ls t))))
        (RtDeflate14.setD_strm (snd (RtDeflate14.read_buf (RtDeflate14.d_wrap t) n (RtDeflate14.d_strm t)))
           (RtDeflate14.setD_ls (RtDeflate14.setL_window (RtDeflate14.win_blit (fst (RtDeflate14.read_buf
             (RtDeflate14.d_wrap t) n (RtDeflate14.d_strm t)))
                 (RtDeflate14.ls_strstart (RtDeflate14.d_ls t)) (RtDeflate14.ls_window (RtDeflate14.d_ls t)))
                   (RtDeflate14.d_ls t)) t)))
     pre_out pre_in).
  { apply (m_lz_step _ _ _ _ _ _ A2); [apply nonlz_ins_ss|].
    apply lz_set_insert; [|rt_lz; unfold ubsan_halts.Z.DeflateBlk.MIN, RtDeflate14.zmin; rewrite wrap32_id by lia;
      reflexivity].
    apply lz_set_strstart; [|rt_lz; reflexivity].
    apply lz_rel_same; [reflexivity | exact (proj1 (proj2 A2))]. }
  pose proof (zlen_done_rel _ _ _ _ H6) as D1.
  pose proof ((rel_view_g gw gm) _ _ _ _ H6) as V6. cbn [RtDeflate14.d_cfg RtDeflate14.setD_ls RtDeflate14.setD_strm] in
    V6.
  specialize (V6 Hc). destruct V6 as (_ & _ & _ & _ & _ & _ & _ & _ & Eai1 & _).
  autorewrite with s5f_block_start s5f_insert s5f_strstart s5f_window s5f_matches s5f_strm in D1, Eai1.
  cbn [RtDeflate14.d_strm RtDeflate14.setD_ls RtDeflate14.setD_strm] in D1, Eai1.
  rewrite R2 in D1. rewrite R3 in Eai1.
  apply (mkSti_g gw gm); [exact H6 | s5_lzs; rewrite ?R5, ?R7; rt_lz; cbn [RtDeflate14.d_strm RtDeflate14.setD_strm
    RtDeflate14.setD_ls];
                           try first [assumption | lia] ..].
  all: first [ eapply rb_ok_frame; [| | | exact A3]; reflexivity
             | intros i Hi; apply win_blit_bytes; [apply rt_read_buf_bytes | apply Hwin; exact Hi]
             | unfold RtDeflate14.zmin; destruct (Z.ltb_spec ((2 ^ gw) - RtDeflate14.ls_insert (RtDeflate14.d_ls t)) n);
               lia ].
Qed.
(* Corollary of the general lemma above. *)
Lemma pair_fill : forall s t pre_out pre_in n, sti s t pre_out pre_in ->
  0 < n <= ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s) -> RtDeflate14.ls_strstart
    (RtDeflate14.d_ls t) + n <= 65536 ->
  let r := RtDeflate14.read_buf (RtDeflate14.d_wrap t) n (RtDeflate14.d_strm t) in
  let l7 := RtDeflate14.setL_window (RtDeflate14.win_blit (fst r) (RtDeflate14.ls_strstart (RtDeflate14.d_ls t))
    (RtDeflate14.ls_window (RtDeflate14.d_ls t)))
              (RtDeflate14.d_ls t) in
  let l8 := RtDeflate14.setL_insert (RtDeflate14.ls_insert l7 + RtDeflate14.zmin n (32768 - RtDeflate14.ls_insert l7))
              (RtDeflate14.setL_strstart (RtDeflate14.ls_strstart l7 + n) l7) in
  sti (ubsan_halts.Z.RefDeflStored6.st_fillw s n) (RtDeflate14.setD_ls l8 (RtDeflate14.setD_strm (snd r)
    (RtDeflate14.setD_ls l7 t))) pre_out pre_in.
Proof.
  intros s t pre_out pre_in n Si Hn Hsn.
  pose proof (pair_fill_w 15 8 s t pre_out pre_in n (sti_to_g _ _ _ _ Si) Hn Hsn) as S.
  cbv zeta in S |- *.
  destruct S. constructor; try assumption.
  apply cfg_facts_of_g; [assumption|]. exact (cf_wrap _ (si_cfg _ _ _ _ Si)).
Qed.

Lemma pair_t_fill_w : forall gw gm s t pre_out pre_in g h, (sti_g gw gm) s t pre_out pre_in -> cfg_facts_g gw gm g -> 0 <= h ->
  RtDeflate14.ls_strstart (RtDeflate14.d_ls t) + h <= (2 * 2 ^ gw) ->
  (sti_g gw gm) (ubsan_halts.Z.RefDeflStored6.st_fillw s (ubsan_halts.Z.RefDeflStored5.fmin h
    (ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s)))) (rt_t_fill g t h) pre_out pre_in.
Proof.
  intros gw gm s t pre_out pre_in g h Si Hg Hh Hsh.
  spow.
  pose proof Si as [Hrel _ _ _ _ _ _ _ Hc _ _ _ _ _ _ _ _].
  destruct ((rel_view_g gw gm) _ _ _ _ Hrel Hc) as (_ & _ & _ & _ & _ & _ & _ & _ & Eai & _).
  pose proof ((cfg_w_size _ _) _ Hg) as Cws.
  unfold rt_t_fill. cbv zeta. rewrite Cws, <- Eai.
  change (ubsan_halts.Z.RefDeflStored5.fmin h (ubsan_halts.Z.DeflateState.cs_avail_in
    (ubsan_halts.Z.DeflateState.ds_strm s))) with (RtDeflate14.zmin h (ubsan_halts.Z.DeflateState.cs_avail_in
    (ubsan_halts.Z.DeflateState.ds_strm s))).
  assert (Hn : 0 <= RtDeflate14.zmin h (ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s))
    <= h
               /\ RtDeflate14.zmin h (ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s)) <=
                 ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s)).
  { pose proof ((si_rel_g gw gm) _ _ _ _ Si) as (_ & _ & _ & _ & _ & Hst). unfold strm_rel in Hst. cbv zeta in Hst.
    unfold RtDeflate14.zmin. destruct (Z.ltb_spec (ubsan_halts.Z.DeflateState.cs_avail_in
      (ubsan_halts.Z.DeflateState.ds_strm s)) h); lia. }
  revert Hn. generalize (RtDeflate14.zmin h (ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm
    s))) as n. intros n Hn.
  destruct (Z.eqb_spec n 0) as [N0|N0].
  - subst n. unfold ubsan_halts.Z.RefDeflStored6.st_fillw. cbn [negb Z.eqb]. exact Si.
  - pose proof ((pair_fill_w gw gm) s t pre_out pre_in n Si ltac:(lia) ltac:(lia)) as H. cbv zeta in H.
    rewrite rt_ls_strm_ls in H. exact H.
Qed.
(* Corollary of the general lemma above. *)
Lemma pair_t_fill : forall s t pre_out pre_in g h, sti s t pre_out pre_in -> cfg_facts g -> 0 <= h ->
  RtDeflate14.ls_strstart (RtDeflate14.d_ls t) + h <= 65536 ->
  sti (ubsan_halts.Z.RefDeflStored6.st_fillw s (ubsan_halts.Z.RefDeflStored5.fmin h
    (ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s)))) (rt_t_fill g t h) pre_out pre_in.
Proof.
  intros s t pre_out pre_in g h Si Hg Hh Hsh.
  pose proof (pair_t_fill_w 15 8 s t pre_out pre_in g h (sti_to_g _ _ _ _ Si) (cfg_facts_to_g g Hg) Hh Hsh) as S.
  destruct S. constructor; try assumption.
  apply cfg_facts_of_g; [assumption|]. rewrite cfg_fill. exact (cf_wrap _ (si_cfg _ _ _ _ Si)).
Qed.

(* ------------------------------------------------------------------------- *)
(* 5.  The last block from the window                                        *)
(* ------------------------------------------------------------------------- *)

Lemma pair_final_w : forall gw gm s t pre_out pre_in g, (sti_g gw gm) s t pre_out pre_in -> cfg_facts_g gw gm g ->
  bs_of (snd (ubsan_halts.Z.RefDeflStored6.st_final s Z_FINISH)) = fst (rt_tail_final g t)
  /\ dst_rel (fst (ubsan_halts.Z.RefDeflStored6.st_final s Z_FINISH)) (snd (rt_tail_final g t)) pre_out pre_in
  /\ post_ok (fst (ubsan_halts.Z.RefDeflStored6.st_final s Z_FINISH)).
Proof.
  intros gw gm s t pre_out pre_in g Si Hg.
  spow.
  pose proof Si as [Hrel Hp Hpo Hbv Hsn Hao Hto Hroom Hc Hrb Hwsz Hbs Hss Hdone Hinl Hwin Hins].
  destruct ((rel_view_g gw gm) _ _ _ _ Hrel Hc)
    as (Ews & Epbs & Epbl & _ & _ & Ess & Ebs & _ & Eai & Eao & Eto & _ & _ & _ & Ebv).
  pose proof ((cfg_w_size _ _) _ Hg) as Cws. pose proof ((cfg_pbs _ _) _ Hg) as Cpbs.
  (* J2-M6: [h] = (bi_valid + 42) >> 3 header bytes, 5 or 6 (was 5 at bi_valid 0) *)
  pose proof (hb_range _ Hbv) as HB.
  (* B1: the block budget [have] = MIN (pending_buf_size - h) MAX_STORED and [min_block] = MIN have w_size stay
     symbolic (HV, MB); at (15, 8) they were 65536 - h and 32768.  At memory level 9 the budget is MAX_STORED. *)
  set (PB := 2 ^ (gm + 6) * 4) in *.
  assert (PBb : 512 <= PB <= 131072) by (unfold PB; lia).
  assert (Eth : ubsan_halts.Z.RefDeflStored5.t_have s = RtDeflate14.zmin (PB - hb
    (ubsan_halts.Z.DeflateState.ds_bi_valid s)) RtDeflate14.MAX_STORED).
  { unfold ubsan_halts.Z.RefDeflStored5.t_have, ubsan_halts.Z.DeflateBlk.MIN, ubsan_halts.Z.DeflateState.MAX_STORED,
    RtDeflate14.zmin, RtDeflate14.MAX_STORED. rewrite Epbs.
    change (Z.shiftr (ubsan_halts.Z.DeflateState.ds_bi_valid s + 42) 3) with (hb (ubsan_halts.Z.DeflateState.ds_bi_valid
      s)). reflexivity. }
  assert (Etm : ubsan_halts.Z.RefDeflStored5.t_mb s = RtDeflate14.zmin (RtDeflate14.zmin (PB - hb
    (ubsan_halts.Z.DeflateState.ds_bi_valid s)) RtDeflate14.MAX_STORED) (2 ^ gw)).
  { unfold ubsan_halts.Z.RefDeflStored5.t_mb. rewrite Eth, Ews. unfold ubsan_halts.Z.DeflateBlk.MIN, RtDeflate14.zmin.
    reflexivity. }
  unfold ubsan_halts.Z.RefDeflStored6.st_final, rt_tail_final. cbv zeta.
  rewrite Eth, Etm, <- Ebv, Cpbs, Cws.
  change (Z.shiftr (ubsan_halts.Z.DeflateState.ds_bi_valid s + 42) 3) with (hb (ubsan_halts.Z.DeflateState.ds_bi_valid
    s)).
  change (2 ^ (gm + 6) * 4) with PB.
  set (h := hb (ubsan_halts.Z.DeflateState.ds_bi_valid s)) in *.
  assert (HVb : 0 < RtDeflate14.zmin (PB - h) RtDeflate14.MAX_STORED <= PB - h /\ RtDeflate14.zmin (PB - h)
    RtDeflate14.MAX_STORED <= 65535).
  { unfold RtDeflate14.zmin, RtDeflate14.MAX_STORED. destruct (Z.ltb_spec 65535 (PB - h)); lia. }
  remember (RtDeflate14.zmin (PB - h) RtDeflate14.MAX_STORED) as HV eqn:EHV.
  assert (MBb : 0 < RtDeflate14.zmin HV (2 ^ gw) <= HV /\ RtDeflate14.zmin HV (2 ^ gw) <= 2 ^ gw).
  { unfold RtDeflate14.zmin. destruct (Z.ltb_spec (2 ^ gw) HV); lia. }
  remember (RtDeflate14.zmin HV (2 ^ gw)) as MB eqn:EMB.
  rewrite (wrap32_id (ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_block_start s)) by lia.
  rewrite <- Ess, <- Ebs, <- Eai.
  rewrite ?fin_eq_rt, ?fin_nf_rt, ?fin_eq_s5, ?fin_nf_s5.
  unfold ubsan_halts.Z.DeflateBlk.MIN, RtDeflate14.zmin.
  match goal with |- context [if ?c then _ else (RtDeflate14.NeedMore, t)] => destruct c eqn:Cf end.
  2: { cbn [fst snd bs_of]. split; [reflexivity|]. split; [exact Hrel | exact ((sti_post_ok_w gw gm) _ _ _ _ Si)]. }
  remember (if HV <? ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_block_start s then HV
            else ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_block_start s) as LEN
              eqn:HLEN.
  assert (HL : 0 <= LEN <= HV /\ LEN <= ubsan_halts.Z.DeflateState.ds_strstart s -
    ubsan_halts.Z.DeflateState.ds_block_start s)
    by (subst LEN; destruct (Z.ltb_spec HV (ubsan_halts.Z.DeflateState.ds_strstart s -
      ubsan_halts.Z.DeflateState.ds_block_start s)); lia).
  remember (if true && (ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s) =? 0) && (LEN =?
    ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_block_start s)
            then 1 else 0) as LAST eqn:HLAST.
  destruct (send_bits3_b s (Z.shiftl ubsan_halts.Z.DeflateState.STORED_BLOCK 1 + LAST) Hbv) as (SB1 & SB2).
  destruct (bi_windup_b (ubsan_halts.Z.Trees.send_bits s (Z.shiftl ubsan_halts.Z.DeflateState.STORED_BLOCK 1 + LAST) 3)
    ltac:(lia)) as (BW1 & _).
  pose proof (tsb_pending s (Some (ubsan_halts.Z.DeflateState.ds_block_start s)) LEN LAST) as TP0. rewrite BW1, SB1,
    SB2, Hp in TP0.
  assert (TP : ubsan_halts.Z.DeflateState.ds_pending (ubsan_halts.Z.Trees.tr_stored_block s (Some
    (ubsan_halts.Z.DeflateState.ds_block_start s)) LEN LAST) = h + LEN)
    by (rewrite TP0; pose proof (hb_split _ Hbv); unfold h; lia).
  clear TP0.
  assert (Hsrc : stored_src_rt t (Some (ubsan_halts.Z.DeflateState.ds_block_start s)) LEN
                   (RtDeflate14.win_take (RtDeflate14.ls_window (RtDeflate14.d_ls t))
                     (ubsan_halts.Z.DeflateState.ds_block_start s) LEN)).
  { unfold stored_src_rt. split; [lia|]. split; [lia|]. split; [reflexivity|]. intros i Hi. apply Hwin. lia. }
  destruct (pair_tr_stored_block s t pre_out pre_in (Some (ubsan_halts.Z.DeflateState.ds_block_start s)) LEN LAST
              (RtDeflate14.win_take (RtDeflate14.ls_window (RtDeflate14.d_ls t))
                (ubsan_halts.Z.DeflateState.ds_block_start s) LEN) Hrel Hsn Hpo
              ltac:(lia) ltac:(lia) Hsrc) as (H1 & Hpo1 & Hsn1).
  pose proof (bw4_tr_stored_block s (Some (ubsan_halts.Z.DeflateState.ds_block_start s)) LEN LAST ltac:(lia)) as F1.
  destruct (bw4_proj _ _ F1) as (_ & Est1 & _ & _).
  assert (Ebs1 : ubsan_halts.Z.DeflateState.ds_block_start (ubsan_halts.Z.Trees.tr_stored_block s (Some
    (ubsan_halts.Z.DeflateState.ds_block_start s)) LEN LAST) = ubsan_halts.Z.DeflateState.ds_block_start s)
    by (destruct F1 as (E & _); rewrite E; unfold set4; s5bw; reflexivity).
  assert (L1 : arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf (ubsan_halts.Z.Trees.tr_stored_block s (Some
    (ubsan_halts.Z.DeflateState.ds_block_start s)) LEN LAST)) = PB)
    by (destruct F1 as (_ & L & _); lia).
  pose proof (tsb_biv s (Some (ubsan_halts.Z.DeflateState.ds_block_start s)) LEN LAST) as V1.
  clear F1.
  revert H1 Hpo1 Hsn1 Est1 Ebs1 L1 V1 TP.
  generalize (ubsan_halts.Z.Trees.tr_stored_block s (Some (ubsan_halts.Z.DeflateState.ds_block_start s)) LEN LAST) as
    x1.
  generalize (PngModel.Trees.tr_stored_block (RtDeflate14.win_take (RtDeflate14.ls_window (RtDeflate14.d_ls t))
    (ubsan_halts.Z.DeflateState.ds_block_start s) LEN) LEN LAST
                (RtDeflate14.d_ts t)) as ts1.
  intros ts1 x1 H1 Hpo1 Hsn1 Est1 Ebs1 L1 V1 TP.
  rewrite Ebs1.
  (* the block start moves past the block, then the flush *)
  remember (RtDeflate14.setD_ts ts1 (RtDeflate14.setD_ls (RtDeflate14.setL_blockstart
    (ubsan_halts.Z.DeflateState.ds_block_start s + LEN) (RtDeflate14.d_ls t)) t))
    as T2 eqn:ET2.
  remember (ubsan_halts.Z.DeflateState.set_block_start x1 (ubsan_halts.Z.DeflateState.ds_block_start s + LEN)) as x2
    eqn:EX2.
  assert (H2 : dst_rel x2 T2 pre_out pre_in).
  { subst x2 T2. rewrite <- rt_ls_ts. apply (m_lz_step _ _ _ _ _ _ H1); [apply nonlz_bs|].
    apply lz_set_block_start; [|reflexivity].
    apply lz_rel_same; [reflexivity | exact (proj1 (proj2 H1))]. }
  assert (Fx2 : ubsan_halts.Z.DeflateState.ds_pending x2 = h + LEN /\ ubsan_halts.Z.DeflateState.ds_pending_out x2 = 0
    /\ ubsan_halts.Z.DeflateState.ds_bi_valid x2 = 0
                /\ ubsan_halts.Z.DeflateState.ds_sym_next x2 = 0 /\ ubsan_halts.Z.DeflateState.ds_strm x2 =
                  ubsan_halts.Z.DeflateState.ds_strm s
                /\ arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf x2) = PB).
  { subst x2. autorewrite with s5f_block_start. repeat split; first [lia | assumption]. }
  destruct Fx2 as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6).
  assert (ET2s : RtDeflate14.d_strm T2 = RtDeflate14.d_strm t) by (subst T2; reflexivity).
  assert (ET2c : RtDeflate14.d_cfg T2 = RtDeflate14.d_cfg t) by (subst T2; reflexivity).
  assert (Hok2 : fp_ok x2) by (unfold fp_ok; rewrite Q5, Q6; lia).
  assert (Hfr2 : flush_room x2) by (left; lia).
  pose proof (dst_flush_pending x2 T2 pre_out pre_in H2 Q4 Hfr2 Hok2) as H3.
  cbn [fst snd].
  split; [destruct (LAST =? 0); reflexivity|]. split; [exact H3|].
  destruct (rt_flush_pending_frame T2) as (G1 & _).
  assert (Hc3 : cfg_facts_g gw gm (RtDeflate14.d_cfg (RtDeflate14.flush_pending T2))) by (rewrite G1, ET2c; exact Hc).
  destruct ((rel_view_g gw gm) _ _ _ _ H3 Hc3) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Eao3 & Eto3 & _).
  assert (Hav2 : 0 <= RtDeflate14.zs_availout (RtDeflate14.d_strm T2)) by (rewrite ET2s, <- Eao; lia).
  destruct (rt_flush_pending_out T2 Hav2) as (O1 & O2 & O3).
  rewrite ET2s in O2, O3.
  split; [rewrite flush_sym_next; exact Q4|]. split.
  - unfold fp_ok. rewrite flush_pending_pb_len, Q6, Eao3, Eto3. lia.
  - intros Hne. destruct (flush_pending_drained x2 Q2 ltac:(lia) ltac:(lia) ltac:(lia) Hne) as (D1 & D2 & _).
    split; [exact D2|]. rewrite D1, flush_pending_pb_len, Q6. lia.
Qed.
Lemma pair_final : forall s t pre_out pre_in g, sti s t pre_out pre_in -> cfg_facts g ->
  bs_of (snd (ubsan_halts.Z.RefDeflStored6.st_final s Z_FINISH)) = fst (rt_tail_final g t)
  /\ dst_rel (fst (ubsan_halts.Z.RefDeflStored6.st_final s Z_FINISH)) (snd (rt_tail_final g t)) pre_out pre_in
  /\ post_ok (fst (ubsan_halts.Z.RefDeflStored6.st_final s Z_FINISH)).
Proof.
  intros. first [ eapply (pair_final_w 15 8); via_g_close
    | apply s5_geom_of_g; eapply (pair_final_w 15 8); via_g_close ].
Qed.

(* ------------------------------------------------------------------------- *)
(* 6.  The tail                                                              *)
(* ------------------------------------------------------------------------- *)

Theorem pair_tail_w : forall gw gm s t pre_out pre_in g, (sti_g gw gm) s t pre_out pre_in -> cfg_facts_g gw gm g ->
  bs_of (snd (ubsan_halts.Z.RefDeflStored6.post_hw s 0 Z_FINISH)) = fst (RtDeflate14.dst_tail Z_FINISH g t)
  /\ dst_rel (fst (ubsan_halts.Z.RefDeflStored6.post_hw s 0 Z_FINISH)) (snd (RtDeflate14.dst_tail Z_FINISH g t)) pre_out
    pre_in
  /\ post_ok (fst (ubsan_halts.Z.RefDeflStored6.post_hw s 0 Z_FINISH)).
Proof.
  intros gw gm s t pre_out pre_in g Si Hg.
  spow.
  rewrite ubsan_halts.Z.RefDeflStored6.post_hw_eq, rt_tail_eq. rewrite fin_nf_s5, fin_eq_s5. cbn [negb andb Z.eqb].
  destruct ((pair_t_slide_w gw gm) s t pre_out pre_in g Si Hg) as (S4 & H4e & H4s).
  revert S4 H4e.
  destruct (ubsan_halts.Z.RefDeflStored6.st_slide3 s (wrap32 (ubsan_halts.Z.DeflateState.ds_window_size s -
    ubsan_halts.Z.DeflateState.ds_strstart s))) as [s4 h4].
  cbn [fst snd]. intros S4 H4e.
  rewrite ubsan_halts.Z.RefDeflStored6.post_slide_eq. subst h4.
  pose proof ((si_ss_g gw gm) _ _ _ _ S4) as Hss4.
  pose proof ((pair_t_fill_w gw gm) s4 (fst (rt_t_slide g t)) pre_out pre_in g (snd (rt_t_slide g t)) S4 Hg
                ltac:(lia) ltac:(lia)) as S5'.
  pose proof ((pair_hw_w gw gm) _ _ _ _ S5') as S6.
  exact ((pair_final_w gw gm) _ _ _ _ g S6 Hg).
Qed.
Theorem pair_tail : forall s t pre_out pre_in g, sti s t pre_out pre_in -> cfg_facts g ->
  bs_of (snd (ubsan_halts.Z.RefDeflStored6.post_hw s 0 Z_FINISH)) = fst (RtDeflate14.dst_tail Z_FINISH g t)
  /\ dst_rel (fst (ubsan_halts.Z.RefDeflStored6.post_hw s 0 Z_FINISH)) (snd (RtDeflate14.dst_tail Z_FINISH g t)) pre_out
    pre_in
  /\ post_ok (fst (ubsan_halts.Z.RefDeflStored6.post_hw s 0 Z_FINISH)).
Proof.
  intros. first [ eapply (pair_tail_w 15 8); via_g_close
    | apply s5_geom_of_g; eapply (pair_tail_w 15 8); via_g_close ].
Qed.

