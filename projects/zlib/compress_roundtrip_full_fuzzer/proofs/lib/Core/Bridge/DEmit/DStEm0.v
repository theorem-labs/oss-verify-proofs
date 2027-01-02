(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.DEmit.DStEm0 — J2-M4 at level 0, L5 (S5 side): [em_core_b0] after S5's deflate_stored.

    - [em_core_b0_of]: from [em_core_b0 s0], [DSt5L0.q5 s0 s'] (the untouched fields, the queue bytes, bi_buf), and
      the queue / bit / output-count facts of [s'], [em_core_b0 s'].  The em_core half is rebuilt from [s0]'s by
      replacing the queue buffer, the bit buffer and the stream ([em_inv_set_pb0], [em_inv_set_bi],
      [em_inv_set_strm]) and reading the rest through [em_view].
    - [post5_final]: those facts after S5's last stored block from the window ([RefDeflStored6.st_final]), from
      [sti]'s S5 half.

    pc-inflate,            (J2-M4 level 0). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefsG
  Core.Bridge.DMatch.MChainW Core.Bridge.DMatch.MFill1 Core.Bridge.DMatch.MFill2 Core.Bridge.DMatch.MFill3
  Core.Bridge.DMatch.MFill4 Core.Bridge.DMatch.MLm2 Core.Bridge.DMatch.MLm3 Core.Bridge.DMatch.MFast1
  Core.Bridge.DMatch.MFast2 Core.Bridge.DMatch.MFast3 Core.Bridge.DMatch.MFast4 Core.Bridge.DMatch.MFast5
  Core.Bridge.DMatch.MFast6 Core.Bridge.DMatch.MFast7 Core.Bridge.DMatch.MLazy1 Core.Bridge.DMatch.MLazy2
  Core.Bridge.DMatch.MLazy3 Core.Bridge.DMatch.MLazy4 Core.Bridge.DMatch.MLazy5 Core.Bridge.DMatch.MLazy6
  Core.Bridge.DMatch.MHuff Core.Bridge.DMatch.MRle Core.Bridge.DMatch.DMatchIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG Core.Bridge.DEmit.BrTopDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelCallC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk ubsan_halts.Z.DeflateOverlay ubsan_halts.Z.RefDeflStored5
  ubsan_halts.Z.RefDeflStored6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields Core.Bridge.BrFlush Core.Bridge.IRelCall Core.Bridge.IRelCallE Core.Bridge.IRelCallL0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs
  Core.Bridge.DEmit.BrDFlush Core.Bridge.DEmit.DTrStored Core.Bridge.DEmit.DZHeader Core.Bridge.DEmit.DStKit
  Core.Bridge.DEmit.DStTail Core.Bridge.DEmit.DSt5L0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs
  Core.Bridge.DMatch.MLz.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* 1.  em_core_b0 from q5                                                    *)
(* ------------------------------------------------------------------------- *)

Lemma tv_inv : forall s s', tv s' = tv s ->
  ubsan_halts.Z.DeflateState.ds_level s' = ubsan_halts.Z.DeflateState.ds_level s /\
    ubsan_halts.Z.DeflateState.ds_sym_next s' = ubsan_halts.Z.DeflateState.ds_sym_next s
  /\ arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf s') = arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf s)
  /\ ubsan_halts.Z.DeflateState.cs_data_type (ubsan_halts.Z.DeflateState.ds_strm s') =
    ubsan_halts.Z.DeflateState.cs_data_type (ubsan_halts.Z.DeflateState.ds_strm s).
Proof. intros s s' T. unfold tv in T. injection T. intros. repeat split; assumption. Qed.

Lemma em_inv_set_bi_g : forall z bv bb, em_inv_w z -> 0 <= bv <= 7 -> 0 <= bb < 2 ^ 16 ->
  em_inv_w (ubsan_halts.Z.DeflateState.set_bi_buf (ubsan_halts.Z.DeflateState.set_bi_valid z bv) bb).
Proof.
  intros z bv bb [H Hn] Hv Hb. split; [|exact Hn].
  destruct H. constructor; autorewrite with s5f_bi_buf s5f_bi_valid.
  all: first [ assumption | match goal with Hx : _ |- _ => exact Hx end ].
Qed.
(* Corollary of the general lemma above. *)
Lemma em_inv_set_bi : forall z bv bb, em_inv z -> 0 <= bv <= 7 -> 0 <= bb < 2 ^ 16 ->
  em_inv (ubsan_halts.Z.DeflateState.set_bi_buf (ubsan_halts.Z.DeflateState.set_bi_valid z bv) bb).
Proof.
  intros z bv bb H Hv Hb.
  apply (em_inv_of_w (ubsan_halts.Z.DeflateState.set_bi_buf (ubsan_halts.Z.DeflateState.set_bi_valid z bv) bb)); [exact
    (proj1 (ec_lbs _ (proj1 H)))|].
  exact (em_inv_set_bi_g z bv bb (em_inv_w_of z H) Hv Hb).
Qed.

(* J2-M6 (r4 (3)): [y5] carries s'''s own bit count (was 0) *)
Definition y5 (s0 s' : ubsan_halts.Z.DeflateState.deflate_state) : ubsan_halts.Z.DeflateState.deflate_state :=
  ubsan_halts.Z.DeflateState.set_strm
    (ubsan_halts.Z.DeflateState.set_bi_buf (ubsan_halts.Z.DeflateState.set_bi_valid
       (ubsan_halts.Z.DeflateState.set_pending_buf (ubsan_halts.Z.DeflateState.set_pending
         (ubsan_halts.Z.DeflateState.set_pending_out (ubsan_halts.Z.DeflateState.set_level s0 1) 0) 0)
         (ubsan_halts.Z.DeflateState.ds_pending_buf s'))
       (ubsan_halts.Z.DeflateState.ds_bi_valid s'))
       (ubsan_halts.Z.DeflateState.ds_bi_buf s'))
    (ubsan_halts.Z.DeflateState.ds_strm s').

Lemma em_view_y5 : forall s0 s', tv s' = tv s0 ->
  em_view (ubsan_halts.Z.DeflateState.set_pending (ubsan_halts.Z.DeflateState.set_pending_out
    (ubsan_halts.Z.DeflateState.set_level s' 1) 0) 0) = em_view (y5 s0 s').
Proof.
  intros s0 s'. destruct s0, s'. repeat match goal with c : ubsan_halts.Z.DeflateState.cstrm |- _ => destruct c end.
  intros T. unfold tv, y5, em_view in *. cbn in *. injection T. intros. subst. reflexivity.
Qed.

Theorem em_core_b0_of_g : forall s0 s', em_core_b0_w s0 -> q5 s0 s' ->
  0 <= ubsan_halts.Z.DeflateState.ds_bi_valid s' <= 7 ->
  0 <= ubsan_halts.Z.DeflateState.ds_pending_out s' -> 0 <= ubsan_halts.Z.DeflateState.ds_pending s' ->
  ubsan_halts.Z.DeflateState.ds_pending_out s' + ubsan_halts.Z.DeflateState.ds_pending s' <= arr_len
    (ubsan_halts.Z.DeflateState.ds_pending_buf s') ->
  (ubsan_halts.Z.DeflateState.ds_pending s' = 0 -> ubsan_halts.Z.DeflateState.ds_pending_out s' = 0) ->
  0 <= ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s') -> 0 <=
    ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s') < 2 ^ 32 ->
  ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s') +
    ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s') + arr_len
    (ubsan_halts.Z.DeflateState.ds_pending_buf s') < 2 ^ 64 ->
  em_core_b0_w s'.
Proof.
  intros s0 s' [L0 [C0 _] Sy0 Bv0] (T & P & B) Hbv Q1 Q2 Q3 Q4 K1 K2 K3.
  destruct (tv_inv _ _ T) as (El & Es & Ep & Ed).
  constructor.
  - rewrite El. exact L0.
  - constructor.
    + apply (em_inv_w_frame (y5 s0 s')); [exact (em_view_y5 s0 s' T)|].
      unfold y5. apply em_inv_set_strm_g.
      * apply em_inv_set_bi_g; [|lia | exact B].
        apply em_inv_set_pb0_g; [exact C0 | exact Sy0 | exact Ep | exact P].
      * change (ubsan_halts.Z.DeflateState.cs_data_type (ubsan_halts.Z.DeflateState.ds_strm s') =
        ubsan_halts.Z.DeflateState.cs_data_type (ubsan_halts.Z.DeflateState.ds_strm s0)). exact Ed.
      * exact K1.
      * exact K2.
      * change (ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s') +
        ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s') + arr_len
        (ubsan_halts.Z.DeflateState.ds_pending_buf s')
                < 2 ^ 64). exact K3.
    + split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3 | exact Q4].
  - rewrite Es. exact Sy0.
  - exact Hbv.
Qed.
(* Corollary of the general lemma above. *)
Theorem em_core_b0_of : forall s0 s', em_core_b0 s0 -> q5 s0 s' ->
  0 <= ubsan_halts.Z.DeflateState.ds_bi_valid s' <= 7 ->
  0 <= ubsan_halts.Z.DeflateState.ds_pending_out s' -> 0 <= ubsan_halts.Z.DeflateState.ds_pending s' ->
  ubsan_halts.Z.DeflateState.ds_pending_out s' + ubsan_halts.Z.DeflateState.ds_pending s' <= arr_len
    (ubsan_halts.Z.DeflateState.ds_pending_buf s') ->
  (ubsan_halts.Z.DeflateState.ds_pending s' = 0 -> ubsan_halts.Z.DeflateState.ds_pending_out s' = 0) ->
  0 <= ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s') -> 0 <=
    ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s') < 2 ^ 32 ->
  ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s') +
    ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s') + arr_len
    (ubsan_halts.Z.DeflateState.ds_pending_buf s') < 2 ^ 64 ->
  em_core_b0 s'.
Proof.
  intros s0 s' H0 Hq Hbv Q1 Q2 Q3 Q4 K1 K2 K3.
  assert (W0 : em_core_b0_w s0).
  { constructor; [exact (e0_level _ H0) | | exact (e0_sym _ H0) | exact (e0_biv _ H0)].
    constructor; [exact (em_inv_w_of _ (eb_core _ (e0_core _ H0))) | exact (eb_q _ (e0_core _ H0))]. }
  assert (L : 2048 <= ubsan_halts.Z.DeflateState.ds_lit_bufsize s').
  { destruct Hq as (T & _ & _).
    assert (E : ubsan_halts.Z.DeflateState.ds_lit_bufsize s' = ubsan_halts.Z.DeflateState.ds_lit_bufsize s0) by (unfold
      tv in T; injection T; intros; assumption).
    rewrite E. exact (proj1 (ec_lbs _ (proj1 (eb_core _ (e0_core _ H0))))). }
  pose proof (em_core_b0_of_g s0 s' W0 Hq Hbv Q1 Q2 Q3 Q4 K1 K2 K3) as W.
  constructor; [exact (e0w_level _ W) | | exact (e0w_sym _ W) | exact (e0w_biv _ W)].
  constructor; [exact (em_inv_of_w (ubsan_halts.Z.DeflateState.set_pending (ubsan_halts.Z.DeflateState.set_pending_out
    (ubsan_halts.Z.DeflateState.set_level s' 1) 0) 0) L
                                   (ebw_core _ (e0w_core _ W)))
               | exact (ebw_q _ (e0w_core _ W))].
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  The window bytes, and the facts after the last block                   *)
(* ------------------------------------------------------------------------- *)

Lemma s5_win_bytes_w : forall w m s t pre_out pre_in, (sti_g w m) s t pre_out pre_in ->
  forall j, 0 <= j < (2 * 2 ^ w) -> 0 <= arr_get (ubsan_halts.Z.DeflateState.ds_window s) j < 256.
Proof.
  intros w m s t pre_out pre_in Si j Hj.
  spow.
  pose proof ((si_rel_g w m) _ _ _ _ Si) as (_ & Hlz & _).
  rewrite (lzr_win _ _ Hlz j) by (rewrite ((si_wsz_g w m) _ _ _ _ Si); exact Hj).
  exact ((si_win_g w m) _ _ _ _ Si j Hj).
Qed.
(** The original statements, as the [15] / [8] instances (corollary checks). *)
Local Ltac via_g_close := first [ eassumption | lia | reflexivity
  | (apply s5_geom_to_g; eassumption)
  | (apply cfg_facts_to_g; eassumption)
  | (apply mt_inv_to_g; eassumption)
  | (apply (proj1 (pv_cl_is_g _ _ _)); eassumption)
  | (apply em_inv_w_of; eassumption)
  | (apply em_core_b_to_w; eassumption)
  | (apply mt0_inv_to_g; eassumption)
  | (apply rt_bi_to_g; eassumption)
  | (apply em_core_b0_to_w; eassumption)
  | (apply em_core_bl_to_w; eassumption)
  | (apply sti_to_g; eassumption)
  | (apply em_inv_to_g8; [assumption | apply sg_lit_bufsize; assumption]) ].

Lemma s5_win_bytes : forall s t pre_out pre_in, sti s t pre_out pre_in ->
  forall j, 0 <= j < 65536 -> 0 <= arr_get (ubsan_halts.Z.DeflateState.ds_window s) j < 256.
Proof.
  intros. first [ eapply (s5_win_bytes_w 15 8); via_g_close
    | apply s5_geom_of_g; eapply (s5_win_bytes_w 15 8); via_g_close ].
Qed.

(** After the last block: the queue inside the buffer, no bits, the output counts kept. *)
(** After the last block: the queue inside the buffer, no bits, the output counts kept. *)
Theorem post5_final_w : forall w m s t pre_out pre_in flush, (sti_g w m) s t pre_out pre_in ->
  let s' := fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflStored6.st_final s flush)
    in
  0 <= ubsan_halts.Z.DeflateState.ds_bi_valid s' <= 7
  /\ 0 <= ubsan_halts.Z.DeflateState.ds_pending_out s' /\ 0 <= ubsan_halts.Z.DeflateState.ds_pending s'
  /\ ubsan_halts.Z.DeflateState.ds_pending_out s' + ubsan_halts.Z.DeflateState.ds_pending s' <= arr_len
    (ubsan_halts.Z.DeflateState.ds_pending_buf s')
  /\ (ubsan_halts.Z.DeflateState.ds_pending s' = 0 -> ubsan_halts.Z.DeflateState.ds_pending_out s' = 0)
  /\ 0 <= ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s') /\ 0 <=
    ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s') < 2 ^ 32
  /\ ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s') +
    ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s') + arr_len
    (ubsan_halts.Z.DeflateState.ds_pending_buf s') < 2 ^ 64
  /\ ubsan_halts.Z.DeflateState.ds_sym_next s' = 0.
Proof.
  intros w m s t pre_out pre_in flush Si. cbv zeta.
  spow.
  pose proof Si as [Hrel Hp Hpo Hbv Hsn Hao Hto Hroom Hc Hrb Hwsz Hbs Hss Hdone Hinl Hwin Hins].
  destruct ((rel_view_g w m) _ _ _ _ Hrel Hc)
    as (Ews & Epbs & Epbl & _ & _ & Ess & Ebs & _ & Eai & Eao & Eto & _ & _ & _ & Ebv).
  pose proof (hb_range _ Hbv) as HB.
  (* B1: the block budget t_have = MIN (PB - h) MAX_STORED stays symbolic (HV); it was 65536 - h at (15, 8) *)
  set (PB := 2 ^ (m + 6) * 4) in *.
  assert (PBb : 512 <= PB <= 131072) by (unfold PB; lia).
  assert (Eth : ubsan_halts.Z.RefDeflStored5.t_have s = RtDeflate14.zmin (PB - hb
    (ubsan_halts.Z.DeflateState.ds_bi_valid s)) RtDeflate14.MAX_STORED).
  { unfold ubsan_halts.Z.RefDeflStored5.t_have, ubsan_halts.Z.DeflateBlk.MIN, ubsan_halts.Z.DeflateState.MAX_STORED,
    RtDeflate14.zmin, RtDeflate14.MAX_STORED. rewrite Epbs.
    change (Z.shiftr (ubsan_halts.Z.DeflateState.ds_bi_valid s + 42) 3) with (hb (ubsan_halts.Z.DeflateState.ds_bi_valid
      s)). reflexivity. }
  set (h := hb (ubsan_halts.Z.DeflateState.ds_bi_valid s)) in *.
  assert (HVb : 0 < RtDeflate14.zmin (PB - h) RtDeflate14.MAX_STORED <= PB - h /\ RtDeflate14.zmin (PB - h)
    RtDeflate14.MAX_STORED <= 65535).
  { unfold RtDeflate14.zmin, RtDeflate14.MAX_STORED. destruct (Z.ltb_spec 65535 (PB - h)); lia. }
  remember (RtDeflate14.zmin (PB - h) RtDeflate14.MAX_STORED) as HV eqn:EHV.
  unfold ubsan_halts.Z.RefDeflStored6.st_final. cbv zeta. rewrite Eth.
  rewrite (wrap32_id (ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_block_start s)) by lia.
  match goal with |- context [if ?c then _ else (s, ubsan_halts.Z.DeflateLz.need_more)] => destruct c end.
  2: { cbn [fst]. rewrite Hp, Hpo, Hsn. repeat split; lia. }
  cbn [fst].
  assert (HL : 0 <= ubsan_halts.Z.DeflateBlk.MIN (ubsan_halts.Z.DeflateState.ds_strstart s -
    ubsan_halts.Z.DeflateState.ds_block_start s) HV <= HV).
  { unfold ubsan_halts.Z.DeflateBlk.MIN. destruct (Z.ltb_spec HV (ubsan_halts.Z.DeflateState.ds_strstart s -
    ubsan_halts.Z.DeflateState.ds_block_start s)); lia. }
  revert HL. generalize (ubsan_halts.Z.DeflateBlk.MIN (ubsan_halts.Z.DeflateState.ds_strstart s -
    ubsan_halts.Z.DeflateState.ds_block_start s) HV) as len. intros len HL.
  match goal with |- context [ubsan_halts.Z.Trees.tr_stored_block s (Some (ubsan_halts.Z.DeflateState.ds_block_start s))
    len ?l] => set (LAST := l) end.
  clearbody LAST.
  destruct (send_bits3_b s (Z.shiftl ubsan_halts.Z.DeflateState.STORED_BLOCK 1 + LAST) Hbv) as (SB1 & SB2).
  destruct (bi_windup_b (ubsan_halts.Z.Trees.send_bits s (Z.shiftl ubsan_halts.Z.DeflateState.STORED_BLOCK 1 + LAST) 3)
    ltac:(lia)) as (BW1 & _).
  pose proof (tsb_pending s (Some (ubsan_halts.Z.DeflateState.ds_block_start s)) len LAST) as TP0. rewrite BW1, SB1,
    SB2, Hp in TP0.
  assert (TP : ubsan_halts.Z.DeflateState.ds_pending (ubsan_halts.Z.Trees.tr_stored_block s (Some
    (ubsan_halts.Z.DeflateState.ds_block_start s)) len LAST) = h + len)
    by (rewrite TP0; pose proof (hb_split _ Hbv); unfold h; lia).
  clear TP0.
  pose proof (bw4_tr_stored_block s (Some (ubsan_halts.Z.DeflateState.ds_block_start s)) len LAST ltac:(lia)) as F1.
  destruct (bw4_proj _ _ F1) as (_ & Est1 & _ & _).
  assert (Ex : ubsan_halts.Z.DeflateState.ds_pending_out (ubsan_halts.Z.Trees.tr_stored_block s (Some
    (ubsan_halts.Z.DeflateState.ds_block_start s)) len LAST) = 0
               /\ arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf (ubsan_halts.Z.Trees.tr_stored_block s (Some
                 (ubsan_halts.Z.DeflateState.ds_block_start s)) len LAST)) = PB
               /\ ubsan_halts.Z.DeflateState.ds_sym_next (ubsan_halts.Z.Trees.tr_stored_block s (Some
                 (ubsan_halts.Z.DeflateState.ds_block_start s)) len LAST) = 0).
  { destruct F1 as (E & L & _). split; [|split].
    - rewrite E. unfold set4. s5bw. exact Hpo.
    - rewrite L. exact Epbl.
    - rewrite E. unfold set4. s5bw. exact Hsn. }
  destruct Ex as (Xpo & Xl & Xsn).
  pose proof (tsb_biv s (Some (ubsan_halts.Z.DeflateState.ds_block_start s)) len LAST) as V1.
  revert TP Est1 Xpo Xl Xsn V1.
  generalize (ubsan_halts.Z.Trees.tr_stored_block s (Some (ubsan_halts.Z.DeflateState.ds_block_start s)) len LAST) as
    x1. intros x1 TP Est1 Xpo Xl Xsn V1.
  set (x2 := ubsan_halts.Z.DeflateState.set_block_start x1 (ubsan_halts.Z.DeflateState.ds_block_start x1 + len)).
  assert (Fx2 : ubsan_halts.Z.DeflateState.ds_pending x2 = h + len /\ ubsan_halts.Z.DeflateState.ds_pending_out x2 = 0
    /\ ubsan_halts.Z.DeflateState.ds_bi_valid x2 = 0
                /\ ubsan_halts.Z.DeflateState.ds_sym_next x2 = 0 /\ ubsan_halts.Z.DeflateState.ds_strm x2 =
                  ubsan_halts.Z.DeflateState.ds_strm s
                /\ arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf x2) = PB).
  { unfold x2. autorewrite with s5f_block_start. repeat split; first [lia | assumption]. }
  clearbody x2. destruct Fx2 as (Q1 & Q2 & Q3 & Q4 & Q5' & Q6').
  destruct (fp_facts7 x2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite Q5'; lia)
              ltac:(rewrite Q5'; lia) ltac:(rewrite Q5'; lia))
    as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10).
  rewrite Q5' in P7, P8.
  split; [rewrite P2, Q3; lia|]. split; [exact P4|]. split; [exact P5|].
  split; [rewrite flush_pending_pb_len, Q6'; lia|]. split; [exact P10|].
  split; [lia|]. split; [lia|]. split; [rewrite flush_pending_pb_len, Q6'; lia|].
  rewrite flush_sym_next. exact Q4.
Qed.
Theorem post5_final : forall s t pre_out pre_in flush, sti s t pre_out pre_in ->
  let s' := fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflStored6.st_final s flush)
    in
  0 <= ubsan_halts.Z.DeflateState.ds_bi_valid s' <= 7
  /\ 0 <= ubsan_halts.Z.DeflateState.ds_pending_out s' /\ 0 <= ubsan_halts.Z.DeflateState.ds_pending s'
  /\ ubsan_halts.Z.DeflateState.ds_pending_out s' + ubsan_halts.Z.DeflateState.ds_pending s' <= arr_len
    (ubsan_halts.Z.DeflateState.ds_pending_buf s')
  /\ (ubsan_halts.Z.DeflateState.ds_pending s' = 0 -> ubsan_halts.Z.DeflateState.ds_pending_out s' = 0)
  /\ 0 <= ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s') /\ 0 <=
    ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s') < 2 ^ 32
  /\ ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s') +
    ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s') + arr_len
    (ubsan_halts.Z.DeflateState.ds_pending_buf s') < 2 ^ 64
  /\ ubsan_halts.Z.DeflateState.ds_sym_next s' = 0.
Proof.
  intros. first [ eapply (post5_final_w 15 8); via_g_close
    | apply s5_geom_of_g; eapply (post5_final_w 15 8); via_g_close ].
Qed.
