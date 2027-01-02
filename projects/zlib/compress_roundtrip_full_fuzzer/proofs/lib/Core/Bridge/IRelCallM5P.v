(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.IRelCallM5P — J2-M5: the marker pairs (            ,           ; WIP)

    deflate()'s block_done arm writes a marker after the block: [_tr_align] at Z_PARTIAL_FLUSH, the empty stored block
    at Z_SYNC_FLUSH / Z_FULL_FLUSH, nothing at Z_BLOCK.  A block_done leaves an empty queue (IRelCallM5R: room is left,
    so [em_inv]), so the marker's bytes go to [pending_buf[0..5]], below the symbol area, whatever [sym_next] is
    (IRelCallH's argument).  Here: [pair_tr_align] (S5's tr_align against RT's, from em_inv) and [em_core_b] after it,
    through a general [em_core_b_bw4] (a bit-writer change from an em_inv state). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.B1Coro3Kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.Deflate ubsan_halts.Z.CompressModel ubsan_halts.Z.RefDeflSafeE1
  ubsan_halts.Z.DeflateTaintBits.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields Core.Bridge.BrBits Core.Bridge.BrFlush Core.Bridge.IRelCall Core.Bridge.IRelCallC
  Core.Bridge.IRelCallE Core.Bridge.IRelCallH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs
  Core.Bridge.DEmit.BrDFlush Core.Bridge.DEmit.DTrStored Core.Bridge.DEmit.DZHeader Core.Bridge.DEmit.BrCompress.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DEmit.BrSbs.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(* ------------------------------------------------------------------------- *)
(* 1.  S5 facts: bytes, frames, bounds                                       *)
(* ------------------------------------------------------------------------- *)

Lemma put_byte_PBB : forall s c, ubsan_halts.Z.CompressModel.PBB s -> ubsan_halts.Z.CompressModel.PBB
  (ubsan_halts.Z.DeflateState.put_byte s c).
Proof.
  intros s c H. unfold ubsan_halts.Z.CompressModel.PBB in *. unfold ubsan_halts.Z.DeflateState.put_byte. cbv zeta.
  autorewrite with s5f_pending s5f_pending_buf. rewrite arr_len_set. intros i Hi. rewrite arr_get_set.
  destruct (_ && _); [apply wrap8_range | apply H; exact Hi].
Qed.

Lemma put_short_PBB : forall s w, ubsan_halts.Z.CompressModel.PBB s -> ubsan_halts.Z.CompressModel.PBB
  (ubsan_halts.Z.Trees.put_short s w).
Proof. intros s w H. unfold ubsan_halts.Z.Trees.put_short. cbv zeta. apply put_byte_PBB, put_byte_PBB, H. Qed.

Lemma bi_flush_PBB : forall s, ubsan_halts.Z.CompressModel.PBB s -> ubsan_halts.Z.CompressModel.PBB
  (ubsan_halts.Z.Trees.bi_flush s).
Proof.
  intros s H. unfold ubsan_halts.Z.Trees.bi_flush. cbv zeta.
  destruct (Z.eqb (ubsan_halts.Z.DeflateState.ds_bi_valid s) 16); [|destruct (Z.leb 8
    (ubsan_halts.Z.DeflateState.ds_bi_valid s))].
  - unfold ubsan_halts.Z.CompressModel.PBB in *. autorewrite with s5f_bi_valid s5f_bi_buf. exact (put_short_PBB _ _ H).
  - unfold ubsan_halts.Z.CompressModel.PBB in *. autorewrite with s5f_bi_valid s5f_bi_buf. exact (put_byte_PBB _ _ H).
  - exact H.
Qed.

Lemma bw4_bi_flush : forall s, bw4 s (ubsan_halts.Z.Trees.bi_flush s).
Proof.
  intros s. unfold ubsan_halts.Z.Trees.bi_flush. cbv zeta.
  destruct (Z.eqb (ubsan_halts.Z.DeflateState.ds_bi_valid s) 16); [|destruct (Z.leb 8
    (ubsan_halts.Z.DeflateState.ds_bi_valid s))].
  - eapply bw4_trans; [|apply bw4_set_bi_valid]. eapply bw4_trans; [|apply bw4_set_bi_buf]. apply bw4_put_short.
  - eapply bw4_trans; [|apply bw4_set_bi_valid]. eapply bw4_trans; [|apply bw4_set_bi_buf]. apply bw4_put_byte.
  - apply bw4_refl.
Qed.

Lemma bi_flush_bits : forall s, 0 <= ubsan_halts.Z.DeflateState.ds_bi_valid s <= 16 -> 0 <=
  ubsan_halts.Z.DeflateState.ds_bi_buf s < 2 ^ 16 ->
  0 <= ubsan_halts.Z.DeflateState.ds_bi_valid (ubsan_halts.Z.Trees.bi_flush s) <= 7 /\ 0 <=
    ubsan_halts.Z.DeflateState.ds_bi_buf (ubsan_halts.Z.Trees.bi_flush s) < 2 ^ 16.
Proof.
  intros s Hv Hb. unfold ubsan_halts.Z.Trees.bi_flush. cbv zeta.
  destruct (Z.eqb_spec (ubsan_halts.Z.DeflateState.ds_bi_valid s) 16) as [E|E].
  - autorewrite with s5f_bi_valid s5f_bi_buf. lia.
  - destruct (Z.leb_spec 8 (ubsan_halts.Z.DeflateState.ds_bi_valid s)) as [L|L].
    + autorewrite with s5f_bi_valid s5f_bi_buf.
      unfold ubsan_halts.Z.DeflateState.put_byte. cbv zeta. autorewrite with s5f_pending s5f_pending_buf.
      split; [lia|]. rewrite Z.shiftr_div_pow2 by lia.
      split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia].
    + split; [lia | exact Hb].
Qed.

Lemma bi_flush_po : forall s, ubsan_halts.Z.DeflateState.ds_pending_out (ubsan_halts.Z.Trees.bi_flush s) =
  ubsan_halts.Z.DeflateState.ds_pending_out s.
Proof.
  intros s. unfold ubsan_halts.Z.Trees.bi_flush, ubsan_halts.Z.Trees.put_short, ubsan_halts.Z.DeflateState.put_byte. cbv
    zeta.
  destruct (Z.eqb (ubsan_halts.Z.DeflateState.ds_bi_valid s) 16); [|destruct (Z.leb 8
    (ubsan_halts.Z.DeflateState.ds_bi_valid s))];
    autorewrite with s5f_bi_valid s5f_bi_buf s5f_pending s5f_pending_buf; reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  _tr_align                                                             *)
(* ------------------------------------------------------------------------- *)

Definition s5_align1 (s : ubsan_halts.Z.DeflateState.deflate_state) : ubsan_halts.Z.DeflateState.deflate_state :=
  ubsan_halts.Z.Trees.send_bits s (Z.shiftl ubsan_halts.Z.DeflateState.STATIC_TREES 1) 3.
Definition s5_align2 (s : ubsan_halts.Z.DeflateState.deflate_state) : ubsan_halts.Z.DeflateState.deflate_state :=
  ubsan_halts.Z.Trees.send_bits (s5_align1 s) (arr_get ubsan_halts.Z.DeflateState.static_ltree_fc
    ubsan_halts.Z.DeflateState.END_BLOCK) (arr_get ubsan_halts.Z.DeflateState.static_ltree_dl
    ubsan_halts.Z.DeflateState.END_BLOCK).

Lemma tr_align_eq : forall s, ubsan_halts.Z.Trees.tr_align s = ubsan_halts.Z.Trees.bi_flush (s5_align2 s).
Proof. intros s. reflexivity. Qed.

Lemma bw4_tr_align : forall s, bw4 s (ubsan_halts.Z.Trees.tr_align s).
Proof.
  intros s. rewrite tr_align_eq. unfold s5_align2, s5_align1.
  eapply bw4_trans; [|apply bw4_bi_flush]. eapply bw4_trans; [|apply bw4_send_bits]. apply bw4_send_bits.
Qed.

Lemma tr_align_PBB : forall s, ubsan_halts.Z.CompressModel.PBB s -> ubsan_halts.Z.CompressModel.PBB
  (ubsan_halts.Z.Trees.tr_align s).
Proof.
  intros s H. rewrite tr_align_eq. unfold s5_align2, s5_align1.
  apply bi_flush_PBB, ubsan_halts.Z.RefDeflSafeE1.send_bits_PBB, ubsan_halts.Z.RefDeflSafeE1.send_bits_PBB, H.
Qed.

Lemma tr_align_facts : forall s, 0 <= ubsan_halts.Z.DeflateState.ds_bi_valid s <= 7 -> 0 <=
  ubsan_halts.Z.DeflateState.ds_bi_buf s < 2 ^ 16 ->
  ubsan_halts.Z.DeflateState.ds_pending_out (ubsan_halts.Z.Trees.tr_align s) = ubsan_halts.Z.DeflateState.ds_pending_out
    s
  /\ ubsan_halts.Z.DeflateState.ds_pending s <= ubsan_halts.Z.DeflateState.ds_pending (ubsan_halts.Z.Trees.tr_align s)
    <= ubsan_halts.Z.DeflateState.ds_pending s + 6
  /\ 0 <= ubsan_halts.Z.DeflateState.ds_bi_valid (ubsan_halts.Z.Trees.tr_align s) <= 7 /\ 0 <=
    ubsan_halts.Z.DeflateState.ds_bi_buf (ubsan_halts.Z.Trees.tr_align s) < 2 ^ 16
  /\ ubsan_halts.Z.DeflateState.ds_pending (s5_align1 s) <= ubsan_halts.Z.DeflateState.ds_pending s + 2
  /\ ubsan_halts.Z.DeflateState.ds_pending (s5_align2 s) <= ubsan_halts.Z.DeflateState.ds_pending s + 4
  /\ ubsan_halts.Z.DeflateState.ds_pending_out (s5_align1 s) = ubsan_halts.Z.DeflateState.ds_pending_out s
  /\ ubsan_halts.Z.DeflateState.ds_pending_out (s5_align2 s) = ubsan_halts.Z.DeflateState.ds_pending_out s
  /\ arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf (s5_align2 s)) = arr_len
    (ubsan_halts.Z.DeflateState.ds_pending_buf s)
  /\ arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf (s5_align1 s)) = arr_len
    (ubsan_halts.Z.DeflateState.ds_pending_buf s).
Proof.
  intros s Hv Hb. rewrite tr_align_eq. unfold s5_align2, s5_align1.
  set (s1 := ubsan_halts.Z.Trees.send_bits s (Z.shiftl ubsan_halts.Z.DeflateState.STATIC_TREES 1) 3).
  set (s2 := ubsan_halts.Z.Trees.send_bits s1 (arr_get ubsan_halts.Z.DeflateState.static_ltree_fc
    ubsan_halts.Z.DeflateState.END_BLOCK) (arr_get ubsan_halts.Z.DeflateState.static_ltree_dl
    ubsan_halts.Z.DeflateState.END_BLOCK)).
  destruct (BrSbs.send_bits_frame s (Z.shiftl ubsan_halts.Z.DeflateState.STATIC_TREES 1) 3) as (F1 & L1). fold s1 in F1,
    L1.
  destruct (BrSbs.send_bits_frame s1 (arr_get ubsan_halts.Z.DeflateState.static_ltree_fc
    ubsan_halts.Z.DeflateState.END_BLOCK) (arr_get ubsan_halts.Z.DeflateState.static_ltree_dl
    ubsan_halts.Z.DeflateState.END_BLOCK))
    as (F2 & L2). fold s2 in F2, L2.
  pose proof (ubsan_halts.Z.RefDeflSafeE1.send_bits_pending_mono s (Z.shiftl ubsan_halts.Z.DeflateState.STATIC_TREES 1)
    3) as P1. fold s1 in P1.
  pose proof (ubsan_halts.Z.RefDeflSafeE1.send_bits_pending_mono s1 (arr_get ubsan_halts.Z.DeflateState.static_ltree_fc
    ubsan_halts.Z.DeflateState.END_BLOCK)
                (arr_get ubsan_halts.Z.DeflateState.static_ltree_dl ubsan_halts.Z.DeflateState.END_BLOCK)) as P2. fold
                  s2 in P2.
  pose proof (ubsan_halts.Z.RefDeflSafeE1.send_bits_biv s (Z.shiftl ubsan_halts.Z.DeflateState.STATIC_TREES 1) 3
    ltac:(lia) ltac:(lia)) as V1. fold s1 in V1.
  assert (Hdl : arr_get ubsan_halts.Z.DeflateState.static_ltree_dl ubsan_halts.Z.DeflateState.END_BLOCK = 7) by
    (vm_compute; reflexivity).
  pose proof (ubsan_halts.Z.RefDeflSafeE1.send_bits_biv s1 (arr_get ubsan_halts.Z.DeflateState.static_ltree_fc
    ubsan_halts.Z.DeflateState.END_BLOCK) (arr_get ubsan_halts.Z.DeflateState.static_ltree_dl
    ubsan_halts.Z.DeflateState.END_BLOCK)
                V1 ltac:(rewrite Hdl; lia)) as V2. fold s2 in V2.
  pose proof (ubsan_halts.Z.RefDeflSafeE1.send_bits_bib s1 (arr_get ubsan_halts.Z.DeflateState.static_ltree_fc
    ubsan_halts.Z.DeflateState.END_BLOCK) (arr_get ubsan_halts.Z.DeflateState.static_ltree_dl
    ubsan_halts.Z.DeflateState.END_BLOCK)
                ltac:(lia)) as B2. fold s2 in B2.
  pose proof (ubsan_halts.Z.DeflateTaintBits.bi_flush_pending_le s2) as P3.
  destruct (bi_flush_bits s2 V2 B2) as (V3 & B3).
  pose proof (bi_flush_po s2) as F3.
  split; [rewrite F3, F2, F1; reflexivity|]. split; [lia|]. split; [exact V3|]. split; [exact B3|].
  split; [lia|]. split; [lia|]. split; [exact F1|]. split; [rewrite F2; exact F1|].
  split; [rewrite L2; exact L1 | exact L1].
Qed.

(** RT's tr_align is a bit-writer change only. *)
Lemma tbw_tr_align : forall ts, tbw ts (PngModel.Trees.tr_align ts).
Proof. intros ts. unfold tbw, PngModel.Trees.tr_align. cbv zeta. reflexivity. Qed.

Lemma br_tr_align : forall s b, bw_rel s b -> ubsan_halts.Z.DeflateState.ds_pending_out s = 0 ->
  ubsan_halts.Z.DeflateState.ds_pending s + 6 <= arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf s) ->
  0 <= ubsan_halts.Z.DeflateState.ds_bi_valid s <= 7 -> 0 <= ubsan_halts.Z.DeflateState.ds_bi_buf s < 2 ^ 16 ->
  bw_rel (ubsan_halts.Z.Trees.tr_align s)
    (ZBitsOut.bw_flush (PngModel.Trees.send_code PngModel.Trees.END_BLOCK PngModel.Trees.static_ltree
                          (ZBitsOut.bw_send_bits (Z.shiftl PngModel.Trees.STATIC_TREES 1) 3 b))).
Proof.
  intros s b Hb Hpo Hroom Hv Hbb.
  destruct (tr_align_facts s Hv Hbb) as (_ & _ & _ & _ & P1 & P2 & F1 & F2 & L2 & L1).
  rewrite tr_align_eq.
  pose proof (br_send_bits s b (Z.shiftl ubsan_halts.Z.DeflateState.STATIC_TREES 1) 3 Hb ltac:(split; [exact Hpo |
    lia])) as H1.
  fold (s5_align1 s) in H1.
  assert (Efc : arr_get ubsan_halts.Z.DeflateState.static_ltree_fc ubsan_halts.Z.DeflateState.END_BLOCK =
    PngModel.Trees.t_code PngModel.Trees.static_ltree PngModel.Trees.END_BLOCK)
    by exact (proj1 static_ltree_rel 256 ltac:(lia)).
  assert (Edl : arr_get ubsan_halts.Z.DeflateState.static_ltree_dl ubsan_halts.Z.DeflateState.END_BLOCK =
    PngModel.Trees.t_len PngModel.Trees.static_ltree PngModel.Trees.END_BLOCK)
    by exact (proj2 static_ltree_rel 256 ltac:(lia)).
  pose proof (br_send_bits (s5_align1 s) _ (arr_get ubsan_halts.Z.DeflateState.static_ltree_fc
    ubsan_halts.Z.DeflateState.END_BLOCK)
                (arr_get ubsan_halts.Z.DeflateState.static_ltree_dl ubsan_halts.Z.DeflateState.END_BLOCK) H1
                ltac:(split; [rewrite F1; exact Hpo | rewrite L1; lia])) as H2.
  fold (s5_align2 s) in H2. rewrite Efc, Edl in H2.
  destruct (br_bi_flush (s5_align2 s) _ H2 ltac:(right; split; [rewrite F2; exact Hpo | rewrite L2; lia]))
    as (H3 & _).
  exact H3.
Qed.

(** Pair: S5's [_tr_align] against RT's, from an empty queue, whatever [sym_next] is. *)
(** Pair: S5's [_tr_align] against RT's, from an empty queue, whatever [sym_next] is. *)
Theorem pair_tr_align_g : forall s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> em_inv_w s ->
  dst_rel (ubsan_halts.Z.Trees.tr_align s) (RtDeflate14.setD_ts (PngModel.Trees.tr_align (RtDeflate14.d_ts t)) t)
    pre_out pre_in.
Proof.
  intros s t pre_out pre_in Hrel He.
  pose proof He as [Hc _].
  pose proof (ecw_pending _ Hc) as P0. pose proof (ecw_pout _ Hc) as PO0.
  pose proof (ecw_pbl _ Hc) as Hpbl. pose proof (ecw_lbs _ Hc) as Hlbs.
  pose proof (ecw_biv _ Hc) as Hv. pose proof (ecw_bib _ Hc) as Hbb.
  destruct (tr_align_facts s Hv Hbb) as (Fpo & Pr & _).
  apply (dst_rel_bw4_g s (ubsan_halts.Z.Trees.tr_align s) t (PngModel.Trees.tr_align (RtDeflate14.d_ts t)) pre_out
    pre_in Hrel); [lia | apply bw4_tr_align
    | apply tbw_tr_align |].
  pose proof Hrel as (_ & _ & Hb & _).
  unfold PngModel.Trees.tr_align. cbv zeta. cbn [PngModel.Trees.ts_bw PngModel.Trees.set_bw].
  exact (br_tr_align s _ Hb PO0 ltac:(lia) Hv Hbb).
Qed.
(** The original statements, as the [15] / [8] instances (corollary checks). *)
Local Ltac via_g_close := first [ eassumption | lia | reflexivity
  | (apply mt_inv_to_g; eassumption)
  | (apply em_inv_w_of; eassumption)
  | (apply em_core_b_to_w; eassumption) ].

Theorem pair_tr_align : forall s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> em_inv s ->
  dst_rel (ubsan_halts.Z.Trees.tr_align s) (RtDeflate14.setD_ts (PngModel.Trees.tr_align (RtDeflate14.d_ts t)) t)
    pre_out pre_in.
Proof.
  intros. first [ eapply pair_tr_align_g; via_g_close
    | apply s5_geom_of_g; eapply pair_tr_align_g; via_g_close ].
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  em_core_b after a bit-writer change from an em_inv state              *)
(* ------------------------------------------------------------------------- *)

Lemma em_inv_set_bi_g : forall z bb bv, em_inv_w z -> 0 <= bb < 2 ^ 16 -> 0 <= bv <= 7 ->
  em_inv_w (ubsan_halts.Z.DeflateState.set_bi_valid (ubsan_halts.Z.DeflateState.set_bi_buf z bb) bv).
Proof.
  intros z bb bv [H Hn] Hb Hv. split; [|exact Hn]. destruct H. constructor.
  all: first [ assumption | match goal with Hx : _ |- _ => exact Hx end ].
Qed.
(* Corollary of the general lemma above. *)
Lemma em_inv_set_bi : forall z bb bv, em_inv z -> 0 <= bb < 2 ^ 16 -> 0 <= bv <= 7 ->
  em_inv (ubsan_halts.Z.DeflateState.set_bi_valid (ubsan_halts.Z.DeflateState.set_bi_buf z bb) bv).
Proof.
  intros z bb bv He Hb Hv. apply em_inv_of_w; [exact (proj1 (ec_lbs _ (proj1 He))) |].
  exact (em_inv_set_bi_g z bb bv (em_inv_w_of z He) Hb Hv).
Qed.

Lemma em_core_b_bw4_g : forall s s', em_inv_w s -> bw4 s s' -> ubsan_halts.Z.DeflateState.ds_pending s' <=
  ubsan_halts.Z.DeflateState.ds_lit_bufsize s ->
  ubsan_halts.Z.CompressModel.PBB s' -> 0 <= ubsan_halts.Z.DeflateState.ds_bi_valid s' <= 7 -> 0 <=
    ubsan_halts.Z.DeflateState.ds_bi_buf s' < 2 ^ 16 -> em_core_b_w s'.
Proof.
  intros s s' He F Hp Hpbb Hv Hb.
  pose proof He as [Hc _].
  pose proof (ecw_pending _ Hc) as P0. pose proof (ecw_pout _ Hc) as PO0.
  pose proof (ecw_pbl _ Hc) as Hpbl. pose proof (ecw_lbs _ Hc) as Hlbs.
  pose proof (bw4_proj _ _ F) as (Epo & Est & Ew & Esn).
  pose proof F as (E & L & Pge & G).
  assert (He1 : em_inv_w (ubsan_halts.Z.DeflateState.set_pending_buf s (ubsan_halts.Z.DeflateState.ds_pending_buf s'))).
  { apply em_inv_set_pb_g_g; [exact He | exact L | exact Hpbb |]. intros k Hk. apply G. right. lia. }
  pose proof (em_inv_set_bi_g _ (ubsan_halts.Z.DeflateState.ds_bi_buf s') (ubsan_halts.Z.DeflateState.ds_bi_valid s')
    He1 Hb Hv) as He2.
  constructor.
  - refine (em_inv_w_frame _ _ _ He2).
    unfold em_view. rewrite E. unfold set4.
    autorewrite with s5f_bi_valid s5f_bi_buf s5f_pending s5f_pending_out s5f_pending_buf.
    rewrite ?P0, ?PO0. reflexivity.
  - rewrite Epo, PO0. split; [lia|]. split; [lia|]. split; [rewrite L; lia|]. intros _; reflexivity.
Qed.
(* Corollary of the general lemma above. *)
Lemma em_core_b_bw4 : forall s s', em_inv s -> bw4 s s' -> ubsan_halts.Z.DeflateState.ds_pending s' <=
  ubsan_halts.Z.DeflateState.ds_lit_bufsize s ->
  ubsan_halts.Z.CompressModel.PBB s' -> 0 <= ubsan_halts.Z.DeflateState.ds_bi_valid s' <= 7 -> 0 <=
    ubsan_halts.Z.DeflateState.ds_bi_buf s' < 2 ^ 16 -> em_core_b s'.
Proof.
  intros s s' He F Hp Hpbb Hv Hb. apply em_core_b_of_w.
  - pose proof F as (E & _). rewrite E. exact (proj1 (ec_lbs _ (proj1 He))).
  - exact (em_core_b_bw4_g s s' (em_inv_w_of s He) F Hp Hpbb Hv Hb).
Qed.

Lemma em_core_b_tr_align_g : forall s, em_inv_w s -> em_core_b_w (ubsan_halts.Z.Trees.tr_align s).
Proof.
  intros s He. pose proof He as [Hc _].
  pose proof (ecw_pending _ Hc) as P0. pose proof (ecw_lbs _ Hc) as Hlbs.
  pose proof (ecw_biv _ Hc) as Hv. pose proof (ecw_bib _ Hc) as Hbb.
  destruct (tr_align_facts s Hv Hbb) as (_ & Pr & V & B & _).
  apply (em_core_b_bw4_g s); [exact He | apply bw4_tr_align | lia | | exact V | exact B].
  apply tr_align_PBB. intros i Hi. exact (ecw_pbb _ Hc i Hi).
Qed.
(* Corollary of the general lemma above. *)
Lemma em_core_b_tr_align : forall s, em_inv s -> em_core_b (ubsan_halts.Z.Trees.tr_align s).
Proof.
  intros s He. apply em_core_b_of_w; [|exact (em_core_b_tr_align_g s (em_inv_w_of s He))].
  assert (L : ubsan_halts.Z.DeflateState.ds_lit_bufsize (ubsan_halts.Z.Trees.tr_align s) =
    ubsan_halts.Z.DeflateState.ds_lit_bufsize s).
  { unfold ubsan_halts.Z.Trees.tr_align, ubsan_halts.Z.Trees.send_code, ubsan_halts.Z.Trees.send_bits,
    ubsan_halts.Z.Trees.bi_flush. cbv zeta.
    repeat (match goal with |- context [if ?c then _ else _] => destruct c end; cbv iota); reflexivity. }
  rewrite L. exact (proj1 (ec_lbs _ (proj1 He))).
Qed.

(* ------------------------------------------------------------------------- *)
(* 4.  The empty stored block (Z_SYNC_FLUSH / Z_FULL_FLUSH)                   *)
(* ------------------------------------------------------------------------- *)

Lemma bi_windup_PBB : forall s, ubsan_halts.Z.CompressModel.PBB s -> ubsan_halts.Z.CompressModel.PBB
  (ubsan_halts.Z.Trees.bi_windup s).
Proof.
  intros s H. unfold ubsan_halts.Z.Trees.bi_windup. cbv zeta. unfold ubsan_halts.Z.CompressModel.PBB in *. autorewrite
    with s5f_bi_valid s5f_bi_buf.
  destruct (Z.ltb 8 (ubsan_halts.Z.DeflateState.ds_bi_valid s)); [exact (put_short_PBB _ _ H)|].
  destruct (Z.ltb 0 (ubsan_halts.Z.DeflateState.ds_bi_valid s)); [exact (put_byte_PBB _ _ H) | exact H].
Qed.

Lemma PBB_set_pending : forall x v, ubsan_halts.Z.CompressModel.PBB x -> ubsan_halts.Z.CompressModel.PBB
  (ubsan_halts.Z.DeflateState.set_pending x v).
Proof. intros x v H. exact H. Qed.

Lemma pend_put_byte : forall s c, ubsan_halts.Z.DeflateState.ds_pending (ubsan_halts.Z.DeflateState.put_byte s c) =
  ubsan_halts.Z.DeflateState.ds_pending s + 1.
Proof. intros s c. unfold ubsan_halts.Z.DeflateState.put_byte. cbv zeta. s5bw. reflexivity. Qed.

Lemma bib_put_short : forall s w, ubsan_halts.Z.DeflateState.ds_bi_buf (ubsan_halts.Z.Trees.put_short s w) =
  ubsan_halts.Z.DeflateState.ds_bi_buf s.
Proof. intros s w. unfold ubsan_halts.Z.Trees.put_short, ubsan_halts.Z.DeflateState.put_byte. cbv zeta. s5bw.
  reflexivity. Qed.

Local Lemma biv_put_short : forall s w, ubsan_halts.Z.DeflateState.ds_bi_valid (ubsan_halts.Z.Trees.put_short s w) =
  ubsan_halts.Z.DeflateState.ds_bi_valid s.
Proof. intros s w. unfold ubsan_halts.Z.Trees.put_short, ubsan_halts.Z.DeflateState.put_byte. cbv zeta. s5bw.
  reflexivity. Qed.

Lemma pend_bi_windup : forall s, ubsan_halts.Z.DeflateState.ds_pending s <= ubsan_halts.Z.DeflateState.ds_pending
  (ubsan_halts.Z.Trees.bi_windup s) <= ubsan_halts.Z.DeflateState.ds_pending s + 2.
Proof.
  intros s. unfold ubsan_halts.Z.Trees.bi_windup. cbv zeta. autorewrite with s5f_bi_valid s5f_bi_buf.
  destruct (Z.ltb 8 (ubsan_halts.Z.DeflateState.ds_bi_valid s)); [rewrite pend_put_short; lia|].
  destruct (Z.ltb 0 (ubsan_halts.Z.DeflateState.ds_bi_valid s)); [rewrite pend_put_byte; lia | lia].
Qed.

Lemma tsb0_eq : forall s, ubsan_halts.Z.Trees.tr_stored_block s None 0 0
  = ubsan_halts.Z.DeflateState.set_pending (ubsan_halts.Z.Trees.put_short (ubsan_halts.Z.Trees.put_short
    (ubsan_halts.Z.Trees.bi_windup (ubsan_halts.Z.Trees.send_bits s (Z.shiftl ubsan_halts.Z.DeflateState.STORED_BLOCK 1
    + 0) 3))
                                                (wrap16 0)) (wrap16 (Z.lnot 0)))
                   (ubsan_halts.Z.DeflateState.ds_pending (ubsan_halts.Z.Trees.put_short (ubsan_halts.Z.Trees.put_short
                     (ubsan_halts.Z.Trees.bi_windup (ubsan_halts.Z.Trees.send_bits s (Z.shiftl
                     ubsan_halts.Z.DeflateState.STORED_BLOCK 1 + 0) 3))
                                                (wrap16 0)) (wrap16 (Z.lnot 0))) + 0).
Proof. intros s. rewrite tsb_unfold. cbv zeta. unfold tsb_copy. reflexivity. Qed.

Lemma tsb0_facts : forall s, 0 <= ubsan_halts.Z.DeflateState.ds_bi_valid s <= 16 ->
  ubsan_halts.Z.DeflateState.ds_pending_out (ubsan_halts.Z.Trees.tr_stored_block s None 0 0) =
    ubsan_halts.Z.DeflateState.ds_pending_out s
  /\ ubsan_halts.Z.DeflateState.ds_pending s <= ubsan_halts.Z.DeflateState.ds_pending
    (ubsan_halts.Z.Trees.tr_stored_block s None 0 0) <= ubsan_halts.Z.DeflateState.ds_pending s + 8
  /\ ubsan_halts.Z.DeflateState.ds_bi_valid (ubsan_halts.Z.Trees.tr_stored_block s None 0 0) = 0
  /\ ubsan_halts.Z.DeflateState.ds_bi_buf (ubsan_halts.Z.Trees.tr_stored_block s None 0 0) = 0
  /\ (ubsan_halts.Z.CompressModel.PBB s -> ubsan_halts.Z.CompressModel.PBB (ubsan_halts.Z.Trees.tr_stored_block s None 0
    0)).
Proof.
  intros s Hv.
  pose proof (bw4_proj _ _ (bw4_tr_stored_block s None 0 0 ltac:(lia))) as (Epo & _).
  pose proof (tsb_pending s None 0 0) as Pt.
  pose proof (ubsan_halts.Z.RefDeflSafeE1.send_bits_pending_mono s (Z.shiftl ubsan_halts.Z.DeflateState.STORED_BLOCK 1 +
    0) 3) as P1.
  pose proof (pend_bi_windup (ubsan_halts.Z.Trees.send_bits s (Z.shiftl ubsan_halts.Z.DeflateState.STORED_BLOCK 1 + 0)
    3)) as P2.
  split; [exact Epo|]. split; [lia|].
  rewrite tsb0_eq. split; [|split].
  - autorewrite with s5f_pending. rewrite !biv_put_short. unfold ubsan_halts.Z.Trees.bi_windup. cbv zeta.
    autorewrite with s5f_bi_valid s5f_bi_buf. reflexivity.
  - autorewrite with s5f_pending. rewrite !bib_put_short. unfold ubsan_halts.Z.Trees.bi_windup. cbv zeta.
    autorewrite with s5f_bi_valid s5f_bi_buf. reflexivity.
  - intros H. apply PBB_set_pending, put_short_PBB, put_short_PBB, bi_windup_PBB,
    ubsan_halts.Z.RefDeflSafeE1.send_bits_PBB, H.
Qed.

(** Pair: the empty stored block from an empty queue with no symbol; [em_core_b] after it. *)
(** Pair: the empty stored block from an empty queue with no symbol; [em_core_b_w] after it. *)
Theorem pair_tsb0_g : forall s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> em_inv_w s -> ubsan_halts.Z.DeflateState.ds_sym_next s = 0 ->
  dst_rel (ubsan_halts.Z.Trees.tr_stored_block s None 0 0) (RtDeflate14.setD_ts (PngModel.Trees.tr_stored_block [] 0 0
    (RtDeflate14.d_ts t)) t) pre_out pre_in
  /\ em_core_b_w (ubsan_halts.Z.Trees.tr_stored_block s None 0 0).
Proof.
  intros s t pre_out pre_in Hrel He Hsn.
  pose proof He as [Hc _].
  pose proof (ecw_pending _ Hc) as P0. pose proof (ecw_pout _ Hc) as PO0.
  pose proof (ecw_pbl _ Hc) as Hpbl. pose proof (ecw_lbs _ Hc) as Hlbs. pose proof (ecw_biv _ Hc) as Hv.
  destruct (tsb0_facts s ltac:(lia)) as (Fpo & Pr & V & B & PB).
  split.
  - destruct (pair_tr_stored_block s t pre_out pre_in None 0 0 [] Hrel Hsn PO0 ltac:(lia) ltac:(lia)
                ltac:(split; reflexivity)) as (H & _ & _).
    exact H.
  - apply (em_core_b_bw4_g s); [exact He | apply bw4_tr_stored_block; lia | lia | | rewrite V; lia | rewrite B; lia].
    apply PB. intros i Hi. exact (ecw_pbb _ Hc i Hi).
Qed.
(* Corollary of the general lemma above. *)
Theorem pair_tsb0 : forall s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> em_inv s -> ubsan_halts.Z.DeflateState.ds_sym_next s = 0 ->
  dst_rel (ubsan_halts.Z.Trees.tr_stored_block s None 0 0) (RtDeflate14.setD_ts (PngModel.Trees.tr_stored_block [] 0 0
    (RtDeflate14.d_ts t)) t) pre_out pre_in
  /\ em_core_b (ubsan_halts.Z.Trees.tr_stored_block s None 0 0).
Proof.
  intros s t pre_out pre_in Hd He Hs.
  destruct (pair_tsb0_g s t pre_out pre_in Hd (em_inv_w_of s He) Hs) as (D & B).
  split; [exact D|]. apply em_core_b_of_w; [|exact B].
  pose proof D as (G1 & _). destruct G1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Glb1 & _).
  pose proof Hd as (G0 & _). destruct G0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Glb0 & _).
  rewrite Glb1. change (RtDeflate14.d_cfg (RtDeflate14.setD_ts (PngModel.Trees.tr_stored_block [] 0 0 (RtDeflate14.d_ts
    t)) t)) with (RtDeflate14.d_cfg t).
  rewrite <- Glb0. exact (proj1 (ec_lbs _ (proj1 He))).
Qed.
