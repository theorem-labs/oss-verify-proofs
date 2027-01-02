(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.DEmit.DZTrailLive — the zlib trailer pair with live symbols.

    [DZHeader.pair_deflate_trailer] (port-small) asks for an empty symbol
    buffer.  At levels 1-9 the trailer runs after [deflate_fast] /
    [deflate_slow] return [finish_done], whose pairs (group M) give only
    [em_inv] ([sym_next = 3 * nsym]).  This is the same pair for any
    [sym_next]: the four trailer bytes and [bi_flush]'s at most two land
    below [lit_bufsize], so the symbol area is untouched ([BrZKit]'s
    [dst_putShortMSB] and [dst_flush_pending']).  The zlib wrapper only
    ([wrap = 1]); that is all compress_fuzzer's [deflateInit] produces.

    Requested by port-dict for [BrCompressCall] (claims board,       ).
    Ownership: group D (pc-deflate). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.Deflate ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields Core.Bridge.BrBits Core.Bridge.BrFlush.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs
  Core.Bridge.DEmit.BrDFlush Core.Bridge.DEmit.BrStored Core.Bridge.DEmit.BrFbKit Core.Bridge.DEmit.BrZKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DEmit.DZHeader.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


Lemma rt_psm_wrap32 : forall y ts, RtDeflate14.putShortMSB (wrap32 y) ts = RtDeflate14.putShortMSB y ts.
Proof.
  intros y ts. unfold RtDeflate14.putShortMSB.
  rewrite (DZHeader.bw_put_byte_u8 (Z.shiftr (wrap32 y) 8) (Z.shiftr y 8)) by apply DZHeader.u8_shiftr8_wrap32.
  rewrite (DZHeader.bw_put_byte_u8 (Z.land (wrap32 y) 255) (Z.land y 255)) by apply DZHeader.u8_land_wrap32.
  reflexivity.
Qed.

Lemma setD_ts_twice : forall x y t, RtDeflate14.setD_ts x (RtDeflate14.setD_ts y t) = RtDeflate14.setD_ts x t.
Proof. reflexivity. Qed.

Lemma psm_frame : forall s b,
  arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf (ubsan_halts.Z.DeflateLz.putShortMSB s b)) = arr_len
    (ubsan_halts.Z.DeflateState.ds_pending_buf s)
  /\ ubsan_halts.Z.DeflateState.ds_bi_valid (ubsan_halts.Z.DeflateLz.putShortMSB s b) =
    ubsan_halts.Z.DeflateState.ds_bi_valid s
  /\ ubsan_halts.Z.DeflateState.ds_strm (ubsan_halts.Z.DeflateLz.putShortMSB s b) = ubsan_halts.Z.DeflateState.ds_strm s
  /\ ubsan_halts.Z.DeflateState.ds_lit_bufsize (ubsan_halts.Z.DeflateLz.putShortMSB s b) =
    ubsan_halts.Z.DeflateState.ds_lit_bufsize s.
Proof.
  intros s b. unfold ubsan_halts.Z.DeflateLz.putShortMSB. cbv zeta. rewrite !pblen_put_byte, !strm_put_byte.
  split; [reflexivity|]. split; [unfold ubsan_halts.Z.DeflateState.put_byte; cbv zeta; autorewrite with s5f_pending
    s5f_pending_buf; reflexivity|].
  split; [reflexivity|]. exact (proj1 (gl_fields' _ _ (eq_trans (gl_put_byte _ _) (gl_put_byte s _)))).
Qed.

Theorem pair_deflate_trailer_live : forall s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> room s 10 -> fp_ok s ->
  ubsan_halts.Z.DeflateState.ds_wrap s = 1 -> 0 <= ubsan_halts.Z.DeflateState.ds_bi_valid s <= 16 ->
    ubsan_halts.Z.DeflateState.ds_pending s + 10 <= ubsan_halts.Z.DeflateState.ds_lit_bufsize s ->
  exists t', RtDeflate14.deflate_trailer t = RtDeflate14.DfRet (snd (ubsan_halts.Z.Deflate.deflate_trailer s)) t'
             /\ dst_rel (fst (ubsan_halts.Z.Deflate.deflate_trailer s)) t' pre_out pre_in.
Proof.
  intros s t pre_out pre_in Hrel [Hpo Hroom] Hok Hw Hbv Hlbs.
  pose proof Hrel as (Hg & _ & _ & _ & _ & Hm).
  assert (Gw : ubsan_halts.Z.DeflateState.ds_wrap s = RtDeflate14.d_wrap t)
    by (destruct Hg as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gw & _); exact Gw).
  assert (Sad : RtDeflate14.zs_adler (RtDeflate14.d_strm t) = ubsan_halts.Z.DeflateState.cs_adler
    (ubsan_halts.Z.DeflateState.ds_strm s))
    by (destruct Hm as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Sad & _); exact Sad).
  pose proof Hok as (Hav & Hlen32 & Htot0 & Htot64).
  rewrite ubsan_halts.Z.DeflateSafe.deflate_trailer_eq. unfold RtDeflate14.deflate_trailer. unfold
    ubsan_halts.Z.DeflateSafe.trailer_st. cbv zeta.
  rewrite <- Gw, Hw, Sad. cbn [Z.eqb Pos.eqb].
  set (a := ubsan_halts.Z.DeflateState.cs_adler (ubsan_halts.Z.DeflateState.ds_strm s)).
  (* the two halves of the adler *)
  destruct (dst_putShortMSB s t pre_out pre_in (wrap32 (Z.shiftr a 16)) Hrel ltac:(split; lia) ltac:(intros; lia))
    as (R1 & P1 & O1).
  destruct (psm_frame s (wrap32 (Z.shiftr a 16))) as (L1 & V1 & S1 & B1).
  rewrite rt_psm_wrap32 in R1.
  set (s1 := ubsan_halts.Z.DeflateLz.putShortMSB s (wrap32 (Z.shiftr a 16))) in *.
  destruct (dst_putShortMSB s1 _ pre_out pre_in (Z.land a 65535) R1
              ltac:(split; [exact O1 | rewrite P1, L1; lia]) ltac:(intros; rewrite P1, B1; lia))
    as (R2 & P2 & O2).
  destruct (psm_frame s1 (Z.land a 65535)) as (L2 & V2 & S2 & B2).
  rewrite d_ts_setD_ts', setD_ts_twice in R2.
  set (s2 := ubsan_halts.Z.DeflateLz.putShortMSB s1 (Z.land a 65535)) in *.
  (* the flush *)
  assert (Hbv2 : 0 <= ubsan_halts.Z.DeflateState.ds_bi_valid s2 <= 16) by (rewrite V2, V1; exact Hbv).
  assert (Hp2 : ubsan_halts.Z.DeflateState.ds_pending s2 + 2 < 2 ^ 32) by (rewrite P2, P1; lia).
  assert (Hsy2 : 0 < ubsan_halts.Z.DeflateState.ds_sym_next s2 -> ubsan_halts.Z.DeflateState.ds_pending s2 + 2 <=
    ubsan_halts.Z.DeflateState.ds_lit_bufsize s2)
    by (intros _; rewrite P2, P1, B2, B1; lia).
  assert (Hfr2 : flush_room s2) by (right; split; [exact O2 | rewrite P2, P1, L2, L1; lia]).
  assert (Hok2 : fp_ok s2) by (unfold fp_ok; rewrite S2, S1, L2, L1; exact Hok).
  pose proof (dst_flush_pending' s2 _ pre_out pre_in R2 O2 Hbv2 Hp2 Hsy2 Hfr2 Hok2) as H2.
  clearbody s1 s2.
  revert H2.
  generalize (ubsan_halts.Z.DeflateLz.flush_pending s2) as x2.
  generalize (RtDeflate14.flush_pending (RtDeflate14.setD_ts (RtDeflate14.putShortMSB (Z.land a 65535)
    (RtDeflate14.putShortMSB (Z.shiftr a 16) (RtDeflate14.d_ts t))) t))
    as t2.
  intros t2 x2 H2.
  assert (Ew : ubsan_halts.Z.DeflateState.ds_wrap x2 = RtDeflate14.d_wrap t2)
    by (destruct H2 as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gw2 & _) & _);
        exact Gw2).
  rewrite <- Ew.
  destruct (0 <? ubsan_halts.Z.DeflateState.ds_wrap x2); cbn [fst snd].
  - exists (RtDeflate14.setD_wrap (- ubsan_halts.Z.DeflateState.ds_wrap x2) t2).
    pose proof (DZHeader.dst_rel_wrap _ _ _ _ (- ubsan_halts.Z.DeflateState.ds_wrap x2) H2) as H3.
    split; [|exact H3].
    rewrite (DZHeader.pend_zlen _ _ _ _ H3).
    destruct (negb (ubsan_halts.Z.DeflateState.ds_pending (ubsan_halts.Z.DeflateState.set_wrap x2 (-
      ubsan_halts.Z.DeflateState.ds_wrap x2)) =? 0)); reflexivity.
  - exists t2. split; [|exact H2].
    rewrite (DZHeader.pend_zlen _ _ _ _ H2). destruct (negb (ubsan_halts.Z.DeflateState.ds_pending x2 =? 0));
      reflexivity.
Qed.

