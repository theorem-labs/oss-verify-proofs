(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.IRelParams — J2-M6: the S5-to-RT bridge across deflateParams between calls (pc-inflate,           ;
      STATEMENT DRAFT r0, for              (J2-M3, RT side),                (bridge owner) and the TL)

    The same shape as J2-M4's call pair (IRelCall / IRelCallR2 / IRelCallL0), across one deflateParams call:
    - S5: gzio's model of deflateParams, GzDP/DP_Model.deflateParams_core (submission 20's text;        's gz line);
    - RT: Spec/PngModel/DeflateParams.deflate_params (g-residue's M3 r0, 1b5d6592);
    - the between-call relation is M4 r3's: dst_rel, RT's [rt_bi] (mt_inv / fin_inv at levels 1-9, mt0_inv / fin0_inv
      at level 0), S5's [em_core_bl] (em_core_b at levels 1-9, em_core_b0 at level 0).
    deflateParams may run deflate(Z_BLOCK) first (a change of strategy or of compression function, unless last_flush =
    -2), then changes the level (sliding or clearing the hash on the way out of level 0) and the strategy.

    [M4b_call_blk_bs] is the internal call: M4b r3 at flush Z_BLOCK.  The whole call is
    IRelParamsR4.M6_params_r4 (rt_bi r4). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.MLz
  Core.Bridge.DMatch.DMatchDefsG Core.Bridge.DMatch.MChainW Core.Bridge.DMatch.MFill1 Core.Bridge.DMatch.MFill2
  Core.Bridge.DMatch.MFill3 Core.Bridge.DMatch.MFill4 Core.Bridge.DMatch.MLm2 Core.Bridge.DMatch.MLm3
  Core.Bridge.DMatch.MFast1 Core.Bridge.DMatch.MFast2 Core.Bridge.DMatch.MFast3 Core.Bridge.DMatch.MFast4
  Core.Bridge.DMatch.MFast5 Core.Bridge.DMatch.MFast6 Core.Bridge.DMatch.MFast7 Core.Bridge.DMatch.MLazy1
  Core.Bridge.DMatch.MLazy2 Core.Bridge.DMatch.MLazy3 Core.Bridge.DMatch.MLazy4 Core.Bridge.DMatch.MLazy5
  Core.Bridge.DMatch.MLazy6 Core.Bridge.DMatch.MHuff Core.Bridge.DMatch.MRle Core.Bridge.DMatch.DMatchIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG Core.Bridge.DEmit.BrTopDefs Core.Bridge.DEmit.DStKit
  Core.Bridge.DEmit.DStTrip Core.Bridge.DEmit.DStWin Core.Bridge.DEmit.DStTail Core.Bridge.DEmit.DStored
  Core.Bridge.DEmit.DStoredIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelCallC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelCallCF
  Core.Bridge.IRelCallE Core.Bridge.IRelCallCH Core.Bridge.IRelCallCS Core.Bridge.IRelCallH Core.Bridge.IRelCallB
  Core.Bridge.IRelCallD Core.Bridge.IRelCallHG Core.Bridge.IRelCallT Core.Bridge.IRelCallR2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState ubsan_halts.Z.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate Core.Spec.PngModel.DeflateParams.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.GzDP.DP_Model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.IRelCall Core.Bridge.IRelCallF Core.Bridge.IRelCallL0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs.
Import ListNotations.
Local Open Scope Z_scope.


(** The internal call: M4b r3 at Z_BLOCK.  No [0 < avail_out] premise: at avail_out = 0 both sides answer
    Z_BUF_ERROR with the state unchanged (deflateParams then reads the block boundary itself).
    r5 (M5 r1,                    ): levels 1-9 run IRelCallM5T's [m5_call_r2 bsI], so the internal call is stated
    over the same block-state predicate [bsI], carried beside rt_bi (M6's [rt_bi4] carries             's [bs_inv]).
    The r0 forms (rt_bi alone: M4b_call_blk, M6_params) are retired; M6's statement is IRelParamsR4.M6_params_r4. *)
(** The internal call: M4b r3 at Z_BLOCK.  No [0 < avail_out] premise: at avail_out = 0 both sides answer
    Z_BUF_ERROR with the state unchanged (deflateParams then reads the block boundary itself).
    r5 (M5 r1,                    ): levels 1-9 run IRelCallM5T's [m5_call_r2_g bsI], so the internal call is stated
    over the same block-state predicate [bsI], carried beside rt_bi_g w m (M6's [rt_bi4] carries             's [bs_inv]).
    The r0 forms (rt_bi_g w m alone: M4b_call_blk, M6_params) are retired; M6's statement is IRelParamsR4.M6_params_r4. *)
Definition M4b_call_blk_bs_g (w m : Z) (bsI : RtDeflate14.DSt -> Prop) : Prop :=
  forall s t pre_out pre_in,
    dst_rel s t pre_out pre_in -> rt_bi_g w m t -> bsI t -> em_core_bl_w s ->
    (ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.INIT_STATE \/
      ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.BUSY_STATE \/
      ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.FINISH_STATE \/
      ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.GZIP_STATE) ->
    ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) +
      ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) + 2 ^ 17 < 2 ^ 64 ->
    exists code t', RtDeflate14.deflate Z_BLOCK t = RtDeflate14.DfRet code t'
      /\ snd (ubsan_halts.Z.Deflate.deflate_core s Z_BLOCK) = code
      /\ dst_rel (fst (ubsan_halts.Z.Deflate.deflate_core s Z_BLOCK)) t' pre_out pre_in
      /\ rt_bi_g w m t' /\ em_core_bl_w (fst (ubsan_halts.Z.Deflate.deflate_core s Z_BLOCK)).
Definition M4b_call_blk_bs (bsI : RtDeflate14.DSt -> Prop) : Prop :=
  forall s t pre_out pre_in,
    dst_rel s t pre_out pre_in -> rt_bi t -> bsI t -> em_core_bl s ->
    (ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.INIT_STATE \/
      ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.BUSY_STATE \/
      ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.FINISH_STATE \/
      ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.GZIP_STATE) ->
    ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) +
      ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) + 2 ^ 17 < 2 ^ 64 ->
    exists code t', RtDeflate14.deflate Z_BLOCK t = RtDeflate14.DfRet code t'
      /\ snd (ubsan_halts.Z.Deflate.deflate_core s Z_BLOCK) = code
      /\ dst_rel (fst (ubsan_halts.Z.Deflate.deflate_core s Z_BLOCK)) t' pre_out pre_in
      /\ rt_bi t' /\ em_core_bl (fst (ubsan_halts.Z.Deflate.deflate_core s Z_BLOCK)).
