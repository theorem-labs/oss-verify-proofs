(** * Bridge.IRelParams — J2-M6: the S5-to-RT bridge across deflateParams between calls (pc-inflate, 2026-11-03;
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
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require DeflateState Deflate.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Base Chunk ZBitsOut Trees Deflate DeflateParams.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDP Require DP_Model.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge Require Import IRelArr IRelDefl IRelCall IRelCallF IRelCallL0.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge.DEmit Require Import DEmitDefs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge.DMatch Require Import DMatchDefs.
Import ListNotations.
Local Open Scope Z_scope.

Module RDP := OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel.DeflateParams.
Module DPM := OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDP.DP_Model.

(** The internal call: M4b r3 at Z_BLOCK.  No [0 < avail_out] premise: at avail_out = 0 both sides answer
    Z_BUF_ERROR with the state unchanged (deflateParams then reads the block boundary itself).
    r5 (M5 r1,              04:59Z): levels 1-9 run IRelCallM5T's [m5_call_r2 bsI], so the internal call is stated
    over the same block-state predicate [bsI], carried beside rt_bi (M6's [rt_bi4] carries             's [bs_inv]).
    The r0 forms (rt_bi alone: M4b_call_blk, M6_params) are retired; M6's statement is IRelParamsR4.M6_params_r4. *)
Definition M4b_call_blk_bs (bsI : RD.DSt -> Prop) : Prop :=
  forall s t pre_out pre_in,
    dst_rel s t pre_out pre_in -> rt_bi t -> bsI t -> em_core_bl s ->
    (DS.ds_status s = DS.INIT_STATE \/ DS.ds_status s = DS.BUSY_STATE \/ DS.ds_status s = DS.FINISH_STATE \/ DS.ds_status s = DS.GZIP_STATE) ->
    DS.cs_total_out (DS.ds_strm s) + DS.cs_avail_out (DS.ds_strm s) + 2 ^ 17 < 2 ^ 64 ->
    exists code t', RD.deflate Z_BLOCK t = RD.DfRet code t'
      /\ snd (SDfl.deflate_core s Z_BLOCK) = code
      /\ dst_rel (fst (SDfl.deflate_core s Z_BLOCK)) t' pre_out pre_in
      /\ rt_bi t' /\ em_core_bl (fst (SDfl.deflate_core s Z_BLOCK)).
