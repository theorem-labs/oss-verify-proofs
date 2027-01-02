(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.DEmit.BrTrFlushDefs — RT's side of pair D22 ([_tr_flush_block]).

    The block the two [FLUSH_BLOCK_ONLY]s hand to [_tr_flush_block]: S5
    passes a window OFFSET ([DeflateOverlay.fb_buf], [None] when
    [block_start < 0]) and [stored_len] mod 2^64 ([fb_len]); RT passes the
    window BYTES ([win_take]) and the plain [Z] length, and returns the
    data type separately ([rt_fb]).  Under [em_core] and [fb_lz] the
    length is in [[0, 2^32)], so the two lengths agree.  [BrTrFlush]
    re-exports this file. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(** RT's [_tr_flush_block] call inside [flush_block_only]. *)
Definition rt_fb (t : RtDeflate14.DSt) (last : Z) : Z * PngModel.Trees.TSt :=
  let l := RtDeflate14.d_ls t in
  let bs := RtDeflate14.ls_blockstart l in
  let stored_len := RtDeflate14.ls_strstart l - bs in
  let buf := if Z.leb 0 bs then Some (RtDeflate14.win_take (RtDeflate14.ls_window l) bs stored_len) else None in
  PngModel.Trees.tr_flush_block buf stored_len last (Chunk.dg_level (RtDeflate14.d_cfg t)) (Chunk.dg_strategy
    (RtDeflate14.d_cfg t))
                    (RtDeflate14.zs_datatype (RtDeflate14.d_strm t)) (RtDeflate14.d_ts t).

(** The RT state right after it (data type and trees installed). *)
Definition rt_fb_state (t : RtDeflate14.DSt) (last : Z) : RtDeflate14.DSt :=
  RtDeflate14.setD_ts (snd (rt_fb t last)) (RtDeflate14.setD_strm (RtDeflate14.setZ_datatype (fst (rt_fb t last))
    (RtDeflate14.d_strm t)) t).
