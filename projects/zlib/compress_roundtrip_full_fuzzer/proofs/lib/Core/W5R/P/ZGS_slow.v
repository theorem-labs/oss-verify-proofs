(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5R.P.ZGS_slow — FROZEN statements of the deflate_slow family at every deflateInit2 geometry (mmap-port,
                ; geometry pin,                  (a): every family's per-lemma statements frozen before its units)

    One [*_stmtG : Prop] per lemma of the family that another file uses (the cross-file interface), and the G forms
    of the four continuation shapes those statements name ([KINSG], [KT1G], [KLMG], [KAG]).  Each is the old
    statement rewritten by template r1's rules: the section variables closed in the old order with [WS HS LB] after
    [L], then the context [slow_ctxG], then the section's contract hypotheses in their G forms; [SINV] / [SK] /
    [SKx] / [SKret] / [KH] / [KD] in their G forms; window and strstart bounds 65536 -> [2 * WS]; [ILI] -> [ILIG WS HS];
    [SCFGg] -> [SCFGgG]; [sdist_ok] / [sdec_ok] / [stail_ok] / [tail_safe] at [WS], [strip_ok] / [sloop_ok] at
    [WS HS]; the premises [ds_w_size X = 32768], [ds_hash_size X = 32768], [ds_lit_bufsize X = 16384] dropped (they
    are [dszG] inside [SINVG]).  Kept: u16 value bounds (65536 / 65535 masks), the distance bound [dd < 32768]
    (the d_code table's), [0 <= flush <= 5].  Unit file -> statements: Z_slow_lit / Z_slow_litT / Zg_slow_fill /
    Z_slow_misc / Z_slow_fbA / Z_slow_fbB / Z_slow_fbC / Zg_slow_fbD / Z_slow_dist1 / Z_slow_hash / Z_slow_dist2 /
    Z_slow_dist / Z_slow (slow_tail1 only) / Zg_slow (the contract [deflate_slow_specG]).  NEW. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zg_slow_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_slow_frameG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.DeflateOverlay ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefFlushBlk13
  ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflFast6 ubsan_halts.Z.RefDeflSlow2
  ubsan_halts.Z.RefDeflSlow3 ubsan_halts.Z.RefDeflSlow5 ubsan_halts.Z.RefDeflSlow6 ubsan_halts.Z.RefDeflSafeW
  ubsan_halts.Z.LmatchModel ubsan_halts.Z.ZCorollaries.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(* ------------------------------------------------------------------------- *)
(* The continuation shapes                                                   *)
(* ------------------------------------------------------------------------- *)

(** Z_slow_dist1's [KINS]. *)
Definition KINSG (L : dlay) (WS HS LB flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32)
    (me : mem) (Q : machine_state -> Prop) (T : deflate_state) (mi : Z) (v11 v12 : word) : Prop :=
  forall (y1 y5 y6 y7 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31 : word) (m' : mem),
    SINVG L WS HS LB flush rest0 lo r me T m' ->
    evt psegs Q (MS (slowR L r y1 y5 y6 y7 (wz flush) (wz (ds_strstart T + 1)) v11 v12 (wz mi) (wz (ds_prev_length T - 1)) y15 y16 y17 y18 y19 y25 y28 y29 y30 y31)
                    F (wz (symaddr (Symbols.Plain.s_deflate_slow + 0x2f8)%Z)) fc None m' (seg_rom psegs)).

(** Z_slow_dist1's [KT1]. *)
Definition KT1G (L : dlay) (WS HS LB flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32)
    (me : mem) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31 : word) (w12 : Z) (m' : mem),
    SINVG L WS HS LB flush rest0 lo r me (sdist1 X) m' -> Z.land (w12 mod 18446744073709551616) 65535 = sdist_D X ->
    evt psegs Q (MS (slowR L r y1 y5 y6 y7 (wz flush) (wz (ds_strstart X)) (wz (ds_lookahead X)) (wz w12) (wz (sdist_D X)) y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31)
                    F (wz (symaddr (Symbols.Plain.s_deflate_slow + 0x274)%Z)) fc None m' (seg_rom psegs)).

(** Z_slow_hash's [KLM]. *)
Definition KLMG (L : dlay) (WS HS LB flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32)
    (me : mem) (Q : machine_state -> Prop) (s : deflate_state) (hh : Z) : Prop :=
  forall (y1 y5 y6 y7 y13 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31 : word) (m' : mem),
    SINVG L WS HS LB flush rest0 lo r me s m' ->
    evt psegs Q (MS (slowR L r y1 y5 y6 y7 (wz flush) (wz 2) (wz hh) (wz (ds_prev_length s)) y13 (wz (ds_strstart s)) y15 y16 y17 y18 y19 y25 y28 y29 y30 y31) F (wz (symaddr (Symbols.Plain.s_deflate_slow + 0x16c)%Z)) fc None m' (seg_rom psegs)).

(** Z_slow_dist2's [KA]. *)
Definition KAG (L : dlay) (WS HS LB flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32)
    (me : mem) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31 : word) (m' : mem),
    SINVG L WS HS LB flush rest0 lo r me X m' ->
    evt psegs Q (MS (slowR L r y1 y5 y6 y7 (wz flush) (wz (ds_strstart X)) y11 y12 y13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31) F (wz (symaddr (Symbols.Plain.s_deflate_slow + 0x424)%Z)) fc None m' (seg_rom psegs)).

(* ------------------------------------------------------------------------- *)
(* Level 1                                                                   *)
(* ------------------------------------------------------------------------- *)

(** Z_slow_lit's [slow_tlit]. *)
Definition slow_tlit_stmtG : Prop :=
  forall (L : dlay) (WS HS LB flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem),
  slow_ctxG L WS HS LB inp rest0 lo r me ->
  forall (Q : machine_state -> Prop) (X : deflate_state)
    (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31 : word) (m : mem),
  SINVG L WS HS LB flush rest0 lo r me X m ->
  strip_inv X -> 1 <= ds_strstart X -> ds_strstart X <= 2 * WS ->
  (ds_sym_next X + 3 <> ds_sym_end X -> SKG L WS HS LB flush rest0 lo r F fc me Q Z_SLOW_LTAIL (slit1 X)) ->
  (ds_sym_next X + 3 = ds_sym_end X -> SKG L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Plain.s_deflate_slow + 0x3f4)%Z) (slit1 X)) ->
  evt psegs Q (MS (slowR L r y1 y5 y6 y7 (wz flush) y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31) F (wz (symaddr (Symbols.Plain.s_deflate_slow + 0x370)%Z)) fc None m (seg_rom psegs)).

(** Z_slow_litT's [slow_tlitT]. *)
Definition slow_tlitT_stmtG : Prop :=
  forall (L : dlay) (WS HS LB flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem),
  slow_ctxG L WS HS LB inp rest0 lo r me ->
  forall (Q : machine_state -> Prop) (X : deflate_state)
    (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31 : word) (m : mem),
  SINVG L WS HS LB flush rest0 lo r me X m ->
  strip_inv X -> 1 <= ds_strstart X -> ds_strstart X <= 2 * WS ->
  SKG L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Plain.s_deflate_slow + 0x640)%Z) (break1_st X) ->
  evt psegs Q (MS (slowR L r y1 y5 y6 y7 (wz flush) y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31) F (wz (symaddr (Symbols.Plain.s_deflate_slow + 0x5c4)%Z)) fc None m (seg_rom psegs)).

(** Zg_slow_fill's [slow_fillg] (its section hypothesis: fill_window's G contract). *)
Definition slow_fillg_stmtG : Prop :=
  forall (L : dlay) (WS HS LB flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem),
  slow_ctxG L WS HS LB inp rest0 lo r me -> fill_window_stmtgG ->
  forall (Q : machine_state -> Prop) (X : deflate_state)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x25 x28 x29 x30 x31 : word) (m : mem),
  SINVG L WS HS LB flush rest0 lo r me X m ->
  strip_ok WS HS X flush -> 0 <= flush <= 5 ->
  ds_wrap X <> 2 -> cs_avail_in (ds_strm X) < 2^31 -> din_tie inp X ->
  (forall X1, st_fill X flush = (X1, Some (LRet need_more)) -> SKretG L WS HS LB flush rest0 lo r F fc me Q 0 X1) ->
  (forall X1, st_fill X flush = (X1, Some LBreak) -> SKG L WS HS LB flush rest0 lo r F fc me Q Z_SLOW_TAIL X1) ->
  (forall X1, st_fill X flush = (X1, None) -> 3 <= ds_lookahead X1 -> KHG L WS HS LB flush rest0 lo r F fc me Q X1) ->
  (forall X1, st_fill X flush = (X1, None) -> ds_lookahead X1 < 3 -> KDG L WS HS LB flush rest0 lo r F fc me Q (prev_st X1)) ->
  evt psegs Q (MS (slowR L r x1 x5 x6 x7 (wz flush) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x25 x28 x29 x30 x31) F (wz Z_SLOW_HEAD) fc None m (seg_rom psegs)).

(** Z_slow_misc's five continuation steps. *)
Definition slow_avail_stmtG : Prop :=
  forall (L : dlay) (WS HS LB flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem),
  slow_ctxG L WS HS LB inp rest0 lo r me ->
  forall (Q : machine_state -> Prop) (X : deflate_state),
  0 <= ds_strstart X < 2^31 -> 0 <= ds_lookahead X < 2^31 ->
  SKG L WS HS LB flush rest0 lo r F fc me Q Z_SLOW_HEAD (avail0_st X) ->
  SKG L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Plain.s_deflate_slow + 0x440)%Z) X.

Definition slow_ltail_stmtG : Prop :=
  forall (L : dlay) (WS HS LB flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem),
  slow_ctxG L WS HS LB inp rest0 lo r me ->
  forall (Q : machine_state -> Prop) (Y : deflate_state),
  0 <= ds_strstart Y < 2^31 -> 0 <= ds_lookahead Y < 2^31 -> 0 <= cs_avail_out (ds_strm Y) < 2^31 ->
  (cs_avail_out (ds_strm Y) = 0 -> SKretG L WS HS LB flush rest0 lo r F fc me Q 0 (ltail_st Y)) ->
  (cs_avail_out (ds_strm Y) <> 0 -> SKG L WS HS LB flush rest0 lo r F fc me Q Z_SLOW_HEAD (ltail_st Y)) ->
  SKG L WS HS LB flush rest0 lo r F fc me Q Z_SLOW_LTAIL Y.

Definition slow_aexit_stmtG : Prop :=
  forall (L : dlay) (WS HS LB flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem),
  slow_ctxG L WS HS LB inp rest0 lo r me ->
  forall (Q : machine_state -> Prop) (Z0 : deflate_state),
  0 <= cs_avail_out (ds_strm Z0) < 2^31 ->
  (cs_avail_out (ds_strm Z0) = 0 -> SKretG L WS HS LB flush rest0 lo r F fc me Q 0 Z0) ->
  (cs_avail_out (ds_strm Z0) <> 0 -> SKG L WS HS LB flush rest0 lo r F fc me Q Z_SLOW_HEAD Z0) ->
  SKG L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Plain.s_deflate_slow + 0x504)%Z) Z0.

Definition slow_fin_stmtG : Prop :=
  forall (L : dlay) (WS HS LB flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem),
  slow_ctxG L WS HS LB inp rest0 lo r me ->
  forall (Q : machine_state -> Prop) (Z0 : deflate_state),
  (* 1.4 (W5R Z_slow_misc at 1.4): FLUSH_BLOCK(s, 1)'s finish test also reads pending and wrap; under wrap <> 0 it
     is 1.3.1's avail_out test, so the statement keeps that code and takes wrap <> 0 *)
  0 <= cs_avail_out (ds_strm Z0) < 2^31 -> ds_wrap Z0 <> 0 -> - 2^31 <= ds_wrap Z0 < 2^31 ->
  SKretG L WS HS LB flush rest0 lo r F fc me Q (if cs_avail_out (ds_strm Z0) =? 0 then 2 else 3) Z0 ->
  SKxG L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Plain.s_deflate_slow + 0x738)%Z) Z0.

(* mmap-port fb14 (          ): slow_fin at the zlib 1.4 FLUSH_BLOCK model, beside slow_fin_stmtG until the top-side
   switch.  No wrap premise; the walk answers the 1.4 code: finish_started (2) iff avail_out == 0 && (pending != 0 ||
   wrap != 0), else finish_done (3) (the shape of             's rle_finB14G). *)
Definition slow_fin14_stmtG : Prop :=
  forall (L : dlay) (WS HS LB flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem),
  slow_ctxG L WS HS LB inp rest0 lo r me ->
  forall (Q : machine_state -> Prop) (Z0 : deflate_state),
  0 <= cs_avail_out (ds_strm Z0) < 2^31 -> 0 <= ds_pending Z0 < 2^64 -> - 2^31 <= ds_wrap Z0 < 2^31 ->
  SKretG L WS HS LB flush rest0 lo r F fc me Q
    (if cs_avail_out (ds_strm Z0) =? 0 then (if negb (ds_pending Z0 =? 0) || negb (ds_wrap Z0 =? 0) then 2 else 3) else 3) Z0 ->
  SKxG L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Plain.s_deflate_slow + 0x738)%Z) Z0.

Definition slow_decide_stmtG : Prop :=
  forall (L : dlay) (WS HS LB flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem),
  slow_ctxG L WS HS LB inp rest0 lo r me ->
  forall (Q : machine_state -> Prop) (X : deflate_state),
  0 <= ds_prev_length X <= 258 -> 0 <= ds_match_length X <= 258 -> 0 <= ds_match_available X <= 1 ->
  (dist_cond X = true ->
   forall (y1 y5 y6 y7 y10 y11 y13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31 : word) (m' : mem),
     SINVG L WS HS LB flush rest0 lo r me X m' ->
     evt psegs Q (MS (slowR L r y1 y5 y6 y7 (wz flush) y10 y11 (wz (ds_prev_length X)) y13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31) F (wz (symaddr (Symbols.Plain.s_deflate_slow + 0x1e0)%Z)) fc None m' (seg_rom psegs))) ->
  (dist_cond X = false -> ds_match_available X <> 0 -> SKG L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Plain.s_deflate_slow + 0x370)%Z) X) ->
  (dist_cond X = false -> ds_match_available X = 0 -> SKG L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Plain.s_deflate_slow + 0x440)%Z) X) ->
  KDG L WS HS LB flush rest0 lo r F fc me Q X.

(** The four flush-block steps (their section hypotheses: the trees' two G contracts). *)
Definition slow_fbA_stmtG : Prop :=
  forall (L : dlay) (WS HS LB flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem),
  slow_ctxG L WS HS LB inp rest0 lo r me -> tr_flush_block_stmtG -> tr_flush_bits_stmtG ->
  forall (Q : machine_state -> Prop) (X : deflate_state)
    (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x25 x28 x29 x30 x31 : word) (m : mem),
  SINVG L WS HS LB flush rest0 lo r me X m ->
  flush_ok X 0 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_block_only X 0))) <= length rest0)%nat ->
  SKG L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Plain.s_deflate_slow + 0x504)%Z) (flush_block_only X 0) ->
  evt psegs Q (MS (slowR L r x1 x5 x6 x7 (wz flush) (wz (ds_strstart X)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x25 x28 x29 x30 x31) F (wz (symaddr (Symbols.Plain.s_deflate_slow + 0x424)%Z)) fc None m (seg_rom psegs)).

Definition slow_fbB_stmtG : Prop :=
  forall (L : dlay) (WS HS LB flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem),
  slow_ctxG L WS HS LB inp rest0 lo r me -> tr_flush_block_stmtG -> tr_flush_bits_stmtG ->
  forall (Q : machine_state -> Prop) (X : deflate_state)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x25 x28 x29 x30 x31 : word) (m : mem),
  SINVG L WS HS LB flush rest0 lo r me X m ->
  flush_ok X 0 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_block_only X 0))) <= length rest0)%nat ->
  SKG L WS HS LB flush rest0 lo r F fc me Q Z_SLOW_LTAIL (flush_block_only X 0) ->
  evt psegs Q (MS (slowR L r x1 x5 x6 x7 (wz flush) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x25 x28 x29 x30 x31) F (wz (symaddr (Symbols.Plain.s_deflate_slow + 0x3f4)%Z)) fc None m (seg_rom psegs)).

Definition slow_fbC_stmtG : Prop :=
  forall (L : dlay) (WS HS LB flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem),
  slow_ctxG L WS HS LB inp rest0 lo r me -> tr_flush_block_stmtG -> tr_flush_bits_stmtG ->
  forall (Q : machine_state -> Prop) (X : deflate_state)
    (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x25 x28 x29 x30 x31 : word) (m : mem),
  SINVG L WS HS LB flush rest0 lo r me X m ->
  flush_ok X 1 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_block_only X 1))) <= length rest0)%nat ->
  SKxG L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Plain.s_deflate_slow + 0x738)%Z) (flush_block_only X 1) ->
  evt psegs Q (MS (slowR L r x1 x5 x6 x7 (wz flush) (wz (ds_strstart X)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x25 x28 x29 x30 x31) F (wz (symaddr (Symbols.Plain.s_deflate_slow + 0x660)%Z)) fc None m (seg_rom psegs)).

Definition slow_fbD_stmtG : Prop :=
  forall (L : dlay) (WS HS LB flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem),
  slow_ctxG L WS HS LB inp rest0 lo r me -> tr_flush_block_stmtG -> tr_flush_bits_stmtG ->
  forall (Q : machine_state -> Prop) (X : deflate_state)
    (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x25 x28 x29 x30 x31 : word) (m : mem),
  SINVG L WS HS LB flush rest0 lo r me X m ->
  flush_ok X 0 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_block_only X 0))) <= length rest0)%nat ->
  SKxG L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Plain.s_deflate_slow + 0x7fc)%Z) (flush_block_only X 0) ->
  evt psegs Q (MS (slowR L r x1 x5 x6 x7 (wz flush) (wz (ds_strstart X)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x25 x28 x29 x30 x31) F (wz (symaddr (Symbols.Plain.s_deflate_slow + 0x684)%Z)) fc None m (seg_rom psegs)).

(** Z_slow_dist1's [slow_tdist1]. *)
Definition slow_tdist1_stmtG : Prop :=
  forall (L : dlay) (WS HS LB flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem),
  slow_ctxG L WS HS LB inp rest0 lo r me ->
  forall (Q : machine_state -> Prop) (X : deflate_state)
    (y1 y5 y6 y7 y10 y11 y13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31 : word) (m : mem),
  SINVG L WS HS LB flush rest0 lo r me X m ->
  strip_inv X -> 3 <= ds_prev_length X -> 1 <= ds_lookahead X <= 2 * WS ->
  KT1G L WS HS LB flush rest0 lo r F fc me Q X ->
  evt psegs Q (MS (slowR L r y1 y5 y6 y7 (wz flush) y10 y11 (wz (ds_prev_length X)) y13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31) F (wz (symaddr (Symbols.Plain.s_deflate_slow + 0x1e0)%Z)) fc None m (seg_rom psegs)).

(** Z_slow_hash's [slow_hash] and [slow_lm]. *)
Definition slow_hash_stmtG : Prop :=
  forall (L : dlay) (WS HS LB flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem),
  slow_ctxG L WS HS LB inp rest0 lo r me ->
  forall (Q : machine_state -> Prop) (X : deflate_state),
  strip_inv X -> 3 <= ds_lookahead X ->
  KLMG L WS HS LB flush rest0 lo r F fc me Q (hash_st X) (hash_hh X) ->
  KHG L WS HS LB flush rest0 lo r F fc me Q X.

Definition slow_lm_stmtG : Prop :=
  forall (L : dlay) (WS HS LB flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem),
  slow_ctxG L WS HS LB inp rest0 lo r me ->
  forall (Q : machine_state -> Prop) (s : deflate_state) (hh : Z),
  0 <= ds_prev_length s <= 258 -> 0 <= ds_max_lazy_match s < 2^31 -> 0 <= ds_strstart s <= 2 * WS ->
  ds_match_length s = 2 -> 0 <= hh < 65536 -> 0 <= ds_strategy s <= 4 ->
  (sl_lm_cond s hh = true -> lm_ok s hh) -> strip_inv (st_lm s hh) ->
  KDG L WS HS LB flush rest0 lo r F fc me Q (st_lm s hh) ->
  KLMG L WS HS LB flush rest0 lo r F fc me Q s hh.

(* ------------------------------------------------------------------------- *)
(* Levels 2-3: the distance branch                                           *)
(* ------------------------------------------------------------------------- *)

(** Z_slow_dist2's [slow_tdist2], [slow_ins], [slow_dexit]. *)
Definition slow_tdist2_stmtG : Prop :=
  forall (L : dlay) (WS HS LB flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem),
  slow_ctxG L WS HS LB inp rest0 lo r me ->
  forall (Q : machine_state -> Prop) (S : deflate_state) (dd w12 : Z)
    (y1 y5 y6 y7 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31 : word) (m : mem),
  SINVG L WS HS LB flush rest0 lo r me S m ->
  Z.land (w12 mod 18446744073709551616) 65535 = dd -> 0 <= dd < 32768 ->
  0 <= ds_strstart S <= 2 * WS -> 1 <= ds_lookahead S <= 2 * WS -> 3 <= ds_prev_length S <= 258 -> ds_prev_length S - 1 <= ds_lookahead S ->
  3 <= ds_strstart S + ds_lookahead S <= 2 * WS -> 0 <= ds_sym_next S < 2^18 -> 0 <= ds_sym_end S < 2^18 ->
  (forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_fc S) i < 65536) ->
  KINSG L WS HS LB flush rest0 lo r F fc me Q (dist2_st (sdist2 S (d_code dd))) (ds_strstart S + ds_lookahead S - 3) (wz (ds_sym_next S)) (wz (ds_sym_end S)) ->
  evt psegs Q (MS (slowR L r y1 y5 y6 y7 (wz flush) (wz (ds_strstart S)) (wz (ds_lookahead S)) (wz w12) (wz dd) y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31)
                  F (wz (symaddr (Symbols.Plain.s_deflate_slow + 0x274)%Z)) fc None m (seg_rom psegs)).

Definition slow_ins_stmtG : Prop :=
  forall (L : dlay) (WS HS LB flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem),
  slow_ctxG L WS HS LB inp rest0 lo r me ->
  forall (n : nat) (Q : machine_state -> Prop) (X : deflate_state) (mi : Z) (v11 v12 : word),
  ILIG WS HS X -> ds_prev_length X = Z.of_nat n -> (1 <= n)%nat -> Z.of_nat n <= 258 -> ds_strstart X + Z.of_nat n + 1 <= 2 * WS ->
  0 <= mi -> mi + 2 < 2 * WS ->
  (forall (y1 y5 y6 y7 y13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31 : word) (m' : mem),
     SINVG L WS HS LB flush rest0 lo r me (deflate_slow_insert n X mi) m' ->
     evt psegs Q (MS (slowR L r y1 y5 y6 y7 (wz flush) (wz (ds_strstart (deflate_slow_insert n X mi) + 1)) v11 v12 y13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31)
                     F (wz (symaddr (Symbols.Plain.s_deflate_slow + 0x410)%Z)) fc None m' (seg_rom psegs))) ->
  KINSG L WS HS LB flush rest0 lo r F fc me Q X mi v11 v12.

Definition slow_dexit_stmtG : Prop :=
  forall (L : dlay) (WS HS LB flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem),
  slow_ctxG L WS HS LB inp rest0 lo r me ->
  forall (Q : machine_state -> Prop) (Xf : deflate_state) (sn se : Z)
    (y1 y5 y6 y7 y13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31 : word) (m : mem),
  SINVG L WS HS LB flush rest0 lo r me Xf m -> 0 <= sn < 2^32 -> 0 <= se < 2^32 ->
  (sn <> se -> SKG L WS HS LB flush rest0 lo r F fc me Q Z_SLOW_HEAD (exit_st Xf)) ->
  (sn = se -> KAG L WS HS LB flush rest0 lo r F fc me Q (exit_st Xf)) ->
  evt psegs Q (MS (slowR L r y1 y5 y6 y7 (wz flush) (wz (ds_strstart Xf + 1)) (wz sn) (wz se) y13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31) F (wz (symaddr (Symbols.Plain.s_deflate_slow + 0x410)%Z)) fc None m (seg_rom psegs)).

(** Z_slow_dist's [slow_dist]. *)
Definition slow_dist_stmtG : Prop :=
  forall (L : dlay) (WS HS LB flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem),
  slow_ctxG L WS HS LB inp rest0 lo r me ->
  forall (Q : machine_state -> Prop) (X : deflate_state)
    (y1 y5 y6 y7 y10 y11 y13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31 : word) (m : mem),
  SINVG L WS HS LB flush rest0 lo r me X m ->
  strip_inv X -> dist_cond X = true -> sdist_ok WS X -> 1 <= ds_lookahead X <= 2 * WS ->
  (snd (st_sdist X) = false -> SKG L WS HS LB flush rest0 lo r F fc me Q Z_SLOW_HEAD (fst (st_sdist X))) ->
  (snd (st_sdist X) = true -> KAG L WS HS LB flush rest0 lo r F fc me Q (fst (st_sdist X))) ->
  evt psegs Q (MS (slowR L r y1 y5 y6 y7 (wz flush) y10 y11 (wz (ds_prev_length X)) y13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31) F (wz (symaddr (Symbols.Plain.s_deflate_slow + 0x1e0)%Z)) fc None m (seg_rom psegs)).

(* ------------------------------------------------------------------------- *)
(* Levels 4-5: the loop and the contract                                     *)
(* ------------------------------------------------------------------------- *)

(** Z_slow's [slow_tail1] (the only lemma of Z_slow the G family uses). *)
Definition slow_tail1_stmtG : Prop :=
  forall (L : dlay) (WS HS LB flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem),
  slow_ctxG L WS HS LB inp rest0 lo r me ->
  forall (Q : machine_state -> Prop) (X1 : deflate_state),
  0 <= ds_match_available X1 <= 1 ->
  (ds_match_available X1 = 0 -> SKG L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Plain.s_deflate_slow + 0x640)%Z) X1) ->
  (ds_match_available X1 <> 0 -> SKG L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Plain.s_deflate_slow + 0x5c4)%Z) X1) ->
  SKG L WS HS LB flush rest0 lo r F fc me Q Z_SLOW_TAIL X1.

(** Zg_slow's [deflate_slow_specg]: the family's contract. *)
Definition deflate_slow_specG_stmt : Prop :=
  fill_window_stmtgG -> tr_flush_block_stmtG -> tr_flush_bits_stmtG -> deflate_slow_stmtgG.
