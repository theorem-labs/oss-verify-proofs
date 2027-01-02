(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5R.P.ZGS_fast — FROZEN statements of the deflate_fast family at every deflateInit2 geometry (mmap-port,
                ; geometry pin,                  (a); template r2 rules, as ZGS_slow)

    One [*_stmtG : Prop] per lemma of the family another file uses, and the G forms of the two continuation shapes
    those statements name ([KT1FG], [KDECG]).  The fast kit is Zg_fast_kitG ([FINVG], [FKG] / [FKAG] / [FKDG] /
    [FKLG] / [FK9G] / [FKsG] / [FKretG]); the context is [slow_ctxG]; [ILIF] -> [ILIFG WS HS].  Window and strstart
    bounds 65536 -> [2 * WS]; the pins [ds_w_size X = 32768] / [ds_hash_size X = 32768] / [ds_lit_bufsize X = 16384]
    dropped (they are [dszG] inside [FINVG]); [trip_ok] at [WS HS]; kept: u16 masks, the d_code distance bound 32768.
    Unit file -> statements: Zg_fast_dist1 / Zg_fast_dist2 / Zg_fast_fbA / fbB / fbC / Zg_fast_fill / Zg_fast_hash
    (3) / Zg_fast_lit / Zg_fast_tail (5) / Zg_fast_ins (2) / Zg_fast_dist / Zg_fast (the contract).  NEW. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_lmatch.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_tr_rod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_defl_iface2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zg_slow_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Zg_fast_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_fast_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_fast_tail.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_fast_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_fast_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflFast2
  ubsan_halts.Z.RefDeflFast3 ubsan_halts.Z.RefDeflFast6 ubsan_halts.Z.LmatchModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(* ------------------------------------------------------------------------- *)
(* The continuation shapes                                                   *)
(* ------------------------------------------------------------------------- *)

(** Zg_fast_dist1's [KT1F]. *)
Definition KT1FG (L : dlay) (WS HS LB flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32)
    (me : mem) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y12 y13 y14 y15 y16 y17 y18 y19 y28 y29 y30 y31 : word) (w10 : Z) (m' : mem),
    FINVG L WS HS LB flush rest0 lo r me (tdist1 X) m' -> Z.land (w10 mod 18446744073709551616) 65535 = tdist_D X ->
    evt psegs Q (MS (fastR L r y1 y5 y6 y7 (wz w10) (wz (tdist_D X)) y12 y13 y14 y15 y16 y17 y18 y19 y28 y29 y30 y31)
                    F (wz (symaddr (Symbols.Plain.s_deflate_fast + 0x1cc)%Z)) fc None m' (seg_rom psegs)).

(** Zg_fast_dist2's [KDEC]. *)
Definition KDECG (L : dlay) (WS HS LB flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32)
    (me : mem) (Q : machine_state -> Prop) (pc : Z) (T : deflate_state) (sn se : Z) : Prop :=
  forall (y1 y5 y6 y7 y13 y14 y15 y16 y17 y18 y19 y28 y29 y30 y31 : word) (m' : mem),
    FINVG L WS HS LB flush rest0 lo r me T m' ->
    evt psegs Q (MS (fastR L r y1 y5 y6 y7 (wz sn) (wz se) (wz (ds_match_length T)) y13 y14 y15 y16 y17 y18 y19 y28 y29 y30 y31)
                    F (wz pc) fc None m' (seg_rom psegs)).

(* ------------------------------------------------------------------------- *)
(* Level 2                                                                   *)
(* ------------------------------------------------------------------------- *)

Definition fast_tdist1_stmtG : Prop :=
  forall (L : dlay) (WS HS LB flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem),
  slow_ctxG L WS HS LB inp rest0 lo r me ->
  forall (Q : machine_state -> Prop) (X : deflate_state),
  trip_inv X -> 3 <= ds_match_length X -> 1 <= ds_lookahead X <= 2 * WS ->
  KT1FG L WS HS LB flush rest0 lo r F fc me Q X ->
  FKDG L WS HS LB flush rest0 lo r F fc me Q X.

Definition fast_tdist2_stmtG : Prop :=
  forall (L : dlay) (WS HS LB flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem),
  slow_ctxG L WS HS LB inp rest0 lo r me ->
  forall (Q : machine_state -> Prop) (S : deflate_state) (dd w10 : Z)
    (y1 y5 y6 y7 y12 y13 y14 y15 y16 y17 y18 y19 y28 y29 y30 y31 : word) (m : mem),
  FINVG L WS HS LB flush rest0 lo r me S m ->
  Z.land (w10 mod 18446744073709551616) 65535 = dd -> 0 <= dd < 32768 ->
  0 <= ds_match_length S <= 258 -> 0 <= ds_lookahead S <= 2 * WS -> ds_match_length S <= ds_lookahead S -> 0 <= ds_max_lazy_match S < 2^31 ->
  0 <= ds_sym_next S < 2^18 -> 0 <= ds_sym_end S < 2^18 ->
  (forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_fc S) i < 65536) ->
  (ins_cond (tdist2 S (d_code dd)) = true -> KDECG L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Plain.s_deflate_fast + 0x220)%Z) (tdist2 S (d_code dd)) (ds_sym_next S) (ds_sym_end S)) ->
  (ins_cond (tdist2 S (d_code dd)) = false -> KDECG L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Plain.s_deflate_fast + 0x2b8)%Z) (tdist2 S (d_code dd)) (ds_sym_next S) (ds_sym_end S)) ->
  evt psegs Q (MS (fastR L r y1 y5 y6 y7 (wz w10) (wz dd) y12 y13 y14 y15 y16 y17 y18 y19 y28 y29 y30 y31)
                  F (wz (symaddr (Symbols.Plain.s_deflate_fast + 0x1cc)%Z)) fc None m (seg_rom psegs)).

Definition fast_fbA_stmtG : Prop :=
  forall (L : dlay) (WS HS LB flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem),
  slow_ctxG L WS HS LB inp rest0 lo r me -> tr_flush_block_stmtG -> tr_flush_bits_stmtG ->
  forall (Q : machine_state -> Prop) (X : deflate_state)
    (x1 x5 x6 x7 x10 x11 x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31 : word) (m : mem),
  FINVG L WS HS LB flush rest0 lo r me X m ->
  flush_ok X 0 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_block_only X 0))) <= length rest0)%nat ->
  FK9G L WS HS LB flush rest0 lo r F fc me Q Z_FAST_AOUT (flush_block_only X 0) ->
  evt psegs Q (MS (fastR L r x1 x5 x6 x7 x10 x11 (wz (ds_strstart X)) x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31) F (wz Z_FAST_FBA) fc None m (seg_rom psegs)).

Definition fast_fbB_stmtG : Prop :=
  forall (L : dlay) (WS HS LB flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem),
  slow_ctxG L WS HS LB inp rest0 lo r me -> tr_flush_block_stmtG -> tr_flush_bits_stmtG ->
  forall (Q : machine_state -> Prop) (X : deflate_state)
    (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31 : word) (m : mem),
  FINVG L WS HS LB flush rest0 lo r me X m ->
  flush_ok X 1 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_block_only X 1))) <= length rest0)%nat ->
  FKsG L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Plain.s_deflate_fast + 0x578)%Z) (flush_block_only X 1) ->
  evt psegs Q (MS (fastR L r x1 x5 x6 x7 (wz (ds_strstart X)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31) F (wz Z_FAST_FBB) fc None m (seg_rom psegs)).

Definition fast_fbC_stmtG : Prop :=
  forall (L : dlay) (WS HS LB flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem),
  slow_ctxG L WS HS LB inp rest0 lo r me -> tr_flush_block_stmtG -> tr_flush_bits_stmtG ->
  forall (Q : machine_state -> Prop) (X : deflate_state)
    (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31 : word) (m : mem),
  FINVG L WS HS LB flush rest0 lo r me X m ->
  flush_ok X 0 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_block_only X 0))) <= length rest0)%nat ->
  FKsG L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Plain.s_deflate_fast + 0x63c)%Z) (flush_block_only X 0) ->
  evt psegs Q (MS (fastR L r x1 x5 x6 x7 (wz (ds_strstart X)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31) F (wz Z_FAST_FBC) fc None m (seg_rom psegs)).

Definition fast_fill_stmtG : Prop :=
  forall (L : dlay) (WS HS LB flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem),
  slow_ctxG L WS HS LB inp rest0 lo r me -> fill_window_stmtgG ->
  forall (Q : machine_state -> Prop) (X : deflate_state),
  trip_ok WS HS X flush -> 0 <= flush <= 5 ->
  ds_wrap X <> 2 -> cs_avail_in (ds_strm X) < 2^31 -> din_tie inp X ->
  (forall X1, st_fill X flush = (X1, Some (LRet need_more)) -> FKretG L WS HS LB flush rest0 lo r F fc me Q 0 X1) ->
  (forall X1, st_fill X flush = (X1, Some LBreak) -> FKG L WS HS LB flush rest0 lo r F fc me Q Z_FAST_TAIL X1) ->
  (forall X1, st_fill X flush = (X1, None) -> 3 <= ds_lookahead X1 -> FKG L WS HS LB flush rest0 lo r F fc me Q Z_FAST_HASH X1) ->
  (forall X1, st_fill X flush = (X1, None) -> ds_lookahead X1 < 3 -> FKG L WS HS LB flush rest0 lo r F fc me Q Z_FAST_MTEST X1) ->
  FKG L WS HS LB flush rest0 lo r F fc me Q Z_FAST_HEAD X.

Definition fast_hash_stmtG : Prop :=
  forall (L : dlay) (WS HS LB flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem),
  slow_ctxG L WS HS LB inp rest0 lo r me ->
  forall (Q : machine_state -> Prop) (X : deflate_state),
  trip_inv X -> 3 <= ds_lookahead X ->
  (lm_cond (ins_str X (ds_strstart X)) (hash_hh X) = false -> FKG L WS HS LB flush rest0 lo r F fc me Q Z_FAST_MTEST (ins_str X (ds_strstart X))) ->
  (lm_cond (ins_str X (ds_strstart X)) (hash_hh X) = true -> FKLG L WS HS LB flush rest0 lo r F fc me Q (ins_str X (ds_strstart X)) (hash_hh X)) ->
  FKG L WS HS LB flush rest0 lo r F fc me Q Z_FAST_HASH X.

Definition fast_mtest_stmtG : Prop :=
  forall (L : dlay) (WS HS LB flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem),
  slow_ctxG L WS HS LB inp rest0 lo r me ->
  forall (Q : machine_state -> Prop) (X : deflate_state),
  0 <= ds_match_length X <= 258 ->
  (3 <= ds_match_length X -> FKDG L WS HS LB flush rest0 lo r F fc me Q X) ->
  (ds_match_length X < 3 -> FKG L WS HS LB flush rest0 lo r F fc me Q Z_FAST_LIT X) ->
  FKG L WS HS LB flush rest0 lo r F fc me Q Z_FAST_MTEST X.

Definition fast_lm_stmtG : Prop :=
  forall (L : dlay) (WS HS LB flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem),
  slow_ctxG L WS HS LB inp rest0 lo r me ->
  forall (Q : machine_state -> Prop) (s : deflate_state) (hh : Z),
  lm_ok s hh ->
  (3 <= snd (longest_match s hh) -> FKDG L WS HS LB flush rest0 lo r F fc me Q (set_match_length (fst (longest_match s hh)) (snd (longest_match s hh)))) ->
  (snd (longest_match s hh) < 3 -> FKG L WS HS LB flush rest0 lo r F fc me Q Z_FAST_LIT (set_match_length (fst (longest_match s hh)) (snd (longest_match s hh)))) ->
  FKLG L WS HS LB flush rest0 lo r F fc me Q s hh.

Definition fast_lit_stmtG : Prop :=
  forall (L : dlay) (WS HS LB flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem),
  slow_ctxG L WS HS LB inp rest0 lo r me ->
  forall (Q : machine_state -> Prop) (X : deflate_state)
    (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y28 y29 y30 y31 : word) (m : mem),
  FINVG L WS HS LB flush rest0 lo r me X m ->
  trip_inv X -> 1 <= ds_lookahead X ->
  (ds_sym_next X + 3 <> ds_sym_end X -> FKG L WS HS LB flush rest0 lo r F fc me Q Z_FAST_HEAD (tlit1 X)) ->
  (ds_sym_next X + 3 = ds_sym_end X -> FKAG L WS HS LB flush rest0 lo r F fc me Q (tlit1 X)) ->
  evt psegs Q (MS (fastR L r y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y28 y29 y30 y31) F (wz Z_FAST_LIT) fc None m (seg_rom psegs)).

(** Zg_fast_tail's five steps. *)
Definition fast_aexit_stmtG : Prop :=
  forall (L : dlay) (WS HS LB flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem),
  slow_ctxG L WS HS LB inp rest0 lo r me ->
  forall (Q : machine_state -> Prop) (Z0 : deflate_state),
  0 <= cs_avail_out (ds_strm Z0) < 2^31 ->
  (cs_avail_out (ds_strm Z0) = 0 -> FKretG L WS HS LB flush rest0 lo r F fc me Q 0 Z0) ->
  (cs_avail_out (ds_strm Z0) <> 0 -> FKG L WS HS LB flush rest0 lo r F fc me Q Z_FAST_HEAD Z0) ->
  FK9G L WS HS LB flush rest0 lo r F fc me Q Z_FAST_AOUT Z0.

Definition fast_tail1_stmtG : Prop :=
  forall (L : dlay) (WS HS LB flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem),
  slow_ctxG L WS HS LB inp rest0 lo r me ->
  forall (Q : machine_state -> Prop) (Y : deflate_state),
  0 <= ds_strstart Y <= 2 * WS -> 0 <= flush <= 5 ->
  (flush = Z_FINISH -> forall (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y19 y28 y29 y30 y31 : word) (m' : mem),
     FINVG L WS HS LB flush rest0 lo r me (tail_st Y) m' ->
     evt psegs Q (MS (fastR L r y1 y5 y6 y7 (wz (ds_strstart (tail_st Y))) y11 y12 y13 y14 y15 y16 y17 y18 y19 y28 y29 y30 y31) F (wz Z_FAST_FBB) fc None m' (seg_rom psegs))) ->
  (flush <> Z_FINISH -> forall (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y19 y28 y29 y30 y31 : word) (m' : mem),
     FINVG L WS HS LB flush rest0 lo r me (tail_st Y) m' ->
     evt psegs Q (MS (fastR L r y1 y5 y6 y7 (wz (ds_strstart (tail_st Y))) y11 y12 y13 y14 y15 y16 y17 y18 y19 y28 y29 y30 y31) F (wz Z_FAST_SYMC) fc None m' (seg_rom psegs))) ->
  FKG L WS HS LB flush rest0 lo r F fc me Q Z_FAST_TAIL Y.

Definition fast_symC_stmtG : Prop :=
  forall (L : dlay) (WS HS LB flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem),
  slow_ctxG L WS HS LB inp rest0 lo r me ->
  forall (Q : machine_state -> Prop) (Z1 : deflate_state),
  0 <= ds_sym_next Z1 < 2^31 ->
  (ds_sym_next Z1 = 0 -> FKretG L WS HS LB flush rest0 lo r F fc me Q 1 Z1) ->
  (ds_sym_next Z1 <> 0 -> forall (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y19 y28 y29 y30 y31 : word) (m' : mem),
     FINVG L WS HS LB flush rest0 lo r me Z1 m' ->
     evt psegs Q (MS (fastR L r y1 y5 y6 y7 (wz (ds_strstart Z1)) y11 y12 y13 y14 y15 y16 y17 y18 y19 y28 y29 y30 y31) F (wz Z_FAST_FBC) fc None m' (seg_rom psegs))) ->
  forall (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y19 y28 y29 y30 y31 : word) (m' : mem),
    FINVG L WS HS LB flush rest0 lo r me Z1 m' ->
    evt psegs Q (MS (fastR L r y1 y5 y6 y7 (wz (ds_strstart Z1)) y11 y12 y13 y14 y15 y16 y17 y18 y19 y28 y29 y30 y31) F (wz Z_FAST_SYMC) fc None m' (seg_rom psegs)).

Definition fast_finB_stmtG : Prop :=
  forall (L : dlay) (WS HS LB flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem),
  slow_ctxG L WS HS LB inp rest0 lo r me ->
  forall (Q : machine_state -> Prop) (Z0 : deflate_state),
  (* 1.4 (W5R Zg_fast_tail at 1.4): FLUSH_BLOCK(s, 1)'s finish test also reads pending and wrap; under wrap <> 0 it
     is 1.3.1's, so the statement keeps that code and takes wrap <> 0 (as slow_fin) *)
  0 <= cs_avail_out (ds_strm Z0) < 2^31 -> ds_wrap Z0 <> 0 -> - 2^31 <= ds_wrap Z0 < 2^31 ->
  FKretG L WS HS LB flush rest0 lo r F fc me Q (if cs_avail_out (ds_strm Z0) =? 0 then 2 else 3) Z0 ->
  FKsG L WS HS LB flush rest0 lo r F fc me Q Z_FAST_FINB Z0.

(* mmap-port fb14 (          ): fast_finB at the zlib 1.4 FLUSH_BLOCK model, beside fast_finB_stmtG until the
   top-side switch.  No wrap premise; the walk answers the 1.4 code (as slow_fin14_stmtG). *)
Definition fast_finB14_stmtG : Prop :=
  forall (L : dlay) (WS HS LB flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem),
  slow_ctxG L WS HS LB inp rest0 lo r me ->
  forall (Q : machine_state -> Prop) (Z0 : deflate_state),
  0 <= cs_avail_out (ds_strm Z0) < 2^31 -> 0 <= ds_pending Z0 < 2^64 -> - 2^31 <= ds_wrap Z0 < 2^31 ->
  FKretG L WS HS LB flush rest0 lo r F fc me Q
    (if cs_avail_out (ds_strm Z0) =? 0 then (if negb (ds_pending Z0 =? 0) || negb (ds_wrap Z0 =? 0) then 2 else 3) else 3) Z0 ->
  FKsG L WS HS LB flush rest0 lo r F fc me Q Z_FAST_FINB Z0.

Definition fast_finC_stmtG : Prop :=
  forall (L : dlay) (WS HS LB flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem),
  slow_ctxG L WS HS LB inp rest0 lo r me ->
  forall (Q : machine_state -> Prop) (Z0 : deflate_state),
  0 <= cs_avail_out (ds_strm Z0) < 2^31 ->
  FKretG L WS HS LB flush rest0 lo r F fc me Q (if cs_avail_out (ds_strm Z0) =? 0 then 0 else 1) Z0 ->
  FKsG L WS HS LB flush rest0 lo r F fc me Q Z_FAST_FINC Z0.

(* ------------------------------------------------------------------------- *)
(* Levels 3-5                                                                *)
(* ------------------------------------------------------------------------- *)

(** Zg_fast_ins's two cross-file steps. *)
Definition fast_noins_stmtG : Prop :=
  forall (L : dlay) (WS HS LB flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem),
  slow_ctxG L WS HS LB inp rest0 lo r me ->
  forall (Q : machine_state -> Prop) (T : deflate_state) (sn se : Z),
  ILIFG WS HS T -> 0 <= ds_match_length T <= 258 -> ds_strstart T + ds_match_length T + 2 <= 2 * WS -> 0 <= sn < 2^32 -> 0 <= se < 2^32 ->
  (sn <> se -> FKG L WS HS LB flush rest0 lo r F fc me Q Z_FAST_HEAD (noins_st T)) ->
  (sn = se -> FKAG L WS HS LB flush rest0 lo r F fc me Q (noins_st T)) ->
  KDECG L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Plain.s_deflate_fast + 0x2b8)%Z) T sn se.

Definition fast_insbr_stmtG : Prop :=
  forall (L : dlay) (WS HS LB flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem),
  slow_ctxG L WS HS LB inp rest0 lo r me ->
  forall (Q : machine_state -> Prop) (T : deflate_state) (sn se : Z),
  ILIFG WS HS T -> 3 <= ds_match_length T <= 258 -> ds_strstart T + ds_match_length T + 2 <= 2 * WS -> 0 <= sn < 2^32 -> 0 <= se < 2^32 ->
  (sn <> se -> FKG L WS HS LB flush rest0 lo r F fc me Q Z_FAST_HEAD (st_ins T)) ->
  (sn = se -> FKAG L WS HS LB flush rest0 lo r F fc me Q (st_ins T)) ->
  KDECG L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Plain.s_deflate_fast + 0x220)%Z) T sn se.

(** Zg_fast_dist's [fast_dist]. *)
Definition fast_dist_stmtG : Prop :=
  forall (L : dlay) (WS HS LB flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem),
  slow_ctxG L WS HS LB inp rest0 lo r me ->
  forall (Q : machine_state -> Prop) (X : deflate_state),
  trip_inv X -> 3 <= ds_match_length X -> dist_ok X -> 1 <= ds_lookahead X <= 2 * WS ->
  (snd (st_dist X) = false -> FKG L WS HS LB flush rest0 lo r F fc me Q Z_FAST_HEAD (fst (st_dist X))) ->
  (snd (st_dist X) = true -> FKAG L WS HS LB flush rest0 lo r F fc me Q (fst (st_dist X))) ->
  FKDG L WS HS LB flush rest0 lo r F fc me Q X.

(** Zg_fast's [deflate_fast_specg]: the family's contract. *)
Definition deflate_fast_specG_stmt : Prop :=
  fill_window_stmtgG -> tr_flush_block_stmtG -> tr_flush_bits_stmtG -> deflate_fast_stmtgG.
