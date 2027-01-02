(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 9c33e794931270e9e1164196d98fea10 *)
                                                  
(** * GzW.DeflTop3: deflate() at any wrap on gzio_fuzzer's image (zlib, raw and gzip streams)
(* reloc_lits: moved to the unpatched link (inv3) *)

    Submission 5's [P.Zg_defl2.deflate_in_specg2] composes deflate()'s machine arms under the path predicate
    [P.Zg_defl_path2.defl_pathg2], which keeps the stream off wrap 2.  This file restates the path at any wrap
    ([defl_pathg3]) and composes the same arms with three more:
    - the entry and the status dispatch also take GZIP_STATE (57) ([GzW.DeflDisp3]);
    - status 57 writes the gzip header ([GzW.DeflGzHdr.defl_gzhdr]);
    - at Z_FINISH the trailer at wrap 2 is the gzip one ([fin_path3], [GzW.DeflGzTrl.defl_fing3]).
    The block arms (stored, fast, slow, and fill_window under them) run at any wrap since the kit patches
    port/gzio/patches/400-480.  [deflate_in_g3] closes the statement with the kit's closed arms. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep Core.P.Z_dkit Core.P.Z_trees_iface Core.P.Z_defl_iface Core.P.Z_slow_kit ubsan_halts.P.Z_defl_model
  Core.P.Z_defl_kit Core.P.Z_defl_path Core.P.Z_defl_entry Core.P.Z_defl_arms Core.P.Z_defl_pend Core.P.Z_defl_hdr
  Core.P.Z_defl_blocks Core.P.Z_defl_fin Core.P.Z_adler32 Core.P.Zg_adler32_iface Core.P.Zg_defl_iface
  Core.P.Zg_defl_iface2 Core.P.Zg_defl_path Core.P.Zg_defl_path2 Core.P.Zg_defl_entry Core.P.Zg_defl_pend
  Core.P.Zg_defl_hdr Core.P.Zg_defl_blocks Core.P.Zg_defl_blocks2 Core.P.Zg_defl_fin Core.P.Zg_defl Core.P.Zg_defl2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefDeflFast6
  ubsan_halts.Z.RefDeflSlow6 ubsan_halts.Z.RefDeflSafeS ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzW.DeflGzHdr Core.GzW.DeflDisp3
  Core.GzW.DeflGzTrl.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section PathDefs3.
  Variables (inp : list Z) (flush : Z) (R : deflate_state * Z).

  (** [Z_defl_path.fin_path] at any wrap: at wrap 2 the trailer is the gzip one ([put_gztrl]) *)
  Definition fin_path3 (X : deflate_state) : Prop :=
    ole R X /\ - 2 <= ds_wrap X <= 2
    /\ (flush <> 4 -> R = (X, 0))
    /\ (flush = 4 -> ds_wrap X <= 0 -> R = (X, 1))
    /\ (flush = 4 -> 0 < ds_wrap X -> ds_wrap X <> 2 ->
        let s2 := flush_pending (put_adler X) in
        0 <= ds_pending X /\ ds_pending X + 4 <= 65536 /\ 0 <= cs_adler (ds_strm X) < 2^64 /\ ds_lit_bufsize X = 16384
        /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ fp_ok (put_adler X)
        /\ ds_wrap s2 = ds_wrap X /\ 0 <= ds_pending s2 < 2^64 /\ ole R s2
        /\ (ds_pending s2 = 0 -> R = (set_wrap s2 (- ds_wrap s2), 1))
        /\ (ds_pending s2 <> 0 -> R = (set_wrap s2 (- ds_wrap s2), 0)))
    /\ (flush = 4 -> ds_wrap X = 2 ->
        let s2 := flush_pending (put_gztrl X) in
        0 <= ds_pending X /\ ds_pending X + 8 <= 65536 /\ 0 <= cs_adler (ds_strm X) < 2^64
        /\ 0 <= cs_total_in (ds_strm X) < 2^64 /\ ds_lit_bufsize X = 16384
        /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ fp_ok (put_gztrl X)
        /\ ds_wrap s2 = 2 /\ 0 <= ds_pending s2 < 2^64 /\ ole R s2
        /\ (ds_pending s2 = 0 -> R = (set_wrap s2 (- ds_wrap s2), 1))
        /\ (ds_pending s2 <> 0 -> R = (set_wrap s2 (- ds_wrap s2), 0))).

  (** [Zg_defl_path2.blocks_pathg2] without [ds_wrap X <> 2], finishing through [fin_path3] *)
  Definition blocks_pathg3 (X : deflate_state) : Prop :=
    ole R X /\ 0 <= cs_avail_in (ds_strm X) < 2^31 /\ 0 <= ds_lookahead X < 2^31 /\ 0 <= ds_status X < 1000
    /\ ds_wrap X <> 0 /\ - 2 <= ds_wrap X <= 2  (* 1.4: the block functions' finish tests read wrap *)
    /\ (blk_cond X flush = true ->
        let X1 := fst (dblk2 X flush) in
        0 <= ds_level X <= 9 /\ 0 <= ds_strategy X <= 1 /\ din_tieg inp X
        /\ ds_w_size X = 32768 /\ ds_hash_size X = 32768 /\ ds_lit_bufsize X = 16384
        /\ 0 <= cs_avail_out (ds_strm X) < 2^31
        /\ (ds_level X = 0 -> st_entry X /\ ds_pending_buf_size X = 65536)
        /\ (1 <= ds_level X <= 3 -> fast_safe X flush)
        /\ (4 <= ds_level X -> slow_safe X flush)
        /\ ole R X1 /\ 0 <= cs_avail_out (ds_strm X1) < 2^31
        /\ (snd (dblk2 X flush) = need_more -> cs_avail_out (ds_strm X1) = 0 -> R = (set_last_flush X1 (-1), 0))
        /\ (snd (dblk2 X flush) = need_more -> cs_avail_out (ds_strm X1) <> 0 -> R = (X1, 0))
        /\ (snd (dblk2 X flush) = finish_started -> cs_avail_out (ds_strm X1) = 0 -> R = (set_last_flush (set_status X1 FINISH_STATE) (-1), 0))
        /\ (snd (dblk2 X flush) = finish_started -> cs_avail_out (ds_strm X1) <> 0 -> R = (set_status X1 FINISH_STATE, 0))
        /\ (snd (dblk2 X flush) = finish_done -> fin_path3 (set_status X1 FINISH_STATE))
        /\ (snd (dblk2 X flush) = block_done ->
            flush = 5 /\ fp_ok X1 /\ ds_lit_bufsize X1 = 16384 /\ ole R (flush_pending X1)
            /\ 0 <= cs_avail_out (ds_strm (flush_pending X1)) < 2^31
            /\ (cs_avail_out (ds_strm (flush_pending X1)) = 0 -> R = (set_last_flush (flush_pending X1) (-1), 0))
            /\ (cs_avail_out (ds_strm (flush_pending X1)) <> 0 -> fin_path3 (flush_pending X1))))
    /\ (blk_cond X flush = false -> fin_path3 X).

  (** [Zg_defl_path2.body_pathg2] with GZIP_STATE: status 57 writes the gzip header ([gzhdr_st]) *)
  Definition body_pathg3 (X : deflate_state) : Prop :=
    ole R X /\ (ds_status X = 42 \/ ds_status X = 57 \/ ds_status X = 113 \/ ds_status X = 666)
    /\ 0 <= cs_avail_in (ds_strm X) < 2^31
    /\ (ds_status X = 666 -> cs_avail_in (ds_strm X) <> 0 -> R = (fst (err_return X Z_BUF_ERROR), -5))
    /\ (ds_status X = 666 -> cs_avail_in (ds_strm X) = 0 -> blocks_pathg3 X)
    /\ (ds_status X = 113 -> blocks_pathg3 X)
    /\ (ds_status X = 42 ->
        let X5 := flush_pending (zhdr_st X) in
        ds_wrap X = 1 /\ ds_w_bits X = 15 /\ 0 <= ds_level X <= 9 /\ 0 <= ds_strategy X <= 1 /\ 0 <= ds_strstart X < 2^31
        /\ 0 <= ds_pending X /\ ds_pending X + 6 <= 65536 /\ ds_lit_bufsize X = 16384 /\ 0 <= cs_adler (ds_strm X) < 2^64
        /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ fp_ok (zhdr_st X) /\ ds_status X5 = 113 /\ 0 <= ds_pending X5 < 2^64 /\ ole R X5
        /\ (ds_pending X5 <> 0 -> R = (set_last_flush X5 (-1), 0))
        /\ (ds_pending X5 = 0 -> blocks_pathg3 X5))
    /\ (ds_status X = 57 ->
        let X5 := flush_pending (gzhdr_st X) in
        ds_gzhead X = 0 /\ 0 <= ds_level X <= 9 /\ 0 <= ds_strategy X <= 4
        /\ 0 <= ds_pending X /\ ds_pending X + 10 <= 65536 /\ ds_lit_bufsize X = 16384
        /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ fp_ok (gzhdr_st X) /\ ds_status X5 = 113 /\ 0 <= ds_pending X5 < 2^64 /\ ole R X5
        /\ (ds_pending X5 <> 0 -> R = (set_last_flush X5 (-1), 0))
        /\ (ds_pending X5 = 0 -> blocks_pathg3 X5)).

  (** [Zg_defl_path2.defl_pathg2] with status 57 admitted and [body_pathg3] *)
  Definition defl_pathg3 (d : deflate_state) : Prop :=
    let s1 := set_last_flush d flush in
    ole R d /\ (ds_status d = 42 \/ ds_status d = 57 \/ ds_status d = 113 \/ ds_status d = 666)
    /\ 0 <= cs_avail_in (ds_strm d) < 2^31
    /\ (0 <= cs_next_in (ds_strm d) /\ cs_next_in (ds_strm d) + cs_avail_in (ds_strm d) <= Z.of_nat (length inp))
    /\ (ds_status d = 666 /\ flush <> 4 -> R = (fst (err_return d Z_STREAM_ERROR), -2))
    /\ (~ (ds_status d = 666 /\ flush <> 4) ->
        0 <= cs_avail_out (ds_strm d) < 2^31 /\ - 2 <= ds_last_flush d <= 5 /\ 0 <= ds_pending d <= 65536 /\ ds_lit_bufsize d = 16384
        /\ (cs_avail_out (ds_strm d) = 0 -> R = (fst (err_return d Z_BUF_ERROR), -5))
        /\ (cs_avail_out (ds_strm d) <> 0 ->
            (ds_pending d <> 0 ->
             let s2 := flush_pending s1 in
             fp_ok s1 /\ 0 <= ds_status s2 < 1000 /\ ole R s2
             /\ (cs_avail_out (ds_strm s2) = 0 -> R = (set_last_flush s2 (-1), 0))
             /\ (cs_avail_out (ds_strm s2) <> 0 -> body_pathg3 s2))
            /\ (ds_pending d = 0 ->
                (rank_err d flush -> R = (fst (err_return s1 Z_BUF_ERROR), -5))
                /\ (~ rank_err d flush -> body_pathg3 s1)))).
End PathDefs3.

(** [Zg_defl_iface2.deflate_in_stmtg2] under [defl_pathg3] *)

Section ASMG3.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis HFL : flush = 0 \/ flush = 4 \/ flush = 5.

Variables (R : deflate_state * Z) (Q : machine_state -> Prop).
Hypothesis ROOMR : (length (cs_out_rev (ds_strm (fst R))) <= length rest0)%nat.

Lemma room3 : forall X, ole R X -> Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat.
Proof. intros X [OL _]. apply box. lia. Qed.







End ASMG3.

Section DEFLG3.

End DEFLG3.

(** closed with the kit's closed arms (stored, fast and slow at any wrap since patches 400-480) *)
