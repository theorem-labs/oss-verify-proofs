(** * GzUW.UW_DA_Path4 — the widened deflate() path and statement on the patched UBSan link (flush 0..5, strategy
    0..4) (U-B2 row 14, learnings-courier, 2026-10-22)

    The U twin of the second half of GzDA.DA_Stmt, kept apart from UW_DA_Stmt so that the arm files that import
    UW_DA_Stmt do not take row 13's files.  [deflate_in_stmtg4] is [UW_DeflTop3.deflate_in_stmtg3] with
    [0 <= flush <= 5] and the path [defl_pathg4]: [UW_DeflTop3.defl_pathg3] with the block functions of
    [Deflate.run_compress_func] (all five), strategy 0..4, and the block_done arm of [DA_Model.bd_st] for any flush.
    U's conditions ride with each block function's safety fact: hbs_ok / rbs_ok (UW_DA_Stmt) for huff / rle,
    fbs_ok / fast_fe and sbs_ok / slow_fe (U's kit) for fast / slow.  [gzhdr_st] is [GzUW.UW_GzHdrModel]'s. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_kit Z_defl_model.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Z_drep Z_dkit Z_trees_iface Z_defl_iface Z_slow_kit
  Z_defl_kit Z_defl_path Z_defl_arms Zg_adler32_iface Zg_defl_iface Zg_fast_fe Zg_defl_iface2 Zg_defl_path Zg_defl_path2.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel
  FillWinModel RefDeflFast6 RefDeflSlow6 RefDeflSafeS DeflateSafe RefDeflSafeFB.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDA Require Import DA_Model.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzUW Require Import UW_GzHdrModel UW_DA_Stmt UW_Hf_fe UW_Rl_fe UW_DeflTop3.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import Usegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section PathDefs4.
  Variables (inp : list Z) (flush : Z) (R : deflate_state * Z).

  (** [UW_DeflTop3.blocks_pathg3] with [run_compress_func] (strategy 0..4) and the block_done arm of [bd_st] *)
  Definition blocks_pathg4 (X : deflate_state) : Prop :=
    ole R X /\ 0 <= cs_avail_in (ds_strm X) < 2^31 /\ 0 <= ds_lookahead X < 2^31 /\ 0 <= ds_status X < 1000
    /\ ds_wrap X <> 0 /\ - 2 <= ds_wrap X <= 2  (* 1.4: the block functions' finish tests read wrap *)
    /\ (blk_cond X flush = true ->
        let X1 := fst (run_compress_func X flush) in
        0 <= ds_level X <= 9 /\ 0 <= ds_strategy X <= 4 /\ din_tieg inp X
        /\ ds_w_size X = 32768 /\ ds_hash_size X = 32768 /\ ds_lit_bufsize X = 16384
        /\ 0 <= cs_avail_out (ds_strm X) < 2^31
        /\ (ds_level X = 0 -> st_entry X /\ ds_pending_buf_size X = 65536)
        /\ (1 <= ds_level X -> ds_strategy X = Z_HUFFMAN_ONLY -> huff_safe X flush /\ hbs_ok (lz_fuel X) X flush /\ huff_fe X flush)
        /\ (1 <= ds_level X -> ds_strategy X = Z_RLE -> rle_safe X flush /\ rbs_ok (lz_fuel X) X flush /\ rle_fe X flush)
        /\ (1 <= ds_level X <= 3 -> ds_strategy X <> Z_HUFFMAN_ONLY -> ds_strategy X <> Z_RLE ->
            fast_safe X flush /\ fbs_ok (lz_fuel X) X flush /\ fast_fe X flush)
        /\ (4 <= ds_level X -> ds_strategy X <> Z_HUFFMAN_ONLY -> ds_strategy X <> Z_RLE ->
            slow_safe X flush /\ Z_defl_iface.sbs_ok (lz_fuel X) X flush /\ slow_fe X flush)
        /\ ole R X1 /\ 0 <= cs_avail_out (ds_strm X1) < 2^31
        /\ (snd (run_compress_func X flush) = need_more -> cs_avail_out (ds_strm X1) = 0 -> R = (set_last_flush X1 (-1), 0))
        /\ (snd (run_compress_func X flush) = need_more -> cs_avail_out (ds_strm X1) <> 0 -> R = (X1, 0))
        /\ (snd (run_compress_func X flush) = finish_started -> cs_avail_out (ds_strm X1) = 0 ->
            R = (set_last_flush (set_status X1 FINISH_STATE) (-1), 0))
        /\ (snd (run_compress_func X flush) = finish_started -> cs_avail_out (ds_strm X1) <> 0 -> R = (set_status X1 FINISH_STATE, 0))
        /\ (snd (run_compress_func X flush) = finish_done -> fin_path3 flush R (set_status X1 FINISH_STATE))
        /\ (snd (run_compress_func X flush) = block_done ->
            let X2 := bd_st X1 flush in
            bd_ok X1 flush /\ fp_ok X2 /\ ds_lit_bufsize X2 = 16384 /\ ole R (flush_pending X2)
            /\ 0 <= cs_avail_out (ds_strm (flush_pending X2)) < 2^31
            /\ (cs_avail_out (ds_strm (flush_pending X2)) = 0 -> R = (set_last_flush (flush_pending X2) (-1), 0))
            /\ (cs_avail_out (ds_strm (flush_pending X2)) <> 0 -> fin_path3 flush R (flush_pending X2))))
    /\ (blk_cond X flush = false -> fin_path3 flush R X).

  (** [UW_DeflTop3.body_pathg3] over [blocks_pathg4] *)
  Definition body_pathg4 (X : deflate_state) : Prop :=
    ole R X /\ (ds_status X = 42 \/ ds_status X = 57 \/ ds_status X = 113 \/ ds_status X = 666)
    /\ 0 <= cs_avail_in (ds_strm X) < 2^31
    /\ (ds_status X = 666 -> cs_avail_in (ds_strm X) <> 0 -> R = (fst (err_return X Z_BUF_ERROR), -5))
    /\ (ds_status X = 666 -> cs_avail_in (ds_strm X) = 0 -> blocks_pathg4 X)
    /\ (ds_status X = 113 -> blocks_pathg4 X)
    /\ (ds_status X = 42 ->
        let X5 := flush_pending (zhdr_st X) in
        ds_wrap X = 1 /\ ds_w_bits X = 15 /\ 0 <= ds_level X <= 9 /\ 0 <= ds_strategy X <= 1 /\ 0 <= ds_strstart X < 2^31
        /\ 0 <= ds_pending X /\ ds_pending X + 6 <= 65536 /\ ds_lit_bufsize X = 16384 /\ 0 <= cs_adler (ds_strm X) < 2^64
        /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ fp_ok (zhdr_st X) /\ ds_status X5 = 113 /\ 0 <= ds_pending X5 < 2^64 /\ ole R X5
        /\ (ds_pending X5 <> 0 -> R = (set_last_flush X5 (-1), 0))
        /\ (ds_pending X5 = 0 -> blocks_pathg4 X5))
    /\ (ds_status X = 57 ->
        let X5 := flush_pending (gzhdr_st X) in
        ds_gzhead X = 0 /\ 0 <= ds_level X <= 9 /\ 0 <= ds_strategy X <= 4
        /\ 0 <= ds_pending X /\ ds_pending X + 10 <= 65536 /\ ds_lit_bufsize X = 16384
        /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ fp_ok (gzhdr_st X) /\ ds_status X5 = 113 /\ 0 <= ds_pending X5 < 2^64 /\ ole R X5
        /\ (ds_pending X5 <> 0 -> R = (set_last_flush X5 (-1), 0))
        /\ (ds_pending X5 = 0 -> blocks_pathg4 X5)).

  (** [UW_DeflTop3.defl_pathg3] over [body_pathg4] *)
  Definition defl_pathg4 (d : deflate_state) : Prop :=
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
             /\ (cs_avail_out (ds_strm s2) <> 0 -> body_pathg4 s2))
            /\ (ds_pending d = 0 ->
                (rank_err d flush -> R = (fst (err_return s1 Z_BUF_ERROR), -5))
                /\ (~ rank_err d flush -> body_pathg4 s1)))).
End PathDefs4.

(** deflate() on the patched UBSan link, any flush 0..5, strategy 0..4 *)
Definition deflate_in_stmtg4 : Prop :=
  forall (L : dlay) (d : deflate_state) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
  DREP m L d -> din m L inp -> dout m L rest0 (ds_strm d) -> mem_inv usegs m -> relro_clean m ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - Z_DEFLATE_IN_STACK -> bv_unsigned sp mod 16 = 0 ->
  dlay_below L lo (bv_unsigned sp) -> dio_sep L (zlength inp) (Z.of_nat (length rest0)) lo ->
  0 <= flush <= Z_BLOCK ->
  defl_pathg4 inp flush (deflate_core d flush) d ->
  (length (cs_out_rev (ds_strm (fst (deflate_core d flush)))) <= length rest0)%nat ->
  a0 = wz (dl_S L) -> a1 = wz flush ->
  evt usegs (deflate_in_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L (fst (deflate_core d flush)) (snd (deflate_core d flush)) inp rest0 lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_DEFLATE_PC) fc None m (seg_rom usegs)).

(** composed in [GzUW.UW_DA_Top4.deflate_in_specg4] (callees as hypotheses) *)
