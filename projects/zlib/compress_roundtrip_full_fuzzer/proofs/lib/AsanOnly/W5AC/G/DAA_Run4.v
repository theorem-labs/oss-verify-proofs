(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* unit-d            wrap step 2: the four strategy cuts get WRP (the run path's wrap range); source md5                                  *)
(* unit-d            a14 DAA_Run4 wrap step 1: blocks_pathgA4 ends with wrap's range, as the 1.4 plain blocks_pathG; source md5                                  *)
(* W5AR geo mover (mmap-port           ): W5A/GzDAA/DAA_Run4.v md5                                  *)
(* w5a-carry (            ): GzDAA/DAA_Run4.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 92069b92cca7f6631fa560719531a9da *)
(** * GzDAA.DAA_Run4: deflate()'s block run for every flush 0..5 and strategy 0..4, composed, on gzio's ASan image
    (gzio P2a)

    [asmg4_run] is tier 1's [A.Zg_defl2A.asmg2_run] over [blocks_pathgA4]: the dispatch of [DAA_Disp.defl_run1G4]
    to all five block functions ([Deflate.run_compress_func]; deflate_huff and deflate_rle through
    [DAA_HrCut]), then [DAA_Bstate.defl_run2G4] with the block_done arm of [DAA_BdArm.defl_bdarmG] at every
    flush.  The path is the ASan twin of the plain [GzDA.DA_Stmt.blocks_pathg4], at any wrap (read_buf's crc32
    arm, the wrap-2 P1 patch, took [ds_wrap X <> 2] off the block functions' statements); its finish arm is a
    parameter [finp] with a section hypothesis [FINH] (tier 1's [asmg2_fin] for wraps 0 and 1,
    dict-halts-scope's trailer arm for wrap 2). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep Core.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_defl_iface
  ubsan_halts.W5U.U.Z_slow_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_defl_model
  Core.P.Z_defl_path Core.P.Zg_defl_path Core.P.Zg_defl_path2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.FlushBlockModel
  ubsan_halts.Z.DeflateSafe ubsan_halts.Z.DeflateOverlay ubsan_halts.Z.RefDeflFast6 ubsan_halts.Z.RefDeflSlow6
  ubsan_halts.Z.RefDeflSafeS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_defl_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_iface2A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_blocksA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_blocks2A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_deflA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl2A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_slowA_ledger.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.GzDAA.DAA_Model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.DAA_Iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.DAA_TrAlign.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.DAA_Bstate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.DAA_BdAlign.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.DAA_BdStored.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.DAA_BdArm.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.DAA_Disp.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.DAA_HrCut.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_HfModelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_RlModelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_daaModelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Lemma rcf_stored : forall X flush, ds_level X = 0 -> run_compress_func X flush = deflate_stored X flush.
Proof. intros X flush E. unfold run_compress_func. rewrite E. reflexivity. Qed.

Lemma rcf_huff : forall X flush, ds_level X <> 0 -> ds_strategy X = Z_HUFFMAN_ONLY -> run_compress_func X flush = deflate_huff X flush.
Proof.
  intros X flush E S. unfold run_compress_func. replace (ds_level X =? 0) with false by (symmetry; apply Z.eqb_neq; exact E).
  rewrite S. reflexivity.
Qed.

Lemma rcf_rle : forall X flush, ds_level X <> 0 -> ds_strategy X = Z_RLE -> run_compress_func X flush = deflate_rle X flush.
Proof.
  intros X flush E S. unfold run_compress_func. replace (ds_level X =? 0) with false by (symmetry; apply Z.eqb_neq; exact E).
  rewrite S. reflexivity.
Qed.

Lemma rcf_fast : forall X flush, 1 <= ds_level X <= 3 -> ds_strategy X <> Z_HUFFMAN_ONLY -> ds_strategy X <> Z_RLE ->
  run_compress_func X flush = deflate_fast X flush.
Proof.
  intros X flush E S2 S3. unfold run_compress_func. replace (ds_level X =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  replace (ds_strategy X =? Z_HUFFMAN_ONLY) with false by (symmetry; apply Z.eqb_neq; exact S2).
  replace (ds_strategy X =? Z_RLE) with false by (symmetry; apply Z.eqb_neq; exact S3).
  replace (ds_level X <=? 3) with true by (symmetry; apply Z.leb_le; lia). reflexivity.
Qed.

Lemma rcf_slow : forall X flush, 4 <= ds_level X -> ds_strategy X <> Z_HUFFMAN_ONLY -> ds_strategy X <> Z_RLE ->
  run_compress_func X flush = deflate_slow X flush.
Proof.
  intros X flush E S2 S3. unfold run_compress_func. replace (ds_level X =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  replace (ds_strategy X =? Z_HUFFMAN_ONLY) with false by (symmetry; apply Z.eqb_neq; exact S2).
  replace (ds_strategy X =? Z_RLE) with false by (symmetry; apply Z.eqb_neq; exact S3).
  replace (ds_level X <=? 3) with false by (symmetry; apply Z.leb_gt; lia). reflexivity.
Qed.

Lemma strm_clear_hash : forall s, ds_strm (clear_hash s) = ds_strm s.
Proof. intros s. reflexivity. Qed.
Lemma strm_bd_reset : forall s, ds_strm (set_insert (set_block_start (set_strstart s 0) 0) 0) = ds_strm s.
Proof. intros s. reflexivity. Qed.

(** the block_done arm keeps the stream *)
Lemma bdone_strm : forall X flush, ds_strm (bdone_st X flush) = ds_strm X.
Proof.
  intros X flush. unfold bdone_st.
  destruct (flush =? Z_PARTIAL_FLUSH); [apply ta_strm|].
  destruct (negb (flush =? Z_BLOCK)); [| reflexivity].
  cbv zeta. destruct (flush =? Z_FULL_FLUSH); [| apply tsb_strm0].
  destruct (ds_lookahead (clear_hash (tr_stored_block X None 0 0)) =? 0).
  - rewrite strm_bd_reset, strm_clear_hash. apply tsb_strm0.
  - rewrite strm_clear_hash. apply tsb_strm0.
Qed.

(** W through the block_done arm: _tr_align, _tr_stored_block, CLEAR_HASH and the window reset keep the lookahead,
    the symbols, the held literal and the stream *)
Lemma W_GS : forall X Y, GS Y = GS X -> ds_strm Y = ds_strm X -> za_W Y = za_W X.
Proof. intros X Y E S. unfold GS in E. injection E as E1 E2 E3. apply za_W_same; [exact E2| exact E1| rewrite S; reflexivity| exact E3]. Qed.

Lemma W_tr_align : forall s, za_W (tr_align s) = za_W s.
Proof.
  intros s. apply W_GS; [| apply ta_strm].
  unfold tr_align, send_code. rewrite (k_bi_flush _ _ _ keeps_GS eq_refl), !(k_send_bits _ _ _ keeps_GS eq_refl). reflexivity.
Qed.

Lemma W_tsb : forall s buf len last, za_W (tr_stored_block s buf len last) = za_W s.
Proof.
  intros s buf len last. apply W_GS; [exact (k_tr_stored_block GS true false keeps_GS eq_refl s buf len last)|].
  exact (k_tr_stored_block ds_strm true true keeps_strm eq_refl s buf len last).
Qed.

Lemma W_clear_hash : forall s, za_W (clear_hash s) = za_W s.
Proof. intros s. apply za_W_same; reflexivity. Qed.
Lemma W_bd_reset : forall s, za_W (set_insert (set_block_start (set_strstart s 0) 0) 0) = za_W s.
Proof. intros s. apply za_W_same; reflexivity. Qed.

Lemma W_bdone : forall X flush, za_W (bdone_st X flush) = za_W X.
Proof.
  intros X flush. unfold bdone_st.
  destruct (flush =? Z_PARTIAL_FLUSH); [apply W_tr_align|].
  destruct (negb (flush =? Z_BLOCK)); [| reflexivity].
  cbv zeta. destruct (flush =? Z_FULL_FLUSH); [| apply W_tsb].
  destruct (ds_lookahead (clear_hash (tr_stored_block X None 0 0)) =? 0).
  - rewrite W_bd_reset, W_clear_hash. apply W_tsb.
  - rewrite W_clear_hash. apply W_tsb.
Qed.

(** the forced flag at deflate_huff and deflate_rle (Zg_deflA has the other three) *)
Lemma sf_huff : forall X flush, ds_level X <> 0 -> ds_strategy X = Z_HUFFMAN_ONLY -> strat_forced X flush = huff_forced X flush.
Proof.
  intros X flush E S. unfold strat_forced. replace (ds_level X =? 0) with false by (symmetry; apply Z.eqb_neq; exact E).
  rewrite S. reflexivity.
Qed.

Lemma sf_rle : forall X flush, ds_level X <> 0 -> ds_strategy X = Z_RLE -> strat_forced X flush = rle_forced X flush.
Proof.
  intros X flush E S. unfold strat_forced. replace (ds_level X =? 0) with false by (symmetry; apply Z.eqb_neq; exact E).
  rewrite S. reflexivity.
Qed.

(* W through the exits' state wrappers *)
Local Ltac wexit4 :=
  rewrite ?W_set_last_flush, ?W_set_status, ?W_set_wrap, ?W_blk2G, ?W_flush_pending, ?W_bdone, ?W_err_return,
    ?W_set_last_flush, ?W_set_status, ?W_flush_pending; lia.

Section PathA4.
  Variables (inp : list Z) (flush : Z) (WSp HSp LBp : Z) (R : deflate_state * Z) (finp : deflate_state -> Prop).

  (** the plain [GzDA.DA_Stmt.blocks_pathg4] with [Z.DeflateSafe.bdone_st] and the finish arm [finp] *)
  Definition blocks_pathgA4 (X : deflate_state) : Prop :=
    ole R X /\ 0 <= cs_avail_in (ds_strm X) < 2^31 /\ 0 <= ds_lookahead X < 2^31 /\ 0 <= ds_status X < 1000
    /\ (blk_cond X flush = true ->
        let X1 := fst (run_compress_func X flush) in
        0 <= ds_level X <= 9 /\ 0 <= ds_strategy X <= 4 /\ din_tieg inp X
        /\ ds_w_size X = WSp /\ ds_hash_size X = HSp /\ ds_lit_bufsize X = LBp
        /\ 0 <= cs_avail_out (ds_strm X) < 2^31
        /\ (ds_level X = 0 -> st_entry X /\ ds_pending_buf_size X = 4 * LBp)
        /\ (1 <= ds_level X -> ds_strategy X = Z_HUFFMAN_ONLY -> huff_safe X flush)
        /\ (1 <= ds_level X -> ds_strategy X = Z_RLE -> rle_safe X flush)
        /\ (1 <= ds_level X <= 3 -> ds_strategy X <> Z_HUFFMAN_ONLY -> ds_strategy X <> Z_RLE -> fast_safe X flush)
        /\ (4 <= ds_level X -> ds_strategy X <> Z_HUFFMAN_ONLY -> ds_strategy X <> Z_RLE -> slow_safe X flush)
        /\ ole R X1 /\ 0 <= cs_avail_out (ds_strm X1) < 2^31
        /\ (snd (run_compress_func X flush) = need_more -> cs_avail_out (ds_strm X1) = 0 -> R = (set_last_flush X1 (-1), 0))
        /\ (snd (run_compress_func X flush) = need_more -> cs_avail_out (ds_strm X1) <> 0 -> R = (X1, 0))
        /\ (snd (run_compress_func X flush) = finish_started -> cs_avail_out (ds_strm X1) = 0 ->
            R = (set_last_flush (set_status X1 FINISH_STATE) (-1), 0))
        /\ (snd (run_compress_func X flush) = finish_started -> cs_avail_out (ds_strm X1) <> 0 -> R = (set_status X1 FINISH_STATE, 0))
        /\ (snd (run_compress_func X flush) = finish_done -> finp (set_status X1 FINISH_STATE))
        /\ (snd (run_compress_func X flush) = block_done ->
            let X2 := bdone_st X1 flush in
            bd_okG HSp LBp X1 flush /\ fp_ok X2 /\ ds_lit_bufsize X2 = LBp /\ ole R (flush_pending X2)
            /\ 0 <= cs_avail_out (ds_strm (flush_pending X2)) < 2^31
            /\ (cs_avail_out (ds_strm (flush_pending X2)) = 0 -> R = (set_last_flush (flush_pending X2) (-1), 0))
            /\ (cs_avail_out (ds_strm (flush_pending X2)) <> 0 -> finp (flush_pending X2))))
    /\ (blk_cond X flush = false -> finp X)
    (* 1.4 (unit-d): wrap's range, appended after the tail exactly as ZL2D6.Dp6_pathG.blocks_pathG does at 1.4
       (FLUSH_BLOCK(s, 1) reads wrap), so DAA_DPathG.dpg_blocks converts the plain path again *)
    /\ - 2 <= ds_wrap X <= 2.
End PathA4.

Section ASMG4.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis HFP : flush_pending_cpsA RT.
Hypothesis HSTO : deflate_stored_cpsA RT.
Hypothesis HFAST : deflate_fast_cpsG RT.
Hypothesis HSLOW : deflate_slow_cpsG RT.
Hypothesis HHUFF : deflate_huff_cpsA RT.
Hypothesis HRLE : deflate_rle_cpsA RT.
Hypothesis HTA : tr_align_stmtA RT.
Hypothesis HTSB : tr_stored_block_cpsAg RT.
Hypothesis MSET : memset_icontractV RT e_asan_memset.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis FDO : vmgrow_stable PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis CTX : defl_ctxG RT Σ0 L wsG hsG lbG flush inp rest0 lo r me.
Variable B : Z.
Hypothesis CRB : B <= rt_credit RT Σ0.
Variables (BW FO : Z).
Hypothesis CB : BW + (3 * (lbG - 1)) * FO <= (lbG - 1) * B.
Hypothesis FO0 : 0 <= FO.
Variable POST : config -> Prop.
Local Notation CK' := (CK RT PMc POST).

Local Notation cut_fp3G' := (cut_fp3G RT AF HFP Σ0 PMc L flush inp rest0 lo r me FDO MST CTX B CRB POST).
Local Notation cut_stoG' := (cut_stoG RT AF HSTO Σ0 PMc L flush inp rest0 lo r me FDO MST CTX B CRB POST).
Local Notation cut_slowG' := (cut_slowG RT AF HSLOW Σ0 PMc L flush inp rest0 lo r me FDO MST CTX B CRB POST).
Local Notation cut_fastG' := (cut_fastG RT AF HFAST Σ0 PMc L flush inp rest0 lo r me FDO MST CTX B CRB POST).
Local Notation cut_huffG' := (cut_huffG RT AF HHUFF Σ0 PMc L flush inp rest0 lo r me FDO MST CTX B CRB POST).
Local Notation cut_rleG' := (cut_rleG RT AF HRLE Σ0 PMc L flush inp rest0 lo r me FDO MST CTX B CRB POST).

Variables (R : deflate_state * Z) (finp : deflate_state -> Prop).
Hypothesis EXIT : forall Σ c X rc, c <= B -> (lbG - 1) * c + 3 * za_W X <= BW + (3 * (lbG - 1)) * FO -> R = (X, rc) ->
  DKE RT Σ0 L wsG hsG lbG rest0 lo r me Σ c (CK' Σ) (wz rc) X.
Hypothesis ROOMR : (length (cs_out_rev (ds_strm (fst R))) <= length rest0)%nat.
Hypothesis FINH : forall Σ c X, c <= B -> (lbG - 1) * c + 3 * za_W X <= BW + (3 * (lbG - 1)) * FO -> finp X -> DKF RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c (CK' Σ) X.

Lemma room_of_ole4 : forall X, ole R X -> Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat.
Proof. intros X OL. exact (room_of_ole' R rest0 X ROOMR OL). Qed.

(* tier 1's W walk (A.Zg_defl2A.asmg2_run): (lbG - 1) * c + 3 * W X <= BW up to the strategy call, whose forced flag FO
   pays the tail block; after it (lbG - 1) * c + 3 * W X <= BW + (3 * (lbG - 1)) * FO *)
Lemma asmg4_run : forall Σ c X, c <= B -> (lbG - 1) * c + 3 * za_W X <= BW -> fc_blocks X flush <= FO -> WN X -> ds_sym_end X = (lbG - 1) * 3 ->
  blocks_pathgA4 inp flush wsG hsG lbG R finp X -> blk_cond X flush = true ->
  forall y10, DKG RT Σ0 L wsG hsG lbG flush rest0 lo r me (symaddr (Symbols.Asan.s_deflate + 0x213c)%Z) Σ c (CK' Σ) y10 X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c X HC0 HW FC WNX SYE (OL & RAI & RLA & RST & PT & _ & WRP) HCN y10.
  destruct (PT HCN) as (LV & SG & TIE & WS & HS & LBS & RAO & SE & SAFEH & SAFER & SAFEF & SAFES & OL1 & RAO2 & ENM0 & ENM1 & EFS0 & EFS1 & KF & KBD).
  rewrite (fcbl_true X flush HCN) in FC.
  assert (LADDER : forall Σ' c', c' <= B -> (lbG - 1) * c' + 3 * za_W (fst (run_compress_func X flush)) <= BW + (3 * (lbG - 1)) * FO ->
    DKSRG RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ' c' (CK' Σ') (fst (run_compress_func X flush)) (snd (run_compress_func X flush))).
  { intros Σ' c' HC' HW'.
    assert (BDA : snd (run_compress_func X flush) = block_done ->
              (flush = 5 -> DKFP3G RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ' c' (CK' Σ') (fst (run_compress_func X flush)))
              /\ (flush = 1 -> DKTAG RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ' c' (CK' Σ') (fst (run_compress_func X flush)))
              /\ (flush <> 1 -> flush <> 5 -> DKTSBG RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ' c' (CK' Σ') (fst (run_compress_func X flush)))).
    { intros Hb. destruct (KBD Hb) as (BOK & FP & LB2 & OLF & RAOF & E0 & E1).
      apply (defl_bdarmG RT AF HTA HTSB MSET Σ0 PMc L flush inp rest0 lo r me FDO MST CTX B POST Σ' c' _ BOK HC').
      intros Σ''. apply (cut_fp3G' Σ'' c' _ FP LB2 ltac:(rewrite bdone_strm; exact RAO2) (unbox _ (room_of_ole4 _ OLF)) HC').
      intros Σ3. apply (defl_bdretG RT AF Σ0 L flush inp rest0 lo r me CTX Σ3 c' (CK' Σ3) _ RAOF).
      - intros A0. apply (EXIT _ _ _ _ HC'); [wexit4| exact (E0 A0)].
      - intros AN. apply (FINH Σ3 c' _ HC'); [wexit4| exact (E1 AN)]. }
    apply (defl_run2G4 RT AF Σ0 L flush inp rest0 lo r me CTX Σ' c' (CK' Σ') _ _ RAO2).
    - intros Hb A0. apply (EXIT _ _ _ _ HC'); [wexit4|].
      destruct Hb as [Hb|Hb]; rewrite Hb; unfold blk2G; cbn [block_state_eqb orb]; [exact (ENM0 Hb A0)| exact (EFS0 Hb A0)].
    - intros Hb AN. apply (EXIT _ _ _ _ HC'); [wexit4|].
      destruct Hb as [Hb|Hb]; rewrite Hb; unfold blk2G; cbn [block_state_eqb orb]; [exact (ENM1 Hb AN)| exact (EFS1 Hb AN)].
    - intros Hb. rewrite Hb. unfold blk2G. cbn [block_state_eqb orb]. apply (FINH Σ' c' _ HC'); [wexit4| exact (KF Hb)].
    - intros Hb F5. exact (proj1 (BDA Hb) F5).
    - intros Hb F1. exact (proj1 (proj2 (BDA Hb)) F1).
    - intros Hb N1 N5. exact (proj2 (proj2 (BDA Hb)) N1 N5). }
  apply (defl_run1G4 RT AF Σ0 L flush inp rest0 lo r me CTX Σ c (CK' Σ) X y10 LV SG).
  - intros L0. destruct (SE L0) as [SEN PBS].
    rewrite (rcf_stored X flush L0) in LADDER, OL1.
    apply (cut_stoG' Σ c X TIE SEN WS LBS PBS (proj2 RAI) RAO (unbox _ (room_of_ole4 _ OL1)) HC0).
    intros Σ'. apply (LADDER Σ' c HC0). pose proof (W_stored X flush (proj1 RAI)).
    pose proof (Z.mul_nonneg_nonneg (3 * (lbG - 1)) FO ltac:(lia) FO0). lia.
  - intros L1 S2. specialize (SAFEH L1 S2).
    rewrite (rcf_huff X flush ltac:(lia) S2) in LADDER, OL1.
    rewrite (sf_huff X flush ltac:(lia) S2) in FC.
    assert (PRE : c + ZA_HUFF_COSTG X flush <= B) by exact (pre_fits B BW FO c X _ HW FC CB LBS ltac:(clear - GR; destruct GR; lia)).
    apply (cut_huffG' Σ c X TIE SAFEH WS HS LBS SYE (proj1 WNX) (proj2 WNX) RAI RAO (unbox _ (room_of_ole4 _ OL1)) PRE WRP).
    intros Σ'. apply (LADDER Σ' _); [| exact (post_fits BW FO c X _ _ _ HW FC LBS ltac:(clear - GR; destruct GR; lia))].
    pose proof (Z.le_min_r (za_wpost X (fst (deflate_huff X flush)) (huff_forced X flush)) (ZA_HUFF_COSTG X flush)). lia.
  - intros L1 S3. specialize (SAFER L1 S3).
    rewrite (rcf_rle X flush ltac:(lia) S3) in LADDER, OL1.
    rewrite (sf_rle X flush ltac:(lia) S3) in FC.
    assert (PRE : c + ZA_RLE_COSTG X flush <= B) by exact (pre_fits B BW FO c X _ HW FC CB LBS ltac:(clear - GR; destruct GR; lia)).
    apply (cut_rleG' Σ c X TIE SAFER WS HS LBS SYE (proj1 WNX) (proj2 WNX) RAI RAO (unbox _ (room_of_ole4 _ OL1)) PRE WRP).
    intros Σ'. apply (LADDER Σ' _); [| exact (post_fits BW FO c X _ _ _ HW FC LBS ltac:(clear - GR; destruct GR; lia))].
    pose proof (Z.le_min_r (za_wpost X (fst (deflate_rle X flush)) (rle_forced X flush)) (ZA_RLE_COSTG X flush)). lia.
  - intros L13 N2 N3. specialize (SAFEF L13 N2 N3).
    rewrite (rcf_fast X flush L13 N2 N3) in LADDER, OL1.
    rewrite (sf_fast X flush L13 N2 N3) in FC.
    assert (PRE : c + ZA_FAST_COSTG X flush <= B) by exact (pre_fits B BW FO c X _ HW FC CB LBS ltac:(clear - GR; destruct GR; lia)).
    apply (cut_fastG' Σ c X TIE SAFEF WS HS LBS SYE (proj1 WNX) (proj2 WNX) RAI RAO (unbox _ (room_of_ole4 _ OL1)) PRE WRP).
    intros Σ'. apply (LADDER Σ' _); [| exact (post_fits BW FO c X _ _ _ HW FC LBS ltac:(clear - GR; destruct GR; lia))].
    pose proof (Z.le_min_r (za_wpost X (fst (deflate_fast X flush)) (fast_forced X flush)) (ZA_FAST_COSTG X flush)). lia.
  - intros L4 N2 N3. specialize (SAFES L4 N2 N3).
    rewrite (rcf_slow X flush L4 N2 N3) in LADDER, OL1.
    rewrite (sf_slow X flush L4 N2 N3) in FC.
    assert (PRE : c + ZA_SLOW_COSTG X flush <= B) by exact (pre_fits B BW FO c X _ HW FC CB LBS ltac:(clear - GR; destruct GR; lia)).
    apply (cut_slowG' Σ c X TIE SAFES WS HS LBS SYE (proj1 WNX) (proj2 WNX) RAI RAO (unbox _ (room_of_ole4 _ OL1)) PRE WRP).
    intros Σ'. apply (LADDER Σ' _); [| exact (post_fits BW FO c X _ _ _ HW FC LBS ltac:(clear - GR; destruct GR; lia))].
    pose proof (Z.le_min_r (za_wpost X (fst (deflate_slow X flush)) (slow_forced X flush)) (ZA_SLOW_COSTG X flush)). lia.
Qed.
End ASMG4.
