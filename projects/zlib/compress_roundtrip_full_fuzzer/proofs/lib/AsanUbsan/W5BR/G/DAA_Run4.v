(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* B twin (mmap-port           ,                        , cut before `Section ASMG4.`, 8 Requires dropped, 1 block(s) dropped, inserted: run4-model-lemmas.v): from DAA_Run4.v md5                                  *)
(* W5AR geo mover (mmap-port           ): W5B/GzDAA/DAA_Run4.v md5                                  *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_defl_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_iface2A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_blocksA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_blocks2A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_deflA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl2A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_slowA_ledger.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.GzDAA.DAA_Model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_HfModelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_RlModelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_daaModelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
#[local] Existing Instance harness_allocator.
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

(* B (mmap-port           ): the two model lemmas the statement part takes from the walk texts DAA_BdAlign /
   DAA_BdStored (verbatim from live       ), so this statement twin does not Require the walks *)
Lemma ta_strm : forall s, ds_strm (tr_align s) = ds_strm s.
Proof.
  intros s. unfold tr_align, send_code.
  rewrite (k_bi_flush _ _ _ keeps_strm eq_refl), !(k_send_bits _ _ _ keeps_strm eq_refl). reflexivity.
Qed.

Lemma tsb_strm0 : forall s, ds_strm (tr_stored_block s None 0 0) = ds_strm s.
Proof. intros s. exact (k_tr_stored_block _ _ _ keeps_strm eq_refl s None 0 0). Qed.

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
    /\ (blk_cond X flush = false -> finp X).
End PathA4.
