(* W5BD clone (                         ,                       ): W5BR/G/Zg_defl_run4B.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/BOBB/Zg_defl_run4B.v md5                                  *)
(*              (       , RT-both carry share): W5B/BOBB/Zg_defl_run4B.v from live:BOBB/Zg_defl_run4B.v, source md5                                  *)
(** * B.Zg_defl_run4B: deflate()'s block run for every flush 0..5 and strategy 0..4 on the both image (B2 target (i),
                )

    The B twin of [GzDAA.DAA_Run4.asmg4_run] over [Zg_defl_path4B.blocks_pathgB4]: the dispatch of
    [Zg_defl_disp4B.defl_run1G4B] to all five block functions (deflate_huff and deflate_rle through
    [Zg_defl_hrcutB], at port-design-2's [GzDAB.DAB_Iface] statements), then [Zg_defl_blocksA.defl_run2G] with the
    block_done arm of [Zg_bdarmB.defl_bdarmGB] at every flush.  The finish arm is a parameter [finp] with a section
    hypothesis [FINH], as in A.  The runtime budget is A's W walk (patches-post 110's B twin). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import Z_kit Z_dview Z_drep Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Z_defl_iface Z_defl_path Z_slow_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import Z_defl_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel
  FlushBlockModel DeflateSafe DeflateOverlay RefDeflFast6 RefDeflSlow6 RefDeflSafeS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A Require Import Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_libiface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_clx.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A Require Import ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_defl_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Z_defl_path.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zg_defl_path.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zg_fast_fe.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zg_defl_path2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_path3B.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_iface2A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_blocksA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_blocks2A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_deflA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl2A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_slowA_ledger.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_tralignB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_bdalignB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_bdstoredB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_bdfullB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_bdarmB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_disp4B.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_hrcutB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_path4B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzDAA Require Import DAA_Model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.DAB_Fe.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.DAB_Cost.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.DAB_Iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RetF.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepGs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dinit_ifaceAR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_fwmodelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_slowframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_fastframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_modelG.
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
  destruct (flush =? Z_PARTIAL_FLUSH); [apply ta_strmB|].
  destruct (negb (flush =? Z_BLOCK)); [| reflexivity].
  cbv zeta. destruct (flush =? Z_FULL_FLUSH); [| apply tsb_strm0B].
  destruct (ds_lookahead (clear_hash (tr_stored_block X None 0 0)) =? 0).
  - rewrite strm_bd_reset, strm_clear_hash. apply tsb_strm0B.
  - rewrite strm_clear_hash. apply tsb_strm0B.
Qed.

(** W through the block_done arm (GzDAA.DAA_Run4's lemmas) *)
Lemma W_GS : forall X Y, GS Y = GS X -> ds_strm Y = ds_strm X -> za_W Y = za_W X.
Proof. intros X Y E S. unfold GS in E. injection E as E1 E2 E3. apply za_W_same; [exact E2| exact E1| rewrite S; reflexivity| exact E3]. Qed.

Lemma W_tr_align : forall s, za_W (tr_align s) = za_W s.
Proof.
  intros s. apply W_GS; [| apply ta_strmB].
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

(** GzDAB.DAB_Cost's zb_ names are copies of B.Zg_defl_ifaceA's (port-design-2       ) *)
Lemma zb_wpost_eq : forall d d' fo, zb_wpost d d' fo = za_wpost d d' fo.
Proof. reflexivity. Qed.
Lemma zb_huff_forced_eq : forall d f, zb_huff_forced d f = huff_forced d f.
Proof. reflexivity. Qed.
Lemma zb_rle_forced_eq : forall d f, zb_rle_forced d f = rle_forced d f.
Proof. reflexivity. Qed.
Lemma ZB_HUFF_eq : forall d f, ZB_HUFF_COSTG d f = za_wpre d (huff_forced d f).
Proof. reflexivity. Qed.
Lemma ZB_RLE_eq : forall d f, ZB_RLE_COSTG d f = za_wpre d (rle_forced d f).
Proof. reflexivity. Qed.

(* W through the exits' state wrappers *)
Local Ltac wexit4 :=
  rewrite ?W_set_last_flush, ?W_set_status, ?W_set_wrap, ?W_blk2G, ?W_flush_pending, ?W_bdone, ?W_err_return,
    ?W_set_last_flush, ?W_set_status, ?W_flush_pending; lia.

Section ASMG4B.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis HFP : flush_pending_cpsA RT.
Hypothesis HSTO : deflate_stored_cpsA RT.
Hypothesis HFAST : deflate_fast_cpsG RT.
Hypothesis HSLOW : deflate_slow_cpsG RT.
Hypothesis HHUFF : deflate_huff_cpsB RT.
Hypothesis HRLE : deflate_rle_cpsB RT.
Hypothesis HTA : tr_align_stmtB RT.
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
Local Notation cut_huffGB' := (cut_huffGB RT AF HHUFF Σ0 PMc L flush inp rest0 lo r me FDO MST CTX B CRB POST).
Local Notation cut_rleGB' := (cut_rleGB RT AF HRLE Σ0 PMc L flush inp rest0 lo r me FDO MST CTX B CRB POST).

Variables (R : deflate_state * Z).
Hypothesis EXIT : forall Σ c X rc, c <= B -> (lbG - 1) * c + 3 * za_W X <= BW + (3 * (lbG - 1)) * FO -> R = (X, rc) ->
  DKE RT Σ0 L wsG hsG lbG rest0 lo r me Σ c (CK' Σ) (wz rc) X.
Hypothesis ROOMR : (length (cs_out_rev (ds_strm (fst R))) <= length rest0)%nat.
(* the finish arm (W5BR.G.Zg_defl3B.asmg3_fin at the top) *)
Hypothesis FINH : forall Σ c X, c <= B -> (lbG - 1) * c + 3 * za_W X <= BW + (3 * (lbG - 1)) * FO -> fin_pathB3 flush lbG R X ->
  DKF RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c (CK' Σ) X.

Lemma room_of_ole4 : forall X, ole R X -> Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat.
Proof. intros X OL. exact (room_of_ole' R rest0 X ROOMR OL). Qed.

Lemma asmg4_runB : forall Σ c X, c <= B -> (lbG - 1) * c + 3 * za_W X <= BW -> fc_blocks X flush <= FO -> WN X -> ds_sym_end X = (lbG - 1) * 3 ->
  blocks_pathgB4 inp flush wsG hsG lbG R X -> blk_cond X flush = true ->
  forall y10, DKG RT Σ0 L wsG hsG lbG flush rest0 lo r me 0x8ca80 Σ c (CK' Σ) y10 (wz (dl_S L + 32)) (wz (gsh (dl_S L + 32))) X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c X HC0 HW FC WNX SYE (OL & RAI & RLA & RST & PT & _ & WRP) HCN y10.
  destruct (PT HCN) as (LV & SG & TIE & WS & HS & LBS & RAO & SE & SAFEH & SAFER & SAFEF & SAFES & OL1 & RAO2 & ENM0 & ENM1 & EFS0 & EFS1 & KF & KBD).
  rewrite (fcbl_true X flush HCN) in FC.
  assert (LADDER : forall Σ' c', c' <= B -> (lbG - 1) * c' + 3 * za_W (fst (run_compress_func X flush)) <= BW + (3 * (lbG - 1)) * FO ->
    DKSRG RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ' c' (CK' Σ') (fst (run_compress_func X flush)) (snd (run_compress_func X flush))).
  { intros Σ' c' HC' HW'.
    assert (BDA : snd (run_compress_func X flush) = block_done ->
              (flush = 5 -> DKFP3G RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ' c' (CK' Σ') (fst (run_compress_func X flush)))
              /\ (flush = 1 -> DKTAG_B RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ' c' (CK' Σ') (fst (run_compress_func X flush)))
              /\ (flush <> 1 -> flush <> 5 -> DKTSBG_B RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ' c' (CK' Σ') (fst (run_compress_func X flush)))).
    { intros Hb. destruct (KBD Hb) as (BOK & FP & LB2 & OLF & RAOF & E0 & E1).
      apply (defl_bdarmGB RT AF HTA HTSB MSET Σ0 PMc L flush inp rest0 lo r me FDO MST CTX B POST Σ' c' _ BOK HC').
      intros Σ''. apply (cut_fp3G' Σ'' c' _ FP LB2 ltac:(rewrite bdone_strm; exact RAO2) (unbox _ (room_of_ole4 _ OLF)) HC').
      intros Σ3. apply (defl_bdretG RT AF Σ0 L flush inp rest0 lo r me CTX Σ3 c' (CK' Σ3) _ RAOF).
      - intros A0. apply (EXIT _ _ _ _ HC'); [pose proof (Z.mul_nonneg_nonneg (3 * (lbG - 1)) FO ltac:(clear - GR; destruct GR; lia) FO0); wexit4| exact (E0 A0)].
      - intros AN. apply (FINH Σ3 c' _ HC'); [wexit4| exact (E1 AN)]. }
    apply (defl_run2G RT AF Σ0 L flush inp rest0 lo r me CTX Σ' c' (CK' Σ') _ _ RAO2).
    - intros Hb A0. apply (EXIT _ _ _ _ HC'); [pose proof (Z.mul_nonneg_nonneg (3 * (lbG - 1)) FO ltac:(clear - GR; destruct GR; lia) FO0); wexit4|].
      destruct Hb as [Hb|Hb]; rewrite Hb; unfold blk2G; cbn [block_state_eqb orb]; [exact (ENM0 Hb A0)| exact (EFS0 Hb A0)].
    - intros Hb AN. apply (EXIT _ _ _ _ HC'); [pose proof (Z.mul_nonneg_nonneg (3 * (lbG - 1)) FO ltac:(clear - GR; destruct GR; lia) FO0); wexit4|].
      destruct Hb as [Hb|Hb]; rewrite Hb; unfold blk2G; cbn [block_state_eqb orb]; [exact (ENM1 Hb AN)| exact (EFS1 Hb AN)].
    - intros Hb. rewrite Hb. unfold blk2G. cbn [block_state_eqb orb]. apply (FINH Σ' c' _ HC'); [wexit4| exact (KF Hb)].
    - intros Hb F5. exact (proj1 (BDA Hb) F5).
    - intros Hb F1. exact (proj1 (proj2 (BDA Hb)) F1).
    - intros Hb N1 N5. exact (proj2 (proj2 (BDA Hb)) N1 N5). }
  apply (defl_run1G4B RT AF Σ0 L flush inp rest0 lo r me CTX Σ c (CK' Σ) X y10 LV SG).
  - intros L0. destruct (SE L0) as [SEN PBS].
    rewrite (rcf_stored X flush L0) in LADDER, OL1.
    apply (cut_stoG' Σ c X TIE SEN WS LBS PBS (proj2 RAI) RAO (unbox _ (room_of_ole4 _ OL1)) HC0).
    intros Σ'. apply (LADDER Σ' c HC0). pose proof (W_stored X flush (proj1 RAI)).
    pose proof (Z.mul_nonneg_nonneg (3 * (lbG - 1)) FO ltac:(clear - GR; destruct GR; lia) FO0). lia.
  - intros L1 S2. destruct (SAFEH L1 S2) as (SAFEH' & HBS & HFE).
    rewrite (rcf_huff X flush ltac:(lia) S2) in LADDER, OL1.
    rewrite (sf_huff X flush ltac:(lia) S2) in FC.
    assert (PRE : c + ZB_HUFF_COSTG X flush <= B) by (rewrite ZB_HUFF_eq; exact (pre_fits B BW FO c X _ HW FC CB LBS ltac:(clear - GR; destruct GR; lia))).
    apply (cut_huffGB' Σ c X TIE SAFEH' HBS HFE WS HS LBS SYE (proj1 WNX) (proj2 WNX) RAI RAO (unbox _ (room_of_ole4 _ OL1)) PRE WRP).
    intros Σ'. apply (LADDER Σ' _).
    + pose proof (Z.le_min_r (zb_wpost X (fst (deflate_huff X flush)) (zb_huff_forced X flush)) (ZB_HUFF_COSTG X flush)). lia.
    + rewrite zb_wpost_eq, zb_huff_forced_eq. exact (post_fits BW FO c X _ _ _ HW FC LBS ltac:(clear - GR; destruct GR; lia)).
  - intros L1 S3. destruct (SAFER L1 S3) as (SAFER' & RBS & RFE).
    rewrite (rcf_rle X flush ltac:(lia) S3) in LADDER, OL1.
    rewrite (sf_rle X flush ltac:(lia) S3) in FC.
    assert (PRE : c + ZB_RLE_COSTG X flush <= B) by (rewrite ZB_RLE_eq; exact (pre_fits B BW FO c X _ HW FC CB LBS ltac:(clear - GR; destruct GR; lia))).
    apply (cut_rleGB' Σ c X TIE SAFER' RBS RFE WS HS LBS SYE (proj1 WNX) (proj2 WNX) RAI RAO (unbox _ (room_of_ole4 _ OL1)) PRE WRP).
    intros Σ'. apply (LADDER Σ' _).
    + pose proof (Z.le_min_r (zb_wpost X (fst (deflate_rle X flush)) (zb_rle_forced X flush)) (ZB_RLE_COSTG X flush)). lia.
    + rewrite zb_wpost_eq, zb_rle_forced_eq. exact (post_fits BW FO c X _ _ _ HW FC LBS ltac:(clear - GR; destruct GR; lia)).
  - intros L13 N2 N3. destruct (SAFEF L13 N2 N3) as (SAFEF' & FBS & FFE).
    rewrite (rcf_fast X flush L13 N2 N3) in LADDER, OL1.
    rewrite (sf_fast X flush L13 N2 N3) in FC.
    assert (PRE : c + ZA_FAST_COSTG X flush <= B) by exact (pre_fits B BW FO c X _ HW FC CB LBS ltac:(clear - GR; destruct GR; lia)).
    apply (cut_fastG' Σ c X TIE SAFEF' FBS FFE WS HS LBS SYE (proj1 WNX) (proj2 WNX) RAI RAO (unbox _ (room_of_ole4 _ OL1)) PRE WRP).
    intros Σ'. apply (LADDER Σ' _); [| exact (post_fits BW FO c X _ _ _ HW FC LBS ltac:(clear - GR; destruct GR; lia))].
    pose proof (Z.le_min_r (za_wpost X (fst (deflate_fast X flush)) (fast_forced X flush)) (ZA_FAST_COSTG X flush)). lia.
  - intros L4 N2 N3. destruct (SAFES L4 N2 N3) as (SAFES' & SBS & SFE).
    rewrite (rcf_slow X flush L4 N2 N3) in LADDER, OL1.
    rewrite (sf_slow X flush L4 N2 N3) in FC.
    assert (PRE : c + ZA_SLOW_COSTG X flush <= B) by exact (pre_fits B BW FO c X _ HW FC CB LBS ltac:(clear - GR; destruct GR; lia)).
    apply (cut_slowG' Σ c X TIE SAFES' SBS SFE WS HS LBS SYE (proj1 WNX) (proj2 WNX) RAI RAO (unbox _ (room_of_ole4 _ OL1)) PRE WRP).
    intros Σ'. apply (LADDER Σ' _); [| exact (post_fits BW FO c X _ _ _ HW FC LBS ltac:(clear - GR; destruct GR; lia))].
    pose proof (Z.le_min_r (za_wpost X (fst (deflate_slow X flush)) (slow_forced X flush)) (ZA_SLOW_COSTG X flush)). lia.
Qed.
End ASMG4B.
