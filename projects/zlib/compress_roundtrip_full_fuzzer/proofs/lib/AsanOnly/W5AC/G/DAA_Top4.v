(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5AR geo mover (mmap-port           ): W5A/GzDAA/DAA_Top4.v md5                                  *)
(* w5a-carry (            ): GzDAA/DAA_Top4.v, source md5                                  *)
(** * GzDAA.DAA_Top4: deflate() on gzio's ASan image for any flush 0..5, strategy 0..4, zlib or gzip stream
    (gzio P2a)

    [deflate_in_proofG4] proves [DAA_Stmt4.deflate_in_cpsG4] as tier 1's [A.Zg_defl2A.deflate_in_proofG2] proves
    [deflate_in_cpsG2], with
    - the entry and the status dispatch at status 57 too ([DAA_Entry4.defl_entryG4], [DAA_Disp4.defl_dispG4]);
    - the gzip header arm (dict-halts-scope's [GzWA.WA_GzHdr2.defl_gzhdrG], [cut_fpGZ], [defl_gzhdr_retG]);
    - the block run of [DAA_Run4.asmg4_run] (all five block functions, the block_done arm at every flush);
    - the finish at any wrap ([asmgT_fin]: dict-halts-scope's [GzWA.WA_GzTrl2.defl_fin1G3] / [defl_fin2G3]).
    The runtime budget is tier 1's W walk: (lbG - 1) * c + 3 * W X <= BW before the strategy call, and
    (lbG - 1) * c + 3 * W X <= BW + (3 * (lbG - 1)) * FO after it and at every exit, with FO deflate()'s forced flag
    ([A.Zg_defl_ifaceA.defl_forced_core]).  The callees are section hypotheses, as in tier 1; [deflate_huff_cpsA]
    is closed by [DAA_HfTop] ([deflate_in_proofG4_h]). *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_defl_iface Core.P.Z_flushpend
  ubsan_halts.W5U.U.Z_slow_model Core.P.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_defl_model
  Core.P.Z_defl_path Core.P.Zg_defl_path Core.P.Zg_defl_hdr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.DeflateSafe
  ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflFast6 ubsan_halts.Z.RefDeflSlow6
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_rlkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_armsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_entryA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_pendA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_pend2A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_hdrA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_hdr2A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_hdr3A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_blocksA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_finA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_deflA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_iface2A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_blocks2A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl2A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_slowA_ledger.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.WA_GzHdr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.WA_GzHdr2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.WA_GzTrl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.WA_GzTrl2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.GzDAA.DAA_Model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.DAA_Iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.DAA_TrAlign.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.DAA_Bstate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.DAA_BdArm.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.DAA_Disp.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.DAA_HrCut.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.DAA_Run4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.DAA_Entry4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.DAA_Disp4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.DAA_Stmt4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.DAA_Zhdr4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.DAA_HfTop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.RetF.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Lemma gzhdr_lbs : forall X, ds_lit_bufsize (gzhdr_st X) = ds_lit_bufsize X. Proof. reflexivity. Qed.
Lemma gzhdr_avail_out : forall X, cs_avail_out (ds_strm (gzhdr_st X)) = cs_avail_out (ds_strm X). Proof. reflexivity. Qed.
Lemma sym_end_gzhdr : forall X, ds_sym_end (gzhdr_st X) = ds_sym_end X. Proof. reflexivity. Qed.
Lemma put_gztrl_lbs : forall X, ds_lit_bufsize (put_gztrl X) = ds_lit_bufsize X. Proof. reflexivity. Qed.
Lemma put_gztrl_strm : forall X, ds_strm (put_gztrl X) = ds_strm X. Proof. reflexivity. Qed.

(** W through the gzip header and trailer *)
Lemma W_gzhdr : forall X, za_W (gzhdr_st X) = za_W X.
Proof. intros X. apply za_W_same; reflexivity. Qed.
Lemma WN_gzhdr : forall X, WN X -> WN (gzhdr_st X).
Proof. intros X H. exact H. Qed.
Lemma W_put_gztrl : forall X, za_W (put_gztrl X) = za_W X.
Proof. intros X. apply za_W_same; reflexivity. Qed.

(** deflate()'s forced flag at status 57 (A.Zg_deflA has 42, 113 and 666) *)
Lemma dsc_false4 : forall d, ds_status d = 42 \/ ds_status d = 57 \/ ds_status d = 113 \/ ds_status d = 666 -> deflateStateCheck d = false.
Proof. intros d [E|[E|[E|E]]]; unfold deflateStateCheck; rewrite E; reflexivity. Qed.

Lemma fcb_57 : forall X flush, ds_status X = 57 -> ds_pending (flush_pending (gzhdr_st X)) = 0 ->
  fc_body X flush = fc_blocks (flush_pending (gzhdr_st X)) flush.
Proof.
  intros X flush ST P0.
  assert (E1 : (ds_status X =? FINISH_STATE) = false) by (rewrite ST; reflexivity).
  assert (E2 : (ds_status X =? INIT_STATE) = false) by (rewrite ST; reflexivity).
  assert (E3 : (ds_status X =? GZIP_STATE) = true) by (rewrite ST; reflexivity).
  assert (E4 : (ds_pending (flush_pending (gzhdr_st X)) =? 0) = true) by (rewrite P0; reflexivity).
  unfold fc_body. rewrite E1, E2. cbn [andb]. unfold fc_hdr. rewrite E2. cbv beta iota.
  unfold fc_gz. rewrite E3. rewrite gzip_header_eq. cbv zeta. rewrite E4. cbn [negb]. cbv beta iota. reflexivity.
Qed.

(* W through the exits' state wrappers *)
Local Ltac wexitT :=
  rewrite ?W_set_last_flush, ?W_set_status, ?W_set_wrap, ?W_flush_pending, ?W_put_adler, ?W_put_gztrl, ?W_err_return,
    ?W_set_last_flush, ?W_set_status, ?W_flush_pending; lia.

Section ASMGT.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis TRFB : tr_flush_bits_stmtA RT.
Hypothesis MCPY : memcpy_icontractV RT e_asan_memcpy.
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
(*                 the forced-flag credit's sign (nonlinear in lbG) *)
Lemma FOn : 0 <= (3 * (lbG - 1)) * FO.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. apply Z.mul_nonneg_nonneg; [lia| exact FO0]. Qed.
Variable POST : config -> Prop.
Local Notation CK' := (CK RT PMc POST).

Local Notation cut_fpG' := (cut_fpG RT AF HFP Σ0 PMc L flush inp rest0 lo r me FDO MST CTX B CRB POST).
Local Notation cut_fp2G' := (cut_fp2G RT AF HFP Σ0 PMc L flush inp rest0 lo r me FDO MST CTX B CRB POST).
Local Notation cut_fpGZ' := (cut_fpGZ RT AF HFP Σ0 PMc L flush inp rest0 lo r me FDO MST CTX B CRB POST).
Local Notation cut_mcpyG' := (cut_mcpyG RT AF MCPY Σ0 PMc L flush inp rest0 lo r me FDO MST CTX POST).

Lemma HFL05T : 0 <= flush <= 5.
Proof. pose proof CTX as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HFL _ _]. unfold Z_NO_FLUSH, Z_FINISH, Z_BLOCK in HFL. lia. Qed.

Variables (R : deflate_state * Z).
Hypothesis EXIT : forall Σ c X rc, c <= B -> (lbG - 1) * c + 3 * za_W X <= BW + (3 * (lbG - 1)) * FO -> R = (X, rc) ->
  DKE RT Σ0 L wsG hsG lbG rest0 lo r me Σ c (CK' Σ) (wz rc) X.
Hypothesis ROOMR : (length (cs_out_rev (ds_strm (fst R))) <= length rest0)%nat.

Local Notation BP := (blocks_pathgA4 inp flush wsG hsG lbG R (fin_pathA3 flush lbG R)).

Lemma room_of_oleT : forall X, ole R X -> Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat.
Proof. intros X OL. exact (room_of_ole' R rest0 X ROOMR OL). Qed.

Lemma asmgT_fin : forall Σ c X, c <= B -> (lbG - 1) * c + 3 * za_W X <= BW + (3 * (lbG - 1)) * FO -> fin_pathA3 flush lbG R X ->
  DKF RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c (CK' Σ) X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c X HC HW (OL & RW & E0 & E1 & TR & TRZ).
  apply (defl_fin1G3 RT AF Σ0 L flush inp rest0 lo r me CTX Σ c (CK' Σ) X RW).
  - intros F4 WP W2. destruct (TR F4 WP W2) as (A1 & A2 & A3 & _). split; [exact A1|]. split; [exact A2| exact A3].
  - intros F4 W2. destruct (TRZ F4 W2) as (A1 & A2 & A3 & A4 & _). split; [exact A1|]. split; [exact A2|]. split; [exact A3| exact A4].
  - intros F4. apply (EXIT _ _ _ _ HC); [wexitT| exact (E0 F4)].
  - intros F4 WN. apply (EXIT _ _ _ _ HC); [wexitT| exact (E1 F4 WN)].
  - intros F4 WP W2. destruct (TR F4 WP W2) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & T1 & T0).
    apply (cut_fp2G' Σ c (put_adler X) A6); [rewrite put_adler_lbs; exact A4| rewrite put_adler_strm; exact A5| exact (unbox _ (room_of_oleT _ A9))| exact HC|].
    intros Σ'. apply (defl_fin2G3 RT AF Σ0 L flush inp rest0 lo r me CTX Σ' c (CK' Σ') (flush_pending (put_adler X))); [lia| exact A8| |].
    + intros P0. apply (EXIT _ _ _ _ HC); [wexitT| exact (T1 P0)].
    + intros PN. apply (EXIT _ _ _ _ HC); [wexitT| exact (T0 PN)].
  - intros F4 W2. destruct (TRZ F4 W2) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & T1 & T0).
    apply (cut_fp2G' Σ c (put_gztrl X) A7); [rewrite put_gztrl_lbs; exact A5| rewrite put_gztrl_strm; exact A6| exact (unbox _ (room_of_oleT _ A10))| exact HC|].
    intros Σ'. apply (defl_fin2G3 RT AF Σ0 L flush inp rest0 lo r me CTX Σ' c (CK' Σ') (flush_pending (put_gztrl X))); [right; exact A8| exact A9| |].
    + intros P0. apply (EXIT _ _ _ _ HC); [wexitT| exact (T1 P0)].
    + intros PN. apply (EXIT _ _ _ _ HC); [wexitT| exact (T0 PN)].
Qed.

Local Notation asmg4_run' :=
  (asmg4_run RT AF HFP HSTO HFAST HSLOW HHUFF HRLE HTA HTSB MSET Σ0 PMc L flush inp rest0 lo r me FDO MST CTX B CRB BW FO CB FO0 POST R
     (fin_pathA3 flush lbG R) EXIT ROOMR asmgT_fin).

Lemma asmgT_blk98 : forall Σ c X, c <= B -> (lbG - 1) * c + 3 * za_W X <= BW -> fc_blocks X flush <= FO -> WN X -> ds_sym_end X = (lbG - 1) * 3 ->
  BP X -> cs_avail_in (ds_strm X) = 0 ->
  DK98 RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c (CK' Σ) X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c X HC0 HW FC WNX SYE BPX A0 x10. pose proof FOn as FOn'. pose proof BPX as (OL & RAI & RLA & RST & PT & PF & _).  (* [14] unit-d          blocks_pathgA4 ends with the wrap range *)
  assert (EC : blk_cond X flush = negb (ds_lookahead X =? 0) || (negb (flush =? Z_NO_FLUSH) && negb (ds_status X =? FINISH_STATE)))
    by (unfold blk_cond; rewrite A0; reflexivity).
  apply (defl_blk98G RT AF Σ0 L flush inp rest0 lo r me CTX Σ c (CK' Σ) X x10 A0 RLA RST).
  - intros C. apply (asmg4_run' Σ c X HC0 HW FC WNX SYE BPX). rewrite EC. exact C.
  - intros C F0. destruct (PF ltac:(rewrite EC; exact C)) as (_ & _ & E0 & _). apply (EXIT Σ c _ _ HC0); [lia|]. apply E0. lia.
  - intros C FN. apply (asmgT_fin Σ c _ HC0); [lia|]. apply PF. rewrite EC. exact C.
Qed.

Lemma asmgT_blk90 : forall Σ c X, c <= B -> (lbG - 1) * c + 3 * za_W X <= BW -> fc_blocks X flush <= FO -> WN X -> ds_sym_end X = (lbG - 1) * 3 ->
  BP X ->
  DK90 RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c (CK' Σ) X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c X HC0 HW FC WNX SYE BPX x10. pose proof BPX as (OL & RAI & _).
  apply (defl_blk90G RT Σ0 L flush inp rest0 lo r me CTX Σ c (CK' Σ) X x10 RAI).
  - intros AN. apply (asmg4_run' Σ c X HC0 HW FC WNX SYE BPX). unfold blk_cond.
    replace (cs_avail_in (ds_strm X) =? 0) with false by (symmetry; apply Z.eqb_neq; exact AN). reflexivity.
  - intros A0. exact (asmgT_blk98 Σ c X HC0 HW FC WNX SYE BPX A0).
Qed.

Lemma asmgT_chain : forall Σ c X, c <= B -> (lbG - 1) * c + 3 * za_W X <= BW -> fc_blocks X flush <= FO -> WN X -> ds_sym_end X = (lbG - 1) * 3 ->
  ds_status X = 113 -> BP X ->
  DKC RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c (CK' Σ) X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c X HC0 HW FC WNX SYE ST BPX. apply (defl_chainG RT AF Σ0 L flush inp rest0 lo r me CTX Σ c (CK' Σ) X ST).
  exact (asmgT_blk90 Σ c X HC0 HW FC WNX SYE BPX).
Qed.

Lemma asmgT_body : forall Σ c X, c <= B -> (lbG - 1) * c + 3 * za_W X <= BW -> fc_body X flush <= FO -> WN X -> ds_sym_end X = (lbG - 1) * 3 ->
  body_pathgA4 inp flush wsG hsG lbG R X ->
  DKB RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c (CK' Σ) X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c X HC0 HW FC WNX SYE (OL & HST & RAI & EERR & B98 & B90 & HDR0 & HDR & GZH). pose proof FOn as FOn'.
  apply (defl_dispG4 RT AF Σ0 L flush inp rest0 lo r me CTX Σ c (CK' Σ) X HST RAI).
  - (*         (          ): status 42 at wrap 0 (raw) and at wrap 1 with strategy 0..4, by DAA_Zhdr4 *)
    intros E42. destruct (Z.eq_dec (ds_wrap X) 0) as [W0|WN0].
    + apply (defl_hdr_raw0G RT AF Σ0 L flush inp rest0 lo r me CTX Σ c (CK' Σ) X W0).
      apply (asmgT_blk90 Σ c _ HC0).
      * rewrite W_set_status. exact HW.
      * rewrite <- (fcb_42raw X flush E42 W0). exact FC.
      * exact WNX.
      * exact SYE.
      * exact (HDR0 E42 W0).
    + pose proof (HDR E42 WN0) as HH. cbv zeta in HH.
      destruct HH as (W1 & WB & LV & SG & RSS & RP0 & RP6 & LBS & RAD & RAO & FPOK & ST5 & RP5 & OL5 & E5 & B5).
      apply (defl_hdrG4 RT AF Σ0 L flush inp rest0 lo r me CTX Σ c (CK' Σ) X W1 WB LV SG RSS RP0 RP6 LBS RAD).
      apply (cut_fpG' Σ c (zhdr_st X) FPOK); [rewrite (zhdr_lbsg4 X WB SG); exact LBS| rewrite (zhdr_avail_outg4 X WB SG); exact RAO
                                             | exact (unbox _ (room_of_oleT _ OL5))| exact HC0|].
      intros Σ'. apply (defl_hdr_retG (ALLOC := ALLOC) RT AF Σ0 L flush inp rest0 lo r me CTX Σ' c (CK' Σ')
        (flush_pending (zhdr_st X)) RP5 ltac:(lia)).
      * intros PN. apply (EXIT Σ' c _ _ HC0); [rewrite W_set_last_flush, W_flush_pending, (W_zhdr4 X WB SG); lia| exact (E5 PN)].
      * intros P0. apply (asmgT_chain Σ' c _ HC0).
        -- rewrite W_flush_pending, (W_zhdr4 X WB SG). exact HW.
        -- rewrite <- (fcb_42 X flush E42 W1 P0 ST5). exact FC.
        -- apply WN_flush_pending. exact (WN_zhdr4 X WB SG WNX).
        -- rewrite sym_end_flush_pending, (sym_end_zhdrg4 X WB SG). exact SYE.
        -- exact ST5.
        -- exact (B5 P0).
  - intros E57. pose proof (GZH E57) as HG. cbv zeta in HG.
    destruct HG as (GZ0 & LV & SG & RP0 & RP10 & LBS & RAO & FPOK & ST5 & RP5 & OL5 & E5 & B5).
    apply (defl_gzhdrG RT AF Σ0 L flush inp rest0 lo r me CTX Σ c (CK' Σ) X E57 GZ0 LV SG RP0 RP10).
    apply (cut_fpGZ' Σ c (gzhdr_st X) FPOK); [rewrite gzhdr_lbs; exact LBS| rewrite gzhdr_avail_out; exact RAO
                                             | exact (unbox _ (room_of_oleT _ OL5))| exact HC0|].
    intros Σ'. apply (defl_gzhdr_retG RT AF Σ0 L flush inp rest0 lo r me CTX Σ' c (CK' Σ') (flush_pending (gzhdr_st X)) RP5 ST5).
    + intros PN. apply (EXIT Σ' c _ _ HC0); [rewrite W_set_last_flush, W_flush_pending, W_gzhdr; lia| exact (E5 PN)].
    + intros P0. apply (asmgT_blk90 Σ' c _ HC0).
      * rewrite W_flush_pending, W_gzhdr. exact HW.
      * rewrite <- (fcb_57 X flush E57 P0). exact FC.
      * apply WN_flush_pending. exact (WN_gzhdr X WNX).
      * rewrite sym_end_flush_pending, sym_end_gzhdr. exact SYE.
      * exact (B5 P0).
  - intros E113. apply (asmgT_chain Σ c _ HC0 HW); [rewrite <- (fcb_113 X flush E113); exact FC| exact WNX| exact SYE| exact E113| exact (B90 E113)].
  - intros E666 A0. apply (asmgT_blk98 Σ c _ HC0 HW); [rewrite <- (fcb_666 X flush E666 A0); exact FC| exact WNX| exact SYE| exact (B98 E666 A0)| exact A0].
  - intros E666 AN. apply (EXIT Σ c _ _ HC0); [rewrite W_err_return; lia| exact (EERR E666 AN)].
Qed.

Lemma asmgT_top : forall (d : deflate_state) (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0),
  0 <= B -> 3 * za_W d <= BW -> defl_forced_core d flush <= FO -> WN d -> ds_sym_end d = (lbG - 1) * 3 ->
  defl_pathgA4 inp flush wsG hsG lbG R d -> (cs_avail_in (ds_strm d) <> 0 -> 0 < zlength inp) -> DREPAGs haG asegs me L
    d wsG hsG lbG -> dout asegs me L rest0 (ds_strm d) -> denvAG RT Σ0 me L wsG hsG lbG (bv_unsigned (r_sp r)) lo ->
  evt asegs (CK' Σ0) (MS (mkR (r_ra r) (r_sp r) (r_gp r) (r_tp r) t0 t1 t2 (r_s0 r) (r_s1 r) (wz (dl_S L)) (wz flush) a2 a3 a4 a5 a6 a7
                           (r_s2 r) (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) t3 t4 t5 t6)
                      F (wz ZA_DEFLATE) fc None me (seg_rom asegs)).
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until fc. intros B0 HW FC WNd SYE PATH AVN DR DOUT ENV. pose proof FOn as FOn'. cbv zeta in PATH. destruct PATH as (OL & HST & RAI & RNI & PERR & POK).
  pose proof HFL05T as HF.
  assert (SYE1 : ds_sym_end (set_last_flush d flush) = (lbG - 1) * 3) by exact SYE.
  assert (SYE2 : ds_sym_end (flush_pending (set_last_flush d flush)) = (lbG - 1) * 3) by (rewrite sym_end_flush_pending; exact SYE).
  assert (HW1 : (lbG - 1) * 0 + 3 * za_W (set_last_flush d flush) <= BW) by (rewrite W_set_last_flush; lia).
  assert (HW2 : (lbG - 1) * 0 + 3 * za_W (flush_pending (set_last_flush d flush)) <= BW) by (rewrite W_flush_pending, W_set_last_flush; lia).
  apply (defl_entryG4 RT AF Σ0 L flush inp rest0 lo r me CTX (CK' Σ0) d t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc DR DOUT (room_of_oleT _ OL) ENV HST RAI RNI AVN).
  - intros C. apply (EXIT Σ0 0 _ _ B0); [rewrite W_err_return; lia| exact (PERR C)].
  - intros NE. destruct (POK NE) as (RAO & RLF & RP & LBS & EBUF & PGO).
    apply (defl_pendG RT AF TRFB Σ0 L flush inp rest0 lo r me CTX Σ0 0 (CK' Σ0) d RAO RAI RLF RP LBS).
    + intros AN PN. exact (proj1 (proj1 (PGO AN) PN)).
    + intros A0. apply (EXIT Σ0 0 _ _ B0); [rewrite W_err_return; lia| exact (EBUF A0)].
    + intros AN P0 RK. apply (EXIT Σ0 0 _ _ B0); [rewrite W_err_return, W_set_last_flush; lia| exact (proj1 (proj2 (PGO AN) P0) RK)].
    + intros AN P0 NRK. apply (asmgT_body Σ0 0 _ B0 HW1); [| exact WNd| exact SYE1| exact (proj2 (proj2 (PGO AN) P0) NRK)].
      rewrite (dfc_entry d flush (dsc_false4 d HST) HF NE AN), (dc_pend_s1 d flush P0 NRK) in FC. cbv beta iota in FC. exact FC.
    +
      intros AN PN L0. destruct (proj1 (PGO AN) PN) as (FPOK & RST & OL2 & E2 & B2).
      pose proof (flush_pending_eq (set_last_flush d flush)) as EF. cbv zeta in EF. rewrite L0 in EF. cbn [Z.eqb] in EF.
      assert (AO2 : cs_avail_out (ds_strm (flush_pending (set_last_flush d flush))) <> 0)
        by (rewrite EF, ubsan_halts.W5U.U.Z_slow_model.tr_flush_bits_strm'; exact AN).
      apply (asmgT_body Σ0 0 _ B0 HW2); [| apply WN_flush_pending; exact WNd| exact SYE2| exact (B2 AO2)].
      rewrite (dfc_entry d flush (dsc_false4 d HST) HF NE AN), (dc_pend_s2 d flush PN AO2) in FC. cbv beta iota in FC. exact FC.
    + intros AN PN LP. destruct (proj1 (PGO AN) PN) as (FPOK & RST & OL2 & E2 & B2).
      apply (cut_mcpyG' Σ0 0 d _ _ eq_refl eq_refl LP FPOK LBS RAO (unbox _ (room_of_oleT _ OL2))).
      * intros A2. apply (EXIT Σ0 0 _ _ B0); [wexitT| exact (E2 A2)].
      * intros A2. apply (asmgT_body Σ0 0 _ B0 HW2); [| apply WN_flush_pending; exact WNd| exact SYE2| exact (B2 A2)].
        rewrite (dfc_entry d flush (dsc_false4 d HST) HF NE AN), (dc_pend_s2 d flush PN A2) in FC. cbv beta iota in FC. exact FC.
Qed.
End ASMGT.

Section DEFLG4.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis TRFB : tr_flush_bits_stmtA RT.
Hypothesis MCPY : memcpy_icontractV RT e_asan_memcpy.
Hypothesis HFP : flush_pending_cpsA RT.
Hypothesis HSTO : deflate_stored_cpsA RT.
Hypothesis HFAST : deflate_fast_cpsG RT.
Hypothesis HSLOW : deflate_slow_cpsG RT.
Hypothesis HHUFF : deflate_huff_cpsA RT.
Hypothesis HRLE : deflate_rle_cpsA RT.
Hypothesis HTA : tr_align_stmtA RT.
Hypothesis HTSB : tr_stored_block_cpsAg RT.
Hypothesis MSET : memset_icontractV RT e_asan_memset.

Theorem deflate_in_proofG4 : deflate_in_cpsG4 RT.
Proof.
  unfold deflate_in_cpsG4.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L wsG hsG lbG d flush inp rest0 lo.
  intros FDO MST -> -> TP DR DIN DOUT ENV DEPTH CRED BEL IO INC OUC HFL SYE RLA SN0 MA0 PATH AVN ROOM.
  set (r := mkSR ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
  pose proof (denvAG_geom RT AF Σ m L _ _ _ _ lo ENV) as (G_LOS & _).
  assert (RAI : 0 <= cs_avail_in (ds_strm d)) by (cbv zeta in PATH; destruct PATH as (_ & _ & RAI & _); lia).
  pose proof (wpre_budget lbG d (defl_forced_core d flush) ltac:(geo_facts; assumption) ltac:(geo_facts; lia)) as CB0.
  pose proof (dfc_range d flush) as FOR.
  pose proof (za_W_nonneg d SN0 RLA RAI MA0) as WD0.
  assert (B0 : 0 <= ZA_DEFL_COSTG d flush)
    by (unfold ZA_DEFL_COSTG, za_wpre; geo_facts; apply Z.div_pos; [| lia];
        pose proof (Z.mul_nonneg_nonneg (3 * (ds_lit_bufsize d - 1)) (defl_forced_core d flush) ltac:(lia) (proj1 FOR)); lia).
  assert (CTX : defl_ctxG RT Σ L wsG hsG lbG flush inp rest0 lo r m).
  { pose proof ENV as [HA MI ST LOW TOP AL SP0 LV FRM ZSH FRS LB].
    constructor; [exact DEPTH| exact AL| exact TOP| exact G_LOS| exact (stg_lay _ _ _ _ _ _ _ _ _ (proj2 DR))| exact BEL| exact IO| exact DIN| exact LOW| exact SP0
                | exact LV| exact FRM| exact FRS| exact INC| exact OUC| exact HFL| lia| exact TP]. }
  revert PATH ROOM. generalize (deflate_core d flush). intros R PATH ROOM.
  intros T c Hc Hk.
  set (POST := dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (slow_W L wsG hsG lbG rest0 lo (bv_unsigned sp))
                  (za_wpost d (fst R) (defl_forced_core d flush)) m
                  (fun v m' => v = wz (snd R mod 2^64) /\ DREPAGs haG asegs m' L (fst R) wsG hsG lbG /\ dout asegs m' L
                    rest0 (ds_strm (fst R)))) in Hk.
  assert (EXIT : forall Σ' c' X rc, c' <= ZA_DEFL_COSTG d flush -> (lbG - 1) * c' + 3 * za_W X <= 3 * za_W d + (3 * (lbG - 1)) * defl_forced_core d flush ->
                 R = (X, rc) -> DKE RT Σ L wsG hsG lbG rest0 lo r m Σ' c' (CK RT PMc POST Σ') (wz rc) X).
  { intros Σ' c' X rc HC HW ER. unfold DKE. intros F0 fc0. intros until m'. intros DI SZ.
    eapply evt_mono; [exact (defl_epiG RT Σ L flush inp rest0 lo r m AF CTX Σ' c' X (wz rc) F0 fc0 y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 spc m' DI SZ)|].
    intros ms' RET. unfold CK. intros T' c2 Hc2 Hk2. apply Hk2. unfold POST, dpostA. exists Σ'.
    destruct RET as (v0 & v1 & v2 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & v3 & v4 & v5 & v6 & F' & fc' & m'' & -> & RA & PR & ZS & DR' & DIN' & DOUT').
    pose proof (wpost_of_ret lbG d X (defl_forced_core d flush) c' ltac:(geo_facts; lia) ltac:(geo_facts; lia) HW) as HP.
    split.
    - eapply ASTA_conseq; [exact Hc2|]. intros ms <-. exists (wz rc), m''. split; [unfold ret_stF; do 16 eexists; reflexivity|].
      split; [exact RA|]. split; [exact PR|]. subst R. cbn [fst snd]. split; [symmetry; apply Z_to_bv_mod64| split; [exact DR'| exact DOUT']].
    - subst R. cbn [fst]. unfold za_same in ZS |- *. decompose [and] ZS. repeat split; try assumption. lia. }
  pose proof (asmgT_top RT AF TRFB MCPY HFP HSTO HFAST HSLOW HHUFF HRLE HTA HTSB MSET Σ PMc L flush inp rest0 lo r m FDO MST CTX (ZA_DEFL_COSTG d flush) CRED
                (3 * za_W d) (defl_forced_core d flush) CB0 (proj1 FOR) POST R EXIT ROOM
                d t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc B0 (Z.le_refl _) (Z.le_refl _) (conj SN0 MA0) SYE PATH AVN DR DOUT ENV) as W.
  exact (cps_of_evtK RT AF Σ PMc POST _ MST W T c Hc Hk).
Qed.
End DEFLG4.

(** with [DAA_HfTop.deflate_huff_proofA]: deflate_huff closed, deflate_rle still a hypothesis *)
Theorem deflate_in_proofG4_h {ALLOC : allocator} : forall RT, art_facts RT -> fill_window_cpsG RT -> tr_flush_block_cpsA
  RT -> tr_flush_bits_stmtA RT ->
  memcpy_icontractV RT e_asan_memcpy -> flush_pending_cpsA RT -> deflate_stored_cpsA RT -> deflate_fast_cpsG RT -> deflate_slow_cpsG RT ->
  deflate_rle_cpsA RT -> tr_align_stmtA RT -> tr_stored_block_cpsAg RT -> memset_icontractV RT e_asan_memset ->
  deflate_in_cpsG4 RT.
Proof.
  intros RT AF HFW TRFBLK TRFB MCPY HFP HSTO HFAST HSLOW HRLE HTA HTSB MSET.
  exact (deflate_in_proofG4 RT AF TRFB MCPY HFP HSTO HFAST HSLOW (deflate_huff_proofA RT AF HFW TRFBLK TRFB MCPY) HRLE HTA HTSB MSET).
Qed.
