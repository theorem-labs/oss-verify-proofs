(* CLONE at zlib DEFAULT allocator words, haR -> haI in code only (pc-inflate                         ,                  (R)): from W5AR/G/Zg_defl2A.v md5                                 ; global table               (0 hits); per-file table -. Comments below are the source's, unchanged. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* unit-d            wrap: cut_fastG takes and passes - 2 <= ds_wrap X <= 2 (deflate_fast_cpsG        ); source md5                                  *)
(* unit-d            a14 deflate_fast call 1.4: frame 336, the 1.4 call registers; source md5                                  *)
(* W5AR geo mover (mmap-port           ): W5A/A/Zg_defl2A.v md5                                  *)
(* w5a-carry (            ): A/Zg_defl2A.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 24b68ebfdaab0fc359812b290178c5d1 *)
(* [comment removed for export] *)

(* Modified by Theorem Labs, 2026-12. Share the stream return and frame rules. *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Stream Require ReturnFrame.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.P.Z_kit plain_halts.P.Z_dview asan_agrees.P.Z_drep asan_agrees.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require asan_agrees.P.Z_defl_iface asan_agrees.P.Z_defl_path asan_agrees.P.Zg_defl_path asan_agrees.P.Z_flushpend plain_halts.P.Z_slow_model asan_agrees.P.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.P.Z_defl_model asan_agrees.P.Zg_defl_hdr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel DeflateSafe RefDeflFast1 RefDeflFastM RefDeflFast6 RefDeflSlow6 RefDeflSafeS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require RefDeflSafeL0 DeflateTaintStored.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_libiface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_clx.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.L_libA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_defl_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_rlkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_armsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_entryA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_pendA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_pend2A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_hdrA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_hdr2A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_hdr3A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_blocksA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_finA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_deflA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P Require Zg_defl_path2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_iface2A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_blocks2A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_slowA_ledger.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Fcsr0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RetF.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepGs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dioG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.Zr_dinit_ifaceAR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_envL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_envG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_fwmodelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_slowframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_fastframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Notation body_pathg2 := P.Zg_defl_path2.body_pathg2.
Notation blocks_pathg2 := P.Zg_defl_path2.blocks_pathg2.
Notation dblk2 := P.Zg_defl_path2.dblk2.
Notation fin_path := P.Z_defl_path.fin_path.
Notation ole := P.Z_defl_path.ole.
Notation blk_cond := P.Z_defl_path.blk_cond.

Lemma zhdr_lbsg : forall X, ds_w_bits X = 15 -> 0 <= ds_strategy X <= 1 -> ds_lit_bufsize (zhdr_st X) = ds_lit_bufsize X.
Proof. intros X WB SG. rewrite (zhdr_eqg X WB SG). cbv zeta. destruct (ds_strstart X =? 0); reflexivity. Qed.

Lemma zhdr_avail_outg : forall X, ds_w_bits X = 15 -> 0 <= ds_strategy X <= 1 -> cs_avail_out (ds_strm (zhdr_st X)) = cs_avail_out (ds_strm X).
Proof. intros X WB SG. rewrite (zhdr_eqg X WB SG). cbv zeta. destruct (ds_strstart X =? 0); reflexivity. Qed.

Lemma put_adler_lbs : forall X, ds_lit_bufsize (put_adler X) = ds_lit_bufsize X.
Proof. intros X. reflexivity. Qed.

Lemma put_adler_strm : forall X, ds_strm (put_adler X) = ds_strm X.
Proof. intros X. reflexivity. Qed.

Lemma sym_end_flush_pending : forall s, ds_sym_end (flush_pending s) = ds_sym_end s.
Proof.
  intros s. destruct (RefDeflSafeL0.SF_fields s (flush_pending s) (DeflateTaintStored.SF_flush_pending s)) as (_ & _ & _ & _ & (_ & _ & _ & _ & E & _) & _). exact E.
Qed.
Lemma sym_end_zhdrg : forall X, ds_w_bits X = 15 -> 0 <= ds_strategy X <= 1 -> ds_sym_end (zhdr_st X) = ds_sym_end X.
Proof. intros X WB SG. rewrite (zhdr_eqg X WB SG). cbv zeta. destruct (ds_strstart X =? 0); reflexivity. Qed.

Lemma lookahead_flush_pending : forall s, ds_lookahead (flush_pending s) = ds_lookahead s.
Proof.
  intros s. destruct (RefDeflSafeL0.SF_fields s (flush_pending s) (DeflateTaintStored.SF_flush_pending s)) as (_ & (_ & _ & _ & _ & _ & _ & E & _) & _). exact E.
Qed.
Lemma avail_in_flush_pending : forall s, cs_avail_in (ds_strm (flush_pending s)) = cs_avail_in (ds_strm s).
Proof.
  intros s. pose proof (flush_pending_eq s) as E. cbv zeta in E. rewrite E. clear E.
  destruct (fp_len (tr_flush_bits s) =? 0).
  - rewrite P.Z_slow_model.tr_flush_bits_strm'. reflexivity.
  - unfold fp_tail. cbv zeta. destruct (_ =? 0); cbn [ds_strm set_strm set_pending set_pending_out cs_avail_in cset_total_out cset_avail_out cs_emit cset_out_rev];
      rewrite P.Z_slow_model.tr_flush_bits_strm'; reflexivity.
Qed.

Lemma W_blk2G : forall X b, za_W (blk2G X b) = za_W X.
Proof. intros X b. unfold blk2G. destruct (_ || _); [apply za_W_same; reflexivity| reflexivity]. Qed.

(* W through the exits' state wrappers (set_last_flush, set_status, the trailer, flush_pending, err_return) *)
Local Ltac wexit :=
  rewrite ?W_set_last_flush, ?W_set_status, ?W_set_wrap, ?W_blk2G, ?W_flush_pending, ?W_put_adler, ?W_err_return,
    ?W_set_last_flush, ?W_set_status, ?W_flush_pending; lia.

Lemma room_of_ole' : forall (R : deflate_state * Z) (rest0 : list byte) X,
  (length (cs_out_rev (ds_strm (fst R))) <= length rest0)%nat -> ole R X -> Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat.
Proof. intros R rest0 X RM [OL _]. apply box. lia. Qed.

(* deflate()'s walk keeps (lbG - 1) * c + 3 * W X <= BW (BW = 3 * W d) up to the strategy call, where its forced flag FO
   (defl_forced_core d flush, equal along the path to the strategy's) pays the tail block; after the call and at every
   exit (lbG - 1) * c + 3 * W X <= BW + (3 * (lbG - 1)) * FO, which is deflate_core's W post. *)
Section ASMG2.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis TRFB : tr_flush_bits_stmtA RT.
Hypothesis MCPY : memcpy_icontractV RT e_asan_memcpy.
Hypothesis HFP : flush_pending_cpsA RT.
Hypothesis HSTO : deflate_stored_cpsA RT.
Hypothesis HFAST : deflate_fast_cpsG RT.
Hypothesis HSLOW : deflate_slow_cpsG RT.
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
Let DI := DINVA RT Σ0 L wsG hsG lbG rest0 lo r me.
Local Notation fbw := (Z_to_bv 64 (bv_unsigned (r_sp r) + -336)).
Local Notation CK' := (CK RT PMc POST).

Local Notation cut_fpG' := (cut_fpG RT AF HFP Σ0 PMc L flush inp rest0 lo r me FDO MST CTX B CRB POST).
Local Notation cut_fp2G' := (cut_fp2G RT AF HFP Σ0 PMc L flush inp rest0 lo r me FDO MST CTX B CRB POST).
Local Notation cut_fp3G' := (cut_fp3G RT AF HFP Σ0 PMc L flush inp rest0 lo r me FDO MST CTX B CRB POST).
Local Notation cut_stoG' := (cut_stoG RT AF HSTO Σ0 PMc L flush inp rest0 lo r me FDO MST CTX B CRB POST).
Local Notation cut_slowG' := (cut_slowG RT AF HSLOW Σ0 PMc L flush inp rest0 lo r me FDO MST CTX B CRB POST).
Local Notation cut_mcpyG' := (cut_mcpyG RT AF MCPY Σ0 PMc L flush inp rest0 lo r me FDO MST CTX POST).

Lemma HFL05' : 0 <= flush <= 5.
Proof. pose proof CTX as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HFL _ _]. unfold Z_NO_FLUSH, Z_FINISH, Z_BLOCK in HFL. lia. Qed.

Lemma cut_fastG : forall Σ c X,
  P.Z_defl_iface.din_tie inp X -> fast_safe X flush ->
  ds_w_size X = wsG -> ds_hash_size X = hsG -> ds_lit_bufsize X = lbG -> ds_sym_end X = (lbG - 1) * 3 ->
  0 <= ds_sym_next X -> 0 <= ds_match_available X ->
  0 <= cs_avail_in (ds_strm X) < 2^31 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (fst (deflate_fast X flush)))) <= length rest0)%nat -> c + ZA_FAST_COSTG X flush <= B ->
  - 2 <= ds_wrap X <= 2 ->  (* [14] wrap's range, for deflate_fast_cpsG's last premise (                  ) *)
  (forall Σ', DKSRG RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ'
                (c + Z.min (za_wpost X (fst (deflate_fast X flush)) (fast_forced X flush)) (ZA_FAST_COSTG X flush))
                (CK' Σ') (fst (deflate_fast X flush)) (snd (deflate_fast X flush))) ->
  DKFAG RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c (CK' Σ) X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c X TIE SAFE WS HS LBS SYE SN0 MA0 RAI RAO ROOM HC WRP KR. unfold DKFAG. intros F fc. intros until m. intros DI0. apply evt_done. unfold CK.
  intros T cfg Hc Hk.
  pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP].
  unfold ZA_DEFL_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  pose proof DI0 as (DR & DOUT & ROOMX & FR & ENV & PR & WM0 & ZS). pose proof ZS as (LVe & FRe & SPe & CRe).
  assert (EU : bv_unsigned fbw = bv_unsigned (r_sp r) + -336) by (apply unsigned_lit; lia).
  apply (HFAST Σ PMc (wz (symaddr (Symbols.Asan.s_deflate + 0x2200)%Z)) fbw (r_gp r) (r_tp r) y5 y6 y7 y8 y9 (wz (dl_As L)) (wz flush) (wz ZA_DEFLATE_FAST) y13 y14 y15 y16 y17
           (wz SHB) y19 y20 (wz (dl_As L + 76)) y22 y23 y24 y25 (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31 F fc m L wsG hsG lbG X flush inp rest0 lo
           FDO MST eq_refl eq_refl TP).
  - exact DR.
  - exact (defl_dinG RT Σ0 L flush inp rest0 lo r me CTX m PR).
  - exact TIE.
  - exact DOUT.
  - rewrite EU. exact ENV.
  - rewrite EU. unfold ZA_FAST_STACK, RT_STACK. lia.
  - lia.
  - rewrite EU. unfold dlay_belowAG in BEL |- *. lia.
  - eapply dio_sepAG_lower; [| exact IO]. first [rewrite EU; lia| rewrite EU'; lia| lia].
  - eapply ino_same; [exact ZS| | exact INC]. first [rewrite EU; lia| rewrite EU'; lia| lia].
  - rewrite LVe. exact OUC.
  - exact SAFE.
  - exact HFL05'.
  - exact WS.
  - exact HS.
  - exact LBS.
  - exact SYE.
  - exact SN0.
  - exact MA0.
  - exact RAI.
  - exact RAO.
  - exact ROOM.
  - exact WRP.
  - exact Hc.
  - intros c1 (Σ' & Hc1 & ZS'). clear Hc.
    destruct (ASTA_unpack RT Σ' _ _ c1 Hc1) as (ms1 & (v & m1 & RST & Returned) & Hc1'). clear Hc1.
    ReturnFrame.shadow_return Returned.
    destruct Returned as (RA & PRES & EV & Block).
    unfold ReturnFrame.status in EV. subst v.
    ReturnFrame.read_block Block. destruct Block as [DR1 DOUT1].
    destruct RST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1 & ->).
    rewrite EU in RA, PRES. rewrite (ret_pc_even (symaddr (Symbols.Asan.s_deflate + 0x2200)%Z)) in Hc1' by lia.
    pose proof (dinvG_call RT Σ0 L flush inp rest0 lo r me AF CTX Σ Σ' c
                  (Z.min (za_wpost X (fst (deflate_fast X flush)) (fast_forced X flush)) (ZA_FAST_COSTG X flush))
                  X _ m m1 (fst (deflate_fast X flush)) _ DI0 eq_refl RA ZS' PRES
                  (blkW_out L rest0 lo r) (blkW_frame RT Σ0 L flush inp rest0 lo r me CTX) DR1 DOUT1 ltac:(apply box; exact ROOM)) as DI2.
    pose proof (KR Σ' F1 fc1 (wz (symaddr (Symbols.Asan.s_deflate + 0x2200)%Z)) u0 u1 u2 y8 y9 b1 b2 b3 b4 b5 b6 b7 y19 y20 y22 y23 y24 y25 u3 u4 u5 u6 j0 j128 j136 j152 m1 DI2) as W.
    exact (cps_of_evtK RT AF Σ' PMc POST _ MST W T c1 Hc1' Hk).
Qed.

Variables (R : deflate_state * Z).
Hypothesis EXIT : forall Σ c X rc, c <= B -> (lbG - 1) * c + 3 * za_W X <= BW + (3 * (lbG - 1)) * FO -> R = (X, rc) ->
  DKE RT Σ0 L wsG hsG lbG rest0 lo r me Σ c (CK' Σ) (wz rc) X.
Hypothesis ROOMR : (length (cs_out_rev (ds_strm (fst R))) <= length rest0)%nat.

End ASMG2.
