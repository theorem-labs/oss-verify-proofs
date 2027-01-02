(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_defl.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 313 of its 353 lines of code are new or changed and 1134 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/Zg_defl2A.v of this fuzz target, with its module paths changed. *)

(* Modified by Theorem Labs, 2026-12. Share the stream return and frame rules. *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.Contracts.Stream Require ReturnFrame.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_slow_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_defl_iface Z_defl_path Zg_defl_path Z_flushpend Z_slow_model Z_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_defl_model Zg_defl_hdr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel DeflateSafe RefDeflFast1 RefDeflFastM RefDeflFast6 RefDeflSlow6 RefDeflSafeS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require RefDeflSafeL0 DeflateTaintStored.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZA_kit Z_dimgA ZG_dkit ZA_env Z_trees_iface Z_defl_iface Z_defl_kitA Zg_defl_ifaceA Zg_defl_kitA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import D_rlkit Zg_defl_armsA Zg_defl_entryA Zg_defl_pendA Zg_defl_pend2A Zg_defl_hdrA Zg_defl_hdr2A Zg_defl_hdr3A Zg_defl_blocksA Zg_defl_finA Zg_deflA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Zg_defl_path2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Zg_defl_iface2A Zg_defl_blocks2A Zg_slowA_ledger.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import RetF.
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

(* deflate()'s walk keeps 16383 * c + 3 * W X <= BW (BW = 3 * W d) up to the strategy call, where its forced flag FO
   (defl_forced_core d flush, equal along the path to the strategy's) pays the tail block; after the call and at every
   exit 16383 * c + 3 * W X <= BW + 49149 * FO, which is deflate_core's W post. *)
Section ASMG2.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis TRFB : tr_flush_bits_stmtA RT.
Hypothesis MCPY : memcpy_icontract RT e_asan_memcpy.
Hypothesis HFP : flush_pending_cpsA RT.
Hypothesis HSTO : deflate_stored_cpsA RT.
Hypothesis HFAST : deflate_fast_cpsG RT.
Hypothesis HSLOW : deflate_slow_cpsG RT.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis FDO : fdfs_only PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis CTX : defl_ctxG RT Σ0 L flush inp rest0 lo r me.

Variable B : Z.
Hypothesis CRB : B <= rt_credit RT Σ0.
Variables (BW FO : Z).
Hypothesis CB : BW + 49149 * FO <= 16383 * B.
Hypothesis FO0 : 0 <= FO.
Variable POST : config -> Prop.
Let DI := DINVA RT Σ0 L rest0 lo r me.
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
  ds_wrap X <> 0 ->  (* 1.4: A2's deflate_fast_cpsG (A/Zg_defl_iface2A) asks for it; placed as A2's cut_slowG *)
  ds_w_size X = 32768 -> ds_hash_size X = 32768 -> ds_lit_bufsize X = 16384 -> ds_sym_end X = 49149 ->
  0 <= ds_sym_next X -> 0 <= ds_match_available X ->
  0 <= cs_avail_in (ds_strm X) < 2^31 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (fst (deflate_fast X flush)))) <= length rest0)%nat -> c + ZA_FAST_COSTG X flush <= B ->
  (forall Σ', DKSRG RT Σ0 L flush rest0 lo r me Σ'
                (c + Z.min (za_wpost X (fst (deflate_fast X flush)) (fast_forced X flush)) (ZA_FAST_COSTG X flush))
                (CK' Σ') (fst (deflate_fast X flush)) (snd (deflate_fast X flush))) ->
  DKFAG RT Σ0 L flush rest0 lo r me Σ c (CK' Σ) X.
Proof.
  intros Σ c X TIE SAFE W0 WS HS LBS SYE SN0 MA0 RAI RAO ROOM HC KR. unfold DKFAG. intros F fc. intros until m. intros DI0. apply evt_done. unfold CK.
  intros T cfg Hc Hk.
  pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP].
  unfold ZA_DEFL_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  pose proof DI0 as (DR & DOUT & ROOMX & FR & ENV & PR & WM0 & ZS). pose proof ZS as (LVe & FRe & SPe & CRe).
  assert (EU : bv_unsigned fbw = bv_unsigned (r_sp r) + -336) by (apply unsigned_lit; lia).
  apply (HFAST Σ PMc (wz 0x907b8) fbw (r_gp r) (r_tp r) y5 y6 y7 y8 y9 (wz (dl_As L)) (wz flush) (wz ZA_DEFLATE_FAST) y13 y14 y15 y16 y17
           (wz SHB) y19 y20 (wz (dl_As L + 76)) (wz (gsh (dl_As L + 40))) (wz (dl_S L + 56)) (wz (dl_S L + 24)) (wz (dl_As L + 40))
           (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31 F fc m L X flush inp rest0 lo
           FDO MST eq_refl eq_refl TP).
  - exact DR.
  - exact (defl_dinG RT Σ0 L flush inp rest0 lo r me CTX m PR).
  - exact TIE.
  - exact DOUT.
  - rewrite EU. exact ENV.
  - rewrite EU. unfold ZA_FAST_STACK, RT_STACK. lia.
  - lia.
  - rewrite EU. unfold dlay_below in BEL |- *. lia.
  - eapply dio_sep_lower; [| exact IO]. first [rewrite EU; lia| rewrite EU'; lia| lia].
  - eapply ino_same; [exact ZS| | exact INC]. first [rewrite EU; lia| rewrite EU'; lia| lia].
  - rewrite LVe. exact OUC.
  - exact SAFE.
  - exact HFL05'.
  - exact W0.
  - exact WS.
  - exact HS.
  - exact LBS.
  - exact SYE.
  - exact SN0.
  - exact MA0.
  - exact RAI.
  - exact RAO.
  - exact ROOM.
  - exact Hc.
  - intros c1 (Σ' & Hc1 & ZS'). clear Hc.
    destruct (ASTA_unpack RT Σ' _ _ c1 Hc1) as (ms1 & (v & m1 & RST & Returned) & Hc1'). clear Hc1.
    ReturnFrame.shadow_return Returned.
    destruct Returned as (RA & PRES & EV & Block).
    unfold ReturnFrame.status in EV. subst v.
    ReturnFrame.read_block Block. destruct Block as [DR1 DOUT1].
    destruct RST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1 & ->).
    rewrite EU in RA, PRES. rewrite (ret_pc_even 0x907b8) in Hc1' by lia.
    pose proof (dinvG_call RT Σ0 L flush inp rest0 lo r me AF CTX Σ Σ' c
                  (Z.min (za_wpost X (fst (deflate_fast X flush)) (fast_forced X flush)) (ZA_FAST_COSTG X flush))
                  X _ m m1 (fst (deflate_fast X flush)) _ DI0 eq_refl RA ZS' PRES
                  (blkW_out L rest0 lo r) (blkW_frame RT Σ0 L flush inp rest0 lo r me CTX) DR1 DOUT1 ltac:(apply box; exact ROOM)) as DI2.
    pose proof (KR Σ' F1 fc1 (wz 0x907b8) u0 u1 u2 y8 y9 b1 b2 b3 b4 b5 b6 b7 y19 y20 u3 u4 u5 u6 j0 j128 m1 DI2) as W.
    exact (cps_of_evtK RT AF Σ' PMc POST _ MST W T c1 Hc1' Hk).
Qed.

Variables (R : deflate_state * Z).
Hypothesis EXIT : forall Σ c X rc, c <= B -> 16383 * c + 3 * za_W X <= BW + 49149 * FO -> R = (X, rc) ->
  DKE RT Σ0 L rest0 lo r me Σ c (CK' Σ) (wz rc) X.
Hypothesis ROOMR : (length (cs_out_rev (ds_strm (fst R))) <= length rest0)%nat.

Lemma room_of_ole2 : forall X, ole R X -> Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat.
Proof. intros X OL. exact (room_of_ole' R rest0 X ROOMR OL). Qed.

Lemma asmg2_fin : forall Σ c X, c <= B -> 16383 * c + 3 * za_W X <= BW + 49149 * FO -> fin_path flush R X ->
  DKF RT Σ0 L flush rest0 lo r me Σ c (CK' Σ) X.
Proof.
  intros Σ c X HC HW (OL & RW & W2 & E0 & E1 & TR).
  apply (defl_fin1G RT AF Σ0 L flush inp rest0 lo r me CTX Σ c (CK' Σ) X RW W2).
  - intros F4 WP. destruct (TR F4 WP) as (A1 & A2 & A3 & _). split; [exact A1|]. split; [exact A2| exact A3].
  - intros F4. apply (EXIT _ _ _ _ HC); [wexit| exact (E0 F4)].
  - intros F4 WN. apply (EXIT _ _ _ _ HC); [wexit| exact (E1 F4 WN)].
  - intros F4 WP. destruct (TR F4 WP) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & T1 & T0).
    apply (cut_fp2G' Σ c (put_adler X) A6); [rewrite put_adler_lbs; exact A4| rewrite put_adler_strm; exact A5| exact (unbox _ (room_of_ole2 _ A9))| exact HC|].
    intros Σ'. apply (defl_fin2G RT AF Σ0 L flush inp rest0 lo r me CTX Σ' c (CK' Σ') (flush_pending (put_adler X))); [lia| exact A8| |].
    + intros P0. apply (EXIT _ _ _ _ HC); [wexit| exact (T1 P0)].
    + intros PN. apply (EXIT _ _ _ _ HC); [wexit| exact (T0 PN)].
Qed.

Lemma asmg2_run : forall Σ c X, c <= B -> 16383 * c + 3 * za_W X <= BW -> fc_blocks X flush <= FO -> WN X -> ds_sym_end X = 49149 ->
  blocks_pathg2 inp flush R X -> blk_cond X flush = true ->
  forall y10, DKG RT Σ0 L flush rest0 lo r me 0x906f4 Σ c (CK' Σ) y10 X.
Proof.
  intros Σ c X HC0 HW FC WNX SYE (OL & RAI & RLA & RST & PT & _) HCN y10.
  destruct (PT HCN) as (LV & SG & TIE & WS & HS & LBS & W2 & RAO & SE & SAFEF & SAFES & OL1 & RAO2 & ENM0 & ENM1 & EFS0 & EFS1 & KF & KBD).
  rewrite (fcbl_true X flush HCN) in FC.

  assert (LADDER : forall Σ' c', c' <= B -> 16383 * c' + 3 * za_W (fst (dblk2 X flush)) <= BW + 49149 * FO ->
    DKSRG RT Σ0 L flush rest0 lo r me Σ' c' (CK' Σ') (fst (dblk2 X flush)) (snd (dblk2 X flush))).
  { intros Σ' c' HC' HW'. apply (defl_run2G RT AF Σ0 L flush inp rest0 lo r me CTX Σ' c' (CK' Σ') _ _ RAO2).
    - intros Hb A0. apply (EXIT _ _ _ _ HC'); [wexit|].
      destruct Hb as [Hb|Hb]; rewrite Hb; unfold blk2G; cbn [block_state_eqb orb]; [exact (ENM0 Hb A0)| exact (EFS0 Hb A0)].
    - intros Hb AN. apply (EXIT _ _ _ _ HC'); [wexit|].
      destruct Hb as [Hb|Hb]; rewrite Hb; unfold blk2G; cbn [block_state_eqb orb]; [exact (ENM1 Hb AN)| exact (EFS1 Hb AN)].
    - intros Hb. rewrite Hb. unfold blk2G. cbn [block_state_eqb orb].
      apply (asmg2_fin Σ' c' _ HC'); [rewrite W_set_status; exact HW'| exact (KF Hb)].
    - intros Hb. destruct (KBD Hb) as (F5 & FP & LB1 & OLF & RAOF & E0 & E1). split; [exact F5|].
      apply (cut_fp3G' Σ' c' _ FP LB1 RAO2 (unbox _ (room_of_ole2 _ OLF)) HC').
      intros Σ''. apply (defl_bdretG RT AF Σ0 L flush inp rest0 lo r me CTX Σ'' c' (CK' Σ'') _ RAOF).
      + intros A0. apply (EXIT _ _ _ _ HC'); [wexit| exact (E0 A0)].
      + intros AN. apply (asmg2_fin Σ'' c' _ HC'); [rewrite W_flush_pending; exact HW'| exact (E1 AN)]. }
  apply (defl_run1G2 RT AF Σ0 L flush inp rest0 lo r me CTX Σ c (CK' Σ) X y10 LV SG).
  -
    intros L0. destruct (SE L0) as [SEN PBS].
    rewrite (P.Zg_defl_path2.dblk2_stored X flush L0) in LADDER, OL1.
    apply (cut_stoG' Σ c X TIE SEN WS LBS PBS (proj2 RAI) RAO (unbox _ (room_of_ole2 _ OL1)) HC0).
    intros Σ'. apply (LADDER Σ' c HC0). pose proof (W_stored X flush (proj1 RAI)). lia.
  -
    intros L13. specialize (SAFEF L13).
    rewrite (P.Zg_defl_path2.dblk2_fast X flush L13) in LADDER, OL1.
    rewrite (sf_fast X flush L13 ltac:(unfold Z_HUFFMAN_ONLY; lia) ltac:(unfold Z_RLE; lia)) in FC.
    assert (PRE : c + ZA_FAST_COSTG X flush <= B) by exact (pre_fits B BW FO c X _ HW FC CB).
    apply (cut_fastG Σ c X TIE SAFEF ltac:(lia) WS HS LBS SYE (proj1 WNX) (proj2 WNX) RAI RAO (unbox _ (room_of_ole2 _ OL1)) PRE).
    intros Σ'. apply (LADDER Σ' _); [| exact (post_fits BW FO c X _ _ _ HW FC)].
    pose proof (Z.le_min_r (za_wpost X (fst (deflate_fast X flush)) (fast_forced X flush)) (ZA_FAST_COSTG X flush)). lia.
  -
    intros L4. specialize (SAFES L4).
    rewrite (P.Zg_defl_path2.dblk2_slow X flush L4) in LADDER, OL1.
    rewrite (sf_slow X flush L4 ltac:(unfold Z_HUFFMAN_ONLY; lia) ltac:(unfold Z_RLE; lia)) in FC.
    assert (PRE : c + ZA_SLOW_COSTG X flush <= B) by exact (pre_fits B BW FO c X _ HW FC CB).
    apply (cut_slowG' Σ c X TIE SAFES ltac:(lia) WS HS LBS SYE (proj1 WNX) (proj2 WNX) RAI RAO (unbox _ (room_of_ole2 _ OL1)) PRE).
    intros Σ'. apply (LADDER Σ' _); [| exact (post_fits BW FO c X _ _ _ HW FC)].
    pose proof (Z.le_min_r (za_wpost X (fst (deflate_slow X flush)) (slow_forced X flush)) (ZA_SLOW_COSTG X flush)). lia.
Qed.

Lemma asmg2_blk98 : forall Σ c X, c <= B -> 16383 * c + 3 * za_W X <= BW -> fc_blocks X flush <= FO -> WN X -> ds_sym_end X = 49149 ->
  blocks_pathg2 inp flush R X -> cs_avail_in (ds_strm X) = 0 ->
  DK98 RT Σ0 L flush rest0 lo r me Σ c (CK' Σ) X.
Proof.
  intros Σ c X HC0 HW FC WNX SYE BP A0 x10. pose proof BP as (OL & RAI & RLA & RST & PT & PF).
  assert (EC : blk_cond X flush = negb (ds_lookahead X =? 0) || (negb (flush =? Z_NO_FLUSH) && negb (ds_status X =? FINISH_STATE)))
    by (unfold blk_cond; rewrite A0; reflexivity).
  apply (defl_blk98G RT AF Σ0 L flush inp rest0 lo r me CTX Σ c (CK' Σ) X x10 A0 RLA RST).
  - intros C. apply (asmg2_run Σ c X HC0 HW FC WNX SYE BP). rewrite EC. exact C.
  - intros C F0. destruct (PF ltac:(rewrite EC; exact C)) as (_ & _ & _ & E0 & _). apply (EXIT Σ c _ _ HC0); [lia|]. apply E0. lia.
  - intros C FN. apply (asmg2_fin Σ c _ HC0); [lia|]. apply PF. rewrite EC. exact C.
Qed.

Lemma asmg2_blk90 : forall Σ c X, c <= B -> 16383 * c + 3 * za_W X <= BW -> fc_blocks X flush <= FO -> WN X -> ds_sym_end X = 49149 ->
  blocks_pathg2 inp flush R X ->
  DK90 RT Σ0 L flush rest0 lo r me Σ c (CK' Σ) X.
Proof.
  intros Σ c X HC0 HW FC WNX SYE BP x10. pose proof BP as (OL & RAI & _).
  apply (defl_blk90G RT Σ0 L flush inp rest0 lo r me CTX Σ c (CK' Σ) X x10 RAI).
  - intros AN. apply (asmg2_run Σ c X HC0 HW FC WNX SYE BP). unfold blk_cond.
    replace (cs_avail_in (ds_strm X) =? 0) with false by (symmetry; apply Z.eqb_neq; exact AN). reflexivity.
  - intros A0. exact (asmg2_blk98 Σ c X HC0 HW FC WNX SYE BP A0).
Qed.

Lemma asmg2_chain : forall Σ c X, c <= B -> 16383 * c + 3 * za_W X <= BW -> fc_blocks X flush <= FO -> WN X -> ds_sym_end X = 49149 ->
  ds_status X = 113 -> blocks_pathg2 inp flush R X ->
  DKC RT Σ0 L flush rest0 lo r me Σ c (CK' Σ) X.
Proof.
  intros Σ c X HC0 HW FC WNX SYE ST BP. apply (defl_chainG RT AF Σ0 L flush inp rest0 lo r me CTX Σ c (CK' Σ) X ST).
  exact (asmg2_blk90 Σ c X HC0 HW FC WNX SYE BP).
Qed.

Lemma asmg2_body : forall Σ c X, c <= B -> 16383 * c + 3 * za_W X <= BW -> fc_body X flush <= FO -> WN X -> ds_sym_end X = 49149 ->
  body_pathg2 inp flush R X ->
  DKB RT Σ0 L flush rest0 lo r me Σ c (CK' Σ) X.
Proof.
  intros Σ c X HC0 HW FC WNX SYE (OL & HST & RAI & EERR & B98 & B90 & HDR).
  apply (defl_dispG RT AF Σ0 L flush inp rest0 lo r me CTX Σ c (CK' Σ) X HST RAI).
  - intros E42. pose proof (HDR E42) as HH. cbv zeta in HH.
    destruct HH as (W1 & WB & LV & SG & RSS & RP0 & RP6 & LBS & RAD & RAO & FPOK & ST5 & RP5 & OL5 & E5 & B5).
    apply (defl_hdrG RT AF Σ0 L flush inp rest0 lo r me CTX Σ c (CK' Σ) X W1 WB LV SG RSS RP0 RP6 LBS RAD).
    apply (cut_fpG' Σ c (zhdr_st X) FPOK); [rewrite (zhdr_lbsg X WB SG); exact LBS| rewrite (zhdr_avail_outg X WB SG); exact RAO
                                           | exact (unbox _ (room_of_ole2 _ OL5))| exact HC0|].
    intros Σ'. apply (defl_hdr_retG RT AF Σ0 L flush inp rest0 lo r me CTX Σ' c (CK' Σ') (flush_pending (zhdr_st X)) RP5 ltac:(lia)).
    + intros PN. apply (EXIT Σ' c _ _ HC0); [rewrite W_set_last_flush, W_flush_pending, (W_zhdr X WB SG); lia| exact (E5 PN)].
    + intros P0. apply (asmg2_chain Σ' c _ HC0).
      * rewrite W_flush_pending, (W_zhdr X WB SG). exact HW.
      * rewrite <- (fcb_42 X flush E42 W1 P0 ST5). exact FC.
      * apply WN_flush_pending. exact (WN_zhdr X WB SG WNX).
      * rewrite sym_end_flush_pending, (sym_end_zhdrg X WB SG). exact SYE.
      * exact ST5.
      * exact (B5 P0).
  - intros E113. apply (asmg2_chain Σ c _ HC0 HW); [rewrite <- (fcb_113 X flush E113); exact FC| exact WNX| exact SYE| exact E113| exact (B90 E113)].
  - intros E666 A0. apply (asmg2_blk98 Σ c _ HC0 HW); [rewrite <- (fcb_666 X flush E666 A0); exact FC| exact WNX| exact SYE| exact (B98 E666 A0)| exact A0].
  - intros E666 AN. apply (EXIT Σ c _ _ HC0); [rewrite W_err_return; lia| exact (EERR E666 AN)].
Qed.

Lemma asmg2_top : forall (d : deflate_state) (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0),
  0 <= B -> 3 * za_W d <= BW -> defl_forced_core d flush <= FO -> WN d -> ds_sym_end d = 49149 ->
  P.Zg_defl_path2.defl_pathg2 inp flush R d -> (cs_avail_in (ds_strm d) <> 0 -> 0 < zlength inp) -> DREP haI asegs me L d -> dout asegs me L rest0 (ds_strm d) -> denvA RT Σ0 me L (bv_unsigned (r_sp r)) lo ->
  evt asegs (CK' Σ0) (MS (mkR (r_ra r) (r_sp r) (r_gp r) (r_tp r) t0 t1 t2 (r_s0 r) (r_s1 r) (wz (dl_S L)) (wz flush) a2 a3 a4 a5 a6 a7
                           (r_s2 r) (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) t3 t4 t5 t6)
                      F (wz ZA_DEFLATE) fc None me (seg_rom asegs)).
Proof.
  intros until fc. intros B0 HW FC WNd SYE PATH AVN DR DOUT ENV. cbv zeta in PATH. destruct PATH as (OL & HST & RAI & RNI & PERR & POK).
  pose proof HFL05' as HF.
  assert (SYE1 : ds_sym_end (set_last_flush d flush) = 49149) by exact SYE.
  assert (SYE2 : ds_sym_end (flush_pending (set_last_flush d flush)) = 49149) by (rewrite sym_end_flush_pending; exact SYE).
  assert (HW1 : 16383 * 0 + 3 * za_W (set_last_flush d flush) <= BW) by (rewrite W_set_last_flush; lia).
  assert (HW2 : 16383 * 0 + 3 * za_W (flush_pending (set_last_flush d flush)) <= BW) by (rewrite W_flush_pending, W_set_last_flush; lia).
  apply (defl_entryG RT AF Σ0 L flush inp rest0 lo r me CTX (CK' Σ0) d t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc DR DOUT (room_of_ole2 _ OL) ENV HST RAI
                    ltac:(unfold zlength; lia) (* defl_entryG takes 0 <= next_in <= zlength inp; RNI is stronger *)
                    AVN).
  - intros C. apply (EXIT Σ0 0 _ _ B0); [rewrite W_err_return; lia| exact (PERR C)].
  - intros NE. destruct (POK NE) as (RAO & RLF & RP & LBS & EBUF & PGO).
    apply (defl_pendG RT AF TRFB Σ0 L flush inp rest0 lo r me CTX Σ0 0 (CK' Σ0) d RAO RAI RLF RP LBS).
    + intros AN PN. exact (proj1 (proj1 (PGO AN) PN)).
    + intros A0. apply (EXIT Σ0 0 _ _ B0); [rewrite W_err_return; lia| exact (EBUF A0)].
    + intros AN P0 RK. apply (EXIT Σ0 0 _ _ B0); [rewrite W_err_return, W_set_last_flush; lia| exact (proj1 (proj2 (PGO AN) P0) RK)].
    + intros AN P0 NRK. apply (asmg2_body Σ0 0 _ B0 HW1); [| exact WNd| exact SYE1| exact (proj2 (proj2 (PGO AN) P0) NRK)].
      rewrite (dfc_entry d flush (dsc_false d HST) HF NE AN), (dc_pend_s1 d flush P0 NRK) in FC. cbv beta iota in FC. exact FC.
    +
      intros AN PN L0. destruct (proj1 (PGO AN) PN) as (FPOK & RST & OL2 & E2 & B2).
      pose proof (flush_pending_eq (set_last_flush d flush)) as EF. cbv zeta in EF. rewrite L0 in EF. cbn [Z.eqb] in EF.
      assert (AO2 : cs_avail_out (ds_strm (flush_pending (set_last_flush d flush))) <> 0)
        by (rewrite EF, P.Z_slow_model.tr_flush_bits_strm'; exact AN).
      apply (asmg2_body Σ0 0 _ B0 HW2); [| apply WN_flush_pending; exact WNd| exact SYE2| exact (B2 AO2)].
      rewrite (dfc_entry d flush (dsc_false d HST) HF NE AN), (dc_pend_s2 d flush PN AO2) in FC. cbv beta iota in FC. exact FC.
    + intros AN PN LP. destruct (proj1 (PGO AN) PN) as (FPOK & RST & OL2 & E2 & B2).
      apply (cut_mcpyG' Σ0 0 d _ _ eq_refl eq_refl LP FPOK LBS RAO (unbox _ (room_of_ole2 _ OL2))).
      * intros A2. apply (EXIT Σ0 0 _ _ B0); [wexit| exact (E2 A2)].
      * intros A2. apply (asmg2_body Σ0 0 _ B0 HW2); [| apply WN_flush_pending; exact WNd| exact SYE2| exact (B2 A2)].
        rewrite (dfc_entry d flush (dsc_false d HST) HF NE AN), (dc_pend_s2 d flush PN A2) in FC. cbv beta iota in FC. exact FC.
Qed.
End ASMG2.

Section DEFLG2.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis TRFB : tr_flush_bits_stmtA RT.
Hypothesis MCPY : memcpy_icontract RT e_asan_memcpy.
Hypothesis HFP : flush_pending_cpsA RT.
Hypothesis HSTO : deflate_stored_cpsA RT.
Hypothesis HFAST : deflate_fast_cpsG RT.
Hypothesis HSLOW : deflate_slow_cpsG RT.

Theorem deflate_in_proofG2 : deflate_in_cpsG2 RT.
Proof.
  unfold deflate_in_cpsG2.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L d flush inp rest0 lo.
  intros FDO MST -> -> TP DR DIN DOUT ENV DEPTH CRED BEL IO INC OUC HFL SYE RLA WR0 SN0 MA0 PATH AVN ROOM.  (* WR0 = A2's deflate_in_cpsG2 ds_wrap d <> 0 *)
  set (r := mkSR ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
  pose proof (denvA_geom RT AF Σ m L _ lo ENV) as (G_LOS & _).
  assert (RAI : 0 <= cs_avail_in (ds_strm d)) by (cbv zeta in PATH; destruct PATH as (_ & _ & RAI & _); lia).
  pose proof (wpre_budget d (defl_forced_core d flush)) as CB0.
  pose proof (dfc_range d flush) as FOR.
  pose proof (za_W_nonneg d SN0 RLA RAI MA0) as WD0.
  assert (B0 : 0 <= ZA_DEFL_COSTG d flush) by (unfold ZA_DEFL_COSTG; lia).
  assert (CTX : defl_ctxG RT Σ L flush inp rest0 lo r m).
  { pose proof ENV as [HA MI ST LOW TOP AL SP0 LV FRM ZSH FRS LB].
    constructor; [exact DEPTH| exact AL| exact TOP| exact G_LOS| exact (st_lay _ _ _ _ _ _ (proj2 DR))| exact BEL| exact IO| exact DIN| exact LOW| exact SP0
                | exact LV| exact FRM| exact FRS| exact INC| exact OUC| unfold Z_NO_FLUSH, Z_FINISH, Z_BLOCK in *; lia| lia| exact TP]. }
  revert PATH ROOM. generalize (deflate_core d flush). intros R PATH ROOM.
  intros T c Hc Hk.
  set (POST := dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (slow_W L rest0 lo (bv_unsigned sp))
                  (za_wpost d (fst R) (defl_forced_core d flush)) m
                  (fun v m' => v = wz (snd R mod 2^64) /\ DREP haI asegs m' L (fst R) /\ dout asegs m' L rest0 (ds_strm (fst R)))) in Hk.
  assert (EXIT : forall Σ' c' X rc, c' <= ZA_DEFL_COSTG d flush -> 16383 * c' + 3 * za_W X <= 3 * za_W d + 49149 * defl_forced_core d flush ->
                 R = (X, rc) -> DKE RT Σ L rest0 lo r m Σ' c' (CK RT PMc POST Σ') (wz rc) X).
  { intros Σ' c' X rc HC HW ER. unfold DKE. intros F0 fc0. intros until m'. intros DI SZ.
    eapply evt_mono; [exact (defl_epiG RT Σ L flush inp rest0 lo r m AF CTX Σ' c' X (wz rc) F0 fc0 y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y24 y25 y26 y27 y28 y29 y30 y31 spc m' DI SZ)|].
    (* A2's DKE (A/Z_defl_kitA) fixes x23 = S + 56, so it binds no y23 *)
    intros ms' RET. unfold CK. intros T' c2 Hc2 Hk2. apply Hk2. unfold POST, dpostA. exists Σ'.
    destruct RET as (v0 & v1 & v2 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & v3 & v4 & v5 & v6 & F' & fc' & m'' & -> & RA & PR & ZS & DR' & DIN' & DOUT').
    pose proof (wpost_of_ret d X (defl_forced_core d flush) c' HW) as HP.
    split.
    - eapply ASTA_conseq; [exact Hc2|]. intros ms <-. exists (wz rc), m''. split; [unfold ret_stF; do 16 eexists; reflexivity|].
      split; [exact RA|]. split; [exact PR|]. subst R. cbn [fst snd]. split; [symmetry; apply Z_to_bv_mod64| split; [exact DR'| exact DOUT']].
    - subst R. cbn [fst]. unfold za_same in ZS |- *. decompose [and] ZS. repeat split; try assumption. lia. }
  pose proof (asmg2_top RT AF TRFB MCPY HFP HSTO HFAST HSLOW Σ PMc L flush inp rest0 lo r m FDO MST CTX (ZA_DEFL_COSTG d flush) CRED
                (3 * za_W d) (defl_forced_core d flush) CB0 (proj1 FOR) POST R EXIT ROOM
                d t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc B0 (Z.le_refl _) (Z.le_refl _) (conj SN0 MA0) SYE PATH AVN DR DOUT ENV) as W.
  exact (cps_of_evtK RT AF Σ PMc POST _ MST W T c Hc Hk).
Qed.
End DEFLG2.
