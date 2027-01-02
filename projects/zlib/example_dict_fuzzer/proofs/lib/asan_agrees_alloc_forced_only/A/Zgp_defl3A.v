(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
(* Modified by Theorem Labs, 2026-12. Share the stream return and frame rules. *)
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.Contracts.Stream Require ReturnFrame.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Zp_drep Zp_slow_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Zp_defl_iface Z_defl_path Zg_defl_path Zp_flushpend Zp_slow_model Zp_dkit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_defl_model Zgp_defl_hdr3.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel DeflateSafe RefDeflFast1 RefDeflFastM RefDeflFast6 RefDeflSlow6 RefDeflSafeS.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require RefDeflSafeL0 DeflateTaintStored.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZGp_drep ZA_kit Zp_dimgA ZGp_dkit ZAp_env Zp_trees_iface Zp_defl_iface Zp_defl_kitA Zgp_defl_ifaceA Zgp_defl_kitA.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import D_rlkit Zgp_defl_armsA Zgp_defl_entryA Zgp_defl_pendA Zgp_defl_pend2A Zgp_defl_hdrA Zgp_defl_hdr2A Zgp_defl_hdr3A Zgp_defl_blocksA Zgp_defl_finA Zgp_deflA.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Zgp_defl_path2 Zgp_defl_path3 Zgp_huff_model Zgp_rle_model.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Zgp_defl_iface2A Zgp_defl_blocks2A Zgp_defl2A Zgp_defl_iface3A Zgp_defl_blocks3A.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Notation body_pathg3 := P.Zgp_defl_path3.body_pathg3.
Notation blocks_pathg3 := P.Zgp_defl_path3.blocks_pathg3.
Notation dblk3 := P.Zgp_defl_path3.dblk3.

Notation fin_path := P.Zgp_defl_path2.fin_path.
Notation ole := P.Zgp_defl_path2.ole.
Notation blk_cond := P.Zgp_defl_path2.blk_cond.

Lemma zhdr_lbsg3 : forall X, 9 <= ds_w_bits X <= 15 -> 0 <= ds_strategy X <= 4 -> ds_lit_bufsize (zhdr_st X) = ds_lit_bufsize X.
Proof. exact zhdr_lbsg. Qed.

Lemma zhdr_avail_outg3 : forall X, 9 <= ds_w_bits X <= 15 -> 0 <= ds_strategy X <= 4 -> cs_avail_out (ds_strm (zhdr_st X)) = cs_avail_out (ds_strm X).
Proof. exact zhdr_avail_outg. Qed.

Lemma sym_end_zhdrg3 : forall X, 9 <= ds_w_bits X <= 15 -> 0 <= ds_strategy X <= 4 -> ds_sym_end (zhdr_st X) = ds_sym_end X.
Proof. exact sym_end_zhdrg. Qed.

Section COSTL3.
Variable L : dlay.
Lemma costg_zhdr3 : forall X, 9 <= ds_w_bits X <= 15 -> 0 <= ds_strategy X <= 4 -> ZA_DEFL_COSTG L (zhdr_st X) = ZA_DEFL_COSTG L X.
Proof. exact (costg_zhdr L). Qed.
End COSTL3.

Section ASMG3.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis TRFB : tr_flush_bits_stmtA RT.
Hypothesis MCPY : memcpy_icontract RT e_asan_memcpy.
Hypothesis HFP : flush_pending_cpsA RT.
Hypothesis HFAST : deflate_fast_cpsG RT.
Hypothesis HSLOW : deflate_slow_cpsG RT.
Hypothesis HHUFF : deflate_huff_cpsG RT.
Hypothesis HRLE : deflate_rle_cpsG RT.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis FDO : fdfs_only PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis CTX : defl_ctxG RT Σ0 L flush inp rest0 lo r me.

Variable B : Z.
Hypothesis CRB : B <= rt_credit RT Σ0.
Variable POST : config -> Prop.
Let DI := DINVA RT Σ0 L rest0 lo r me.
Local Notation fbw := (Z_to_bv 64 (bv_unsigned (r_sp r) + -336)).
Local Notation CK' := (CK RT PMc POST).

Local Notation cut_fpG' := (cut_fpG RT AF HFP Σ0 PMc L flush inp rest0 lo r me FDO MST CTX B CRB POST).
Local Notation cut_fp2G' := (cut_fp2G RT AF HFP Σ0 PMc L flush inp rest0 lo r me FDO MST CTX B CRB POST).
Local Notation cut_fp3G' := (cut_fp3G RT AF HFP Σ0 PMc L flush inp rest0 lo r me FDO MST CTX B CRB POST).
Local Notation cut_slowG' := (cut_slowG RT AF HSLOW Σ0 PMc L flush inp rest0 lo r me FDO MST CTX B CRB POST).
Local Notation cut_mcpyG' := (cut_mcpyG RT AF MCPY Σ0 PMc L flush inp rest0 lo r me FDO MST CTX POST).
Local Notation cut_fastG' := (cut_fastG RT AF HFAST Σ0 PMc L flush inp rest0 lo r me FDO MST CTX B CRB POST).

Lemma HFL05_3 : 0 <= flush <= 5.
Proof. pose proof CTX as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HFL _ _]. unfold Z_NO_FLUSH, Z_FINISH, Z_BLOCK in HFL. lia. Qed.

Lemma cut_huffG : forall Σ c X,
  P.Zp_defl_iface.din_tie inp X -> huff_safe X flush ->
  ds_w_size X = dl_ws L -> ds_hash_size X = dl_hs L -> ds_lit_bufsize X = dl_lb L -> ds_sym_end X = 3 * (dl_lb L - 1) -> ds_wrap X <> 2 -> ds_wrap X <> 0 ->
  cs_avail_in (ds_strm X) < 2^31 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (fst (deflate_huff X flush)))) <= length rest0)%nat -> c + ZA_HUFF_COSTG L X <= B ->
  - 2 <= ds_wrap X <= 2 ->
  (forall Σ', DKHRG RT Σ0 L flush rest0 lo r me Σ' (c + ZA_HUFF_COSTG L X) (CK' Σ') (fst (deflate_huff X flush)) (snd (deflate_huff X flush))) ->
  DKHUG RT Σ0 L flush rest0 lo r me Σ c (CK' Σ) X.
Proof.
  intros Σ c X TIE SAFE WS HS LBS SYE W2 W0 RAI RAO ROOM HC WRP KR. unfold DKHUG. intros F fc. intros until m. intros DI0. apply evt_done. unfold CK.
  intros T cfg Hc Hk.
  pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP].
  unfold ZA_DEFL_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  pose proof DI0 as (DR & DOUT & ROOMX & FR & ENV & PR & WM0 & ZS). pose proof ZS as (LVe & FRe & SPe & CRe).
  assert (EU : bv_unsigned fbw = bv_unsigned (r_sp r) + -336) by (apply unsigned_lit; lia).
  apply (HHUFF Σ PMc (wz 0x8a6d0) fbw (r_gp r) (r_tp r) y5 y6 y7 y8 y9 (wz (dl_As L)) (wz flush) y12 y13 y14 y15 y16 y17
           (wz SHB) y19 y20 (wz (dl_As L + 76)) y22 y23 y24 y25 (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31 F fc m L X flush inp rest0 lo
           FDO MST eq_refl eq_refl TP).
  - exact DR.
  - exact (defl_dinG RT Σ0 L flush inp rest0 lo r me CTX m PR).
  - exact TIE.
  - exact DOUT.
  - rewrite EU. exact ENV.
  - rewrite EU. unfold ZA_HUFF_STACK, RT_STACK. lia.
  - unfold ZA_HUFF_COSTG in *. lia.
  - rewrite EU. unfold dlay_below in BEL |- *. lia.
  - exact IO.
  - rewrite LVe. exact INC.
  - rewrite LVe. exact OUC.
  - exact SAFE.
  - exact HFL05_3.
  - exact WS.
  - exact HS.
  - exact LBS.
  - exact SYE.
  - exact W2.
  - exact W0.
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
    rewrite EU in RA, PRES. rewrite (ret_pc_even 0x8a6d0) in Hc1' by lia.
    pose proof (dinvG_call RT Σ0 L flush inp rest0 lo r me AF CTX Σ Σ' c (ZA_HUFF_COSTG L X) X _ m m1 (fst (deflate_huff X flush)) _ DI0 eq_refl RA ZS' PRES
                  (blkW_out L rest0 lo r) (blkW_frame RT Σ0 L flush inp rest0 lo r me CTX) DR1 DOUT1 ltac:(apply box; exact ROOM)) as DI2.
    pose proof (KR Σ' F1 fc1 u0 u1 u2 y8 y9 b1 b2 b3 b4 b5 b6 b7 y19 y20 y22 y23 y24 y25 u3 u4 u5 u6 j0 j128 j136 j152 m1 DI2) as W.
    exact (cps_of_evtK RT AF Σ' PMc POST _ MST W T c1 Hc1' Hk).
Qed.

Lemma cut_rleG : forall Σ c X,
  P.Zp_defl_iface.din_tie inp X -> rle_safe X flush ->
  ds_w_size X = dl_ws L -> ds_hash_size X = dl_hs L -> ds_lit_bufsize X = dl_lb L -> ds_sym_end X = 3 * (dl_lb L - 1) -> ds_wrap X <> 2 -> ds_wrap X <> 0 ->
  cs_avail_in (ds_strm X) < 2^31 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (fst (deflate_rle X flush)))) <= length rest0)%nat -> c + ZA_RLE_COSTG L X <= B ->
  - 2 <= ds_wrap X <= 2 ->
  (forall Σ', DKRRG RT Σ0 L flush rest0 lo r me Σ' (c + ZA_RLE_COSTG L X) (CK' Σ') (fst (deflate_rle X flush)) (snd (deflate_rle X flush))) ->
  DKRLG RT Σ0 L flush rest0 lo r me Σ c (CK' Σ) X.
Proof.
  intros Σ c X TIE SAFE WS HS LBS SYE W2 W0 RAI RAO ROOM HC WRP KR. unfold DKRLG. intros F fc. intros until m. intros DI0. apply evt_done. unfold CK.
  intros T cfg Hc Hk.
  pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP].
  unfold ZA_DEFL_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  pose proof DI0 as (DR & DOUT & ROOMX & FR & ENV & PR & WM0 & ZS). pose proof ZS as (LVe & FRe & SPe & CRe).
  assert (EU : bv_unsigned fbw = bv_unsigned (r_sp r) + -336) by (apply unsigned_lit; lia).
  apply (HRLE Σ PMc (wz 0x8a710) fbw (r_gp r) (r_tp r) y5 y6 y7 y8 y9 (wz (dl_As L)) (wz flush) y12 y13 y14 y15 y16 y17
           (wz SHB) y19 y20 (wz (dl_As L + 76)) y22 y23 y24 y25 (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31 F fc m L X flush inp rest0 lo
           FDO MST eq_refl eq_refl TP).
  - exact DR.
  - exact (defl_dinG RT Σ0 L flush inp rest0 lo r me CTX m PR).
  - exact TIE.
  - exact DOUT.
  - rewrite EU. exact ENV.
  - rewrite EU. unfold ZA_RLE_STACK, RT_STACK. lia.
  - unfold ZA_RLE_COSTG in *. lia.
  - rewrite EU. unfold dlay_below in BEL |- *. lia.
  - exact IO.
  - rewrite LVe. exact INC.
  - rewrite LVe. exact OUC.
  - exact SAFE.
  - exact HFL05_3.
  - exact WS.
  - exact HS.
  - exact LBS.
  - exact SYE.
  - exact W2.
  - exact W0.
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
    rewrite EU in RA, PRES. rewrite (ret_pc_even 0x8a710) in Hc1' by lia.
    pose proof (dinvG_call RT Σ0 L flush inp rest0 lo r me AF CTX Σ Σ' c (ZA_RLE_COSTG L X) X _ m m1 (fst (deflate_rle X flush)) _ DI0 eq_refl RA ZS' PRES
                  (blkW_out L rest0 lo r) (blkW_frame RT Σ0 L flush inp rest0 lo r me CTX) DR1 DOUT1 ltac:(apply box; exact ROOM)) as DI2.
    pose proof (KR Σ' F1 fc1 u0 u1 u2 y8 y9 b1 b2 b3 b4 b5 b6 b7 y19 y20 y22 y23 y24 y25 u3 u4 u5 u6 j0 j128 j136 j152 m1 DI2) as W.
    exact (cps_of_evtK RT AF Σ' PMc POST _ MST W T c1 Hc1' Hk).
Qed.

Variables (R : deflate_state * Z).
Hypothesis EXIT : forall Σ c X rc, c <= B -> R = (X, rc) -> DKE RT Σ0 L rest0 lo r me Σ c (CK' Σ) (wz rc) X.
Hypothesis ROOMR : (length (cs_out_rev (ds_strm (fst R))) <= length rest0)%nat.

Lemma room_of_ole2 : forall X, ole R X -> Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat.
Proof. intros X OL. exact (room_of_ole' R rest0 X ROOMR OL). Qed.

Lemma asmg3_fin : forall Σ c X, c <= B -> fin_path flush R (dl_lb L) X -> DKF RT Σ0 L flush rest0 lo r me Σ c (CK' Σ) X.
Proof.
  intros Σ c X HC (OL & RW & W2 & E0 & E1 & TR).
  apply (defl_fin1G RT AF Σ0 L flush inp rest0 lo r me CTX Σ c (CK' Σ) X RW W2).
  - intros F4 WP. destruct (TR F4 WP) as (A1 & A2 & A3 & _). split; [exact A1|]. split; [exact A2| exact A3].
  - intros F4. exact (EXIT _ _ _ _ HC (E0 F4)).
  - intros F4 WN. exact (EXIT _ _ _ _ HC (E1 F4 WN)).
  - intros F4 WP. destruct (TR F4 WP) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & T1 & T0).
    apply (cut_fp2G' Σ c (put_adler X) A6); [rewrite put_adler_lbs; exact A4| rewrite put_adler_strm; exact A5| exact (unbox _ (room_of_ole2 _ A9))| exact HC|].
    intros Σ'. apply (defl_fin2G RT AF Σ0 L flush inp rest0 lo r me CTX Σ' c (CK' Σ') (flush_pending (put_adler X))); [lia| exact A8| |].
    + intros P0. exact (EXIT _ _ _ _ HC (T1 P0)).
    + intros PN. exact (EXIT _ _ _ _ HC (T0 PN)).
Qed.

Lemma asmg3_run : forall Σ c X, c <= B -> c + ZA_DEFL_COSTG L X <= B -> ds_sym_end X = 3 * (dl_lb L - 1) -> blocks_pathg3 inp flush R (dl_ws L) (dl_hs L) (dl_lb L) X -> blk_cond X flush = true ->
  forall y10, DKG RT Σ0 L flush rest0 lo r me 0x8a684 Σ c (CK' Σ) y10 X.
Proof.
  intros Σ c X HC0 HC SYE (OL & RAI & RLA & RST & PT & _) HCN y10.
  destruct (PT HCN) as (LV & SG & TIE & WS & HS & LBS & W1 & RAO & SAFEH & SAFER & SAFEF & SAFES & OL1 & RAO2 & ENM0 & ENM1 & EFS0 & EFS1 & KF & KBD).

  assert (LADDER : forall Σ' c', c' <= B ->
    DKSRG RT Σ0 L flush rest0 lo r me Σ' c' (CK' Σ') (fst (dblk3 X flush)) (snd (dblk3 X flush))).
  { intros Σ' c' HC'. apply (defl_run2G RT AF Σ0 L flush inp rest0 lo r me CTX Σ' c' (CK' Σ') _ _ RAO2).
    - intros Hb A0. apply (EXIT _ _ _ _ HC'). destruct Hb as [Hb|Hb]; rewrite Hb; unfold blk2G; cbn [block_state_eqb orb]; [exact (ENM0 Hb A0)| exact (EFS0 Hb A0)].
    - intros Hb AN. apply (EXIT _ _ _ _ HC'). destruct Hb as [Hb|Hb]; rewrite Hb; unfold blk2G; cbn [block_state_eqb orb]; [exact (ENM1 Hb AN)| exact (EFS1 Hb AN)].
    - intros Hb. rewrite Hb. unfold blk2G. cbn [block_state_eqb orb]. exact (asmg3_fin Σ' c' _ HC' (KF Hb)).
    - intros Hb. destruct (KBD Hb) as (F5 & FP & LB1 & OLF & RAOF & E0 & E1). split; [exact F5|].
      apply (cut_fp3G' Σ' c' _ FP LB1 RAO2 (unbox _ (room_of_ole2 _ OLF)) HC').
      intros Σ''. apply (defl_bdretG RT AF Σ0 L flush inp rest0 lo r me CTX Σ'' c' (CK' Σ'') _ RAOF).
      + intros A0. exact (EXIT _ _ _ _ HC' (E0 A0)).
      + intros AN. exact (asmg3_fin Σ'' c' _ HC' (E1 AN)). }
  apply (defl_run1G3 RT AF Σ0 L flush inp rest0 lo r me CTX Σ c (CK' Σ) X y10 ltac:(lia) SG).
  -
    intros L0. exfalso. lia.
  - intros _ S2. specialize (SAFEH S2).
    rewrite (P.Zgp_defl_path3.dblk3_huff X flush S2) in LADDER, OL1.
    apply (cut_huffG Σ c X TIE SAFEH WS HS LBS SYE ltac:(lia) ltac:(lia) (proj2 RAI) RAO (unbox _ (room_of_ole2 _ OL1)) ltac:(rewrite ZA_HUFF_COSTG_eq; exact HC) ltac:(lia)).
    intros Σ'. apply defl_huffretG. exact (LADDER Σ' (c + ZA_HUFF_COSTG L X) ltac:(rewrite ZA_HUFF_COSTG_eq; exact HC)).
  - intros _ S3. specialize (SAFER S3).
    rewrite (P.Zgp_defl_path3.dblk3_rle X flush S3) in LADDER, OL1.
    apply (cut_rleG Σ c X TIE SAFER WS HS LBS SYE ltac:(lia) ltac:(lia) (proj2 RAI) RAO (unbox _ (room_of_ole2 _ OL1)) ltac:(rewrite ZA_RLE_COSTG_eq; exact HC) ltac:(lia)).
    intros Σ'. apply defl_rleretG. exact (LADDER Σ' (c + ZA_RLE_COSTG L X) ltac:(rewrite ZA_RLE_COSTG_eq; exact HC)).
  - intros N2 N3 L13. specialize (SAFEF N2 N3 L13).
    rewrite (P.Zgp_defl_path3.dblk3_fast X flush N2 N3 L13) in LADDER, OL1.
    apply (cut_fastG' Σ c X TIE SAFEF WS HS LBS SYE ltac:(lia) ltac:(lia) (proj2 RAI) RAO (unbox _ (room_of_ole2 _ OL1)) ltac:(rewrite ZA_FAST_COSTG_eq; exact HC) ltac:(lia)).
    intros Σ'. exact (LADDER Σ' (c + ZA_FAST_COSTG L X) ltac:(rewrite ZA_FAST_COSTG_eq; exact HC)).
  - intros N2 N3 L4. specialize (SAFES N2 N3 L4).
    rewrite (P.Zgp_defl_path3.dblk3_slow X flush N2 N3 L4) in LADDER, OL1.
    apply (cut_slowG' Σ c X TIE SAFES WS HS LBS SYE ltac:(lia) ltac:(lia) (proj2 RAI) RAO (unbox _ (room_of_ole2 _ OL1)) HC ltac:(lia)).
    intros Σ'. exact (LADDER Σ' (c + ZA_SLOW_COSTG L X) HC).
Qed.

Lemma asmg3_blk98 : forall Σ c X, c <= B -> c + ZA_DEFL_COSTG L X <= B -> ds_sym_end X = 3 * (dl_lb L - 1) -> blocks_pathg3 inp flush R (dl_ws L) (dl_hs L) (dl_lb L) X -> cs_avail_in (ds_strm X) = 0 ->
  DK98 RT Σ0 L flush rest0 lo r me Σ c (CK' Σ) X.
Proof.
  intros Σ c X HC0 HC SYE BP A0 x10. pose proof BP as (OL & RAI & RLA & RST & PT & PF).
  assert (EC : blk_cond X flush = negb (ds_lookahead X =? 0) || (negb (flush =? Z_NO_FLUSH) && negb (ds_status X =? FINISH_STATE)))
    by (unfold blk_cond; rewrite A0; reflexivity).
  apply (defl_blk98G RT AF Σ0 L flush inp rest0 lo r me CTX Σ c (CK' Σ) X x10 A0 RLA RST).
  - intros C. apply (asmg3_run Σ c X HC0 HC SYE BP). rewrite EC. exact C.
  - intros C F0. destruct (PF ltac:(rewrite EC; exact C)) as (_ & _ & _ & E0 & _). apply (EXIT Σ c _ _ HC0). apply E0. lia.
  - intros C FN. apply (asmg3_fin Σ c _ HC0). apply PF. rewrite EC. exact C.
Qed.

Lemma asmg3_blk90 : forall Σ c X, c <= B -> c + ZA_DEFL_COSTG L X <= B -> ds_sym_end X = 3 * (dl_lb L - 1) -> blocks_pathg3 inp flush R (dl_ws L) (dl_hs L) (dl_lb L) X ->
  DK90 RT Σ0 L flush rest0 lo r me Σ c (CK' Σ) X.
Proof.
  intros Σ c X HC0 HC SYE BP x10. pose proof BP as (OL & RAI & _).
  apply (defl_blk90G RT Σ0 L flush inp rest0 lo r me CTX Σ c (CK' Σ) X x10 RAI).
  - intros AN. apply (asmg3_run Σ c X HC0 HC SYE BP). unfold blk_cond.
    replace (cs_avail_in (ds_strm X) =? 0) with false by (symmetry; apply Z.eqb_neq; exact AN). reflexivity.
  - intros A0. exact (asmg3_blk98 Σ c X HC0 HC SYE BP A0).
Qed.

Lemma asmg3_chain : forall Σ c X, c <= B -> c + ZA_DEFL_COSTG L X <= B -> ds_sym_end X = 3 * (dl_lb L - 1) -> ds_status X = 113 -> blocks_pathg3 inp flush R (dl_ws L) (dl_hs L) (dl_lb L) X ->
  DKC RT Σ0 L flush rest0 lo r me Σ c (CK' Σ) X.
Proof.
  intros Σ c X HC0 HC SYE ST BP. apply (defl_chainG RT AF Σ0 L flush inp rest0 lo r me CTX Σ c (CK' Σ) X ST). exact (asmg3_blk90 Σ c X HC0 HC SYE BP).
Qed.

Lemma asmg3_body : forall Σ c X, c <= B -> c + ZA_DEFL_COSTG L X <= B -> ds_sym_end X = 3 * (dl_lb L - 1) -> body_pathg3 inp flush R (dl_ws L) (dl_hs L) (dl_lb L) X ->
  DKB RT Σ0 L flush rest0 lo r me Σ c (CK' Σ) X.
Proof.
  intros Σ c X HC0 HC SYE (OL & HST & RAI & EERR & B98 & B90 & HDR).
  apply (defl_dispG RT AF Σ0 L flush inp rest0 lo r me CTX Σ c (CK' Σ) X HST RAI).
  - intros E42. pose proof (HDR E42) as HH. cbv zeta in HH.
    destruct HH as (W1 & WB & LV & SG & RSS & RP0 & RP6 & LBS & RAD & RAO & FPOK & ST5 & RP5 & OL5 & E5 & B5).
    apply (defl_hdrG RT AF Σ0 L flush inp rest0 lo r me CTX Σ c (CK' Σ) X W1 WB ltac:(lia) SG RSS RP0 RP6 LBS RAD).
    apply (cut_fpG' Σ c (zhdr_st X) FPOK); [rewrite (zhdr_lbsg X WB SG); exact LBS| rewrite (zhdr_avail_outg X WB SG); exact RAO
                                           | exact (unbox _ (room_of_ole2 _ OL5))| exact HC0|].
    intros Σ'. apply (defl_hdr_retG RT AF Σ0 L flush inp rest0 lo r me CTX Σ' c (CK' Σ') (flush_pending (zhdr_st X)) RP5 ltac:(lia)).
    + intros PN. exact (EXIT Σ' c _ _ HC0 (E5 PN)).
    + intros P0. apply (asmg3_chain Σ' c _ HC0); [rewrite costg_flush_pending, (costg_zhdr L X WB SG); exact HC
                 | rewrite sym_end_flush_pending, (sym_end_zhdrg X WB SG); exact SYE| exact ST5| exact (B5 P0)].
  - intros E113. exact (asmg3_chain Σ c _ HC0 HC SYE E113 (B90 E113)).
  - intros E666 A0. exact (asmg3_blk98 Σ c _ HC0 HC SYE (B98 E666 A0) A0).
  - intros E666 AN. exact (EXIT Σ c _ _ HC0 (EERR E666 AN)).
Qed.

Lemma asmg3_top : forall (d : deflate_state) (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  0 <= B -> ZA_DEFL_COSTG L d <= B -> ds_sym_end d = 3 * (dl_lb L - 1) ->
  P.Zgp_defl_path3.defl_pathg3 inp flush R (dl_ws L) (dl_hs L) (dl_lb L) d -> DREP haI asegs me L d -> dout asegs me L rest0 (ds_strm d) -> denvA RT Σ0 me L (bv_unsigned (r_sp r)) lo ->
  evt asegs (CK' Σ0) (MS (mkR (r_ra r) (r_sp r) (r_gp r) (r_tp r) t0 t1 t2 (r_s0 r) (r_s1 r) (wz (dl_S L)) (wz flush) a2 a3 a4 a5 a6 a7
                           (r_s2 r) (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) t3 t4 t5 t6)
                      F (wz ZA_DEFLATE) fc None me (seg_rom asegs)).
Proof.
  intros until fc. intros B0 BD SYE PATH DR DOUT ENV. cbv zeta in PATH. destruct PATH as (OL & HST & RAI & RNI & PERR & POK).
  assert (SYE1 : ds_sym_end (set_last_flush d flush) = 3 * (dl_lb L - 1)) by exact SYE.
  assert (SYE2 : ds_sym_end (flush_pending (set_last_flush d flush)) = 3 * (dl_lb L - 1)) by (rewrite sym_end_flush_pending; exact SYE).
  assert (HC1 : 0 + ZA_DEFL_COSTG L (set_last_flush d flush) <= B) by (rewrite costg_set_last_flush; lia).
  assert (HC2 : 0 + ZA_DEFL_COSTG L (flush_pending (set_last_flush d flush)) <= B) by (rewrite costg_flush_pending, costg_set_last_flush; lia).
  apply (defl_entryG RT AF Σ0 L flush inp rest0 lo r me CTX (CK' Σ0) d t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc DR DOUT (room_of_ole2 _ OL) ENV HST RAI RNI).
  - intros C. exact (EXIT Σ0 0 _ _ B0 (PERR C)).
  - intros NE. destruct (POK NE) as (RAO & RLF & RP & LBS & EBUF & PGO).
    apply (defl_pendG RT AF TRFB Σ0 L flush inp rest0 lo r me CTX Σ0 0 (CK' Σ0) d RAO RAI RLF RP LBS).
    + intros AN PN. exact (proj1 (proj1 (PGO AN) PN)).
    + intros A0. exact (EXIT Σ0 0 _ _ B0 (EBUF A0)).
    + intros AN P0 RK. exact (EXIT Σ0 0 _ _ B0 (proj1 (proj2 (PGO AN) P0) RK)).
    + intros AN P0 NRK. exact (asmg3_body Σ0 0 _ B0 HC1 SYE1 (proj2 (proj2 (PGO AN) P0) NRK)).
    +
      intros AN PN L0. destruct (proj1 (PGO AN) PN) as (FPOK & RST & OL2 & E2 & B2).
      pose proof (flush_pending_eq (set_last_flush d flush)) as EF. cbv zeta in EF. rewrite L0 in EF. cbn [Z.eqb] in EF.
      apply (asmg3_body Σ0 0 _ B0 HC2 SYE2). apply B2. rewrite EF, P.Zp_slow_model.tr_flush_bits_strm'. exact AN.
    + intros AN PN LP. destruct (proj1 (PGO AN) PN) as (FPOK & RST & OL2 & E2 & B2).
      apply (cut_mcpyG' Σ0 0 d _ _ eq_refl eq_refl LP FPOK LBS RAO (unbox _ (room_of_ole2 _ OL2))).
      * intros A2. exact (EXIT Σ0 0 _ _ B0 (E2 A2)).
      * intros A2. exact (asmg3_body Σ0 0 _ B0 HC2 SYE2 (B2 A2)).
Qed.
End ASMG3.

Section DEFLG3.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis TRFB : tr_flush_bits_stmtA RT.
Hypothesis MCPY : memcpy_icontract RT e_asan_memcpy.
Hypothesis HFP : flush_pending_cpsA RT.
Hypothesis HFAST : deflate_fast_cpsG RT.
Hypothesis HSLOW : deflate_slow_cpsG RT.
Hypothesis HHUFF : deflate_huff_cpsG RT.
Hypothesis HRLE : deflate_rle_cpsG RT.

Theorem deflate_in_proofG3 : deflate_in_cpsG3 RT.
Proof.
  unfold deflate_in_cpsG3.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L d flush inp rest0 lo.
  intros FDO MST -> -> TP DR DIN DOUT ENV DEPTH CRED BEL IO INC OUC HFL SYE RLA PATH ROOM.
  set (r := mkSR ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
  pose proof (denvA_geom RT AF Σ m L _ lo ENV) as (G_LOS & _).
  assert (RAI : 0 <= cs_avail_in (ds_strm d)) by (cbv zeta in PATH; destruct PATH as (_ & _ & RAI & _); lia).
  pose proof (dlayA_sizes haI L (st_lay _ _ _ _ _ _ (proj2 DR))) as DLSZ.
  pose proof (za_slow_costg_nonneg L (ds_lookahead d) (cs_avail_in (ds_strm d)) ltac:(lia) RLA RAI) as B0. fold (ZA_DEFL_COSTG L d) in B0.
  assert (CTX : defl_ctxG RT Σ L flush inp rest0 lo r m).
  { pose proof ENV as [HA MI ST LOW TOP AL SP0 LV FRM ZSH FRS LB].
    constructor; [exact DEPTH| exact AL| exact TOP| exact G_LOS| exact (st_lay _ _ _ _ _ _ (proj2 DR))| exact BEL| exact IO| exact DIN| exact LOW| exact SP0
                | exact LV| exact FRM| exact FRS| exact INC| exact OUC| exact HFL| lia| exact TP]. }
  revert PATH ROOM. generalize (deflate_core d flush). intros R PATH ROOM.
  intros T c Hc Hk.
  set (POST := dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (slow_W L rest0 lo (bv_unsigned sp)) (ZA_DEFL_COSTG L d) m
                  (fun v m' => v = wz (snd R mod 2^64) /\ DREP haI asegs m' L (fst R) /\ dout asegs m' L rest0 (ds_strm (fst R)))) in Hk.
  assert (EXIT : forall Σ' c' X rc, c' <= ZA_DEFL_COSTG L d -> R = (X, rc) -> DKE RT Σ L rest0 lo r m Σ' c' (CK RT PMc POST Σ') (wz rc) X).
  { intros Σ' c' X rc HC ER. unfold DKE. intros F0 fc0. intros until m'. intros DI SZ.
    eapply evt_mono; [exact (defl_epiG RT Σ L flush inp rest0 lo r m AF CTX Σ' c' X (wz rc) F0 fc0 y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 spc m' DI SZ)|].
    intros ms' RET. unfold CK. intros T' c2 Hc2 Hk2. apply Hk2. unfold POST, dpostA. exists Σ'.
    destruct RET as (v0 & v1 & v2 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & v3 & v4 & v5 & v6 & F' & fc' & m'' & -> & RA & PR & ZS & DR' & DIN' & DOUT').
    split.
    - eapply ASTA_conseq; [exact Hc2|]. intros ms <-. exists (wz rc), m''. split; [unfold ret_st; do 16 eexists; reflexivity|].
      split; [exact RA|]. split; [exact PR|]. subst R. cbn [fst snd]. split; [symmetry; apply Z_to_bv_mod64| split; [exact DR'| exact DOUT']].
    - unfold za_same in ZS |- *. destruct ZS as (Z1 & Z2 & Z3 & Z4). repeat split; try assumption. lia. }
  pose proof (asmg3_top RT AF TRFB MCPY HFP HFAST HSLOW HHUFF HRLE Σ PMc L flush inp rest0 lo r m FDO MST CTX (ZA_DEFL_COSTG L d) CRED POST R EXIT ROOM
                d t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc B0 ltac:(lia) SYE PATH DR DOUT ENV) as W.
  exact (cps_of_evtK RT AF Σ PMc POST _ MST W T c Hc Hk).
Qed.
End DEFLG3.
