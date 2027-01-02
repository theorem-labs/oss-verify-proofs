(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/D_defs.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 149 of its 163 lines of code are new or changed and 265 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/GzDAB/DAB_HrCut.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_slow_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_defl_iface Z_defl_path.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_defl_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env Z_trees_iface Z_defl_iface Z_defl_kitA Zg_defl_ifaceA Zg_defl_kitA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Zg_defl_blocksA Zg_deflA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAA Require Import DAA_Model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAB Require Import DAB_HfFe DAB_RlFe DAB_Iface DAB_Disp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RetF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section HRCUT.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis HHUFF : deflate_huff_cpsA RT.
Hypothesis HRLE : deflate_rle_cpsA RT.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis FDO : fdfs_only PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis CTX : defl_ctxG RT Σ0 L flush inp rest0 lo r me.
Variable B : Z.
Hypothesis CRB : B <= rt_credit RT Σ0.
Variable POST : config -> Prop.
Let DI := DINVA RT Σ0 L rest0 lo r me.
Local Notation fbw := (Z_to_bv 64 (bv_unsigned (r_sp r) + -256)).
Local Notation CK' := (CK RT PMc POST).

Lemma HFL05h : 0 <= flush <= 5.
Proof. pose proof CTX as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HFL _ _]. unfold Z_NO_FLUSH, Z_FINISH, Z_BLOCK in HFL. lia. Qed.

Lemma cut_huffG : forall Σ c X,
  P.Z_defl_iface.din_tie inp X -> huff_safe X flush -> huff_fe X flush -> hbs_ok (lz_fuel X) X flush -> ds_wrap X <> 0 ->
  ds_w_size X = 32768 -> ds_hash_size X = 32768 -> ds_lit_bufsize X = 16384 -> ds_sym_end X = 49149 ->
  0 <= ds_sym_next X -> 0 <= ds_match_available X ->
  0 <= cs_avail_in (ds_strm X) < 2^31 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (fst (deflate_huff X flush)))) <= length rest0)%nat -> c + ZA_HUFF_COSTG X flush <= B ->
  (forall Σ', DKSRG RT Σ0 L flush rest0 lo r me Σ'
                (c + Z.min (za_wpost X (fst (deflate_huff X flush)) (huff_forced X flush)) (ZA_HUFF_COSTG X flush))
                (CK' Σ') (fst (deflate_huff X flush)) (snd (deflate_huff X flush))) ->
  DKHUG RT Σ0 L flush rest0 lo r me Σ c (CK' Σ) X.
Proof.
  intros Σ c X TIE SAFE FE BS WRP WS HS LBS SYE SN0 MA0 RAI RAO ROOM HC KR. unfold DKHUG. intros F fc. intros until j128. intros m DI0. apply evt_done. unfold CK.
  intros T cfg Hc Hk.
  pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP].
  unfold ZA_DEFL_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  pose proof DI0 as (DR & DOUT & ROOMX & FR & ENV & PR & WM0 & ZS). pose proof ZS as (LVe & FRe & SPe & CRe).
  assert (EU : bv_unsigned fbw = bv_unsigned (r_sp r) + -256) by (apply unsigned_lit; lia).
  apply (HHUFF Σ PMc (wz 0xa05f4) fbw (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L + 40)) y9 (wz (dl_As L)) (wz flush) y12 y13 y14 y15 y16 y17
           y18 (wz (dl_As L)) (wz (dl_S L + 32)) (wz SHB) (wz (gsh (dl_S L + 32))) (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) y25 y26 y27 y28 y29 y30 y31 F fc m L X flush inp rest0 lo
           FDO MST eq_refl eq_refl TP).
  - exact DR.
  - exact (defl_dinG RT Σ0 L flush inp rest0 lo r me CTX m PR).
  - exact TIE.
  - exact DOUT.
  - rewrite EU. exact ENV.
  - rewrite EU. unfold ZA_HR_STACK, RT_STACK. lia.
  - unfold ZA_HUFF_COSTG in *. lia.
  - rewrite EU. unfold dlay_below in BEL |- *. lia.
  - eapply dio_sep_lower; [| exact IO]. rewrite EU; lia.
  - first [ (rewrite LVe; exact INC) | (eapply ino_same; [exact ZS| | exact INC]; rewrite EU; lia) ].
  - rewrite LVe. exact OUC.
  - exact SAFE.
  - exact FE.
  - exact BS.
  - exact HFL05h.
  - exact WRP.
  - exact WS.
  - exact HS.
  - exact LBS.
  - exact SYE.
  - exact SN0.
  - exact MA0.
  - exact RAI.
  - exact RAO.
  - exact ROOM.
  - exact (fc_ok fc).
  - exact Hc.
  - intros c1 (Σ' & Hc1 & ZS'). clear Hc.
    destruct (ASTA_unpack RT Σ' _ _ c1 Hc1) as (ms1 & (v & m1 & RST & RA & PRES & -> & DR1 & DOUT1) & Hc1'). clear Hc1.
    destruct RST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1 & ->).
    rewrite EU in RA, PRES. rewrite (ret_pc_even 0xa05f4) in Hc1' by lia.
    pose proof (dinvG_call RT Σ0 L flush inp rest0 lo r me AF CTX Σ Σ' c
                  (Z.min (za_wpost X (fst (deflate_huff X flush)) (huff_forced X flush)) (ZA_HUFF_COSTG X flush))
                  X _ m m1 (fst (deflate_huff X flush)) _ DI0 eq_refl RA ZS' PRES
                  (blkW_out L rest0 lo r) (blkW_frame RT Σ0 L flush inp rest0 lo r me CTX) DR1 DOUT1 ltac:(apply box; exact ROOM)) as DI2.
    pose proof (defl_huffretG RT Σ0 L flush rest0 lo r me Σ'
                  (c + Z.min (za_wpost X (fst (deflate_huff X flush)) (huff_forced X flush)) (ZA_HUFF_COSTG X flush)) (CK' Σ') _ _ (KR Σ')
                  F1 fc1 u0 u1 u2 y9 b1 b2 b3 b4 b5 b6 b7 y18 y25 y26 y27 u3 u4 u5 u6 j0 j128 m1 DI2) as W.
    exact (cps_of_evtK RT AF Σ' PMc POST _ MST W T c1 Hc1' Hk).
Qed.

Lemma cut_rleG : forall Σ c X,
  P.Z_defl_iface.din_tie inp X -> rle_safe X flush -> rle_fe X flush -> rbs_ok (lz_fuel X) X flush -> ds_wrap X <> 0 ->
  ds_w_size X = 32768 -> ds_hash_size X = 32768 -> ds_lit_bufsize X = 16384 -> ds_sym_end X = 49149 ->
  0 <= ds_sym_next X -> 0 <= ds_match_available X ->
  0 <= cs_avail_in (ds_strm X) < 2^31 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (fst (deflate_rle X flush)))) <= length rest0)%nat -> c + ZA_RLE_COSTG X flush <= B ->
  (forall Σ', DKSRG RT Σ0 L flush rest0 lo r me Σ'
                (c + Z.min (za_wpost X (fst (deflate_rle X flush)) (rle_forced X flush)) (ZA_RLE_COSTG X flush))
                (CK' Σ') (fst (deflate_rle X flush)) (snd (deflate_rle X flush))) ->
  DKRLG RT Σ0 L flush rest0 lo r me Σ c (CK' Σ) X.
Proof.
  intros Σ c X TIE SAFE FE BS WRP WS HS LBS SYE SN0 MA0 RAI RAO ROOM HC KR. unfold DKRLG. intros F fc. intros until j128. intros m DI0. apply evt_done. unfold CK.
  intros T cfg Hc Hk.
  pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP].
  unfold ZA_DEFL_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  pose proof DI0 as (DR & DOUT & ROOMX & FR & ENV & PR & WM0 & ZS). pose proof ZS as (LVe & FRe & SPe & CRe).
  assert (EU : bv_unsigned fbw = bv_unsigned (r_sp r) + -256) by (apply unsigned_lit; lia).
  apply (HRLE Σ PMc (wz 0xa0628) fbw (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L + 40)) y9 (wz (dl_As L)) (wz flush) y12 y13 y14 y15 y16 y17
           y18 (wz (dl_As L)) (wz (dl_S L + 32)) (wz SHB) (wz (gsh (dl_S L + 32))) (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) y25 y26 y27 y28 y29 y30 y31 F fc m L X flush inp rest0 lo
           FDO MST eq_refl eq_refl TP).
  - exact DR.
  - exact (defl_dinG RT Σ0 L flush inp rest0 lo r me CTX m PR).
  - exact TIE.
  - exact DOUT.
  - rewrite EU. exact ENV.
  - rewrite EU. unfold ZA_HR_STACK, RT_STACK. lia.
  - unfold ZA_RLE_COSTG in *. lia.
  - rewrite EU. unfold dlay_below in BEL |- *. lia.
  - eapply dio_sep_lower; [| exact IO]. rewrite EU; lia.
  - first [ (rewrite LVe; exact INC) | (eapply ino_same; [exact ZS| | exact INC]; rewrite EU; lia) ].
  - rewrite LVe. exact OUC.
  - exact SAFE.
  - exact FE.
  - exact BS.
  - exact HFL05h.
  - exact WRP.
  - exact WS.
  - exact HS.
  - exact LBS.
  - exact SYE.
  - exact SN0.
  - exact MA0.
  - exact RAI.
  - exact RAO.
  - exact ROOM.
  - exact (fc_ok fc).
  - exact Hc.
  - intros c1 (Σ' & Hc1 & ZS'). clear Hc.
    destruct (ASTA_unpack RT Σ' _ _ c1 Hc1) as (ms1 & (v & m1 & RST & RA & PRES & -> & DR1 & DOUT1) & Hc1'). clear Hc1.
    destruct RST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1 & ->).
    rewrite EU in RA, PRES. rewrite (ret_pc_even 0xa0628) in Hc1' by lia.
    pose proof (dinvG_call RT Σ0 L flush inp rest0 lo r me AF CTX Σ Σ' c
                  (Z.min (za_wpost X (fst (deflate_rle X flush)) (rle_forced X flush)) (ZA_RLE_COSTG X flush))
                  X _ m m1 (fst (deflate_rle X flush)) _ DI0 eq_refl RA ZS' PRES
                  (blkW_out L rest0 lo r) (blkW_frame RT Σ0 L flush inp rest0 lo r me CTX) DR1 DOUT1 ltac:(apply box; exact ROOM)) as DI2.
    pose proof (defl_rleretG RT Σ0 L flush rest0 lo r me Σ'
                  (c + Z.min (za_wpost X (fst (deflate_rle X flush)) (rle_forced X flush)) (ZA_RLE_COSTG X flush)) (CK' Σ') _ _ (KR Σ')
                  F1 fc1 u0 u1 u2 y9 b1 b2 b3 b4 b5 b6 b7 y18 y25 y26 y27 u3 u4 u5 u6 j0 j128 m1 DI2) as W.
    exact (cps_of_evtK RT AF Σ' PMc POST _ MST W T c1 Hc1' Hk).
Qed.
End HRCUT.
