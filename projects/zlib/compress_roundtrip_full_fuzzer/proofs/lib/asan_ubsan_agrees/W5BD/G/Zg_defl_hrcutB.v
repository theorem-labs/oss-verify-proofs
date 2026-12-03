(* W5BD clone (                         ,                       ): W5BR/G/Zg_defl_hrcutB.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/BOBB/Zg_defl_hrcutB.v md5                                  *)
(*              (       , RT-both carry share): W5B/BOBB/Zg_defl_hrcutB.v from live:BOBB/Zg_defl_hrcutB.v, source md5                                  *)
(** * B.Zg_defl_hrcutB: deflate()'s calls of deflate_huff and deflate_rle on the both image, cut at their statements
    (gzio B2, target (i);             )

    The B twin of GzDAA.DAA_HrCut.  [cut_huffGB] / [cut_rleGB]: from [Zg_defl_disp4B.DKHUGB] / [DKRLGB] (the calls from
            /        ) through port-design-2's [W5BR.G.DAB_Iface.deflate_huff_cpsB] / [deflate_rle_cpsB] to the common
    return site         ([W5BR.G.Zg_defl_blocksA.DKSRG]).  The twins of [W5BR.G.Zg_defl2A.cut_fastG] (the W credit, here in
    GzDAB.DAB_Cost's names) and [W5BR.G.Zg_deflA.cut_stoG] (a return through a `j`). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import Z_kit Z_dview Z_drep Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Z_defl_iface Z_defl_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel DeflateSafe.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import Z_defl_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_blocksA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_deflA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_disp4B.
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

Section HRCUTB.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis HHUFF : deflate_huff_cpsB RT.
Hypothesis HRLE : deflate_rle_cpsB RT.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis FDO : vmgrow_stable PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis CTX : defl_ctxG RT Σ0 L wsG hsG lbG flush inp rest0 lo r me.
Variable B : Z.
Hypothesis CRB : B <= rt_credit RT Σ0.
Variable POST : config -> Prop.
Let DI := DINVA RT Σ0 L wsG hsG lbG rest0 lo r me.
Local Notation fbw := (Z_to_bv 64 (bv_unsigned (r_sp r) + -256)).
Local Notation CK' := (CK RT PMc POST).

Lemma HFL05hB : 0 <= flush <= 5.
Proof. pose proof CTX as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HFL _ _]. unfold Z_NO_FLUSH, Z_FINISH, Z_BLOCK in HFL. lia. Qed.

Lemma cut_huffGB : forall Σ c X,
  din_tie inp X -> huff_safe X flush -> hbs_ok (lz_fuel X) X flush -> huff_fe X flush ->
  ds_w_size X = wsG -> ds_hash_size X = hsG -> ds_lit_bufsize X = lbG -> ds_sym_end X = (lbG - 1) * 3 ->
  0 <= ds_sym_next X -> 0 <= ds_match_available X ->
  0 <= cs_avail_in (ds_strm X) < 2^31 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (fst (deflate_huff X flush)))) <= length rest0)%nat -> c + ZB_HUFF_COSTG X flush <= B ->
  - 2 <= ds_wrap X <= 2 ->  (* [14] mmap-port 1.4 DEV: wrap's range, for deflate_huff_cpsB's last premise (as unit-d's ASan DAA_HrCut        ) *)
  (forall Σ', DKSRG RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ'
                (c + Z.min (zb_wpost X (fst (deflate_huff X flush)) (zb_huff_forced X flush)) (ZB_HUFF_COSTG X flush))
                (CK' Σ') (fst (deflate_huff X flush)) (snd (deflate_huff X flush))) ->
  DKHUGB RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c (CK' Σ) X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c X TIE SAFE HBS HFE WS HS LBS SYE SN0 MA0 RAI RAO ROOM HC WRP KR. unfold DKHUGB. intros F fc. intros until j128. intros m DI0. apply evt_done. unfold CK.
  intros T cfg Hc Hk.
  pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP].
  unfold ZA_DEFL_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  pose proof DI0 as (DR & DOUT & ROOMX & FR & ENV & PR & WM0 & ZS). pose proof ZS as (LVe & FRe & SPe & CRe).
  assert (EU : bv_unsigned fbw = bv_unsigned (r_sp r) + -256) by (apply unsigned_lit; lia).
  apply (HHUFF Σ PMc (wz 0x8cacc) fbw (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L + 40)) y9 (wz (dl_As L)) (wz flush) y12 y13 y14 y15 y16 y17
           y18 (wz (dl_As L)) (wz (dl_S L + 32)) (wz SHB) (wz (gsh (dl_S L + 32))) (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) y25 y26 y27 y28 y29 y30 y31 F fc m L wsG hsG lbG X flush inp rest0 lo
           FDO MST eq_refl eq_refl TP).
  - exact DR.
  - exact (defl_dinG RT Σ0 L flush inp rest0 lo r me CTX m PR).
  - exact TIE.
  - exact DOUT.
  - rewrite EU. exact ENV.
  - rewrite EU. unfold ZB_HR_STACK, RT_STACK. lia.
  - lia.
  - rewrite EU. unfold dlay_belowAG in BEL |- *. lia.
  - eapply dio_sepAG_lower; [| exact IO]. first [rewrite EU; lia| rewrite EU'; lia| lia].
  - eapply ino_same; [exact ZS| | exact INC]. first [rewrite EU; lia| rewrite EU'; lia| lia].
  - rewrite LVe. exact OUC.
  - exact SAFE.
  - exact HBS.
  - exact HFE.
  - exact HFL05hB.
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
    destruct (ASTA_unpack RT Σ' _ _ c1 Hc1) as (ms1 & (v & m1 & RST & RA & PRES & -> & DR1 & DOUT1) & Hc1'). clear Hc1.
    destruct RST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1 & ->).
    rewrite EU in RA, PRES. rewrite (ret_pc_even 0x8cacc) in Hc1' by lia.
    pose proof (dinvG_call RT Σ0 L flush inp rest0 lo r me AF CTX Σ Σ' c
                  (Z.min (zb_wpost X (fst (deflate_huff X flush)) (zb_huff_forced X flush)) (ZB_HUFF_COSTG X flush))
                  X _ m m1 (fst (deflate_huff X flush)) _ DI0 eq_refl RA ZS' PRES
                  (blkW_out L rest0 lo r) (blkW_frame RT Σ0 L flush inp rest0 lo r me CTX) DR1 DOUT1 ltac:(apply box; exact ROOM)) as DI2.
    pose proof (defl_huffretGB RT Σ0 L flush rest0 lo r me Σ'
                  (c + Z.min (zb_wpost X (fst (deflate_huff X flush)) (zb_huff_forced X flush)) (ZB_HUFF_COSTG X flush)) (CK' Σ') _ _ (KR Σ')
                  F1 fc1 u0 u1 u2 y9 b1 b2 b3 b4 b5 b6 b7 y18 y25 y26 y27 u3 u4 u5 u6 j0 j128 m1 DI2) as W.
    exact (cps_of_evtK RT AF Σ' PMc POST _ MST W T c1 Hc1' Hk).
Qed.

Lemma cut_rleGB : forall Σ c X,
  din_tie inp X -> rle_safe X flush -> rbs_ok (lz_fuel X) X flush -> rle_fe X flush ->
  ds_w_size X = wsG -> ds_hash_size X = hsG -> ds_lit_bufsize X = lbG -> ds_sym_end X = (lbG - 1) * 3 ->
  0 <= ds_sym_next X -> 0 <= ds_match_available X ->
  0 <= cs_avail_in (ds_strm X) < 2^31 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (fst (deflate_rle X flush)))) <= length rest0)%nat -> c + ZB_RLE_COSTG X flush <= B ->
  - 2 <= ds_wrap X <= 2 ->  (* [14] mmap-port 1.4 DEV: wrap's range, for deflate_rle_cpsB's last premise (as unit-d's ASan DAA_HrCut        ) *)
  (forall Σ', DKSRG RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ'
                (c + Z.min (zb_wpost X (fst (deflate_rle X flush)) (zb_rle_forced X flush)) (ZB_RLE_COSTG X flush))
                (CK' Σ') (fst (deflate_rle X flush)) (snd (deflate_rle X flush))) ->
  DKRLGB RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c (CK' Σ) X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c X TIE SAFE RBS RFE WS HS LBS SYE SN0 MA0 RAI RAO ROOM HC WRP KR. unfold DKRLGB. intros F fc. intros until j128. intros m DI0. apply evt_done. unfold CK.
  intros T cfg Hc Hk.
  pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP].
  unfold ZA_DEFL_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  pose proof DI0 as (DR & DOUT & ROOMX & FR & ENV & PR & WM0 & ZS). pose proof ZS as (LVe & FRe & SPe & CRe).
  assert (EU : bv_unsigned fbw = bv_unsigned (r_sp r) + -256) by (apply unsigned_lit; lia).
  apply (HRLE Σ PMc (wz 0x8cb00) fbw (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L + 40)) y9 (wz (dl_As L)) (wz flush) y12 y13 y14 y15 y16 y17
           y18 (wz (dl_As L)) (wz (dl_S L + 32)) (wz SHB) (wz (gsh (dl_S L + 32))) (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) y25 y26 y27 y28 y29 y30 y31 F fc m L wsG hsG lbG X flush inp rest0 lo
           FDO MST eq_refl eq_refl TP).
  - exact DR.
  - exact (defl_dinG RT Σ0 L flush inp rest0 lo r me CTX m PR).
  - exact TIE.
  - exact DOUT.
  - rewrite EU. exact ENV.
  - rewrite EU. unfold ZB_HR_STACK, RT_STACK. lia.
  - lia.
  - rewrite EU. unfold dlay_belowAG in BEL |- *. lia.
  - eapply dio_sepAG_lower; [| exact IO]. first [rewrite EU; lia| rewrite EU'; lia| lia].
  - eapply ino_same; [exact ZS| | exact INC]. first [rewrite EU; lia| rewrite EU'; lia| lia].
  - rewrite LVe. exact OUC.
  - exact SAFE.
  - exact RBS.
  - exact RFE.
  - exact HFL05hB.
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
    destruct (ASTA_unpack RT Σ' _ _ c1 Hc1) as (ms1 & (v & m1 & RST & RA & PRES & -> & DR1 & DOUT1) & Hc1'). clear Hc1.
    destruct RST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1 & ->).
    rewrite EU in RA, PRES. rewrite (ret_pc_even 0x8cb00) in Hc1' by lia.
    pose proof (dinvG_call RT Σ0 L flush inp rest0 lo r me AF CTX Σ Σ' c
                  (Z.min (zb_wpost X (fst (deflate_rle X flush)) (zb_rle_forced X flush)) (ZB_RLE_COSTG X flush))
                  X _ m m1 (fst (deflate_rle X flush)) _ DI0 eq_refl RA ZS' PRES
                  (blkW_out L rest0 lo r) (blkW_frame RT Σ0 L flush inp rest0 lo r me CTX) DR1 DOUT1 ltac:(apply box; exact ROOM)) as DI2.
    pose proof (defl_rleretGB RT Σ0 L flush rest0 lo r me Σ'
                  (c + Z.min (zb_wpost X (fst (deflate_rle X flush)) (zb_rle_forced X flush)) (ZB_RLE_COSTG X flush)) (CK' Σ') _ _ (KR Σ')
                  F1 fc1 u0 u1 u2 y9 b1 b2 b3 b4 b5 b6 b7 y18 y25 y26 y27 u3 u4 u5 u6 j0 j128 m1 DI2) as W.
    exact (cps_of_evtK RT AF Σ' PMc POST _ MST W T c1 Hc1' Hk).
Qed.
End HRCUTB.
