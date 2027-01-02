(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_inflate_mem.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim Stdio ZHarness.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import F_fwritex Z_ikit Z_infl_defs Z_infl_defs2 Z_updwin Zlib_iface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg ZIface InflateState.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.MallocP Require Import RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Z_inflate_mem () := "I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes6option00I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P6Z_irep4ilay00I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState=inflate_state00I47Corelib7Numbers7BinNums1Z00I47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z5ZProg3blkC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState=is_window_blkK47Corelib4Init9Datatypes6option02I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P6Z_irep3IST00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P8Z_updwin7il_setwC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P6Z_irep3isAC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P6Z_irep3isTC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P6Z_irep5ilensC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P6Z_irep5iworkC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P6Z_irep6icodesC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P6Z_irep4iwinC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P6Z_irep5iarrsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P6Z_irep7ilay_okK99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P6Z_irep3IST01C47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Image5psegsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P6Z_irep5il_AsK47Corelib4Init9Datatypes4list02I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell00K99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell01C45stdpp9bitvector;definitions7Z_to_bvC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P6Z_irep4il_SK99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell02C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7is_modeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7is_lastC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7is_wrapK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState;is_havedictC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState8is_flagsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7is_dmaxK47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState8is_checkC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState8is_totalC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7is_headC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState8is_wbitsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState8is_wsizeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState8is_whaveC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState8is_wnextC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P6Z_irep8win_addrC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7is_holdC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7is_bitsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState9is_lengthC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState9is_offsetC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState8is_extraC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P6Z_irep7cp_addrC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState:is_lencodeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState;is_distcodeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState:is_lenbitsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState;is_distbitsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState8is_ncodeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7is_nlenC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState8is_ndistC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7is_haveC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3mulC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7is_nextK47Corelib4Init9Datatypes4list01C47Corelib4Init5Logic6eq_indC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Arr5u8arrC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P6Z_irep5il_AwC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P7Z_dview3av8C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState9is_windowI47Corelib4Init5Logic4True00K47Corelib4Init5Logic4True01I47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P6Z_drep6blk_okC47Corelib4Init5Logic3notC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P6Z_drep5apartK47Corelib4Init5Logic3and01C47Corelib4Init5Logic9False_ind".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma izs_of_pub : forall m L c z (p1 p2 : list byte),
  rw_cells psegs m (il_S L) (zs_pub (il_NI L + ic_next_in c) (ic_avail_in c) (ic_total_in c) (il_NO L + ic_next_out c) (ic_avail_out c) (ic_total_out c) p1 p2) ->
  izq m L z -> zs_msg z = ic_msg c -> zs_adler z = ic_adler c -> izs m L c.
Proof.
  intros m L c z p1 p2 PUB (dt & p3 & resv & PRIV) E1 E2. exists p1, p2, dt, p3, resv.
  unfold izs_call_cells. apply (proj2 (rw_cells_app psegs m _ _ _)). split.
  - exact PUB.
  - rewrite <- E1, <- E2. exact PRIV.
Qed.

Lemma izs_to_pub : forall m L c, izs m L c ->
  (exists p1 p2, rw_cells psegs m (il_S L) (zs_pub (il_NI L + ic_next_in c) (ic_avail_in c) (ic_total_in c) (il_NO L + ic_next_out c) (ic_avail_out c) (ic_total_out c) p1 p2))
  /\ izq m L (zstrm_of_icall c).
Proof.
  intros m L c (p1 & p2 & dt & p3 & resv & H). unfold izs_call_cells in H. apply (proj1 (rw_cells_app psegs m _ _ _)) in H. destruct H as [H1 H2].
  split; [exists p1, p2; exact H1|]. exists dt, p3, resv. exact H2.
Qed.

Lemma IST_setw : forall m L s A, is_window_blk s = None -> IST m L s -> IST m (il_setw L A) s.
Proof.
  ltac2:(KReplay.run1 (kr_t_Z_inflate_mem ()) [] "p%1p%2p'2g0000S10g000SS11g0011S12Q12Q12Q12Q12Q12g001VS13O1O1S14O1S15O1O1O1S16O1S17O1g002;S18Q10Q11Q15O1O1O1pB1000g002]g0043g005Xg0066S19Q18g006PS1:O1g007bS1;f1O1g009ES1<Q1:O1O3g009gS1=f4f3f2O3Q1=f5f4f3Q1=f6g00;<S1>f5f3O2f4O3f0g00<US1?f=f<f;O3g00=hf>f=f<O3g00?;f?f>f=O3g00@Pf@f?f>O3g00AefAf@f?O3g00C;S1@fBfAf@O3g00DOfAO1g00EdS1AfCfBO2g00G;fEQ1>fDfBO2S1BfCg00HPS1CQ18Q1:O1Q1<Q1:O1Q18Q1:O1g00HnS1Dg00JFS1EfFg00K\S1FQ1>fEfCO2S1GO1S1Hg00M1S1Ig00MQS1Jg00NhS1Kg00P?S1LQ17g00PeS1MQ1GO1O2O1Q1IQ1Jg00R9S1NQ1LQ17g00SPS1OfDO1O2O1S1PQ1IQ1JQ1NQ1LQ17g00TmS1QfDO1O2O1S1RQ1IQ1JQ1NQ1LQ17g00VJS1SfDO1O2O1S1TQ1IQ1JQ1NQ1LQ17g00WgS1Ug00XES1VQ12Q13O1O1S1WO1O2O1S1XQ1IQ1JQ1NQ1LQ17g00XjS1YfDO1O2O1S1ZQ1IQ1JQ1NQ1LQ17g00ZKS1[fDO1O2O1S1\Q1IQ1JQ1NQ1LQ17g00[iS1]fDO1O2O1S1^Q1IQ1JQ1NQ1LQ17g00]FO2O1S1_Q1IQ1JQ1KQ1LQ17g00]dS1`fDO1O2O1S1aQ1IQ1JQ1KQ1LQ17g00_BS1bfDO1O2O1S1cQ1IQ1JQ1KQ1LQ17g00``S1dfDO1O2O1S1eQ1IQ1JQ1NQ1LQ17Q1UQ1VQ1VQ1VQ13O1O1S1fO1O1O2O1S1gQ1IQ1JQ1NQ1LQ17g00b=S1hfDO1O2O1S1iQ1IQ1JQ1NQ1LQ17g00c[S1jfDO1O2O1S1kQ1IQ1JQ1NQ1LQ17g00e9S1lfDO1O2O1S1mQ1IQ1JQ1NQ1LQ17g00fWS1nfDO1O2O1S1oQ1IQ1JQ1_Q1IQ1JQ1KQ1LQ17g00h5S1pQ1Gf0O2O2O1Q1IQ1JQ1KQ1LQ17g00iMS1qfDO1O2O1S1rQ1IQ1JQ1NQ1LQ17g00jjS1sfDO1O2O1S1tQ1IQ1JQ1NQ1LQ17g00lGS1ufDO1O2O1S1vQ1IQ1JQ1NQ1LQ17g00mfS1wfDO1O2O1S1xQ1IQ1JQ1NQ1LQ17g00oES1yfDO1O2O1S1zQ1IQ1JQ1KQ1LQ17g010cS1{Q1Gg012:S1|fDO1O2O2O1Q1IQ1JQ1KQ1LQ17Q1{Q1Gg013ZS1}fDO1O2O2O1Q1IQ1JQ1NQ1LQ17g015;S1~fDO1O2O1S20Q1IQ1JQ1NQ1LQ17g016[S21fDO1O2O1S22Q1IQ1JQ1NQ1LQ17g018<S23fDO1O2O1S24Q1IQ1JQ1NQ1LQ17g019ZS25fDO1O2O1S26Q1IQ1JQ1NQ1LQ17g01;7S27fDO1O2O1S28Q1IQ1JQ1NQ1LQ17g01<US29fDO1O2O1S2:Q1IQ1JQ1KQ1LQ17g01>2S2;Q2;Q1HQ1UQ12Q12Q12Q1VQ12Q1VQ1VQ12Q1WO1O1O1O1O1O1O1O1O1S2<O2g01>OS2=Q1UQ14O1S2>g01>lS2?fDO1O2S2@O2O2O1g01@IS2AQ1JO1O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O4i201opB0120g01@iQ18Q1:O1Q1;fCO1Q18Q1:O1Q1DQ1EfFQ1FfEO1Q1IQ1JQ1KQ1LQ17Q1MfEO1O2O1Q1IQ1JQ1PQ1IQ1JQ1RQ1IQ1JQ1TQ1IQ1JQ1XQ1IQ1JQ1ZQ1IQ1JQ1\Q1IQ1JQ1^Q1IQ1JQ1_Q1IQ1JQ1aQ1IQ1JQ1cQ1IQ1JQ1eQ1IQ1JQ1gQ1IQ1JQ1iQ1IQ1JQ1kQ1IQ1JQ1mQ1IQ1JQ1oQ1IQ1JQ1_Q1IQ1JQ1KQ1LQ17Q1pfEf0O2O2O1Q1IQ1JQ1rQ1IQ1JQ1tQ1IQ1JQ1vQ1IQ1JQ1xQ1IQ1JQ1zQ1IQ1JQ1KQ1LQ17Q1{fEQ1|fDO1O2O2O1Q1IQ1JQ1KQ1LQ17Q1{fEQ1}fDO1O2O2O1Q1IQ1JQ20Q1IQ1JQ22Q1IQ1JQ24Q1IQ1JQ26Q1IQ1JQ28Q1IQ1JQ2:Q1IQ1JQ1KQ1LQ17Q2;Q2;Q1FfEO1Q2<O2Q2@O2O2O1Q2AQ1JO1O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O4pB0120f7Q1<Q1:O1fAO6Q1DQ1EfEQ1FfDO1Q1IQ1JQ1KQ1LQ17Q1MfDO1O2O1Q1IQ1JQ1NQ1LQ17Q1OfCO1O2O1Q1IQ1JQ1NQ1LQ17Q1QfCO1O2O1Q1IQ1JQ1NQ1LQ17Q1SfCO1O2O1Q1IQ1JQ1XQ1IQ1JQ1NQ1LQ17Q1YfCO1O2O1Q1IQ1JQ1NQ1LQ17Q1[fCO1O2O1Q1IQ1JQ1NQ1LQ17Q1]fCO1O2O1Q1IQ1JQ1_Q1IQ1JQ1KQ1LQ17Q1`fCO1O2O1Q1IQ1JQ1KQ1LQ17Q1bfCO1O2O1Q1IQ1JQ1KQ1LQ17Q1dfCO1O2O1Q1IQ1JQ1gQ1IQ1JQ1NQ1LQ17Q1hfCO1O2O1Q1IQ1JQ1NQ1LQ17Q1jfCO1O2O1Q1IQ1JQ1NQ1LQ17Q1lfCO1O2O1Q1IQ1JQ1NQ1LQ17Q1nfCO1O2O1Q1IQ1JQ1_Q1IQ1JQ1KQ1LQ17Q1pfDQ1<Q1:O1O2O2O1Q1IQ1JQ1KQ1LQ17Q1qfCO1O2O1Q1IQ1JQ1NQ1LQ17Q1sfCO1O2O1Q1IQ1JQ1NQ1LQ17Q1ufCO1O2O1Q1IQ1JQ1NQ1LQ17Q1wfCO1O2O1Q1IQ1JQ1NQ1LQ17Q1yfCO1O2O1Q1IQ1JQ1KQ1LQ17Q1{fDQ1|fCO1O2O2O1Q1IQ1JQ1KQ1LQ17Q1{fDQ1}fCO1O2O2O1Q1IQ1JQ1NQ1LQ17Q1~fCO1O2O1Q1IQ1JQ1NQ1LQ17Q21fCO1O2O1Q1IQ1JQ1NQ1LQ17Q23fCO1O2O1Q1IQ1JQ1NQ1LQ17Q25fCO1O2O1Q1IQ1JQ1NQ1LQ17Q27fCO1O2O1Q1IQ1JQ1NQ1LQ17Q29fCO1O2O1Q1IQ1JQ1KQ1LQ17Q2;Q2;Q1FfDO1Q2<O2Q2=Q2>Q2?fCO1O2O2O2O1Q2AQ1JO1O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O4f0i212GApB2121Q1;fCO1fAO6Q1?fEQ1BfCO3ef6f5f4f3Q1CQ18Q1:O1Q1<Q1:O1Q18Q1:O1Q18Q1:p-0f0g01AEQ1EfGg01BYS2BQ1>fFfDO2S2CO1S2Dg01Cng01EBfEO1Q1UQ12Q12Q12Q12Q12Q12Q12Q12Q12Q16O1O1O1O1O1O1O1O1O1O1S2EO2O4g01Fai221xi231bn10112200021012300pB0120g01G=Q1;fCO1fAO6Q1@fEQ1BfCO3ef1g01GYS2Fg01H4S2GQ1FfDO1Q1UQ12Q12Q12Q1VQ12Q12Q12Q12Q12Q12Q1fO1O1O1O1O1O1O1O1O1O1O1S2HO2g01IJS2IQ19Q18Q1:O1Q1;fCO1Q1<Q1:O1O3O1Q2FQ2GQ2BfEO1Q2EO2g01IcS2JQ1FfEO1Q2HQ2BfEO1Q2EO4O2pB1000Q2FQ2GQ1HQ2HO2Q2IQ19Q18Q1:O1Q1;fDO1Q1<Q1:O1O3O1Q2FQ2GQ2DQ2EO2Q2JQ1FQ2CO1Q2HQ2DQ2EO4O2pB1000O2f0Q2GQ1FfFO1Q2HO2Q2IQ19Q18Q1:O1Q1;fFO1Q1<Q1:O1O3O1Q2FQ2GQ2BfHO1Q2EO2Q2JQ1FfHO1Q2HQ2BfHO1Q2EO4O2pB1000g01K8Q2GQ1FQ1>fHfFO2O1Q2HO2Q2IQ19Q18Q1:O1Q1;fGO1Q1<Q1:O1O3O1S2KQ2FQ2GQ2BQ1>fIfGO2S2LO1S2MQ2EO2Q2JQ1FQ2LO1Q2HQ2MQ2EO4O2S2NpB1000f1Q2Kg01KSQ2Nf0fFO1O2i242NEpB0124O4i252_HpB0125i262L1pB0126f1f0O2n2011000010121000000Q1AQ1BfCO2eO;i273LAYpB0127i284ARRSpB0128i294GwinpB0129i2:2GcpB012:i2;2GwpB012;i2<2GlpB012<i2=2GTpB012=pB0121f7f6f5f4f3f2f1f0O8i2>5ist_Ai2?5ist_Ti2@8ist_lensi2A8ist_worki2B9ist_codesi2C7ist_wini2D8ist_arrsi2E7ist_layn3000100000018112>12?12@12A12B12C12D12Ei2F1HpB012Fi2G2HBpB012Gi2H1ApB012Hi2I1spB012Ii2J1LpB012Ji2K1mpB012Ko").
Qed.
Lemma izs_setw : forall m L c A, izs m L c -> izs m (il_setw L A) c.
Proof. intros m L c A H. exact H. Qed.

Lemma agree_iv : forall LBx SP m1 m2 lo hi, rheap_pres LBx SP m1 m2 -> 0 <= lo -> hi <= 2^64 ->
  (forall a, lo <= a < hi -> rclient_addr LBx SP a) -> Z_dview.agree_on lo hi m1 m2.
Proof. intros LBx SP m1 m2 lo hi H Hlo Hhi HC a Ha. apply H; [lia| apply HC; exact Ha]. Qed.

Lemma in_block_iv : forall LBx (b : block) a, In b LBx -> blk_addr b <= a < blk_addr b + blk_size b -> in_block LBx a.
Proof. intros LBx b a Hb Ha. exists b. split; assumption. Qed.

Lemma imem_heap_pres : forall (X : ictx) s c r put LBx SPx m1 m2 (bs bc bu : block),
  rheap_pres LBx SPx m1 m2 ->
  SPx <= bv_unsigned (ix_sp X) + -224 -> bv_unsigned (ix_sp X) <= il_S (ix_L X) -> il_S (ix_L X) + 112 < 2^63 -> 0 <= SPx ->
  In bs LBx -> blk_addr bs = il_As (ix_L X) -> blk_size bs = 7176 -> 0 < il_As (ix_L X) -> il_As (ix_L X) + 7176 < 2^63 ->
  In bc LBx -> blk_addr bc <= il_NI (ix_L X) -> il_NI (ix_L X) + arr_len (ix_input X) <= blk_addr bc + blk_size bc -> 0 < il_NI (ix_L X) -> blk_addr bc + blk_size bc < 2^63 ->
  In bu LBx -> blk_addr bu <= il_NO (ix_L X) -> il_NO (ix_L X) + Z.of_nat (length (ix_rest0 X)) <= blk_addr bu + blk_size bu -> 0 < il_NO (ix_L X) -> blk_addr bu + blk_size bu < 2^63 ->
  0 <= arr_len (ix_input X) -> 0 <= put <= Z.of_nat (length (ix_rest0 X)) ->
  is_window_blk s = None ->
  iframeL X r m1 -> IREP m1 (ix_L X) s c -> iin m1 X -> iout m1 (ix_L X) (ix_rest0 X) c put ->
  iframeL X r m2 /\ IREP m2 (ix_L X) s c /\ iin m2 X /\ iout m2 (ix_L X) (ix_rest0 X) c put.
Proof.
  intros X s c r put LBx SPx m1 m2 bs bc bu HP SP1 SP2 S63 SP0 Hbs Ebs1 Ebs2 As0 As63 Hbc Ebc1 Ebc2 NI0 Bc63 Hbu Ebu1 Ebu2 NO0 Bu63 RIN RPUT HB (retw & jf & FRM) [ZS ST] IN OUT.
  assert (STKC : forall lo hi, SPx <= lo -> hi < 2^63 -> Z_dview.agree_on lo hi m1 m2).
  { intros lo hi H1 H2. apply (agree_iv LBx SPx); [exact HP| lia| lia|]. intros a Ha. left. lia. }
  split; [|split; [|split]].
  - exists retw, jf. eapply Z_dview.rw_cells_agree; [exact FRM|]. apply STKC; [lia|].
    unfold iframe_cells. cbn [cells_size csize Nat.add]. lia.
  - split.
    + eapply izs_agree; [exact ZS|]. apply STKC; lia.
    + eapply IST_agree; [exact ST|]. split.
      * apply (agree_iv LBx SPx); [exact HP| lia| lia|]. intros a Ha. right; right. apply (in_block_iv _ bs); [exact Hbs| lia].
      * intros NE. exfalso. apply NE. exact HB.
  - unfold iin in *. unfold u8ro in *. eapply Z_dview.bytes_at_agree; [exact IN|]. rewrite av8_length.
    apply (agree_iv LBx SPx); [exact HP| lia| lia|]. intros a Ha. right; right. apply (in_block_iv _ bc); [exact Hbc| lia].
  - unfold iout in *. eapply Z_dview.u8arr_agree; [exact OUT|]. rewrite iout_bytes_length by lia.
    apply (agree_iv LBx SPx); [exact HP| lia| lia|]. intros a Ha. right; right. apply (in_block_iv _ bu); [exact Hbu| lia].
Qed.

Lemma IREPq_relay : forall m L0 s z NI NO, IREPq m L0 s z -> IREPq m (Z_irep.mkIL (il_S L0) (il_As L0) (il_Aw L0) NI NO) s z.
Proof.
  intros m [S0 As0 Aw0 NI0 NO0] s z NI NO [(dt & p3 & resv & HZ) [GA GT Gl Gw Gc Gwin ARRS LAY]].
  split; [exists dt, p3, resv; exact HZ|]. constructor; [exact GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY].
Qed.
