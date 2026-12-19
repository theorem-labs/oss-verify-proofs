(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Malloc/ASlot_M5D.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep SFModel ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Malloc Require Import MallocRep F_malloc_free F_malloc_fast F_malloc_entry F_malloc_enframe MallocTree MallocFacts_A MallocHINV MallocKit_A F_mm_syscalls.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Malloc Require Import MallocKit_AB.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import STree Malloc MallocCtrl Monad Prog.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Malloc Require Import Malloc_fp MallocKit_A2 AllocSlot_iface F_malloc_join Malloc_iface F_malloc_bigw F_malloc_big.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Malloc Require Import MallocNat MallocFacts_AS MallocKit_A3 ASlot_W0 ASlot_W1 ASlot_W9 ASlot_W12 ASlot_W13 ASlot_W14 ASlot_W18 ASlot_I ASlot_M0 ASlot_M3 ASlot_M4P ASlot_M4 ASlot_M5P.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_ASlot_M5D () := "I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc6mstate00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc4aptrI99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc6region00I47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Malloc7CeilWinAceil_window_holdsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Malloc7CeilWin;ceil_windowI99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Malloc9Malloc_fp7slot_ok00I47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc:get_strideC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc<get_meta_recC56Stdlib6ZArith6BinInt1Z3addK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc4optrC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc5m_memK47Corelib4Init9Datatypes6option01I47Corelib4Init9Datatypes6option00C35stdpp4base6lookupI47Corelib7Numbers7BinNums1N00I35stdpp4gmap4gmap00C45stdpp7numbers1N6eq_decC35stdpp9countable;N_countableC35stdpp4gmap;gmap_lookupC47Corelib4Init9Datatypes3fstC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc9s_regionsI99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc5rkind00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc6r_kindK99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc5rkind03C47Corelib4Init9Datatypes3sndC56Stdlib6ZArith6BinInt1Z6moduloI47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc:m_last_idxC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3mulC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc;round_up_pgC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc5r_lenC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z3powK47Corelib7Numbers7BinNums8positive01I47Corelib4Init9Datatypes4prod00I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc4ghdr00C35stdpp9decidable;prod_eq_decC45stdpp7numbers1Z6eq_decC35stdpp9countable>prod_countableC35stdpp9countable;Z_countableC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc8s_groupsI47Corelib4Init5Logic2or00I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc7cellval00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc9cell_readC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc:get_shadowK99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc7cellval01C56Stdlib6ZArith6BinInt1Z3divK47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc7s_slotsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Malloc9MallocRep9meta_slotC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc7m_availC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc7m_freedC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc:m_freeableC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc8m_maplenC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc;m_sizeclassC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Malloc9Malloc_fp7az_metaK99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Malloc9Malloc_fp7slot_ok01C46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes:comparison00C56Stdlib6ZArith6BinInt1Z7compareK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr01K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega7EnvRing5PExpr07K47Corelib7Numbers7BinNums1N02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findK47Corelib4Init9Datatypes4list02K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr05".
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Section WithCeiling0. Context {CE__ : Ceiling}.
Lemma slot_ok_N st g b r idx n N :
  slot_ok st g b r idx n -> get_stride (get_meta_rec st g) = N + 4 -> 0 <= N -> slot_ok st g b r idx N.
Proof. ltac2:(KReplay.run1 (kr_t_ASlot_M5D ()) [] "p%1p%2p%3p'2g0000g001KS10Q10g002bS11g004=S12Q12Q12g004[p,4CE__O1g006Bp,4CE__O1g007cS13f7f6f5f4f3f2O6g009DS14Q12g009^S15g00;;S16f8f7O2O1g00<ZS17f2g00=7S18g00=US19Q19g00>:S1:O1O1S1;O1S1<O2S1=O3g00>_S1>g00?;S1?f3O2Q13f:f9f8f7f6f5Q13f;f:f9f8f7f5O6f2Q14g00?Yg00A0Q16fRfQO2O1g00BHS1@Q10fPO2O3Q14g00BjS1AQ11O1g00CLS1Bg00C`S1CQ11g00D>S1DQ1Cg00DRS1Eg00DkS1FQ11O4g00EIS1GQ1CQ1EQ1FQ11O4g00EbS1HQ1CQ12fQO3g00F?fSO1O6Q1@Q11fPO2O3Q14g00G[g00I5fQO1g00JNO3Q1>Q1?g00KhS1IQ1CQ12fSO3O2Q14Q12g00LES1JQ1IQ1CQ12fTO3Q18Q19Q19Q1;O1O1S1KO1S1LO2Q1?O3g00LeS1MQ1>Q1?fSO2Q1>fSg00M@S1NQ16fWfVO2O1O2O2g00N]S1OQ1NQ16fXfWO2O1Q18Q19Q1KO1S1PO1S1QO2Q1>Q17Q17Q1IQ1CQ12fWO3Q1LO2g00O9S1RQ15Q16fYfXO2S1SO1Q17Q1NQ1SO1Q18Q1:O1O2O2O2g00OVg00Q4fVO1O1O2Q1>Q1LQ15Q16fZfYO2O1O2Q14Q12Q1JQ15Q16f[fZO2O1Q1LO2Q1?O3Q1Og00RLS1TQ1TQ15Q16f\f[O2O1Q1<O2fWO2g00RiS1UQ18Q19Q1:O1O1S1VQ18g00SFS1WQ1WQ1WQ1WQ1:O1O1S1XO1O1S1YO1S1ZO2S1[O2Q1>Q1?fXO2Q1>Q17fYQ1<O2Q15Q16f^f]O2O1O2g00SkS1\Q1CQ12O2S1]g00TKS1^Q14Q1AQ1^O1Q1BQ1]Q1^Q1DQ10g00UdQ1CQ1EQ12g00VBS1_O4S1`g00V[Q1CQ1EQ1FQ12Q1_g00W<O6S1aQ1^O4Q1GQ10Q1`Q1aQ1^O4f1g00WZfaO1O6Q1@Q1^f0O2O3Q14Q1CQ1HQ1CQ12f2O3Q1HQ1CQ12f`O3S1bO3g00Y5S1cQ1>Q17Q1IQ1CQ12f3O3S1dQ18Q1WQ1;O1O1O2Q1TQ17Q17Q1IQ1CQ12faO3Q1LO2Q1RQ15Q16fcfbO2O1S1ef_O2O2S1fQ1<O2O2Q1>Q1TQ17Q1fQ1eO2Q1<O2Q1dO2O2pB1000pB1000i202ghpB1120i212b'pB1121Q14g00YOS1gg00ZkS1hg00\GS1if`Q1HQ1CQ12f^O3O2Q1TQ17Q17Q1IQ1CQ12f^O3Q1LO2Q1RQ15Q16f`f_O2O1f\O2O2Q1<O2O2g00]dS1jQ1?O1O3Q12Q1>Q1?f0O2S1kQ1>Q17Q17Q1RQ1Lf1O2S1lf^O2Q1<O2Q1eO2Q1Og00_@Q17Q1RQ15Q16fdfcO2S1mO1f`O2Q1RQ1Lf2O2O2Q1LO2Q18Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q1PO1O1O1O1O1O1O1O1O1O1O1O1O2pB1000pB1000i223offpB1122Q14Q1AQ1\Q10Q12O2S1nO1Q1BQ1]Q1nQ1DQ10Q1`Q1aQ1nO4Q1GQ10Q1`Q1aQ1nO4g00_]S1oQ1CQ12Q1bQ17Q17Q1IQ1CQ12f`O3Q1LO2Q1RQ15Q16fbfaO2O1f^O2O2O4g00`=fbO1O6Q1@Q1nQ1oQ10Q12faf^O4O2O3g00aWfcfbO2Q1MQ1>Q1?g00c8Q1mO1S1pO2Q1OQ1pQ1UQ1VQ1QO2S1qO2O2Q1MQ1>Q1?g00dRQ16fefdO2O1S1rO2Q1OQ1rQ1qO2O2Q1MQ1>Q1?g00elQ16fffeO2O1S1sO2Q1OQ1sQ1VO2O2Q1MQ1>Q1?g00gIS1tQ16fgffO2O1S1uO2Q1OQ1uQ1UQ1VQ18Q19Q19Q19Q1WQ19Q1:O1O1O1O1O1O1S1vO2S1wO2O2Q1cQ1MQ1>Q1?g00hdQ16fhfgO2S1xO1S1yO2Q1OQ1yQ18Q19Q19Q19Q19Q1WQ1:O1O1O1O1O1O1O2O2Q1MQ14Q12Q1yQ18Q1WQ1YO1O1O3Q1MQ14Q12Q1NQ1xO1Q1?O3Q1OQ1?Q1tQ1xO1O2O2O2O2g00jBQ16fifhO2O1Q12Q1MQ1>Q17Q17Q1IQ1CQ12fiO3S1zQ1LO2Q1RQ15Q16fkfjO2O1S1{fgO2O2S1|f0O2Q1Of0Q1TQ17Q1|Q1{O2Q1<O2O2O2Q14Q1gQ1hQ1iflQ1HQ1CQ12fjO3O2f1O2Q1jQ1?O1O3pB1000i231opB1123pB1000g00kafjfifhfgfffdfGfFfEfDfCfBfAf@f?f>g00mBS1}Q1IQ1CQ12fhO3Q1LfDO3S1~Q1>Q1?Q1LO2S20Q1>Q1?Q1JQ1zQ1LO2O2pB1000S21g00n3S22Q1VQ1QO2S23Q1OQ1?Q1VO2S24Q1>Q1?Q1QO2Q1OQ1?Q1qO2pB1000S25pB1000S26Q1>Q1?Q1VO2S27g00n[S28g00o7S29Q1VQ1Qf1O3pB0000i242HapB0124S2:Q27Q28Q1>Q1?Q1qO2pB1000pB1124S2;Q22Q1VQ1vO2S2<Q24Q1>Q1?Q1vO2Q1OQ1?Q1wO2pB1000S2=pB1000S2>Q27Q28Q29Q1VQ1vf1O3pB0000pB0124S2?Q27Q28Q1>Q1?Q1wO2pB1000pB1124S2@Q1}Q15Q16fofnO2O1S2AQ1LO2S2BQ1>Q1?Q2AO2Q20Q1>Q1?Q1JQ15Q16fqfpO2O1Q1LO2O2pB1000pB1000S2CQ22Q1VQ1ZO2S2DQ24Q1>Q1?Q1ZO2Q1OQ1?Q1[O2pB1000S2EpB1000S2FQ27Q28Q29Q1VQ1Zf1O3pB0000pB0124S2GQ27Q28Q1>Q1?Q1[O2pB1000pB1124S2Hf1g00o[S2Ig0105g010[Q1?Q1VO2O2Q24eS2JO1S2KQ2Ef5Q2JO1S2LQ2=f8Q2JO1S2MQ25Q12Q12g011<S2Ng011\S2OO1g012HS2PQ2OO1g012hS2QQ12g013FS2RQ12f2O2f1g013dS2SQ12O1O4S2Tg014BS2UQ12O1g014`S2Vg015DS2WQ12O1g015oS2Xg016NS2YQ2Yg016nS2Zg017NS2[Q2WQ12O1Q2XQ2YQ2YQ2Zg0182S2\Q12g018]S2]Q12Q1:O2S2^g019@S2_g019gS2`Q12Q2]Q12Q19Q1:O1O2S2ag01:JS2bQ12Q1<O2S2cO3S2dO4g01:mS2eO7g01;MS2fQ2YO1Q2[Q2WQ12O1Q2XQ2YQ2YQ2ZQ2\Q12g01;oS2gQ12Q2gQ12Q2^Q2cO3Q2aO3g01<Rg01=9Q12Q2bQ12Q1VO2g01=\Q1YO1O3O4Q2eO7O8g01>:Q2WQ12O1Q2ZO2S2hg01>\f0f2Q2Ig01?NS2ig01?nS2jO2Q14Q2ig01@Nf0f2O2Q2jO3dg01A:Q12Q1?f1O3O4S2ki254__ffpB2125i268__varmappB2126i275__witpB2127i284__x1pB0128i294__x2pB0129Q12Q12Q14Q12f0Q17f1Q1<O2O3Q1OQ1TQ1Tf1Q1<O2f2O2Q1[O2pB1000pB1128pB1129f0fpQ15Q16fvfuO2O1S2lfmO3i2:7__arithpB212:i2;7__sat38pB212;i2<7__sat36pB212<i2=7__sat33pB212=i2>7__sat32pB212>pB212=i2?7__sat34pB212?i2@7__sat35pB212@pB212<i2A7__sat37pB212ApB212;i2B7__sat39pB212Bf`Q1~Q21Q23Q26Q2:Q2;Q2<Q2>Q2?Q2@Q2BQ2CQ2DQ2FQ2GQ2HQ2KQ2EQ2LQ2=Q2MQ25Q12Q12g01AYS2mQ2Og01B9S2ng01BeS2oQ12g01CNQ12g01D7Q12g01DXQ1:O1O2g01E6S2pQ12g01E_S2qQ2qg01F>S2rO1O1S2sO2S2tO3Q2pQ12Q2rO2S2uO3g01F]S2vO2Q2NQ2OO1O3Q2PQ2OO1Q2TQ2UQ12O1Q2VQ2WQ12O1Q2XQ2YQ2YQ2ZQ2[Q2WQ12O1Q2XQ2YQ2YQ2ZQ2\Q12Q2aQ2_Q2`Q12Q2^Q2cO3S2wO4Q2eO7Q2fQ2YO1Q2VQ2WQ12O1Q2XQ2YQ2YQ2ZQ2[Q2WQ12O1Q2XQ2YQ2YQ2ZQ2\Q12Q2bQ12Q1LO2S2xg01GIS2yQ2aO4Q2eO7Q2fQ2YO1Q2[Q2WQ12O1Q2XQ2YQ2YQ2ZQ2\Q12Q2wQ2yQ2aO4Q2eO7O8O8Q2hQ2kpB2125pB2126pB2127pB0128pB0129Q12Q12Q14Q12f1Q17f0Q1<O2O3Q1>Q1Lf2O2Q1>Q1=f3O2pB1000pB1000pB1128pB1129f0Q2lfpfmfKO4pB212:pB212;pB212<pB212=pB212>pB212=pB212?pB212@pB212<pB212ApB212;pB212Bf:f9Q12Q1kQ1>Q17Q17Q1lffO2Q1<O2Q15Q16flfkO2O1O2f;f2Q1}Q1IQ1CQ12fkO3Q1LfGO3S2zQ20Q1>Q1?Q1JQ1IQ1CQ12flO3Q1LO2O2pB1000S2{Q23Q26Q2:Q2;Q2<Q2>Q2?Q2@Q1}Q15Q16frfqO2O1S2|Q1LO2S2}Q1>Q1?Q2|O2Q20Q1>Q1?Q1JQ15Q16ftfsO2O1Q1LO2O2pB1000pB1000S2~Q2DQ2FQ2GQ2HQ2KQ2EQ2LQ2=Q2MQ25Q12Q2NQ2OO1Q2PQ2OO1Q2RQ12f1O2Q2UQ12O1Q2VQ2WQ12O1Q2XQ2YQ2YQ2ZQ2[Q2WQ12O1Q2XQ2YQ2YQ2ZQ2\Q12Q2bQ12Q1?O2Q2yQ2^O4Q2eO7S30Q2fQ2YO1Q30O8Q2hQ2kpB2125pB2126pB2127pB0128Q12Q1kQ1>Q1?f1O2pB1000pB1128f0f>f=O2pB212:pB212;pB212<pB212=pB212>pB212=pB212?pB212@pB212<pB212ApB212;pB212BQ2zQ2{Q23Q26Q2:Q2;Q2<Q2>Q2?Q2@Q2}Q2~Q2DQ2FQ2GQ2HQ2KQ2EQ2LQ2=Q2MQ25Q12Q12Q12Q12Q2mQ2OQ2nQ2oQ12Q2pQ12Q2qQ2qQ2sO1S31O1O2Q2oQ12Q2pQ12Q31O2Q2oQ12Q2tQ2uO3O3O3Q2vO2Q2NQ2OO1O3Q2PQ2OO1Q2QQ12Q2QQ12Q2SQ12O1f2Q2QQ12Q2SQ12O1f4Q2RQ12f4O2O4O4f1Q2RQ12f3O2O4Q2UQ12O1Q2VQ2WQ12O1Q2XQ2YQ2YQ2ZQ2[Q2WQ12O1Q2XQ2YQ2YQ2ZQ2\Q12Q2`Q12Q2`Q12g01H0Q12Q2xQ2^O3S32Q2]Q12Q19Q1XO1O2S33O3Q2cO3Q2yQ2]Q12Q1WQ1:O1O2S34O4Q2eO7Q2fQ2YO1Q2VQ2WQ12O1Q2XQ2YQ2YQ2ZQ2[Q2WQ12O1Q2XQ2YQ2YQ2ZQ2\Q12Q34Q2_Q2`Q12Q33Q2cO3O4Q2eO7Q2fQ2YO1Q2VQ2WQ12O1Q2XQ2YQ2YQ2ZQ2[Q2WQ12O1Q2XQ2YQ2YQ2ZQ2\Q12Q2dQ2yQ34O4Q2eO7Q2fQ2YO1Q2VQ2WQ12O1Q2XQ2YQ2YQ2ZQ2[Q2WQ12O1Q2XQ2YQ2YQ2ZQ2\Q12Q2xQ2yQ34O4Q2eO7Q2fQ2YO1Q2[Q2WQ12O1Q2XQ2YQ2YQ2ZQ2\Q12Q2`Q12Q2`Q12Q32Q2aO3Q2cO3Q2yQ34O4Q2eO7O8O8O8O8Q2hQ2kpB2125pB2126pB2127pB0128pB0129i2C4__x3pB012Ci2D4__x4pB012DQ12Q12Q12Q12Q1>Q17Q17Q1RQ1Lf0O2f3O2Q1<O2f2O2Q14Q12f3Q17f4Q1<O2O3Q1>Q17f3Q1<O2f4O2Q1>Q1Lf5O2Q1>Q17Q17Q1RQ1Lf4O2f5O2Q1<O2f6O2pB1000pB1000pB1000pB1000pB1128pB1129pB112CpB112Df0fsQ15Q16fyfxO2O1ftf>f<fpfJfNO8pB212:pB212;pB212<pB212=pB212>pB212=pB212?pB212@pB212<pB212ApB212;pB212BO3i2E2OFpB012Ei2F2O0pB012FpB0122f7f6f5f4f3f2f1f0ONi2G5so_azpB012Gi2H5so_scpB012Hi2I9so_maplenpB012Ii2J;so_freeablepB012Ji2K8so_freedpB012Ki2L8so_availpB012Li2M8so_mslotpB012Mi2N7so_slotpB012Ni2O6so_q16pB012Oi2P7so_hdr0pB012Pi2Q8so_nogrppB012Qi2R6so_fitpB012Ri2S4so_npB012Si2T6so_s31pB012Ti2U7so_smodpB012Ui2V6so_s16pB012Vi2W7so_spanpB012Wi2X5so_lipB012Xi2Y6so_idxpB012Yi2Z6so_b16pB012Zi2[5so_b0pB012[i2\7so_kindpB012\i2]6so_regpB012]i2^6so_mempB012^fGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OHn600000010000001H112^12]12\12[12Z12Y12X12W12V12U12T12S12R12Q12P12O12N12M12L12K12J12I12H12Gi2_2N0pB012_i2`3STRpB012`i2a2SOpB012ai2b<CEIL_RANGE__pB212bi2c1NpB012ci2d1npB012di2e3idxpB012ei2f1rpB012fi2g1bpB012gi2h1gpB012hi2i2stpB012io").
Qed.

Lemma outside_app' W1 W2 a : outside (W1 ++ W2) a <-> outside W1 a /\ outside W2 a.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). induction W1 as [|[lo hi] W1 IH]; cbn; [tauto|]. rewrite IH. tauto. Qed.

Lemma arith_prog_dec a c s n : 0 < s ->
  (exists j, 0 <= j <= n /\ a = c + s * j) \/ (forall j, 0 <= j <= n -> a <> c + s * j).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hs. destruct (Z.eq_dec ((a - c) mod s) 0) as [M0|M1].
  - pose proof (Z.div_mod (a - c) s ltac:(lia)) as DM. rewrite M0, Z.add_0_r in DM.
    destruct (Z_le_dec 0 ((a - c) / s)) as [L0|L0]; [destruct (Z_le_dec ((a - c) / s) n) as [L1|L1]|].
    + left. exists ((a - c) / s). split; [lia|]. lia.
    + right. intros j Hj E. assert ((a - c) / s = j) by (subst a; replace (c + s * j - c) with (j * s) by lia; rewrite Z_div_mult by lia; lia). lia.
    + right. intros j Hj E. assert ((a - c) / s = j) by (subst a; replace (c + s * j - c) with (j * s) by lia; rewrite Z_div_mult by lia; lia). lia.
  - right. intros j Hj E. apply M1. subst a. replace (c + s * j - c) with (j * s) by lia. apply Z_mod_mult.
Qed.

Lemma meta_slot_mono stA stB g :
  (forall a, is_Some ((s_areas stA) !! a) -> is_Some ((s_areas stB) !! a)) -> meta_slot stA g -> meta_slot stB g.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros HA (ar & arr & kk & Ha & Hk & E). destruct (HA ar ltac:(rewrite Ha; eexists; reflexivity)) as [arr' Ha'].
  exists ar, arr', kk. auto.
Qed.

Definition nreq (sc cnt1 : Z) : Z := UNIT + cnt1 * (UNIT * size_class sc) - IB.
Definition ncls (sc cnt1 : Z) : Z := size_to_class (nreq sc cnt1).

Lemma nest_class sc (SC : 0 <= sc < 48) cnt1 : 1 <= cnt1 <= 32 -> size_class sc * UNIT * cnt1 + UNIT <= 2048 ->
  nreq sc cnt1 = size_class sc * 16 * cnt1 + 12 /\ 0 <= ncls sc cnt1 <= 26 /\ 16 * size_class sc * cnt1 + 16 <= UNIT * size_class (ncls sc cnt1)
  /\ sc < ncls sc cnt1 /\ 0 <= nreq sc cnt1 < 2^32 /\ nreq sc cnt1 + 4 <= 16 * size_class (ncls sc cnt1).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros C1 SM. pose proof (size_class_range sc SC) as SZR.
  assert (E : nreq sc cnt1 = size_class sc * 16 * cnt1 + 12) by (unfold nreq, UNIT, IB; lia).
  assert (QR : 1 <= size_class sc * cnt1 <= 127) by (unfold UNIT in SM; nia).
  pose proof (stc_q_eq (size_class sc) cnt1 SZR C1 ltac:(unfold UNIT in SM; lia)) as EJ.
  assert (EJ' : ncls sc cnt1 = stc_q (size_class sc * cnt1)) by (unfold ncls; rewrite E; exact EJ).
  destruct (nest_class_props (size_class sc * cnt1) QR) as [J1 J2]. rewrite <- EJ' in J1, J2.
  split; [exact E|]. split; [exact J1|]. split; [unfold UNIT; nia|].
  split.
  { destruct (Z_lt_le_dec sc (ncls sc cnt1)) as [L|GE]; [exact L|]. exfalso.
    destruct (Z.eq_dec (ncls sc cnt1) sc) as [EQ|NE]; [rewrite EQ in J2; nia|].
    pose proof (size_class_mono (ncls sc cnt1) sc ltac:(lia) ltac:(lia)). nia. }
  split; [lia|]. nia.
Qed.

Section LEVEL.
Context {R : Type}.
Variables (f : nat) (k : mstate -> Z -> Malloc.M R) (bail : Malloc.M R) (o : mem) (s : PState) (Q : R -> PState -> machine_state -> Prop).
Variables (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32).
Variables (m : mem) (st0 st : mstate) (LB : list block) (lo sc req : Z) (errv : word).
Hypothesis IS : IST st0 st.
Hypothesis ER : ENTRY_REL st0 st.
Hypothesis AC : ALLC st.
Hypothesis SC : 0 <= sc < 48.
Hypothesis RQ : 0 <= req < 2^32.
Hypothesis FIT : req + 4 <= 16 * size_class sc.
Hypothesis TK : ticks_ok st.
Hypothesis UA : unk_agree st o m.
Hypothesis BL : brk_link_ps st s.
Hypothesis CLO : alloc_ceiling <= lo.
Hypothesis LO : lo <= bv_unsigned sp - AS_STACK (S f).
Hypothesis A0 : a0 = Z_to_bv 64 sc.
Hypothesis A1 : a1 = Z_to_bv 64 req.

End LEVEL.
End WithCeiling0.
