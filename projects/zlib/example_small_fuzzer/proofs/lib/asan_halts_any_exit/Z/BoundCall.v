(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/BoundCall.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 17 of its 170 lines of code are new or changed and 3 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)


From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require ZIface DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateLz DeflateBlk Deflate DeflateSafe DeflateOverlay.
Require OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ZIface OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.DeflateState OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.DeflateLz OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.DeflateBlk OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Deflate OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.DeflateSafe OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.DeflateOverlay.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflateRel RefDeflSafeZ RefDeflSafeG RefDeflSafeFB.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflSafeI1 RefDeflSafeI2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflSafeLF.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflSafeLF.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflSafeI6.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeI1 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeI2 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeLF.RefDeflSafeI3 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeLF.RefDeflSafeI4 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeI6.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflProgress.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflSafeZ.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require BoundDefs.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require BoundSlow.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require BoundSlow.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require BoundSlow.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require BoundSlow BoundCore.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeZ.BoundArith OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.BoundDefs OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.BoundFw OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.BoundSlow.BoundTfb OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.BoundSlow.BoundMc OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.BoundSlow OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.BoundCore.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_BoundCall () := "I47Corelib7Numbers7BinNums1Z00I47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface6wrap64C56Stdlib6ZArith6BinInt1Z3subI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3powK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C56Stdlib6ZArith6BinInt1Z3addC47Corelib4Init5Logic6eq_indC56Stdlib6ZArith6BinInt1Z6moduloC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface:wrap64_modC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula04I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op201K47Corelib4Init9Datatypes4unit01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC47Corelib7Classes9MorphismsMtrans_co_eq_inv_impl_morphismC47Corelib7Classes?RelationClasses=eq_TransitiveC47Corelib7Classes9Morphisms@reflexive_properC47Corelib7Classes9Morphisms:respectfulC47Corelib7Classes9MorphismsIreflexive_reflexive_proxyC47Corelib7Classes9MorphismsJreflexive_eq_dom_reflexiveC47Corelib7Classes?RelationClasses<eq_ReflexiveC47Corelib7Classes?RelationClasses8symmetryC47Corelib7Classes?RelationClasses<eq_SymmetricC47Corelib7Classes9Morphisms?eq_proper_proxyC47Corelib4Init5Logic8eq_ind_rC56Stdlib6ZArith6BinInt1Z7add_modK46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega7EnvRing5PExpr01K47Corelib7Numbers7BinNums1N02I47Corelib4Init5Logic5False00C56Stdlib6ZArith6BinInt1Z9mod_smallK46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega=RingMicromega3Op205K47Corelib4Init9Datatypes6option02K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega5Tauto8GFormula05".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac fit3_l2_prune :=
  repeat match goal with
         | H : _ \/ _ |- _ => clear H
         | H : ?fit3A -> ?fit3B |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         | H : exists _, _ |- _ => clear H
         end.
Local Ltac lia ::= first [ solve [ fit3_l2_prune; Zify.zify; xlia zchecker ] | Zify.zify; xlia zchecker ].

Definition AposI (IN : Z) (s : deflate_state) : Z := IN - ds_lookahead s - (ds_strstart s - ds_block_start s).

Record HI (ds : deflate_state) (z : zstrm) : Prop := {
  hi_dd : DD ds;
  hi_lvl : ds_level ds = 6;
  hi_strat : ds_strategy ds = 0;
  hi_lbs : ds_lit_bufsize ds = 16384;
  hi_ws : ds_w_size ds = 32768;
  hi_shape : SHAPE ds;
  hi_cov : ds_status ds <> FINISH_STATE -> COV ds;
  hi_apos : 0 <= AposI (zs_total_in z) ds;
  hi_budget : zs_total_out z + Mloc ds <= phi0 (AposI (zs_total_in z) ds) + paid ds;
  hi_gz : ds_gzhead ds = 0;
  hi_ins : ds_insert ds = 0 \/ ds_status ds = FINISH_STATE }.


Lemma wrap64_sub_inj : forall a b c, wrap64 (a - b) = wrap64 c -> 0 <= a < 2 ^ 64 -> 0 <= c + b < 2 ^ 64 -> a = c + b.
Proof.
  ltac2:(KReplay.run1 (kr_t_BoundCall ()) [] "p%1p%2p%3p'2g0000S10Q10Q10g000NS11Q10g000hS12g002=S13f2f1O2O1Q12f0O1O3g002ZS14g0035S15g003QS16f3O2g003oS17f3g004Kg004hS18g005FS19g005kS1:O1O1S1;Q18Q19Q19Q19Q19Q19Q19Q1:O1O1O1O1O1O1S1<O1S1=O2S1>O2O2Q14Q15Q16g006PS1?f2f3O2S1@O2Q17Q1@Q1>O2O2S1Ag006mS1BQ10Q12Q13f5f4O2S1CO1Q10Q11Q10f0Q12f4O1O3i201zpB0120f2g007IS1DQ1CQ1>O2S1Eg007iS1FQ1CO1O6Q11Q10Q1EQ12f3O1O3Q1BQ10Q12f4O1Q10Q11Q10Q1DQ13f7f6O2S1GQ1>O2f0O3pB0120f0Q1Df4Q1>O2S1HQ1Ff4O1O6Q11Q10Q1DQ13f6f5O2Q1>O2Q1HO3g009BS1If5Q1>O2Q15Q16f5O2Q15Q16Q1>O2S1JQ15Q16Q1Df7Q1>O2S1KO2pB1000pB1000g00:3Q1;Q1=O2S1LQ17Q16Q1;O2Q15Q16Q1=O2Q17Q16Q1>O2S1MpB1000pB1000S1NQ15Q16Q1;O2S1Og00:[S1Pg00;7Q1;Q1=f1O3pB0000i212HapB0121S1QQ1OQ1PQ1JpB1000pB1121S1RQ1IQ13f:f9O2S1SQ1>O2Q15Q16Q1SO2Q1JQ15Q16Q1DQ13f<f;O2S1TQ1>O2S1UO2pB1000pB1000g00;[S1VQ13f;f:O2S1WQ1>O2g00<<Q11Q10Q1>Q16O3S1XO1S1YQ11Q10Q1TQ1?g00<US1ZQ1>g00=2S1[Q1TQ1>O2O2Q1UO2O3pB1000g00=OS1\Q1TQ1>O2Q1MQ14Q15Q16Q1DQ13f=f<O2S1]Q1>O2S1^O2S1_Q17Q1^Q1>O2O2pB1000g00>6S1`Q1]Q1>O2Q17Q1>Q16O2S1aQ14Q17Q1>Q1DQ13f>f=O2S1bQ1>O2S1cO2Q15Q1cQ16O2O2pB1000g00>]S1dQ1bQ1>O2Q1XQ11Q10Q1[Q13f?f>O2S1eQ1>O2S1fQ16O3pB1000g00?CS1gQ1eQ1>O2Q1XQ11Q10Q1DQ13f@f?O2S1hQ1>O2S1iQ1hO3pB1000Q1[Q1hQ1>O2S1jQ10Q1DQ13fAf@O2S1kQ1>O2S1lQ10Q1Vf@Q1>O2Q1YQ11Q10fAQ1?Q1ZQ1>Q1[fAQ1>O2O2Q1DfAQ1>O2O2O3pB1000Q1\fAQ1>O2Q1MQ14Q15Q16Q1DfBQ1>O2S1mO2Q17Q1mQ1>O2O2pB1000Q1`fBQ1>O2Q1aQ14Q17Q1>Q1DfCQ1>O2S1nO2Q15Q1nQ16O2O2pB1000Q1dfCQ1>O2Q1XQ11Q10Q1[fDQ1>O2Q16O3pB1000Q1gfDQ1>O2Q1XQ11Q10Q1DfEQ1>O2fEO3pB1000Q1[fEQ1>O2S1oQ10Q1DfFQ1>O2S1pQ10Q14Q15Q16Q1?fGfHO2S1qO2Q17Q1qQ1>O2Q11Q10Q1?Q13fJfIO2fIO2fJO3fDQ15Q16Q1?fIfJO2S1rO2Q17Q1?fJfKO2S1sQ1>O2Q14Q15Q16fMO2Q17fMQ1>O2Q11Q10Q1?Q13fNfMO2fMO2fNO3fIQ15Q16fOO2Q17fPQ1>O2Q10Q10g00?iS1tg00@IS1uO1g00A5S1vQ1uO1g00AUQ10g00B3S1wQ10f2O2f1g00BQS1xQ10O1O4S1yg00BoS1zQ10O1g00CMS1{g00D1S1|Q10O1g00D\S1}g00E;S1~Q1~g00E[S20g00F;S21Q10g00FfS22Q10g00GIQ10g00GlS23Q10Q1:O2S24Q23Q10Q19Q1:O1O2S25O3Q25O3g00HOS26Q24O4g00I6S27O7g00IVQ1|Q10O1Q20O2S28g00J8f0f2g00JjS29g00KDS2:g00KdS2;O2Q11Q2:g00LDf0f2O2Q2;O3dg00M0Q10Q16f1O3O4S2<i224__ffpB2122i238__varmappB2123i245__witpB2124i254__x1pB0125i264__x2pB0126Q10Q10Q11Q10Q1?Q13f0f1O2f1O2f0O3pB1125pB1126f0fQfRO2i277__arithpB2127i283H12pB0128i293H11pB0129f1f0O2n2001000000121000000i2:3H10pB012:i2;2H9pB012;f1f0O2n2001000000121000000i2<2r0pB212<i2=2q0pB212=i2>2H8pB212>i2?2H7pB212?i2@2H6pB212@i2A2H5pB212Ai2B2H4pB212Bi2C1rpB212Ci2D1qpB212Di2E2H3pB212Ei2F2H2pB212Fi2G2H1pB212Gi2H2H0pB212Hi2I1HpB212Ii2J6__sat0pB212Ji2K6__sat1pB212Ki2L6__sat2pB212Li2M6__sat3pB212MQ11Q10Q1?Q1Gf6O2f7O3Q11Q10Q1?Q13f8f7O2S2=f7O2S2>f8O3g00MOQ10Q11Q10O1g00NIQ10O1Q1Df9Q1>O2S2?Q1DQ1?Q13f9f8O2f8O2S2@Q1>O2g00O9Q10Q10Q10i2N1bpB112Ni2O1apB112OS2Ag00OfS2BQ10Q10Q10pB112NQ11Q10O1Q2BQ10Q10Q11Q10O1Q11Q10O1O4S2CO4S2Dg00PMQ2AQ2Dg00QCS2EQ10Q10Q10pB112NQ2CQ2EQ10Q10Q11Q10O1g00R:Q10O1O4O4O3Q1Df9Q2@g00RiQ10Q11Q10O1g00STQ10O1Q2@f9f0O6Q1>Q1>g00TCS2FQ10Q1>O2O:Q1DQ1?f7f8O2S2GQ1>O2S2HQ2HQ2FQ10Q2HO2O9i2P5lemmapB012Pf0g00ToS2IQ10Q1DQ1?Q1DQ2=Q1>O2S2JQ1KO2Q1>O2Q10Q11Q10f0Q2HO3pB0120S2KQ2IQ10Q1Df6Q1>O2S2LQ10Q11Q10Q1DQ1?f0Q1Df8Q1>O2S2MO2Q1>O2Q2HO3pB0120Q1BQ10Q1DQ1?f6f7O2Q1>O2S2NQ2KQ29Q10Q2NO2Q1DQ1?Q2LQ1KO2Q1>O2g00UMS2Of6f7Q1>Q1If6Q1>O2S2PQ15Q16f6O2Q1JQ15Q16Q2MO2pB1000pB1000S2QQ1LQ1NQ1QQ1RQ1IQ1WQ1>O2Q15Q16Q1WO2Q1JQ1_pB1000pB1000Q1VQ1TQ1>O2Q1YQ11Q10Q1]Q1?Q1ZQ1>Q1[Q1]Q1>O2O2Q1^O2O3pB1000Q1\Q1]Q1>O2Q1MQ14Q15Q16Q1cO2Q17Q1cQ1>O2O2pB1000Q1`Q1bQ1>O2Q1aQ14Q17Q1>Q1DQ1eQ1>O2S2RO2Q15Q2RQ16O2O2pB1000Q1dQ1eQ1>O2Q1XQ11Q10Q1jQ16O3pB1000Q1gQ1hQ1>O2Q1XQ11Q10Q1lQ1kO3pB1000Q1[Q1kQ1>O2Q10Q1DQ13fBfAO2S2SQ1>O2Q10Q1VfAQ1>O2Q1YQ11Q10fBQ1?Q1ZQ1>Q1[fBQ1>O2O2Q1mO2O3pB1000Q1\fBQ1>O2Q1MQ14Q15Q16Q1nO2Q17Q1nQ1>O2O2pB1000Q1`fCQ1>O2Q1aQ14Q17Q1>Q1DfDQ1>O2S2TO2Q15Q2TQ16O2O2pB1000Q1dfDQ1>O2Q1XQ11Q10Q1oQ16O3pB1000Q1gfEQ1>O2Q1XQ11Q10Q1pfFO3pB1000Q1[fFQ1>O2Q10Q1DfGQ1>O2Q10Q14Q15Q16Q1?fHfIO2S2UO2Q17Q2UQ1>O2Q1YfEQ15Q16Q1sO2Q17Q1?fKfLO2Q1>O2Q14Q15Q16fNO2Q17fNQ1>O2Q1YfJQ15Q16fPO2Q17fQQ1>O2Q1tQ1uO1Q1vQ1uO1Q1xQ10O1Q1zQ10O1g00UnQ1|Q10O1Q1}Q1~Q1~Q20Q1{Q1|Q10O1Q1}Q1~Q1~Q20Q21Q10g00VRQ10g00W5S2VQ10Q1;O2g00WXQ1<O1O3S2WQ26Q2VQ10Q16O2S2XO4Q27O7O6Q28Q2<pB2122pB2123pB2124Q1Xg00X6pB1000f0pB2127pB0128pB0129f1f0O2n2001000000121000000pB012:pB012;f1f0O2n2001000000121000000pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MS2YO4O6Q2Jf1O6Q1DQ2>Q1>O2Q2OQ2=f7Q1>Q2YO4O6O2pB212IQ11Q10Q1KQ1DQ1?f5f6O2Q1>O2O3Q1BQ10Q2MQ2Kf0f8g00XSS2Zf8Q1>Q2PQ2QQ1If9Q1>O2Q15Q16f9O2Q1JQ15Q16Q1Df;Q1>O2O2pB1000pB1000Q1IQ1?f8f9O2S2[Q1>O2S2\Q15Q16Q2[O2Q1JQ15Q16Q1DQ1?f:f;O2Q1>O2O2pB1000pB1000S2]Q1LQ1NQ1QQ1RQ1IQ1]Q1>O2S2^Q15Q16Q1]O2Q1JQ15Q16Q2RO2pB1000pB1000S2_Q1VQ1bQ1>O2S2`Q1YQ11Q10Q1eQ1?Q1ZQ1>Q1fO2Q2RO2O3pB1000S2aQ1\Q1eQ1>O2S2bQ1MQ14Q15Q16Q1iO2Q17Q1iQ1>O2O2pB1000S2cQ1`Q1hQ1>O2S2dQ1aQ14Q17Q1>Q1lO2Q15Q1lQ16O2O2pB1000S2eQ1dQ1kQ1>O2S2fQ1XQ11Q10Q1[Q2SQ1>O2Q16O3pB1000S2gQ1gQ2SQ1>O2S2hQ1XQ11Q10Q1DQ13fCfBO2S2iQ1>O2Q2iO3pB1000S2jQ1[Q2iQ1>O2S2kQ10Q1DQ13fDfCO2Q1>O2S2lQ10Q1VQ1?fCfDO2Q1>O2S2mQ1YQ11Q10Q1?fDfEO2S2nQ1?Q1ZQ1>Q1[Q2nQ1>O2O2Q1DQ2nQ1>O2O2O3pB1000S2oQ1\Q2nQ1>O2S2pQ1MQ14Q15Q16Q1DQ1?fEfFO2S2qQ1>O2S2rO2Q17Q2rQ1>O2O2pB1000S2sQ1`Q2qQ1>O2S2tQ1aQ14Q17Q1>Q1DQ1?fFfGO2S2uQ1>O2S2vO2Q15Q2vQ16O2O2pB1000S2wQ1dQ2uQ1>O2S2xQ1XQ11Q10Q1[Q1qQ1>O2Q16O3pB1000S2yQ1gQ1qQ1>O2S2zQ1XQ11Q10Q1DQ2UQ1>O2Q2UO3pB1000S2{Q1[Q2UQ1>O2S2|Q10Q1DQ1rQ1>O2S2}Q10Q1VfLQ1>O2Q1YQ11Q10fMQ1?Q1ZQ1>Q1[fMQ1>O2O2Q1DfMQ1>O2S2~O2O3pB1000Q1\fMQ1>O2Q1MQ14Q15Q16Q1DfNQ1>O2S30O2Q17Q30Q1>O2O2pB1000Q1`fNQ1>O2Q1aQ14Q17Q1>Q1DfOQ1>O2S31O2Q15Q31Q16O2O2pB1000Q1dfOQ1>O2Q1XQ11Q10Q1[fPQ1>O2Q16O3pB1000Q1gfPQ1>O2Q1XQ11Q10Q1DfQQ1>O2fQO3pB1000Q1[fQQ1>O2Q10Q1DfRQ1>O2S32Q10Q1VfQQ1>O2Q1YQ11Q10fRQ1?Q1ZQ1>Q1[fRQ1>O2O2Q32O2O3pB1000Q1\fRQ1>O2Q1MQ14Q15Q16Q1DfSQ1>O2S33O2Q17Q33Q1>O2O2pB1000Q1`fSQ1>O2Q1aQ14Q17Q1>Q1DfTQ1>O2S34O2Q15Q34Q16O2O2pB1000Q1dfTQ1>O2Q1XQ11Q10Q1[fUQ1>O2Q16O3pB1000Q1gfUQ1>O2Q1XQ11Q10Q1DfVQ1>O2fVO3pB1000Q1[fVQ1>O2Q10Q1DfWQ1>O2Q10Q14Q15Q16Q1?fXfYO2S35O2Q17Q35Q1>O2Q14Q15Q16f[O2Q17f[Q1>O2O2fUQ15Q16Q1?fZf[O2O2Q17Q1?f[f\O2Q1>O2Q14Q15Q16f^O2Q17f^Q1>O2Q14Q15Q16f_O2Q17f_Q1>O2O2fZQ15Q16f`O2Q17faQ1>O2fWf5O1Q1JQ15Q16fGO2pB1000fYf2O1Q1JQ15Q16fAO2pB1000Q10Q1tQ1uO1Q1vQ1uO1Q1wQ10f1O2Q1zQ10O1g00Y6S36Q1|Q10O1Q1}Q1~Q1~Q20Q1{Q1|Q10O1Q1}Q1~Q1~Q20Q21Q10Q24g00YZS37Q2WO4Q27O7S38g00ZAS39Q1~O1Q36Q1|Q10O1Q1}Q1~Q1~Q20Q1{Q1|Q10O1Q1}Q1~Q1~Q20Q21Q10Q2Xg00ZcS3:Q24O4Q27O7S3;Q39Q1~O1g00[JS3<Q1|Q10O1Q1}Q1~Q1~Q20Q3;Q38O7O8O8Q28Q2<pB2122pB2123pB2124pB0125Q10Q17f0Q1>O2Q15Q16f1O2Q14Q15Q16f2O2Q17f2Q1>O2O2pB1000pB1000pB1125f0fef3f4O3pB2127i2Q6__sat7pB212Qi2R6__sat6pB212Ri2S3H22pB012Si2T3H21pB012Tf1f0O2n2001000000121000000i2U3H20pB012Ui2V3H19pB012Vf1f0O2n2001000000121000000i2W2r2pB212Wi2X2q2pB212Xi2Y3H18pB212Yi2Z3H17pB212Zi2[3H16pB212[i2\3H15pB212\i2]3H14pB212]i2^2r1pB212^i2_2q1pB212_i2`3H13pB212`pB2128pB2129pB212:pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212Mi2a6__sat4pB212ai2b6__sat5pB212bpB212RpB212Qi2c6__sat8pB212cO3O6Q11Q10f8Q2NO3Q1BQ10Q2HQ10Q11Q10f:f0O3pB0120f0Q2GQ2ZQ2GQ1>Q1If7Q1>O2Q15Q16f7O2Q1JQ15Q16Q2?O2pB1000pB1000Q2\Q2]Q1LQ1NQ1QQ1RQ2^Q2_Q2`Q2aQ2bQ2cQ2dQ2eQ2fQ2gQ2hQ2jQ2kQ10Q2lQ10Q2mQ2oQ2pQ2sQ2tQ2wQ2xQ2yQ2zQ2{Q2|Q10Q2}Q10Q1VfJQ1>O2Q1YQ11Q10fKQ1?Q1ZQ1>Q1[fKQ1>O2O2Q1DfKQ1>O2O2O3pB1000Q1\fKQ1>O2Q1MQ14Q15Q16Q1DfLQ1>O2S3=O2Q17Q3=Q1>O2O2pB1000Q1`fLQ1>O2Q1aQ14Q17Q1>Q2~O2Q15Q2~Q16O2O2pB1000Q1dfMQ1>O2Q1XQ11Q10Q1[fNQ1>O2Q16O3pB1000Q1gfNQ1>O2Q1XQ11Q10Q31fOO3pB1000Q1[fOQ1>O2Q10Q1DfPQ1>O2Q10Q14Q15Q16Q1?fQfRO2S3>O2Q17Q3>Q1>O2Q14Q15Q16Q1?fRfSO2S3?O2Q17Q3?Q1>O2O2fNQ15Q16Q1?fSfTO2O2Q17Q1?fTfUO2Q1>O2Q14Q15Q16fWO2Q17fWQ1>O2Q14Q15Q16Q1?fVfWO2S3@O2Q17Q3@Q1>O2O2fSQ15Q16fYO2Q17fZQ1>O2fPf5O1Q1JQ15Q16f@O2pB1000Q10Q10Q1tQ1uO1Q1vQ1uO1Q1yQ1zQ10O1Q36Q1|Q10O1Q1}Q1~Q1~Q20Q1{Q1|Q10O1Q1}Q1~Q1~Q20Q21Q10Q22Q10Q24Q25O3S3AQ37Q2WO4Q27O7S3BQ39Q1~O1Q36Q1|Q10O1Q1}Q1~Q1~Q20Q1{Q1|Q10O1Q1}Q1~Q1~Q20Q21Q10Q2XQ3:Q3AO4Q27O7S3CQ39Q1~O1Q3<Q1|Q10O1Q1}Q1~Q1~Q20Q3CQ3BO7O8O8Q28Q2<pB2122pB2123pB2124pB0125pB0126Q10Q10Q17Q1?f0f1O2Q1>O2Q15Q16Q1?f1f2O2O2Q1ApB1000pB1000pB1125pB1126f0f\f[f6f7O4pB2127pB212RpB012ZpB012[f1f0O2n2001000000121000000pB012\pB012]f1f0O2n2001000000121000000pB212^pB212_pB212`pB2128pB2129pB212:pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212MpB212apB212bpB212RpB212QO3O6Q11Q10f9Q2GO3f0i2d2E2pB212dpB212dpB212di2e1EpB212epB212ei2f2HcpB012fpB0121pB012ei2g1cpB012gpB012NpB012Oo").
Qed.


Lemma entry_fields : forall ds c,
  let s0 := set_strm ds c in
  ds_level s0 = ds_level ds /\ ds_strategy s0 = ds_strategy ds /\ ds_lit_bufsize s0 = ds_lit_bufsize ds /\ ds_w_size s0 = ds_w_size ds
  /\ ds_status s0 = ds_status ds /\ ds_wrap s0 = ds_wrap ds /\ ds_strstart s0 = ds_strstart ds
  /\ ds_lookahead s0 = ds_lookahead ds /\ ds_block_start s0 = ds_block_start ds
  /\ ds_pending s0 = ds_pending ds /\ ds_bi_valid s0 = ds_bi_valid ds /\ ds_strm s0 = c
  /\ ds_pending_buf s0 = ds_pending_buf ds /\ ds_sym_next s0 = ds_sym_next ds /\ ds_match_available s0 = ds_match_available ds
  /\ ds_match_length s0 = ds_match_length ds /\ ds_match_start s0 = ds_match_start ds.
Proof. intros ds c s0. subst s0. repeat split; reflexivity. Qed.

Lemma zlength_cs_output : forall c, zlength (cs_output c) = Z.of_nat (length (cs_out_rev c)).
Proof. intros c. unfold cs_output, zlength. rewrite rev_append_rev, app_nil_r, length_rev. reflexivity. Qed.

Theorem bcall : forall ds zc flush, HI ds (zc_strm zc) -> dcall_wf zc -> flush = Z_NO_FLUSH \/ flush = Z_FINISH ->
  (flush = Z_NO_FLUSH -> 0 < zlength (zc_input zc) /\ ds_status ds <> FINISH_STATE) ->
  (ds_status ds = FINISH_STATE -> zlength (zc_input zc) = 0) ->
  0 < zc_avail_out zc ->
  zs_total_in (zc_strm zc) + zlength (zc_input zc) < 2 ^ 64 -> zs_total_out (zc_strm zc) + zc_avail_out zc < 2 ^ 64 ->
  let r := deflate_m ds zc flush in
  HI (fst r) (zr_strm (snd r))
  /\ (zr_rc (snd r) = Z_OK \/ (flush = Z_FINISH /\ zr_rc (snd r) = Z_STREAM_END /\ ds_status (fst r) = FINISH_STATE))
  /\ (flush = Z_NO_FLUSH -> ds_status (fst r) <> FINISH_STATE)
  /\ (ds_status (fst r) = FINISH_STATE -> zr_consumed (snd r) = zlength (zc_input zc))
  /\ zs_total_in (zr_strm (snd r)) = zs_total_in (zc_strm zc) + zr_consumed (snd r)
  /\ zs_total_out (zr_strm (snd r)) = zs_total_out (zc_strm zc) + zlength (zr_output (snd r))
  /\ 0 <= zr_consumed (snd r) <= zlength (zc_input zc) /\ 0 <= zlength (zr_output (snd r)) <= zc_avail_out zc
  /\ zstrm_okP (zr_strm (snd r)) /\ bytes_okP (zr_output (snd r))
  /\ (zr_rc (snd r) = Z_OK -> 0 < zr_consumed (snd r) + zlength (zr_output (snd r))).
Proof.
  intros ds zc flush HI0 Hzc HFL HNF HFIN Hao Hti Hto. cbv zeta.
  set (c0 := cstrm_of_call zc). set (IN0 := zs_total_in (zc_strm zc)).
  pose proof (C0OK'_of_call zc Hzc) as HC0. fold c0 in HC0.
  destruct (entry_fields ds c0) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17).
  assert (H0 : DC c0 (set_strm ds c0)) by (split; [apply DD_set_strm; exact (hi_dd _ _ HI0) | subst c0; apply SV_entry; exact Hzc]).
  unfold deflate_m. fold c0.
  set (s0 := set_strm ds c0) in *.
  pose proof H0 as [[D0 X0] V0].
  assert (Ec0 : cs_next_in c0 = 0 /\ cs_avail_in c0 = zlength (zc_input zc) /\ cs_out_rev c0 = [] /\ cs_avail_out c0 = zc_avail_out zc
                /\ cs_total_in c0 = IN0 /\ cs_total_out c0 = zs_total_out (zc_strm zc) /\ arr_len (cs_input c0) = zlength (zc_input zc)).
  { subst c0 IN0. unfold cstrm_of_call. cbn [cs_next_in cs_avail_in cs_out_rev cs_avail_out cs_total_in cs_total_out cs_input].
    rewrite arr_len_of_list. repeat split; reflexivity. }
  destruct Ec0 as (N0 & A0 & O0 & AO0 & TI0 & TO0 & IL0).
  assert (EA0 : Apos IN0 s0 = AposI IN0 ds) by (unfold Apos, AposI; rewrite F12, N0, F8, F7, F9; lia).
  assert (EM0 : Mc s0 = Mloc ds) by (unfold Mc, olen, Mloc; rewrite F12, O0, F10, F11; reflexivity).
  assert (EP0 : paid s0 = paid ds) by (unfold paid; rewrite F5, F6; reflexivity).
  assert (C0 : CI c0 s0 IN0 s0).
  { constructor.
    - split; [exact H0 | reflexivity].
    - rewrite F1. exact (hi_lvl _ _ HI0).
    - rewrite F2. exact (hi_strat _ _ HI0).
    - reflexivity.
    - unfold SHAPE. rewrite F5, F6, F7. exact (hi_shape _ _ HI0).
    - rewrite F5. intros N. apply (COV_same ds s0); try assumption.
      + rewrite F7, F9. reflexivity.
      + unfold nbP. rewrite F9, F4, F7. exact (cv_nb _ (hi_cov _ _ HI0 N)).
      + rewrite F7, F17. reflexivity.
      + exact (hi_cov _ _ HI0 N).
    - rewrite EA0. exact (hi_apos _ _ HI0).
    - rewrite F5. intros E. rewrite AIN_def, F12, A0. exact (HFIN E).
    - apply Z.le_refl.
    - exact (hi_gz _ _ HI0).
    - rewrite F5. exact (hi_ins _ _ HI0). }
  assert (HNF' : flush = Z_NO_FLUSH -> 0 < cs_avail_in c0 /\ ds_status s0 <> FINISH_STATE)
    by (intros F; rewrite A0, F5; exact (HNF F)).
  assert (PRGR : RES c0 s0 (deflate_core s0 flush)).
  { apply (core_prog c0 s0 HC0 F12 D0 flush (conj H0 eq_refl)); [rewrite F2; exact (hi_strat _ _ HI0) | |].
    - destruct HFL as [-> | ->]; unfold Z_NO_FLUSH, Z_FINISH; lia.
    - destruct HFL as [F|F]; [right; split; [exact F | exact (proj1 (HNF' F))] | left; exact F]. }
  pose proof (bcore c0 s0 IN0 HC0 F12 D0 FB_CALL_ok ltac:(rewrite F3; exact (hi_lbs _ _ HI0)) ltac:(rewrite F4; exact (hi_ws _ _ HI0))
                flush C0 HFL HNF' ltac:(rewrite AO0; exact Hao)) as (C1 & RC & NF1).
  destruct PRGR as [_ PRGR].
  destruct (deflate_core s0 flush) as [s1 rc]. cbn [fst snd] in C1, RC, NF1, PRGR |- *.
  unfold zret_of_cs. cbn [zr_strm zr_rc zr_consumed zr_output zstrm_of_cs zs_total_in zs_total_out].
  pose proof (ci_st _ _ _ _ C1) as [[[D1 X1] V1] K1].
  pose proof (sv_nin _ _ V1) as Ni. pose proof (sv_inlen _ _ V1) as Il. pose proof (sv_ain _ _ V1) as Ai.
  pose proof (sv_out _ _ V1) as Ou. pose proof (sv_aout _ _ V1) as Ao. pose proof (sv_tin _ _ V1) as Ti. pose proof (sv_tout _ _ V1) as To.
  rewrite O0 in Ou, To. unfold zlen in Ou, To. cbn [length Z.of_nat] in Ou, To. rewrite IL0 in Il. rewrite AO0 in Ou. rewrite TO0 in To.
  destruct Hzc as ((Hz1 & Hz2 & _) & _).
  
  assert (ETI : cs_total_in (ds_strm s1) = IN0 + cs_next_in (ds_strm s1)).
  { apply wrap64_sub_inj; [| exact Ti | subst IN0; lia].
    pose proof (ci_fwT _ _ _ _ C1) as E. unfold fwT in E. rewrite F12, TI0, N0, Z.sub_0_r in E. exact E. }
  
  assert (ETO : cs_total_out (ds_strm s1) = zs_total_out (zc_strm zc) + Z.of_nat (length (cs_out_rev (ds_strm s1)))).
  { rewrite To. rewrite Z.sub_0_r. apply wrap64_id. lia. }
  rewrite zlength_cs_output.
  split.
  { pose proof (KV_fields _ _ K1) as (Kw & _ & Kl & _).
    assert (EA1 : AposI (cs_total_in (ds_strm s1)) s1 = Apos IN0 s1) by (unfold AposI, Apos; rewrite ETI; reflexivity).
    constructor; unfold zstrm_of_cs; cbn [zs_total_in zs_total_out].
    - exact (conj D1 X1).
    - exact (ci_lvl _ _ _ _ C1).
    - exact (ci_strat _ _ _ _ C1).
    - rewrite Kl, F3. exact (hi_lbs _ _ HI0).
    - rewrite Kw, F4. exact (hi_ws _ _ HI0).
    - exact (ci_shape _ _ _ _ C1).
    - exact (ci_cov _ _ _ _ C1).
    - rewrite EA1. exact (ci_apos _ _ _ _ C1).
    - rewrite EA1, ETO. pose proof (ci_G _ _ _ _ C1) as G. unfold Gs in G. rewrite EA0, EM0, EP0 in G.
      pose proof (hi_budget _ _ HI0) as B. fold IN0 in B. unfold Mc, olen in G. lia.
    - exact (ci_gz _ _ _ _ C1).
    - exact (ci_ins _ _ _ _ C1). }
  split; [exact RC|]. split; [exact NF1|].
  split; [intros E; pose proof (ci_fin _ _ _ _ C1 E) as A; rewrite AIN_def in A; lia|].
  split; [exact ETI|]. split; [exact ETO|]. split; [lia|]. split; [lia|].
  split.
  { unfold zstrm_okP, zstrm_of_cs. cbn [zs_total_in zs_total_out zs_adler zs_data_type].
    split; [exact Ti|]. split; [rewrite ETO; lia|]. split; [exact (sv_adler _ _ V1) | exact (sv_dt _ _ V1)]. }
  split.
  { unfold bytes_okP, cs_output. rewrite rev_append_rev, app_nil_r. apply Forall_rev. exact (sv_outb _ _ V1). }
  intros Erc. destruct (PRGR Erc) as [_ PR]. rewrite A0, AO0 in PR. clear - PR Il Ou Ni Ai Ao Hao. lia.
Qed.


Lemma HI_total_out : forall ds z, HI ds z -> zs_total_out z <= phi0 (zs_total_in z) + 11.
Proof.
  intros ds z H. pose proof (hi_budget _ _ H) as B. pose proof (hi_apos _ _ H) as A. destruct (hi_dd _ _ H) as [D X].
  pose proof (df_pend _ D) as (_ & P & _). pose proof (df_bi _ D) as ((Bv & _) & _).
  pose proof (df_look _ D) as L.
  assert (SB : 0 <= ds_strstart ds - ds_block_start ds).
  { pose proof (dx_ext _ X) as E. rewrite (dmode4 ds (hi_lvl _ _ H) (hi_strat _ _ H)) in E. specialize (E ltac:(lia)). lia. }
  assert (Hm : 0 <= Mloc ds) by (unfold Mloc; pose proof (cdiv8_nonneg (ds_bi_valid ds) Bv); lia).
  assert (Hp : paid ds <= 11) by (unfold paid; destruct (_ =? INIT_STATE), (_ =? FINISH_STATE), (_ <=? 0); lia).
  pose proof (phi0_mono (AposI (zs_total_in z) ds) (zs_total_in z) ltac:(unfold AposI in *; lia)). lia.
Qed.
