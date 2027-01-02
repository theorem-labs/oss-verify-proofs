(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefInflateSafeIT.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InftreesCoverage.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ModelRel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ItDefs.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ItGen.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ItMath.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ItSort.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ItSimPre.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ItSim1.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ItSim2.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ItCover.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ItTable.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ItableModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateSafeT1spec.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefInflateSafeIT () := "I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z8Inftrees5ItCtx00I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z8Inftrees4ItSt00I47Corelib4Init9Datatypes4bool00I47Corelib4Init9Datatypes4prod00I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7arr_getC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z8Inftrees6t_workC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z8Inftrees5t_symK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z8Inftrees8it_matchC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z8Inftrees4x_tyK47Corelib4Init9Datatypes4prod01K47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z3lebC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface5wrap8C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z8Inftrees8it_extraC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z8Inftrees7it_baseK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive01I47Corelib4Init5Logic2eq00I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z8Inftrees6ItStep00C47Corelib4Init9Datatypes4andbC56Stdlib6ZArith6BinInt1Z3eqbC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface6wrap16C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z8Inftrees7t_countC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z8Inftrees5t_lenC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z8Inftrees5x_maxK99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z8Inftrees6ItStep02K99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z8Inftrees4ItSt01C47Corelib4Init9Datatypes4negbC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z8Inftrees<it_incr_backC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z8Inftrees6t_huffC56Stdlib6ZArith6BinInt1Z4landC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface6wrap32C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z8Inftrees6x_lensC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z8Inftrees:x_lens_ofsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z8Inftrees6t_nextC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z8Inftrees6t_currC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z8Inftrees6t_dropC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z8Inftrees5t_lowC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z8Inftrees6t_usedC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface5shl32C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7arr_setC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z8Inftrees7it_fillC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState9code_packC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z8Inftrees5t_tblC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z8Inftrees6x_rootC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z8Inftrees6x_maskC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z8Inftrees=it_not_enoughC56Stdlib6ZArith6BinInt1Z6shiftlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z8Inftrees@it_subtable_currK99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z8Inftrees6ItStep03C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z8Inftrees5t_minK99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z8Inftrees6ItStep01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z8Inftrees7x_tableK47Corelib4Init5Logic2eq01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z8Inftrees7it_step".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Local Ltac bsplit := repeat (apply andb_true_intro; split).
Local Ltac blia := first [apply Z.leb_le | apply Z.ltb_lt | apply Z.eqb_eq]; lia.

Lemma it_step_min : forall x st,
  match it_step x st with ItCont s' | ItBreak s' | ItFail s' => t_min s' end = shl32 1 (t_curr st).
Proof.
  ltac2:(KReplay.run1 (kr_t_RefInflateSafeIT ()) [] "p%1p%2p%3p'2g0000g001Ig002aS10g003AS11g003aS12Q12O2S13g004?S14g004\S15g0059S16Q12g006PS17f0O1g007hS18f0O1O3S19g009?S1:g009]S1;O1O2g00:Bg00;\S1<f1O1O1S1=O2g00=2S1>Q12Q12g00=RS1?Q19O4Q10Q13g00>0Q1=Q19O2Q1>Q12Q12g00>MS1@g00?bQ1<f1O1Q17f0O1g00A<S1AQ19Q1=O2S1BO3O1g00AYQ1<f1O1Q17f0O1Q1BO3O4Q1>Q12Q12Q1:g00C2S1CQ1CQ1CQ1CQ1Cg00CWQ1;O1O1O1O1O1O1O1Q1?O4n0100000020000n0100000020001Q13Q11Q12Q12g00D<S1DQ12g00DVS1EQ12Q11Q12Q12Q1Ef0Q10Q1Eg00F0S1Fg00FNS1Gg00FkS1HQ1AQ16Q12g00HAS1If4O1g00IZS1Jf4O1O3Q1:Q1;O1O2O1S1KQ1?O2S1LQ1GQ1Jf4O1g00K1S1Mf5O1O2S1NO2g00LHS1Og00MbS1PQ10Q12g00O:S1QQ1Gg00OXS1Rg00Q6S1Sf4O1Q1Jf4O1O2S1TQ1?O2O1Q15g00RNS1UQ1Sf4O1Q1AQ1TQ1:Q1;O1O2O2Q1TO2Q1?n0100000020000S1Vg00RlS1WQ15Q18f4O1Q1:Q1;O1O2O1S1XQ10Q12Q1FQ1LQ1QQ1NO1O2Q16Q12g00TBS1Yf5O1Q15g00UZS1Zf5O1Q16Q12Q17f4O1Q1XO3O2O3Q1Jf4O1n0100000020000S1[g00W6S1\f4O1g00XNS1]f4O1g00YfS1^f4O1g00[>S1_f4O1g00\US1`f4O1g00]mS1aQ1:Q1;O1Q1]f4O1O2S1bg00_BS1cQ12Q1If4O1Q1Jf4O1Q1KO4S1dg00`YS1eg00b2S1ff1Q1@Q1AQ1Jf4O1Q1^f4O1O2S1gO1f0O3Q1aQ1:Q1;O1Q1gO2Q1Sf4O1Q1^f4O1Q1\f4O1Q1bg00cQS1hf4O1O7S1iQ17f4O1O<S1jO1Q10Q1EQ1FQ14g00dhS1kf5O1Q1[O2Q1QQ1GQ1UQ1Vg00f@S1lf5O1O2S1mQ1_Q1jO1S1nO2O1O2Q10Q1Eg00gXS1oQ1<f5O1Q1WQ15Q1`Q1jO1g00i7S1pQ1:Q1;O1g00iWS1qQ1dQ1[Q10Q12Q1GQ1^Q1jO1S1rQ1?O2Q1kf5O1Q1rn0100000020001S1sQ1Mf5O1O4S1tO2O2O1S1uO2g00k9S1vQ1PQ1VQ1XQ1[Q15Q1\Q1jO1g00lSS1wQ1jO1S1xO2S1yQ1tQ1sQ1nQ1uQ1xQ1dQ1iQ17Q1jO1O<S1zO1g00mjS1{Q1PQ1VQ1XQ1[Q1yQ1tQ1sQ1mQ1uQ1wQ1zO1Q1dQ1cQ12Q1iQ15g00oDS1|f5O1Q1mO2Q1fQ1tQ1kf5O1Q1AQ1yQ1|f5O1O2O3O4Q17Q1zO1O<O1n0100000020101Q1{Q1jO1n0100000020101i203brkn0112000020101i211xi227here_opi238here_valn2001121000121122123Q1wf0O1Q1wf0O1Q1wf0O1i242s'n011210003101241012410124Q1aQ1:Q1;O1Q1]f2O1O2O3f0Q12Q12Q1FQ1GQ1HQ1AQ16Q12Q1If5O1Q1Jf5O1O3Q1:Q1;O1O2O1S1}Q1?O2S1~Q1GQ1Jf5O1Q1Mf6O1O2S20O2S21Q10Q10Q1DQ12Q1EQ12Q10Q1Ef0Q1OQ1PQ10Q12Q1QQ1GQ1RQ1Sf7O1Q1Jf7O1O2S22Q1?O2O1Q15Q1UQ1Sf7O1Q1AQ22Q1:Q1;O1O2O2Q22O2Q1?n0100000020000S23Q1WQ15Q18f7O1Q1:Q1;O1O2O1S24Q10Q12Q1FQ1GQ1HQ1AQ16Q12Q1If7O1Q1Jf7O1O3Q1:Q1;O1O2O1S25Q1?O2Q1QQ1GQ1Jf7O1Q1Mf8O1O2O1O2Q16Q12Q1Yf8O1Q15Q1Zf8O1Q16Q12Q17f7O1Q24O3O2O3Q1Jf7O1n0100000020000S26Q1\f7O1Q1]f7O1Q1^f7O1Q1_f7O1Q1`f7O1Q1aQ1:Q1;O1Q1]f7O1O2S27Q1cQ12Q1If7O1Q1Jf7O1Q25O4S28Q1eQ1ff3Q1@Q1AQ1Jf7O1Q1^f7O1O2S29O1f2O3Q1aQ1:Q1;O1Q29O2Q1Sf7O1Q1^f7O1Q1\f7O1Q27Q1hf7O1O7S2:Q17f7O1O<S2;O1Q10Q1EQ1FQ14Q1kf8O1Q26O2Q1QQ1GQ1UQ23Q1lf8O1O2S2<Q1_Q2;O1S2=O2O1O2Q10Q1EQ1oQ1<f8O1Q1WQ15Q1`Q2;O1Q1pQ1:Q1;O1Q1qQ28Q26Q10Q12Q1GQ1^Q2;O1S2>Q1?O2Q1kf8O1Q2>n0100000020001S2?Q1Mf8O1O4S2@O2O2O1S2AO2S2BQ1vQ1PQ23Q24Q26Q15Q1\Q2;O1Q1wQ2;O1S2CO2S2DQ2@Q2?Q2=Q2AQ2CQ28Q2:Q17Q2;O1O<S2EO1Q1{Q1PQ23Q24Q26Q2DQ2@Q2?Q2<Q2AQ1wQ2EO1Q28Q1cQ12Q2:Q15Q1|f8O1Q2<O2Q1fQ2@Q1kf8O1Q1AQ2DQ1|f8O1O2O3O4Q17Q2EO1O<O1n0100000020101Q1{Q2;O1n0100000020101n0112000020101Q1wf0O1Q1wf0O1Q1wf0O1n011210003101241012410124Q27O3f0g010]S2FQ12Q1aQ1:Q1;O1Q1]f6O1O2S2GO2Q1FQ14Q1kf7O1Q10Q12Q1FQ1GQ1HQ1AQ16Q12Q1If6O1Q1Jf6O1O3Q1:Q1;O1O2O1S2HQ1?O2Q1QQ1GQ1Jf6O1Q1Mf7O1O2O1O2Q16Q12Q1Yf7O1Q15Q1Zf7O1Q16Q12Q17f6O1Q1WQ15Q18f6O1Q1:Q1;O1O2O1S2IO3O2O3Q1Jf6O1n0100000020000S2JO2Q1QQ1GQ1UQ10Q12Q1QQ1GQ1RQ1Sf6O1Q1Jf6O1O2S2KQ1?O2O1Q15Q1UQ1Sf6O1Q1AQ2KQ1:Q1;O1O2O2Q2KO2Q1?n0100000020000S2LQ1lf7O1O2Q1_Q1PQ2LQ2IQ2JQ1\f6O1Q1]f6O1Q1^f6O1Q1_f6O1Q1`f6O1Q2GQ1cQ12Q1If6O1Q1Jf6O1Q2HO4Q1eQ1ff2Q1@Q1AQ1Jf6O1Q1^f6O1O2S2MO1f1O3Q1aQ1:Q1;O1Q2MO2Q1Sf6O1Q1^f6O1Q1\f6O1Q2GQ1hf6O1O7Q17f6O1O<O1O2O1O2Q10Q10Q1DQ12Q1EQ12Q10Q1Ef0Q10Q1EQ1oQ1<f9O1Q1WQ15Q1`Q1PQ10Q12Q1QQ1GQ1RQ1Sf8O1Q1Jf8O1O2S2NQ1?O2O1Q15Q1UQ1Sf8O1Q1AQ2NQ1:Q1;O1O2O2Q2NO2Q1?n0100000020000S2OQ1WQ15Q18f8O1Q1:Q1;O1O2O1S2PQ10Q12Q1FQ1GQ1HQ1AQ16Q12Q1If8O1Q1Jf8O1O3Q1:Q1;O1O2O1S2QQ1?O2Q1QQ1GQ1Jf8O1Q1Mf9O1O2O1O2Q16Q12Q1Yf9O1Q15Q1Zf9O1Q16Q12Q17f8O1Q2PO3O2O3Q1Jf8O1n0100000020000S2RQ1\f8O1Q1]f8O1Q1^f8O1Q1_f8O1Q1`f8O1Q1aQ1:Q1;O1Q1]f8O1O2S2SQ1cQ12Q1If8O1Q1Jf8O1Q2QO4S2TQ1eQ1ff4Q1@Q1AQ1Jf8O1Q1^f8O1O2S2UO1f3O3Q1aQ1:Q1;O1Q2UO2Q1Sf8O1Q1^f8O1Q1\f8O1Q2SQ1hf8O1O7S2VQ17f8O1O<S2WO1Q1pQ1:Q1;O1Q1qQ2TQ2RQ10Q12Q1GQ1^Q2WO1S2XQ1?O2Q1kf9O1Q2Xn0100000020001S2YQ1Mf9O1O4S2ZO2O2O1S2[O2Q1vQ1PQ2OQ2PQ2RQ15Q1\Q2WO1Q1wQ2WO1S2\O2S2]Q2ZQ2YQ1_Q2WO1Q2[Q2\Q2TQ2VQ17Q2WO1O<S2^O1Q1{Q1PQ2OQ2PQ2RQ2]Q2ZQ2YQ1UQ2OQ1lf9O1O2S2_Q2[Q1wQ2^O1Q2TQ1cQ12Q2VQ15Q1|f9O1Q2_O2Q1fQ2ZQ1kf9O1Q1AQ2]Q1|f9O1O2O3O4Q17Q2^O1O<O1n0100000020101Q1{Q2WO1n0100000020101Q1wf0O1Q1wf0O1Q1wf0O1n011210003101241012410124Q2SO3f0Q2BQ10Q10Q1DQ12Q1EQ12Q10Q1Ef0Q1vQ1PQ10Q12Q1QQ1GQ1RQ1Sf9O1Q1Jf9O1O2S2`Q1?O2O1Q15Q1UQ1Sf9O1Q1AQ2`Q1:Q1;O1O2O2Q2`O2Q1?n0100000020000S2aQ1WQ15Q18f9O1Q1:Q1;O1O2O1S2bQ10Q12Q1FQ1GQ1HQ1AQ16Q12Q1If9O1Q1Jf9O1O3Q1:Q1;O1O2O1S2cQ1?O2Q1QQ1GQ1Jf9O1Q1Mf:O1O2O1O2Q16Q12Q1Yf:O1Q15Q1Zf:O1Q16Q12Q17f9O1Q2bO3O2O3Q1Jf9O1n0100000020000S2dQ15Q1\Q1PQ2aQ2bQ2dQ1\f9O1Q1]f9O1Q1^f9O1Q1_f9O1Q1`f9O1Q1aQ1:Q1;O1Q1]f9O1O2S2eQ1cQ12Q1If9O1Q1Jf9O1Q2cO4S2fQ1eQ1ff5Q1@Q1AQ1Jf9O1Q1^f9O1O2S2gO1f4O3Q1aQ1:Q1;O1Q2gO2Q1Sf9O1Q1^f9O1Q1\f9O1Q2eQ1hf9O1O7S2hQ17f9O1O<S2iO1Q1wQ2iO1S2jO2S2kQ1qQ2fQ2dQ10Q12Q1GQ1^Q2iO1S2lQ1?O2Q1kf:O1Q2ln0100000020001S2mQ1Mf:O1O4S2nQ2mQ1_Q2iO1Q1WQ15Q1`Q2iO1Q1pQ1:Q1;O1Q2nO2O2O1S2oQ2jQ2fQ2hQ17Q2iO1O<S2pO1Q1{Q1PQ2aQ2bQ2dQ2kQ2nQ2mQ1UQ2aQ1lf:O1O2S2qQ2oQ1wQ2pO1Q2fQ1cQ12Q2hQ15Q1|f:O1Q2qO2Q1fQ2nQ1kf:O1Q1AQ2kQ1|f:O1O2O3O4Q17Q2pO1O<O1n0100000020101Q1wf0O1Q1wf0O1Q1wf0O1n011210003101241012410124Q2eO3f0Q2FQ12Q2SO2S2rQ2ri251bn0112501020000pB2125Q2FQ12Q27O2n0112501020100pB2125n0112501020001pB2125Q1DQ12Q1EQ12Q10Q1EQ21Q1OQ1PQ10Q12Q1QQ1GQ1RQ1Sf5O1Q1Jf5O1O2S2sQ1?O2O1Q15Q1UQ1Sf5O1Q1AQ2sQ1:Q1;O1O2O2Q2sO2Q1?n0100000020000S2tQ1WQ15Q18f5O1Q1:Q1;O1O2O1S2uQ10Q12Q1FQ1~Q1QQ20O1O2Q16Q12Q1Yf6O1Q15Q1Zf6O1Q16Q12Q17f5O1Q2uO3O2O3Q1Jf5O1n0100000020000S2vQ1\f5O1Q1]f5O1Q1^f5O1Q1_f5O1Q1`f5O1Q1aQ1:Q1;O1Q1]f5O1O2S2wQ1cQ12Q1If5O1Q1Jf5O1Q1}O4S2xQ1eQ1ff1Q1@Q1AQ1Jf5O1Q1^f5O1O2S2yO1f0O3Q1aQ1:Q1;O1Q2yO2Q1Sf5O1Q1^f5O1Q1\f5O1Q2wQ1hf5O1O7S2zQ17f5O1O<S2{O1Q10Q1EQ1FQ14Q1kf6O1Q2vO2Q1QQ1GQ1UQ2tQ1lf6O1O2S2|Q1_Q2{O1S2}O2O1O2Q10Q1EQ1oQ1<f6O1Q1WQ15Q1`Q2{O1Q1pQ1:Q1;O1Q1qQ2xQ2vQ10Q12Q1GQ1^Q2{O1S2~Q1?O2Q1kf6O1Q2~n0100000020001S30Q1Mf6O1O4S31O2O2O1S32O2Q1vQ1PQ2tQ2uQ2vQ15Q1\Q2{O1Q1wQ2{O1S33O2S34Q31Q30Q2}Q32Q33Q2xQ2zQ17Q2{O1O<S35O1Q1{Q1PQ2tQ2uQ2vQ34Q31Q30Q2|Q32Q1wQ35O1Q2xQ1cQ12Q2zQ15Q1|f6O1Q2|O2Q1fQ31Q1kf6O1Q1AQ34Q1|f6O1O2O3O4Q17Q35O1O<O1n0100000020101Q1{Q2{O1n0100000020101n0112000020101Q1wf0O1Q1wf0O1Q1wf0O1n011210003101241012410124Q2wO3ei264hvalpB0126i273hoppB0127f1f0O2i281pi291zn2001128010121129129i2:1ypB212:Q1DQ12Q1EQ12g0117f1f0O2Q1wf0O1Q1wf0O1Q1wf0O1n011210003101241012410124Q1aQ1:Q1;O1Q1]f0O1O2O3ei2;2stpB012;pB0121o").
Qed.

Section T1.
  Variable ty : codetype.
Variable lens : arr.
Variable lens_ofs : Z.
Variable codes : Z.
Variable ll : list Z.
Variable wl : list Z.
Variable table : Z.
Variable bits : Z.
Variable tbl : arr.
Variable work : arr.
  Hypothesis Hcodes : 0 <= codes <= 288.
  Hypothesis Hlens : forall i, lens_ofs <= i < lens_ofs + codes -> 0 <= arr_get lens i <= 15.
  Hypothesis Ell : ll = lens_list lens lens_ofs codes.
  Hypothesis Ewl : wl = wl_of ll.
  Hypothesis Hty : ty_ok ty ll bits.
  Hypothesis Hbits : 1 <= bits <= 15.
  Hypothesis HWN : codes <= arr_len work.
  Hypothesis HWN2 : arr_len work <= 65536.
  Hypothesis Hofs : 0 <= lens_ofs.
  Hypothesis HLN : lens_ofs + codes <= arr_len lens.
  Hypothesis Htable : 0 <= table.
  Hypothesis HTN : table + it_room ty <= arr_len tbl.

  Let HW := HW lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl.
  Let HL := HL lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl.
  Let Hll' := ItSimPre.Hll lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl.

  Local Notation W := (W wl).
  Local Notation NZ := (NZ wl).
  Local Notation MAXL := (MAXL wl).
  Local Notation MINL := (MINL wl).
  Local Notation len_at := (len_at wl).
  Local Notation rank_at := (rank_at wl).
  Local Notation hf := (hf wl).
  Local Notation wsym := (wsym wl ll).

  Lemma NC_ll' : NC ll = codes.
  Proof. exact (NC_ll lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl). Qed.

  Lemma Hty' : ty = CODES -> codes <= 19.
  Proof. intros ->. cbn [ty_ok] in Hty. rewrite NC_ll' in Hty. lia. Qed.

  Lemma NZC : NZ <= codes.
  Proof. exact (NZ_le_codes lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl). Qed.

  Lemma room2 : 2 <= it_room ty <= 852.
  Proof. destruct ty; cbn [it_room]; unfold ENOUGH_LENS, ENOUGH_DISTS; lia. Qed.

  Lemma match_ok : forall w, 0 <= w < codes ->
    (if w + 1 <? it_match ty then true
     else if it_match ty <=? w then w - it_match ty <? it_ext_len ty (arr_len work) else true) = true.
  Proof.
    intros w Hw. pose proof Hty as T. pose proof NC_ll' as E. destruct ty; cbn [it_match it_ext_len ty_ok] in *.
    - rewrite E in T. destruct (Z.ltb_spec (w + 1) 20); [reflexivity | lia].
    - rewrite E in T. destruct (Z.ltb_spec (w + 1) 257); [reflexivity|]. destruct (Z.leb_spec 257 w); [| reflexivity]. blia.
    - rewrite E in T. destruct (Z.ltb_spec (w + 1) 0); [reflexivity|]. destruct (Z.leb_spec 0 w); [| reflexivity]. blia.
  Qed.

  Lemma sort_ok : forall O, arr_len O = 16 -> (forall l, 1 <= l <= 15 -> arr_get O l = OFF wl l) ->
    it_sort_ok lens lens_ofs codes O (arr_len work) = true.
  Proof.
    intros O HOL HO. unfold it_sort_ok. pose proof NZC as NZC0. pose proof Hll' as FL.
    enough (G : (fun sym st =>
                   arr_len (fst st) = 16 /\
                   (forall l, 1 <= l <= 15 -> arr_get (fst st) l = OFF wl l + countz l (firstn (Z.to_nat sym) ll)) /\
                   snd st = true) codes
                (forZ 0 codes (fun sym st => let '(offs, ok) := st in
                   let l := arr_get lens (lens_ofs + sym) in
                   if negb (l =? 0) then
                     let o := arr_get offs l in (arr_set offs l (wrap16 (o + 1)), ok && ((0 <=? o) && (o <? arr_len work)))
                   else (offs, ok)) (O, true))).
    { cbn beta in G. destruct G as [_ [_ G]]. exact G. }
    apply forZ_ind.
    - intros i [offs ok] Hi [L [G E]]. cbn [fst snd] in L, G, E. cbn zeta. subst ok.
      pose proof (Hlens (lens_ofs + i) ltac:(lia)) as R.
      rewrite <- (LofS_ll lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl i) by lia.
      rewrite <- (LofS_ll lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl i) in R by lia.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      destruct (Z.eqb_spec (LofS ll i) 0) as [Z0|NZ0]; cbn [negb fst snd].
      + split; [exact L|]. split; [|reflexivity]. intros l Hl.
        rewrite countz_firstn_S by (rewrite (ll_length lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl); lia).
        replace (nth (Z.to_nat i) ll 0) with (LofS ll i) by reflexivity. rewrite Z0.
        destruct (Z.eqb_spec l 0); [lia|]. rewrite G by lia. lia.
      + pose proof (sidx_range ll FL i ltac:(rewrite NC_ll'; lia) NZ0) as [SR LR].
        unfold sidx in SR. rewrite <- Ewl in SR. rewrite <- G in SR by lia.
        pose proof (OFF_mono wl HW HL (LofS ll i + 1) 16 ltac:(lia)) as M. rewrite (NZ_eq wl HW HL) in NZC0.
        pose proof (OFF_nonneg wl HW HL (LofS ll i)) as ON.
        split; [rewrite arr_len_set; exact L|]. split.
        * intros l Hl. rewrite arr_get_set. unfold arr_inb. rewrite L.
          rewrite countz_firstn_S by (rewrite (ll_length lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl); lia).
          replace (nth (Z.to_nat i) ll 0) with (LofS ll i) by reflexivity.
          destruct (Z.eqb_spec (LofS ll i) l) as [EQ|NE].
          -- rewrite <- EQ. destruct (Z.leb_spec 0 (LofS ll i)); [|lia]. destruct (Z.ltb_spec (LofS ll i) 16); [|lia]. cbn [andb].
             rewrite Z.eqb_refl. rewrite wrap16_small by lia. rewrite G by lia. lia.
          -- cbn [andb]. destruct (Z.eqb_spec l (LofS ll i)); [congruence|]. rewrite G by lia. lia.
        * cbn [andb]. apply andb_true_intro. split; blia.
    - cbn [fst snd]. split; [exact HOL|]. split; [|reflexivity]. intros l Hl. rewrite HO by lia.
      change (firstn (Z.to_nat 0) ll) with (@nil Z). rewrite countz_nil. lia.
    - lia.
  Qed.

  Section Loop.
    Variable root : Z.
    Hypothesis Hroot : MINL <= root <= MAXL.
    Hypothesis HM1 : 1 <= MAXL.
    Hypothesis HK : TM wl MAXL <= 2 ^ MAXL.
    Hypothesis Eroot : root = ROOT wl bits.
    Hypothesis NE0 : it_not_enough ty (2 ^ root) = false.

    Local Notation noff := (noff wl root).
    Local Notation curr := (curr wl root).
    Local Notation used := (used wl root).
    Local Notation drop := (drop wl root).
    Local Notation low := (low wl root).
    Local Notation Pfx := (Pfx wl root).
    Local Notation islong := (islong wl root).
    Local Notation newtable := (newtable wl root).
    Local Notation XX := (X ty lens lens_ofs wl table root).
    Local Notation SM := (StM ll wl table root).

    Lemma codes_flat : forall k, ty = CODES -> 0 <= k < NZ -> islong k = false /\ used k = 2 ^ root /\ root <= 7.
    Proof.
      intros k Hc Hk. subst ty.
      destruct (codes_short wl ll bits Hll' Ewl Hbits Hty HM1) as [E7 M7]. rewrite <- Eroot in E7.
      pose proof (len_at_range wl HW HL k Hk) as LR.
      assert (HS : islong k = false) by (unfold ItDefs.islong; apply Z.ltb_ge; lia).
      destruct (lay_inv wl HW HL root Hroot HM1 k Hk) as [LI _]. destruct (LI HS) as [_ [_ U]].
      split; [exact HS|]. split; [exact U | lia].
    Qed.

    Lemma root_room : 2 ^ root <= it_room ty.
    Proof.
      pose proof (root_range wl HW HL root Hroot HM1) as RR. pose proof (NZ_pos wl HW HL HM1) as NP.
      destruct (codetype_eqb ty CODES) eqn:TC.
      - assert (E : ty = CODES) by (destruct ty; cbn in TC; congruence).
        destruct (codes_flat 0 E ltac:(lia)) as (_ & _ & R7). rewrite E. cbn [it_room].
        change 128 with (2 ^ 7). apply Z.pow_le_mono_r; lia.
      - apply (room_enough wl ll bits Hll' Ewl Hbits ty); [exact NE0 | destruct ty; cbn in TC; congruence].
    Qed.

    Lemma used_room : forall k, 0 <= k < NZ -> it_not_enough ty (used k) = false -> used k <= it_room ty.
    Proof.
      intros k Hk Hne. destruct (codetype_eqb ty CODES) eqn:TC.
      - assert (E : ty = CODES) by (destruct ty; cbn in TC; congruence).
        destruct (codes_flat k E Hk) as (_ & U & _). rewrite U. exact root_room.
      - apply (room_enough wl ll bits Hll' Ewl Hbits ty); [exact Hne | destruct ty; cbn in TC; congruence].
    Qed.

    Lemma trip_ok : forall k st, 0 <= k < NZ -> SM k st -> 0 <= t_min st <= 32768 ->
      it_not_enough ty (used k) = false ->
      it_trip_ok XX (arr_len work) (arr_len lens) (arr_len tbl) st = true.
    Proof.
      intros k st Hk SMk Hmin Hne.
      pose proof (trip_spec ty lens lens_ofs codes ll wl table root Hcodes Hlens Ell Ewl Hroot HM1 HK Hty' k st Hk SMk) as TS.
      pose proof (root_range wl HW HL root Hroot HM1) as RR.
      pose proof (len_at_spec wl HW HL k Hk) as [L1 _].
      pose proof (rank_at_spec wl HW HL k Hk) as RK.
      pose proof (curr_range wl HW HL root Hroot HM1 k Hk) as [CR1 [CR2 CR3]].
      pose proof (used_eq wl HW HL root Hroot HM1 k Hk) as UE.
      pose proof (used_room k Hk Hne) as UR. pose proof room2 as R2. pose proof root_room as RRm.
      pose proof (hf_div_bound wl root HW HL Hroot HM1 HK k Hk) as HB.
      pose proof (rev_bound (len_at k) (code wl k) ltac:(lia)) as HFB. rewrite <- (hf_spec wl HW HL HK k Hk) in HFB.
      pose proof (pow2_le_15 (len_at k) ltac:(lia)) as P1. pose proof (pow2_le_15 (curr k) ltac:(lia)) as P2.
      pose proof (wsym_facts ty lens lens_ofs codes ll wl root Hcodes Hlens Ell Ewl Hroot HM1 HK Hty' k Hk) as [WR WL].
      pose proof NZC as NZC0.
      assert (Hdrop : 0 <= drop k <= root /\ drop k <= len_at k).
      { unfold ItDefs.drop. destruct (islong k) eqn:E; [unfold ItDefs.islong in E; apply Z.ltb_lt in E; lia | lia]. }
      assert (WB : W (len_at k) <= NZ).
      { pose proof (OFF_mono wl HW HL (len_at k + 1) 16 ltac:(lia)) as M. rewrite (OFF_step wl HW HL) in M by lia.
        pose proof (OFF_nonneg wl HW HL (len_at k)). rewrite <- (NZ_eq wl HW HL) in M. lia. }
      destruct st as [huff sym len next cur drp lw usd mn cnt tb wk].
      destruct SMk as (Eh & Es & El & En & Ec & Ed & Elw & Eu & Lc & Hc & Hw).
      cbn [t_huff t_sym t_len t_next t_curr t_drop t_low t_used t_min t_count t_tbl t_work] in *.
      subst huff sym len next cur drp lw usd.

      assert (CC : (if (W (len_at k) - rank_at k - 1 =? 0) && negb (len_at k =? MAXL)
                    then (k + 1 <? arr_len work) && (0 <=? arr_get wk (k + 1)) && (0 <=? lens_ofs + arr_get wk (k + 1))
                         && (lens_ofs + arr_get wk (k + 1) <? arr_len lens)
                         && ((1 <=? arr_get lens (lens_ofs + arr_get wk (k + 1))) && (arr_get lens (lens_ofs + arr_get wk (k + 1)) <=? 15))
                    else true) = true).
      { destruct (Z.eqb_spec (W (len_at k) - rank_at k - 1) 0) as [Hc0|Hc0]; [| reflexivity].
        destruct (Z.eqb_spec (len_at k) MAXL) as [HlM|HlM]; cbn [andb negb]; [reflexivity|].
        pose proof (last_iff wl HW HL k Hk) as LI.
        assert (Hk1 : k + 1 < NZ) by (destruct (Z.eq_dec k (NZ - 1)) as [E|E]; [apply proj1 in LI; specialize (LI E); lia | lia]).
        rewrite (Hw (k + 1)) by lia.
        pose proof (wsym_facts ty lens lens_ofs codes ll wl root Hcodes Hlens Ell Ewl Hroot HM1 HK Hty' (k + 1) ltac:(lia)) as [WR1 WL1].
        rewrite <- (LofS_ll lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl (wsym (k + 1))) by lia.
        rewrite WL1. pose proof (len_at_spec wl HW HL (k + 1) ltac:(lia)) as [L2 _].
        bsplit; blia. }
      unfold it_trip_ok. cbv zeta.
      lazymatch goal with |- context [it_step ?x ?s] => destruct (it_step x s) as [st'|st'|st'] end.
      all: cbv beta iota delta [t_huff t_sym t_len t_next t_curr t_drop t_low t_used t_min t_count t_tbl t_work
                               x_ty x_lens x_lens_ofs x_table x_root x_max x_mask ItSim2.X].
      all: rewrite (Hw k Hk).
      all: rewrite (Hc (len_at k)) by lia.
      all: rewrite (REM_self ty lens lens_ofs codes ll wl root Hcodes Hlens Ell Ewl Hroot HM1 HK Hty' k Hk).
      all: rewrite (wrap16_small (W (len_at k) - rank_at k - 1)) by lia.
      all: rewrite Z.shiftr_div_pow2 by lia. all: rewrite !Z.shiftl_1_l.
      all: rewrite (match_ok (wsym k) WR).
      all: rewrite CC.

      1: { destruct TS as (Hk1 & Hfa & SM' & _ & _).
           destruct st' as [huff' sym' len' next' cur' drp' lw' usd' mn' cnt' tb' wk'].
           destruct SM' as (_ & _ & _ & En' & Ec' & _ & Elw' & _).
           cbn [t_huff t_sym t_len t_next t_curr t_drop t_low t_used t_min t_count t_tbl t_work] in *.
           subst next' cur' lw'.
           pose proof (curr_range wl HW HL root Hroot HM1 (k + 1) ltac:(lia)) as [CS1 _].
           destruct (newtable (k + 1)) eqn:HN.
           - pose proof (lay_S_new wl HW HL root Hroot HM1 k ltac:(lia) HN) as [En1 _].
             pose proof (drop_low_new ty lens lens_ofs codes ll wl root Hcodes Hlens Ell Ewl Hroot HM1 HK Hty' k HN) as [_ Elo1].
             rewrite En1, Elo1.
             pose proof (rev_bound root (Pfx (k + 1)) ltac:(lia)) as RB.
             match goal with |- _ && (if ?c then _ else _) = true => destruct c end; bsplit; try blia; reflexivity.
           - pose proof (lay_same_proj wl HW HL root Hroot HM1 k ltac:(lia) HN) as [En1 _].
             pose proof (drop_low_same ty lens lens_ofs codes ll wl root Hcodes Hlens Ell Ewl Hroot HM1 HK Hty' k ltac:(lia) Hk1 HN) as [_ Elo1].
             rewrite En1, Elo1, !Z.eqb_refl. cbn [negb orb]. bsplit; try blia; reflexivity. }
      all: bsplit; try blia; try reflexivity.
      all: match goal with |- ?g => idtac "TRIPLEFT" g end.
    Qed.

    Hypothesis Hinc : 0 < LEFT wl -> codetype_eqb ty CODES = false /\ MAXL = 1.

    Lemma loop_ok : forall n k st, 0 <= k < NZ -> SM k st -> 0 <= t_min st <= 32768 ->
      it_not_enough ty (used k) = false ->
      (forall j, 0 <= j < k -> fails_at wl root ty j = false) ->
      NZ - k <= Z.of_nat n ->
      it_loop_ok n XX (arr_len work) (arr_len lens) (arr_len tbl) st = true.
    Proof.
      induction n as [|n IH]; intros k st Hk SMk Hmin Hne Hnf Hf; [change (Z.of_nat 0%nat) with 0 in Hf; lia|].
      rewrite it_loop_ok_S. rewrite (trip_ok k st Hk SMk Hmin Hne). cbn [andb].
      pose proof (trip_spec ty lens lens_ofs codes ll wl table root Hcodes Hlens Ell Ewl Hroot HM1 HK Hty' k st Hk SMk) as TS.
      pose proof (it_step_min XX st) as TMIN.
      pose proof (root_range wl HW HL root Hroot HM1) as RR.
      pose proof (curr_range wl HW HL root Hroot HM1 k Hk) as [CR1 _].
      pose proof SMk as (_ & _ & _ & _ & Ec & _).
      destruct (it_step XX st) as [st'|st'|st'].
      -
        destruct TS as (Hk1 & Hfa & SM' & _ & _).
        apply (IH (k + 1)); [lia | exact SM' | | | | rewrite Nat2Z.inj_succ in Hf; lia].
        + rewrite TMIN, Ec, shl32_pow2 by lia. pose proof (pow2_le_15 (curr k) ltac:(lia)). lia.
        + unfold ItDefs.fails_at in Hfa. destruct (Z.ltb_spec (k + 1) NZ); [|lia]. cbn [andb] in Hfa.
          destruct (newtable (k + 1)) eqn:HN; cbn [andb] in Hfa; [exact Hfa|].
          pose proof (lay_same_proj wl HW HL root Hroot HM1 k ltac:(lia) HN) as (_ & _ & EU). rewrite EU. exact Hne.
        + intros j Hj. destruct (Z.eq_dec j k) as [->|NE]; [exact Hfa | apply Hnf; lia].
      -
        destruct TS as (Hk1 & Eh & _ & _ & En & _ & _ & _). rewrite Eh, En.
        destruct (Z.eqb_spec (hf NZ) 0) as [Z0|Z0]; cbn [negb]; [reflexivity|].
        pose proof (LEFT_sign wl HW HL) as [LS1 [LS2 LS3]].
        destruct (Z.eq_dec (LEFT wl) 0) as [HC0|HC0].
        { exfalso. apply Z0. apply (hf_NZ_complete wl root ty HW HL Hroot HM1 HK (proj1 LS2 HC0)); [| exact NE0].
          intros j Hj. apply Hnf. lia. }
        assert (HLp : 0 < LEFT wl) by lia.
        destruct (Hinc HLp) as [TC HMx].
        destruct (incomplete_facts wl ll bits Hll' Ewl Hbits HLp HMx) as (Emin & W1 & NZ1 & R1 & _).
        rewrite <- Eroot in R1.
        assert (Ek : k = 0) by lia. subst k.
        pose proof (len_at_0 wl HW HL HM1) as EL. rewrite Emin in EL.
        assert (Ehf1 : hf 1 = 1).
        { unfold ItDefs.hf. cbn [Z.eqb]. change (1 - 1) with 0. rewrite (code_0 wl HW HL HM1), EL. reflexivity. }
        rewrite NZ1, Ehf1. unfold ItDefs.noff. rewrite (lay_0 wl HW HL root Hroot HM1). cbn [fst].
        pose proof room2 as R2. bsplit; blia.
      - reflexivity.
    Qed.
  End Loop.

  Theorem it_safe_main : it_safe ty lens lens_ofs codes tbl table bits work = true.
  Proof.
    pose proof (count_spec lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl) as [CL CC].
    set (C := CNT lens lens_ofs codes) in CL, CC.
    pose proof (MAXL_spec wl HW HL) as [M1 [M2 M3]]. pose proof room2 as R2. pose proof NZC as NZC0.
    unfold it_safe, itm_count. change (it_count lens lens_ofs codes (it_zero_count (arr_make 16 0))) with C.
    cbv zeta. unfold itm_max. rewrite (find_max_spec lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl C CC).
    replace ((0 <=? codes) && (codes <=? arr_len work) && (arr_len work <=? 65536)) with true by (symmetry; bsplit; blia).
    cbn [andb].
    destruct (Z.eqb_spec MAXL 0) as [HM0|HM0]; [bsplit; blia|].
    assert (HM1 : 1 <= MAXL) by lia.
    unfold itm_min. rewrite (find_min_spec lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl C CC HM1).
    unfold itm_reject. rewrite (left_check_spec lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl C CC).
    pose proof (LEFT_sign wl HW HL) as [LS1 [LS2 LS3]].
    destruct (Z.ltb_spec (LEFT wl) 0) as [HL0|HL0]; [reflexivity|].
    assert (HK : TM wl MAXL <= 2 ^ MAXL) by lia.
    destruct ((0 <? LEFT wl) && (codetype_eqb ty CODES || negb (MAXL =? 1))) eqn:Hrej; [reflexivity|].
    assert (Hinc : 0 < LEFT wl -> codetype_eqb ty CODES = false /\ MAXL = 1).
    { intros HLp. destruct (Z.ltb_spec 0 (LEFT wl)); [|lia]. cbn [andb] in Hrej.
      apply Bool.orb_false_iff in Hrej as [A B]. apply Bool.negb_false_iff in B. apply Z.eqb_eq in B. split; assumption. }
    pose proof (offs_spec lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl C CC) as [OL OC].
    unfold itm_offs. change (it_offs C (arr_make 16 0)) with (OFS C). set (O := OFS C) in OL, OC |- *.
    rewrite (sort_ok O OL OC). cbn [andb].
    assert (ER : itm_root bits MAXL MINL = ROOT wl bits).
    { pose proof (MINL_spec wl HW HL HM1) as [A _]. unfold itm_root, ROOT.
      destruct (Z.ltb_spec MAXL bits); [destruct (Z.ltb_spec MAXL MINL) | destruct (Z.ltb_spec bits MINL)]; lia. }
    rewrite ER. pose proof (ROOT_range ty lens lens_ofs codes ll wl bits Hcodes Hlens Ell Ewl Hty' Hbits HM1) as RR.
    set (root := ROOT wl bits) in *.
    pose proof (root_range wl HW HL root RR HM1) as RR2.
    unfold itm_used. rewrite shl32_pow2 by lia.
    destruct (it_not_enough ty (2 ^ root)) eqn:NE0; [reflexivity|].
    pose proof (root_room root RR HM1 eq_refl NE0) as RRm.
    replace ((0 <=? table) && (table + 2 ^ root <=? arr_len tbl)) with true by (symmetry; bsplit; blia). cbn [andb].
    unfold itm_ctx, itm_used. rewrite shl32_pow2 by lia.
    change (mkItCtx ty lens lens_ofs table root MAXL (2 ^ root - 1)) with (X ty lens lens_ofs wl table root).
    unfold itm_work, itm_st0, itm_used. rewrite (sort_spec lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl O work OL OC).
    rewrite shl32_pow2 by lia.
    pose proof (NZ_pos wl HW HL HM1) as NP.
    apply (loop_ok root RR HM1 HK eq_refl NE0 Hinc (Z.to_nat (codes + 1)) 0); [lia | | | | intros j Hj; lia | rewrite Z2Nat.id by lia; lia].
    - unfold StM. cbn [t_huff t_sym t_len t_next t_curr t_drop t_low t_used t_count t_work].
      pose proof (lay_inv wl HW HL root RR HM1 0 ltac:(lia)) as [LI _].
      assert (HS : islong wl root 0 = false).
      { unfold islong. rewrite (len_at_0 wl HW HL HM1). apply Z.ltb_ge. lia. }
      destruct (LI HS) as [N0 [C0 U0]]. rewrite N0, C0, U0. unfold ItDefs.drop, ItDefs.low. rewrite HS.
      rewrite (len_at_0 wl HW HL HM1).
      repeat split; try reflexivity; try lia.
      + intros l Hl. rewrite CC by lia. unfold REM. rewrite (len_at_0 wl HW HL HM1).
        pose proof (MINL_spec wl HW HL HM1) as [A [B D]]. unfold rank_at. rewrite (len_at_0 wl HW HL HM1).
        rewrite (OFF_below_MINL wl HW HL MINL) by lia.
        destruct (Z.ltb_spec l MINL); [apply D; lia|]. destruct (Z.eqb_spec l MINL); [subst; lia | reflexivity].
      + intros j Hj. rewrite Ewl in Hj |- *. apply (sorted_work ll Hll'); [|exact Hj].
        pose proof (NZ_le_NC ll Hll') as NN. rewrite NC_ll' in NN. lia.
    - cbn [t_min]. clear; lia.
    - unfold ItDefs.used. rewrite (lay_0 wl HW HL root RR HM1). cbn [snd]. exact NE0.
  Qed.
End T1.

Theorem it_safe_intro : IT_SAFE_INTRO.
Proof.
  intros ty lens lens_ofs codes tbl table bits work Hcodes HWN HWN2 Hofs HLN Hlens Hty Hbits Htable HTN.
  exact (it_safe_main ty lens lens_ofs codes (lens_list lens lens_ofs codes) (wl_of (lens_list lens lens_ofs codes))
           table bits tbl work Hcodes Hlens eq_refl eq_refl Hty Hbits HWN HWN2 Hofs HLN Htable HTN).
Qed.
