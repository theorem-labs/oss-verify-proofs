(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_infl_a_dist.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_ikit Z_infl_defs Z_infl_defs2 Z_infl_pure Z_infl_pure2 Zh_kit Z_infl_c_defs Z_infl_c_pure Z_infl_c_tab Z_infl_a_match Z_infl_a_distext Z_infl_a_dist1.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg ZIface InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY RefInflateArmLib RefInflateOkb RefInflateA_DIST1 RefInflateA_DIST2 RefInflateA_DIST RefInflateSafeOK RefInflateSafeOK2 InffastMem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Z_infl_a_dist () := "I47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P7Z_dview:le4_wz_modC45stdpp9bitvector;definitions7Z_to_bvK47Corelib7Numbers7BinNums1N02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C56Stdlib6ZArith6BinInt1Z3addC45stdpp9bitvector;definitions8bv_swrapC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7swrap32C47Corelib4Init5Logic8eq_ind_rC45stdpp9bitvector;definitions7bv_wrapI47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z3powK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface6wrap32C56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic3notK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib4Init9Datatypes4list02I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega:ZMicromega;ZArithProof01K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op201K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr02K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findI47Corelib4Init5Logic5False00C56Stdlib6ZArith6BinInt1Z4of_NC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface:wrap32_modC45stdpp9bitvector;definitions;bv_unsignedC45stdpp9bitvector;definitions@Z_to_bv_unsigned".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Lemma land64_cases : forall op, 0 <= op < 256 -> 0 <= Z.land op 64 <= 64.
Proof.
  intros op Hop.
  assert (H : forallb (fun i : nat => (0 <=? Z.land (Z.of_nat i) 64) && (Z.land (Z.of_nat i) 64 <=? 64)) (seq 0 256) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in H. specialize (H (Z.to_nat op) ltac:(apply in_seq; lia)). rewrite Z2Nat.id in H by lia.
  apply andb_prop in H. destruct H as [H1 H2]. apply Z.leb_le in H1, H2. lia.
Qed.
Lemma land15_range : forall op, 0 <= Z.land op 15 < 16.
Proof. intros op. change 15 with (Z.ones 4). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. Qed.
Lemma land32_cases : forall op, 0 <= op < 256 -> 0 <= Z.land op 32 <= 32.
Proof.
  intros op Hop.
  assert (H : forallb (fun i : nat => (0 <=? Z.land (Z.of_nat i) 32) && (Z.land (Z.of_nat i) 32 <=? 32)) (seq 0 256) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in H. specialize (H (Z.to_nat op) ltac:(apply in_seq; lia)). rewrite Z2Nat.id in H by lia.
  apply andb_prop in H. destruct H as [H1 H2]. apply Z.leb_le in H1, H2. lia.
Qed.

Lemma le4_back_add2 : forall b l h, le4 (wz (bv_swrap 32 b + l + h)) = le4 (wz (swrap32 (swrap32 (b + l) + h))).
Proof.
  ltac2:(KReplay.run1 (kr_t_Z_infl_a_dist ()) [] "p%1p%2p%3p'2g0000S10Q10Q10g000Ng001ig002OS11g002mS12Q12Q12Q12Q12Q12g003RS13O1O1S14O1S15O1S16O1S17O1S18O1S19g0047S1:Q1:g004TS1;Q11Q17O1S1<f2O2f1O2f0O2S1=O2S1>g005;S1?Q1:Q1?Q1:f2f1O2S1@O1f0O2O1S1Ag006RS1BQ10g0070S1CQ19Q1=O2S1DQ10g007VS1EQ10g0080S1Ff0g008PS1Gg008mS1HQ12Q13O1O1S1IQ1HQ17O1O2S1JO2Q1FQ1?Q1:Q1?Q1:f3f2O2O1f1O2O1Q1JO2O3i201zpB0120Q1BQ10Q1FQ1:Q1:g009KS1Kg009hS1LQ1:Q1@Q1HQ12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q18O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1MO1S1NO2S1OO1S1PQ1NO2f0O2Q1NO2S1QQ1JO2Q10Q1EQ10Q1FQ1CQ19Q1:Q1:Q1;Q1<f3O2f2O2f1O2O2Q1JO2S1RQ1FQ1Kf0Q1NO2S1SQ1JO2O3pB0120Q1BQ10Q1FQ1OQ1JO2S1TQ10Q1EQ10Q1RQ1FQ1KQ1FQ1:Q1:Q1Sf1O2Q1NO2Q1JO2Q1NO2Q1JO2O3pB0120g00;>S1UQ1HQ12Q1MO1O1S1VQ1IO2g00;_S1WQ1EQ10Q1Ig00<8S1XO3S1YO1Q1EQ10Q1VQ1:g00<VS1ZQ1Ig00=3S1[Q1VQ1IO2S1\O2Q1FQ1VQ1IO2S1]O2O3pB1000g00=PS1^Q1VQ1IO2g00>7S1_Q1XQ1IO2S1`g00>SS1ag00>nS1bQ1XQ1]O2Q1_Q1]Q1IO2O2pB1000g00?JS1cQ1VQ1IO2Q1_Q1IQ1XO2Q1aQ1_Q1IQ1]O2Q1bQ1]Q1XO2O2pB1000g00@1S1dQ1VQ1IO2Q1YQ1EQ10Q1\Q1XO3pB1000g00@WS1eQ1VQ1IO2Q1YQ1EQ10Q1]Q1VO3pB1000Q1\Q10Q1]Q10Q1UQ1FQ1:Q1:Q1KQ1FQ1:f9f1O2Q1VO2f1O2f8O2f7O2Q1GQ1IQ1HQ18O1S1fO2S1gO2Q1VO2Q1WQ1EQ10Q1VQ1XO3S1hO1S1iQ1EQ10Q1FQ1:Q1:Q1KQ1FQ1:f:f2O2Q1VO2f2O2f9O2f8O2Q1gO2S1jQ1:Q1ZQ1VQ1[Q1jQ1VO2O2Q1FQ1jQ1VO2O2O3pB1000Q1^Q1jQ1VO2Q1_Q1XQ1VO2S1kQ1aQ1bQ1XQ1FQ1FQ1:Q1:Q1KQ1FQ1:f;f3O2S1lQ1VO2f3O2f:O2f9O2Q1gO2S1mQ1VO2S1nO2Q1_Q1nQ1VO2O2pB1000Q1cQ1mQ1VO2Q1_Q1VQ1XO2S1oQ1aQ1_Q1VQ1FQ1FQ1:Q1:Q1KQ1FQ1:f<f4O2Q1VO2f4O2f;O2f:O2Q1gO2S1pQ1VO2S1qO2Q1bQ1qQ1XO2O2pB1000Q1dQ1pQ1VO2Q1hQ1EQ10Q1[Q1FQ1:Q1:Q1KQ1FQ1:f=f5O2Q1VO2f5O2f<O2f;O2Q1gO2S1rQ1VO2Q1XO3pB1000Q1eQ1rQ1VO2Q1hQ1EQ10Q1FQ1FQ1:Q1:Q1KQ1FQ1:f>f6O2Q1VO2f6O2f=O2f<O2Q1gO2S1sQ1VO2Q1sO3pB1000Q1[Q1sQ1VO2Q10Q1FQ1FQ1:Q1:Q1KQ1FQ1:f?f7O2Q1VO2f7O2f>O2f=O2Q1gO2Q1VO2Q10Q1UQ1KQ1FQ1:Q1:Q1KQ1FQ1:Q1:f@f?O2Q1NO2Q1VO2Q1NO2f>O2Q1NO2Q1VO2Q1NO2Q1VO2Q1iQ1EQ10Q1KQ1FQ1:Q1:Q1KQ1FQ1:Q1:fAf@O2Q1NO2Q1VO2Q1NO2f?O2Q1NO2Q1VO2Q1NO2S1tQ1:Q1ZQ1VQ1[Q1tQ1VO2O2Q1FQ1tQ1VO2O2O3pB1000Q1^Q1tQ1VO2Q1kQ1aQ1bQ1XQ1FQ1KQ1FQ1:Q1:Q1KQ1FQ1:Q1:fBfAO2Q1NO2Q1VO2Q1NO2f@O2Q1NO2Q1VO2Q1NO2S1uQ1VO2S1vO2Q1_Q1vQ1VO2O2pB1000Q1cQ1uQ1VO2Q1oQ1aQ1_Q1VQ1FQ1KQ1FQ1:Q1:Q1KQ1FQ1:Q1:fCfBO2Q1NO2Q1VO2Q1NO2fAO2Q1NO2Q1VO2Q1NO2S1wQ1VO2S1xO2Q1bQ1xQ1XO2O2pB1000Q1dQ1wQ1VO2Q1hQ1EQ10Q1[Q1KQ1FQ1:Q1:Q1KQ1FQ1:Q1:fDfCO2Q1NO2Q1VO2Q1NO2fBO2Q1NO2Q1VO2Q1NO2S1yQ1VO2Q1XO3pB1000Q1eQ1yQ1VO2Q1hQ1EQ10Q1FQ1KQ1FQ1:Q1:Q1KQ1FQ1:Q1:fEfDO2Q1NO2Q1VO2Q1NO2fCO2Q1NO2Q1VO2Q1NO2S1zQ1VO2Q1zO3pB1000Q1[Q1zQ1VO2Q10Q1FQ1KQ1FQ1:Q1:Q1KQ1FQ1:Q1:fFfEO2Q1NO2Q1VO2Q1NO2fDO2Q1NO2Q1VO2Q1NO2Q1VO2Q10Q1UQ1:Q1:Q1KQ1FQ1:Q1:fGfFO2Q1NO2Q1VO2Q1NO2fEO2Q1NO2Q1VO2Q1iQ1EQ10Q1:Q1:Q1KQ1FQ1:Q1:fHfGO2Q1NO2Q1VO2Q1NO2fFO2Q1NO2S1{Q1:Q1ZQ1VQ1[Q1{Q1VO2O2Q1FQ1{Q1VO2O2O3pB1000Q1^Q1{Q1VO2Q1kQ1aQ1bQ1XQ1FQ1:Q1:Q1KQ1FQ1:Q1:fIfHO2Q1NO2Q1VO2Q1NO2fGO2Q1NO2S1|Q1VO2S1}O2Q1_Q1}Q1VO2O2pB1000Q1cQ1|Q1VO2Q1oQ1aQ1_Q1VQ1FQ1:Q1:Q1KQ1FQ1:Q1:fJfIO2Q1NO2Q1VO2Q1NO2fHO2Q1NO2S1~Q1VO2S20O2Q1bQ20Q1XO2O2pB1000Q1dQ1~Q1VO2Q1hQ1EQ10Q1[Q1:Q1:Q1KQ1FQ1:Q1:fKfJO2Q1NO2Q1VO2Q1NO2fIO2Q1NO2S21Q1VO2Q1XO3pB1000Q1eQ21Q1VO2Q1hQ1EQ10Q1FQ1:Q1:Q1KQ1FQ1:Q1:fLfKO2Q1NO2Q1VO2Q1NO2fJO2Q1NO2S22Q1VO2Q22O3pB1000Q1[Q22Q1VO2Q10Q1FQ1:Q1:Q1KQ1FQ1:Q1:fMfLO2Q1NO2Q1VO2Q1NO2fKO2Q1NO2Q1VO2Q10Q1UQ1:Q1:fNfMO2Q1NO2Q1VO2Q1iQ1EQ10Q1:Q1:fOfNO2Q1NO2S23Q1:Q1ZQ1VQ1[Q23Q1VO2O2Q1FQ23Q1VO2O2O3pB1000Q1^Q23Q1VO2Q1kQ1aQ1bQ1XQ1FQ1:Q1:fPfOO2Q1NO2S24Q1VO2S25O2Q1_Q25Q1VO2O2pB1000Q1cQ24Q1VO2Q1oQ1aQ1_Q1VQ1FQ1:Q1:fQfPO2Q1NO2S26Q1VO2S27O2Q1bQ27Q1XO2O2pB1000Q1dQ26Q1VO2Q1hQ1EQ10Q1[Q1:Q1:fRfQO2Q1NO2S28Q1VO2Q1XO3pB1000Q1eQ28Q1VO2Q1hQ1EQ10Q1FQ1:Q1:fSfRO2Q1NO2S29Q1VO2Q29O3pB1000Q1[Q29Q1VO2Q10Q1FQ1:Q1:fTfSO2Q1NO2Q1VO2Q10Q1UQ1:Q1:Q1KQ1FQ1:fUfMO2Q1VO2fMO2fTO2fSO2Q1gO2Q1WQ1EQ10Q1gQ1XO3S2:O1Q1EQ10Q1:Q1:Q1KQ1FQ1:fVfNO2Q1VO2fNO2fUO2fTO2S2;Q1:Q1ZQ1gQ1[Q2;Q1gO2O2Q1FQ2;Q1gO2O2O3pB1000Q1^Q2;Q1gO2Q1_Q1XQ1gO2S2<Q1aQ1bQ1XQ1FQ1:Q1:Q1KQ1FQ1:fWfOO2Q1VO2fOO2fVO2fUO2S2=Q1gO2S2>O2Q1_Q2>Q1gO2O2pB1000Q1cQ2=Q1gO2Q1_Q1gQ1XO2Q1aQ1_Q1gQ1FQ1:Q1:Q1KQ1FQ1:fXfPO2Q1VO2fPO2fWO2fVO2S2?Q1gO2S2@O2Q1bQ2@Q1XO2O2pB1000Q1dQ2?Q1gO2Q2:Q1EQ10Q1[Q1:Q1:Q1KQ1FQ1:fYfQO2Q1VO2fQO2fXO2fWO2S2AQ1gO2Q1XO3pB1000Q1eQ2AQ1gO2Q2:Q1EQ10Q1FQ1:Q1:Q1KQ1FQ1:fZfRO2Q1VO2fRO2fYO2fXO2S2BQ1gO2Q2BO3pB1000Q1[Q2BQ1gO2Q10Q1FQ1:Q1:Q1KQ1FQ1:f[fSO2Q1VO2fSO2fZO2fYO2Q1gO2Q10Q1UQ1:f\fTO2Q1VO2Q1iQ1EQ10Q1:f]fUO2S2CQ1:Q1ZQ1VQ1[Q2CQ1VO2O2Q1FQ2CQ1VO2O2O3pB1000Q1^Q2CQ1VO2Q1kQ1aQ1bQ1XQ1FQ1:f^fVO2S2DQ1VO2S2EO2Q1_Q2EQ1VO2O2pB1000Q1cQ2DQ1VO2Q1oQ1aQ1_Q1VQ1FQ1:f_fWO2S2FQ1VO2S2GO2Q1bQ2GQ1XO2O2pB1000Q1dQ2FQ1VO2Q1hQ1EQ10Q1[Q1:f`fXO2S2HQ1VO2Q1XO3pB1000Q1eQ2HQ1VO2Q1hQ1EQ10Q1FQ1:fafYO2S2IQ1VO2Q2IO3pB1000Q1[Q2IQ1VO2Q10Q1FQ1:fbfZO2Q1VO2Q10g00A=Q1IQ1fO2Q1`Q1bQ1XQ1fO2Q2<pB1000pB1000Q1bQ1XQ1IO2S2Jg00AeS2Kg00BAQ1IQ1ff1O3pB0000i212HapB0121Q2JQ2KQ1bQ1XQ1gO2pB1000pB1121Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10g00BeS2Lg00CES2Mg00D1S2Ng00D]S2OQ10g00EFS2PQ10g00EoS2QQ2QQ2QQ2QQ2QQ2QQ2QQ2QQ2QQ2Qg00FNS2RO1O1S2SO1S2TO1S2UO1S2VO1S2WO1S2XO1S2YO1S2ZO1S2[O2S2\Q2OQ10Q2PQ10Q2ZO2S2]Q2OQ10g00FmS2^Q10g00GVQ10g00H7Q13O1O2S2_Q2PQ10Q2YO2S2`O3S2aQ2OQ10Q2^Q10Q2_Q2PQ10Q2XO2S2bO3Q2OQ10Q2^Q10Q2_Q2PQ10Q2UO2S2cO3Q2OQ10Q2PQ10Q2QQ2RO1O2S2dQ2PQ10Q2RO2S2eO3O3O3O3O3O3g00HUS2fQ2OQ10g00IAQ10g00IjQ10Q1VO2Q2eO3S2gQ2OQ10Q2^Q10Q2_Q2PQ10Q2QQ2[O1O2S2hO3Q2OQ10Q2^Q10Q2_Q2\O3S2iQ2OQ10Q2]Q2OQ10Q2`Q2OQ10Q2PQ10Q2WO2Q2OQ10Q2PQ10Q2VO2S2jQ2OQ10Q2cQ2^Q10Q2_Q2PQ10Q2SO2S2kO3O3O3O3O3O3O3O3O3g00JSS2lO2O2Q2LQ2MQ2NQ2OQ10Q2iQ2OQ10Q2^Q10Q2_Q2]O3S2mQ2OQ10Q2`Q2OQ10Q2bQ2OQ10Q2cQ2OQ10Q2^Q10Q2_Q2dO3Q2eO3O3O3O3O3O3Q2fQ2OQ10Q2gQ2OQ10Q2hQ2OQ10Q2\Q2OQ10Q2mQ2OQ10Q2aQ2OQ10Q2bQ2OQ10Q2^Q10Q2_Q2jO3Q2OQ10Q2PQ10Q2TO2Q2kO3O3O3O3O3O3O3O3Q2lO2O2g00K?Q2MO1O3O3g00K_Q2MO1g00L?S2nQ10Q2nQ10Q2nQ10Q2nQ10g00L]S2oQ10f?O2f7g00M;S2pQ10O1O4f@Q2oQ10f;O2O4f2Q2nQ10Q2oQ10f9O2f5Q2oQ10f=O2O4O4f1Q2nQ10Q2nQ10Q2nQ10Q2oQ10f@O2f8Q2pQ10O1O4f4Q2oQ10f<O2O4f3Q2nQ10Q2oQ10f:O2f6Q2oQ10f>O2O4O4O4g00MYQ10O1g00N7S2qg00N[S2rQ10O1g00OFS2sg00OeS2tQ2tg00PES2uQ2qQ2rQ10O1Q2sQ2tQ2tQ2ug00PeS2vQ2rQ10O1Q2sQ2tQ2tQ2ug00QIS2wQ2rQ10O1Q2sQ2tQ2tQ2ug00QmS2xQ10g00RXS2yQ10Q1VO2S2zg00S;S2{Q2yQ10Q1XO2S2|O4g00SbS2}O7O6S2~g00TBS30Q2tO1Q2wQ2rQ10O1Q2sQ2tQ2tQ2uQ2xQ10g00TdS31Q10g00UGS32Q10Q12Q12g00UjS33Q13O1O1S34O1O2S35Q32Q10Q33Q13O1O2S36O3Q2{Q31Q10g00VOS37Q10Q2zQ32Q10Q33Q15O1O2O3Q32Q10Q33Q33Q33Q13O1O1S38O1O2S39O3O4Q2}O7O8Q30Q2tO1Q2qQ2rQ10O1Q2sQ2tQ2tQ2uQ2qQ2rQ10O1Q2sQ2tQ2tQ2uQ2vQ2rQ10O1Q2sQ2tQ2tQ2uQ2wQ2rQ10O1Q2sQ2tQ2tQ2uQ2xQ10g00W2Q10Q2yQ10Q1IO2Q19O3S3:Q2{Q2|O4Q2}O7O6Q30Q2tO1Q2wQ2rQ10O1Q2sQ2tQ2tQ2uQ2xQ10Q31Q10Q31Q10g00WUS3;Q10Q39Q36O3Q32Q10Q33Q34O1O2S3<O3Q32Q10Q12Q33Q12Q13O1O1S3=O1O2S3>O3Q2{Q31Q10Q37Q10Q3:Q32Q10Q16O2O3Q32Q10Q3=O2S3?O3O4Q2}O7O8Q30Q2tO1Q2qQ2rQ10O1Q2sQ2tQ2tQ2uQ2qQ2rQ10O1Q2sQ2tQ2tQ2uQ2~Q30Q2tO1Q2wQ2rQ10O1Q2sQ2tQ2tQ2uQ2xQ10Q31Q10Q31Q10Q35Q3<O3Q2yQ10Q1NO2S3@O3Q2{Q31Q10Q37Q10Q2zQ32Q10Q12Q38O1O2O3Q32Q10Q33Q14O1O2S3AO3O4Q2}O7O8Q30Q2tO1Q2qQ2rQ10O1Q2sQ2tQ2tQ2uQ2qQ2rQ10O1Q2sQ2tQ2tQ2uQ2~Q30Q2tO1Q2wQ2rQ10O1Q2sQ2tQ2tQ2uQ2xQ10Q31Q10Q31Q10Q3;Q10Q3AQ3@O3Q3>O3Q3@O3Q2{Q31Q10Q37Q10Q2zQ32Q10Q33Q3=O1O2O3Q32Q10Q38O2S3BO3O4Q2}O7O8Q30Q2tO1Q2qQ2rQ10O1Q2sQ2tQ2tQ2uQ2qQ2rQ10O1Q2sQ2tQ2tQ2uQ2wQ2rQ10O1Q2sQ2tQ2tQ2uQ2xQ10Q2|g00X8S3CQ2zO4Q2}O7S3DQ30Q2tO1g00X_S3EQ2rQ10O1Q2sQ2tQ2tQ2uQ2wQ2rQ10O1Q2sQ2tQ2tQ2uQ2xQ10Q2|g00YCS3FQ32Q10Q12Q13O1O2S3GO4Q2}O7Q2wQ2rQ10O1Q2sQ2tQ2tQ2uQ2xQ10Q3GQ3CQ2zO4Q2}O7O7O8Q30Q2tO1Q2qQ2rQ10O1Q2sQ2tQ2tQ2uQ2qQ2rQ10O1Q2sQ2tQ2tQ2uQ2~Q30Q2tO1Q2wQ2rQ10O1Q2sQ2tQ2tQ2uQ2xQ10Q3;Q10Q3BQ3@O3Q2{Q31Q10Q37Q10Q2zQ32Q10Q15O2O3Q3GO3O4Q2}O7O8Q30Q2tO1Q2qQ2rQ10O1Q2sQ2tQ2tQ2uQ2qQ2rQ10O1Q2sQ2tQ2tQ2uQ3DQ30Q2tO1Q3EQ2rQ10O1Q2sQ2tQ2tQ2uQ2wQ2rQ10O1Q2sQ2tQ2tQ2uQ2xQ10Q2|Q3FQ32Q10Q13O2S3HO4Q2}O7Q2wQ2rQ10O1Q2sQ2tQ2tQ2uQ2xQ10Q3HQ3CQ2zO4Q2}O7O7O8Q30Q2tO1Q2qQ2rQ10O1Q2sQ2tQ2tQ2uQ2qQ2rQ10O1Q2sQ2tQ2tQ2uQ2~Q30Q2tO1Q2wQ2rQ10O1Q2sQ2tQ2tQ2uQ2xQ10Q3?Q2{Q31Q10Q37Q10Q2zQ32Q10Q34O2O3Q3HO3O4Q2}O7O8Q30Q2tO1Q2wQ2rQ10O1Q2sQ2tQ2tQ2uQ2xQ10Q3HQ2{Q3GO4Q2}O7O8O8O8O8O8O8O8O8g00YjQ2rQ10O1Q2uO2g00ZLf0f2g00[>g00[XS3Ig00\8S3JO2Q1EQ3Ig00\Xf0f2O2Q3JO3dg00]DQ10Q1Xf1O3O4i224__ffpB2122i238__varmappB2123i245__witpB2124i254__x1pB0125i264__x2pB0126i274__x3pB0127i284__x4pB0128i294__x5pB0129i2:4__x6pB012:i2;4__x7pB012;i2<4__x8pB012<i2=4__x9pB012=i2>5__x10pB012>i2?5__x11pB012?i2@5__x12pB012@i2A5__x13pB012Ai2B5__x14pB012Bi2C5__x15pB012Ci2D5__x16pB012DQ10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q1hg00]cS3KpB1000S3LQ1EQ10Q1lQ1:Q1ZQ1Vf@O2f>O2O3pB1000Q2:Q3KpB1000Q1EQ10Q1:Q1:Q1Kf?f4O2f=O2f:O2Q1:Q1ZQ1gf@O2f5O2O3pB1000Q3LQ1EQ10Q1:Q1:f=f>O2Q1NO2Q1:Q1ZQ1Vf?O2f:O2O3pB1000Q3LQ1EQ10Q1:Q1:Q1Kf;Q1NO2S3Mf<O2Q1NO2Q1:Q1ZQ1Vf=O2f9O2O3pB1000Q1kQ1aQ1bQ1Xf6O2Q1_f6Q1VO2O2pB1000Q3LQ1EQ10Q3MQ1:Q1ZQ1Vf<O2S3Nf7O2O3pB1000Q1kQ1aQ1bQ1Xf7O2Q1_f7Q1VO2O2pB1000Q3LQ1EQ10f;Q1:Q3Nf8O2O3pB1000Q1EQ10f8f9O3pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1125pB1126pB1127pB1128pB1129pB112:pB112;pB112<pB112=pB112>pB112?pB112@pB112ApB112BpB112CpB112Df0f4f;f3fBfefffIfdfAfPfHfWf:f^fOfVf9f@fGfNfTfUf[f\OHi2E7__arithpB212Ei2F7__sat34pB212Fi2G7__sat35pB212Gi2H2r5pB212Hi2I2q5pB212Ii2J3H33pB212Ji2K3H32pB212Ki2L3H31pB212Li2M3H30pB212Mi2N3H29pB212Ni2O2r4pB212Oi2P2q4pB212Pi2Q3H28pB212Qi2R3H27pB212Ri2S3H26pB212Si2T3H25pB212Ti2U3H24pB212Ui2V2r3pB212Vi2W2q3pB212Wi2X3H23pB212Xi2Y3H22pB212Yi2Z3H21pB212Zi2[3H20pB212[i2\3H19pB212\i2]2r2pB212]i2^2q2pB212^i2_3H18pB212_i2`3H17pB212`i2a3H16pB212ai2b3H15pB212bi2c3H14pB212ci2d2r1pB212di2e2q1pB212ei2f3H13pB212fi2g3H12pB212gi2h3H11pB212hi2i3H10pB212ii2j2H9pB212ji2k2r0pB212ki2l2q0pB212li2m2H8pB212mi2n2H7pB212ni2o2H6pB212oi2p2H5pB212pi2q2H4pB212qi2r1rpB212ri2s1qpB212si2t2H3pB212ti2u2H2pB212ui2v2H1pB212vi2w2H0pB212wi2x1HpB212xQ1EQ10Q1FQ1FQ1:Q1:Q1KQ1FQ1:f2Q1[Q1GQ1Ig00^@S3OQ1<O1O2S3PQ1IO2S3QO2Q3PO2Q3QO2f1O2f0O2Q1GQ1IQ3OQ19O1O2O2Q1JO2Q1FQ1KQ1FQ1:Q1:Q1KQ1TQ1NO2f0O2Q1NO2Q1JO2Q1NO2Q1JO2S3RO3eQ1EQ10Q1FQ1DQ1JO2S3SQ3RO3eQ1Pg00^^S3TQ1OO1O6Q1LQ1QO1Q3TQ1QO1O6Q1EQ10Q3SQ1FQ1AQ1JO2O3eg00`8Q19Q1>O2g00`bQ19Q1=O2O6O3i2y1hpB012yi2z1lpB012zi2{1bpB012{o").
Qed.

Definition DREGS (c : icall) (r : iregs) : Prop :=
  0 <= ir_next r /\ 0 <= ir_have r <= 1 /\ ir_next r + ir_have r = arr_len (ic_input c) /\ 0 <= ir_bits r <= 63 /\ 0 <= ir_hold r < 2 ^ ir_bits r.
Lemma DREGS_of_REGS : forall c r, REGS c r -> arr_len (ic_input c) <= 1 -> DREGS c r.
Proof. intros c r (Rn & Rh & Rnh & _ & _ & _ & [RB RH] & _) Hin. unfold DREGS. repeat split; try lia. Qed.
Lemma dec_r1_facts : forall c r r1, DREGS c r -> (forall i, 0 <= arr_get (ic_input c) i < 256) ->
  (r1 = r \/ (r1 = pullr c r /\ ir_have r = 1 /\ ir_bits r <= 31)) ->
  DREGS c r1 /\ ir_in r1 = ir_in r /\ ir_out r1 = ir_out r /\ ir_ret r1 = ir_ret r /\ ir_put r1 = ir_put r /\ ir_left r1 = ir_left r.
Proof.
  intros c r r1 (Rn & Rh & Rnh & RB & RH) Rin [->|(-> & H1 & HB)]; [repeat split; try reflexivity; try lia|].
  pose proof (Rin (ir_next r)) as RBy.
  pose proof (pull_hold_range (arr_get (ic_input c) (ir_next r)) (ir_bits r) (ir_hold r) RBy ltac:(lia) RH) as PR.
  unfold DREGS. pullr_rw c r. repeat split; try reflexivity; lia.
Qed.
Lemma DREGS_hold64 : forall c r, DREGS c r -> 0 <= ir_hold r < 2^64.
Proof. intros c r (_ & _ & _ & RB & RH). split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. Qed.

Definition dt_sb (s : inflate_state) (Bm : Z) : inflate_state := iset_back s Bm.
Definition dt_bad (s : inflate_state) (c : icall) (here : Z) (rt : iregs) (Bm : Z) : iw :=
  mkW (iset_mode (iset_back s Bm) BAD) (icset_msg c MSG_invalid_distance_code) (ddrop rt (code_bits here)).
Definition dt_ok (s : inflate_state) (c : icall) (here : Z) (rt : iregs) (Bm : Z) : iw :=
  mkW (iset_mode (iset_extra (iset_offset (iset_back s Bm) (code_val here)) (Z.land (code_op here) 15)) DISTEXT) c (ddrop rt (code_bits here)).

Lemma dist_tail_walk : forall X s c r0 rt here B Bm q ms,
  ILOOPh X (mkW s c r0) PC_DIST_T q ms -> dist_QT X here rt B q -> ix_ok X -> PATI X (mkW s c r0) ->
  ir_in rt = ir_in r0 -> ir_out rt = ir_out r0 -> ir_ret rt = ir_ret r0 -> ir_put rt = ir_put r0 -> ir_left rt = ir_left r0 ->
  le4 (wz (B + code_bits here)) = le4 (wz Bm) -> - 2^31 <= B < 2^31 + 256 ->
  code_bits here <= ir_bits rt <= 63 -> 0 <= ir_hold rt < 2^64 -> 0 <= ir_have rt < 2^32 -> 0 <= ir_next rt ->
  0 <= ir_put r0 <= Z.of_nat (length (ix_rest0 X)) ->
  evt psegs (fun ms' =>
     if negb (Z.land (code_op here) 64 =? 0) then exists x8, ILOOP X (dt_bad s c here rt Bm) PC_DISPATCH x8 (wz BAD) ms'
     else exists q', ILOOPg X (dt_ok s c here rt Bm) PC_DISTEXT_E q' ms' /\ sc13 q' = wz (Z.land (code_op here) 15)
                     /\ sc26 q' = wz (il_NI (ix_L X) + ir_next rt)) ms.
Proof.
  intros X s c r0 rt here B Bm [x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x22 x23 x26 x27 x28 x29 x30 x31] ms HL HQ XO HP
         EI EO ER EP EL HB RBv RB RH RHV RNX RPUT.
  destruct HQ as (E6 & E16 & E14 & E15 & E13 & E22 & E12 & E27 & E9 & E29 & E31).
  cbn [h5 h6 h7 h8 h9 h12 h13 h14 h15 h16 h17 h22 h23 h26 h27 h28 h29 h30 h31] in *. subst x6 x16 x14 x15 x13 x22 x12 x27 x9 x29 x31.
  apply (ILOOPh_regs X s c r0 rt) in HL; [|assumption..].
  iarm_openh HL.
  pose proof HP as (_ & _ & _ & _ & _ & Pwin & Pin & Pin1 & Pout & Pout1 & _). cbn [w_s w_c w_r] in *.
  pose proof (code_op_range here) as ROP. pose proof (code_val_range here) as RVAL. pose proof (code_bits_range here) as RBITS.
  ix_open XO. unfold PC_DIST_T.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put rt) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_isT GT. open_izs ZS.
  pose proof (munch_refl [(il_S (ix_L X), il_S (ix_L X) + 112); (ix_lo X, bv_unsigned (ix_sp X)); (il_As (ix_L X), il_As (ix_L X) + 168);
                          (il_As (ix_L X) + 7160, il_As (ix_L X) + 7176)] m) as MUf.
  pose proof (wmono_refl psegs m) as WMf.
  pose proof (land64_cases (code_op here) ROP) as R64. pose proof (land15_range (code_op here)) as R15.
  do 4 zs. rewrite (land63_small (code_bits here)) by lia.
  do 2 zs. br_cases K.
  -
    replace (Z.land (code_op here) 64 =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb].
    do 8 zs.
    itr_groups MUf WMf.
    apply evt_done. eexists. eapply ILOOP_intro; unfold dt_bad, ddrop; ired; [ireg .. |].
    apply IMEM_intro; inorm;
    [ exists jf; exact FRM | exact STK
    | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS
    | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| unfold isT, isT_cells; exists padT; inorm; close_cells GT; exact HB
                          | exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]
    | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].
  - replace (Z.land (code_op here) 64 =? 0) with true by (symmetry; apply Z.eqb_eq; lia). cbn [negb].
    do 7 zs.
    itr_groups MUf WMf.
    apply evt_done. eexists. split; [eapply ILOOPg_intro; unfold dt_ok, ddrop; ired; [ireg .. |]|cbn [sc13 sc26]; split; reflexivity].
    apply IMEM_intro; inorm;
    [ exists jf; exact FRM | exact STK
    | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS
    | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| unfold isT, isT_cells; exists padT; inorm; close_cells GT; exact HB
                          | exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]
    | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].
Qed.

Lemma cpok_ofs_ok : forall ty codes p root, cpok ty codes p root -> cp_ofs_ok p.
Proof. intros ty codes [ofs| |] root H; cbn in *; [exact (proj1 H)| exact I| exact I]. Qed.

Lemma dist_fin : forall X s c r rt here sb B q ms,
  ILOOPh X (mkW s c r) PC_DIST_T q ms -> dist_QT X here rt B q -> ix_ok X -> WINV (mkW s c r) -> PATI X (mkW s c r) -> is_mode s = DIST ->
  ir_in rt = ir_in r -> ir_out rt = ir_out r -> ir_ret rt = ir_ret r -> ir_put rt = ir_put r -> ir_left rt = ir_left r ->
  (addback sb (code_bits here) = iset_back s (swrap32 (is_back sb + code_bits here))) ->
  le4 (wz (B + code_bits here)) = le4 (wz (swrap32 (is_back sb + code_bits here))) -> - 2^31 <= B < 2^31 + 256 ->
  code_bits here <= ir_bits rt <= 63 -> 0 <= ir_hold rt < 2^64 -> 0 <= ir_have rt < 2^32 -> 0 <= ir_next rt ->
  dist_next (mkW s c r) = dist_tailnext s c here rt sb ->
  evt psegs (fun ms' => IPOST X (dist_tail c here rt sb) ms' /\ PATI X (wof (dist_tail c here rt sb))) ms.
Proof.
  intros X s c r rt here sb B q ms HL HQ XO HW HP HM EI EO ER EP EL ESB HB RBv RB RH RHV RNX HN.
  pose proof HW as (_ & HREGS & _). cbn [w_s w_c w_r] in HREGS. destruct HREGS as (_ & _ & _ & Rp & Rl & Rpl & _).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & POBY). cbn [w_s w_c w_r] in *.
  assert (Pf0 : is_flags s = 0) by (destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM in E; discriminate E).
  eapply evt_cut; [exact (dist_tail_walk X s c r rt here B _ q ms HL HQ XO HP EI EO ER EP EL HB RBv RB RH RHV RNX ltac:(lia))|].
  intros ms1 H1. unfold dist_tail. unfold dist_tailnext, dt_s in HN. cbv zeta. rewrite ESB. unfold dt_bad, dt_ok in H1.
  destruct (negb (Z.land (code_op here) 64 =? 0)).
  - destruct H1 as (x8' & H1). apply evt_done. split; [cbn [IPOST]; exists x8'; exact H1|]. cbn [wof].
    eapply PATI_step; [exact HP| reflexivity| reflexivity| reflexivity| exact Pf0| unfold BAD, FLAGS, HCRC; cbn; lia| reflexivity| reflexivity| reflexivity| exact EP| reflexivity| exact EO| exact EL| reflexivity|]. exact Pisr.
  - destruct H1 as (q' & H1 & E13 & E26).
    destruct (dist_next_WINV _ _ HW HM HN) as [HW3 HM3].
    refine (distext_core X _ q' ms1 H1 E13 E26 XO HW3 _ HM3).
    eapply PATI_step; [exact HP| reflexivity| reflexivity| reflexivity| exact Pf0| unfold DISTEXT, FLAGS, HCRC; cbn; lia| reflexivity| reflexivity| reflexivity| exact EP| reflexivity| exact EO| exact EL| reflexivity|]. exact Pisr.
Qed.

Lemma ddrop_facts' : forall r n, 0 <= n <= ir_bits r -> ir_bits r <= 63 -> 0 <= ir_hold r < 2^64 ->
  ir_in (ddrop r n) = ir_in r /\ ir_out (ddrop r n) = ir_out r /\ ir_ret (ddrop r n) = ir_ret r /\ ir_put (ddrop r n) = ir_put r
  /\ ir_left (ddrop r n) = ir_left r /\ ir_bits (ddrop r n) = ir_bits r - n /\ 0 <= ir_hold (ddrop r n) < 2^64
  /\ ir_have (ddrop r n) = ir_have r /\ ir_next (ddrop r n) = ir_next r.
Proof.
  intros r n Hn Hb Hh. unfold ddrop. destruct r; cbn in *. rewrite wrap32_id by lia.
  pose proof (shiftr_le ir_hold n ltac:(lia) ltac:(lia)). repeat split; try reflexivity; lia.
Qed.

Lemma dist_core : forall X w x8 x12 ms,
  ILOOP X w PC_DIST x8 x12 ms -> ix_ok X -> WINV w -> PATI X w -> is_mode (w_s w) = DIST ->
  evt psegs (fun ms' => IPOST X (arm_DIST ivar_ref w) ms' /\ PATI X (wof (arm_DIST ivar_ref w))) ms.
Proof.
  intros X [s c r] x8 x12 ms HL XO HW HP HM. cbn [w_s] in HM.
  pose proof (WINV_dist_okb _ HW HM) as OKB. unfold dist_okb in OKB. cbn [w_s w_c w_r] in OKB.
  pose proof HW as (HCORE & HREGS & HMF & _). cbn [w_s w_c w_r] in *.
  rewrite HM in HMF. unfold MF in HMF. cbn in HMF. destruct HMF as (_ & _ & [_ TD] & _).
  pose proof (cpok_ofs_ok _ _ _ _ TD) as CPO.
  pose proof HP as (_ & _ & _ & _ & _ & _ & Pin & Pin1 & _). cbn [w_s w_c w_r] in *.
  assert (HIN1 : arr_len (ic_input c) <= 1) by (rewrite Pin; exact Pin1).
  pose proof (DREGS_of_REGS c r HREGS HIN1) as DR.
  assert (Rin : forall i, 0 <= arr_get (ic_input c) i < 256) by (destruct HREGS as (_&_&_&_&_&_&_&H&_); exact H).
  destruct (decode_okb_lvl1 _ _ _ _ _ _ OKB) as [RN D1].
  pose proof (dlvl_of_dchk c s _ _ _ r D1 ltac:(destruct DR as (_&H&_); exact H) ltac:(destruct DR as (_&_&_&H&_); lia)) as DL1.
  rewrite arm_DIST_eq. change (DECODE1 (is_distcode s) (is_distbits s)) with (DECODE_k 8 (is_distcode s) (dec_idx1 (is_distbits s)) code_bits).
  eapply evt_cut; [exact (dist_lvl1 X s c r x8 x12 ms HL XO HREGS HP RN CPO DL1)|].
  intros ms1 [(r1 & q1 & ED1 & EC1 & KB1 & RI1 & HR1 & HJ1 & HQ1)|(r1 & ED1 & HR1 & HLV)].
  2:{ rewrite ED1. apply evt_done. split; [exact HLV|]. cbn [wof].
      destruct (dec_r1_facts c r r1 DR Rin HR1) as (_ & _ & EO1 & _ & EP1 & EL1). eapply PATI_regs; [exact HP| assumption..]. }
  rewrite ED1.
  destruct (dec_r1_facts c r r1 DR Rin HR1) as (DR1 & EI1 & EO1 & ER1 & EP1 & EL1).
  assert (HN0 : dist_next (mkW s c r) =
                if dist_two (code_op (code_at s (is_distcode s) (dec_idx1 (is_distbits s) (ir_hold r1)))) then
                  match DECODE_k 8 (is_distcode s) (dec_idx2 (code_at s (is_distcode s) (dec_idx1 (is_distbits s) (ir_hold r1))))
                                 (dec_need2 (code_at s (is_distcode s) (dec_idx1 (is_distbits s) (ir_hold r1)))) (mkW s c r1) with
                  | ARun here (mkW _ _ r2) => dist_tailnext s c here (ddrop r2 (code_bits (code_at s (is_distcode s) (dec_idx1 (is_distbits s) (ir_hold r1)))))
                                                (addback s (code_bits (code_at s (is_distcode s) (dec_idx1 (is_distbits s) (ir_hold r1)))))
                  | _ => None
                  end
                else dist_tailnext s c (code_at s (is_distcode s) (dec_idx1 (is_distbits s) (ir_hold r1))) r1 s).
  { unfold dist_next. cbn [w_s w_c w_r]. change (DECODE1 (is_distcode s) (is_distbits s)) with (DECODE_k 8 (is_distcode s) (dec_idx1 (is_distbits s)) code_bits).
    rewrite ED1. reflexivity. }
  set (last := code_at s (is_distcode s) (dec_idx1 (is_distbits s) (ir_hold r1))) in *.
  pose proof (code_bits_range last) as RLB.
  pose proof (DREGS_hold64 c r1 DR1) as RH1. destruct DR1 as (RNX1 & RHV1 & RNH1 & RB1 & RHB1).
  change (Z.land (code_op last) 240 =? 0) with (dist_two (code_op last)).
  change (DECODE2 (is_distcode s) last) with (DECODE_k 8 (is_distcode s) (dec_idx2 last) (dec_need2 last)).
  destruct (dist_two (code_op last)) eqn:TWO.
  -
    destruct (decode_okb_lvl2 _ _ _ _ _ _ r1 OKB EC1 KB1 TWO) as [K31 D2]. fold last in K31, D2.
    pose proof (dlvl_of_dchk c s _ _ _ r1 D2 RHV1 ltac:(lia)) as DL2.
    eapply evt_cut; [exact (dist_lvl2 X s c r r1 q1 ms1 HJ1 HQ1 XO HP EI1 EO1 EP1 EL1 ER1 RHV1 RNX1 RNH1 RB1 RHB1 Rin RI1 CPO last eq_refl TWO KB1 K31 DL2)|].
    intros ms2 [(r2 & q2 & ED2 & EC2 & KB2 & RI2 & HR2 & HJ2 & HQ2)|(r2 & ED2 & HR2 & HLV)].
    2:{ rewrite ED2. apply evt_done. split; [exact HLV|]. cbn [wof].
        destruct (dec_r1_facts c r1 r2 (conj RNX1 (conj RHV1 (conj RNH1 (conj RB1 RHB1)))) Rin HR2) as (_ & _ & EO2 & _ & EP2 & EL2).
        eapply PATI_regs; [exact HP| congruence..]. }
    rewrite ED2. rewrite ED2 in HN0.
    destruct (dec_r1_facts c r1 r2 (conj RNX1 (conj RHV1 (conj RNH1 (conj RB1 RHB1)))) Rin HR2) as (DR2 & EI2 & EO2 & ER2 & EP2 & EL2).
    pose proof (DREGS_hold64 c r2 DR2) as RH2. destruct DR2 as (RNX2 & RHV2 & RNH2 & RB2 & RHB2).
    set (e2 := code_at s (is_distcode s) (dec_idx2 last (ir_hold r2))) in *. pose proof (code_bits_range e2) as RHB.
    assert (KB2' : code_bits last + code_bits e2 <= ir_bits r2) by (unfold dec_need2 in KB2; rewrite wrap32_id in KB2 by lia; exact KB2).
    eapply evt_cut; [exact (dist_j2 X s c r r2 last q2 ms2 HJ2 HQ2 XO RI2 CPO ltac:(lia) RH2)|].
    intros ms3 (q3 & HJ3 & HQ3). fold e2 in HQ3.
    destruct (ddrop_facts' r2 (code_bits last) ltac:(lia) ltac:(lia) RH2) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
    pose proof (bv_swrap32_range (is_back s)) as RBK.
    refine (dist_fin X s c r (ddrop r2 (code_bits last)) e2 (addback s (code_bits last)) _ q3 ms3 HJ3 HQ3 XO HW HP HM _ _ _ _ _ eq_refl (le4_back_add2 (is_back s) (code_bits last) (code_bits e2)) _ _ F7 _ _ HN0);
      try congruence; try lia.
  -
    eapply evt_cut; [exact (dist_direct X s c r r1 q1 ms1 HJ1 HQ1 XO RI1 CPO TWO)|].
    intros ms3 (q3 & HJ3 & HQ3). fold last in HQ3.
    pose proof (bv_swrap32_range (is_back s)) as RBK.
    refine (dist_fin X s c r r1 last s _ q3 ms3 HJ3 HQ3 XO HW HP HM EI1 EO1 ER1 EP1 EL1 eq_refl (le4_back_add (is_back s) (code_bits last)) _ _ RH1 _ _ HN0); lia.
Qed.

