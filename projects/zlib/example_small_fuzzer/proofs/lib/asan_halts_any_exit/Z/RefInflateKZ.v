(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefInflateKZ.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)



From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require ZSeqExecP.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ZSeqExecP.BvAux.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefZApi.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefInflateKZ () := "I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=deflate_state00C47Corelib4Init5Logic3iffI47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes4bool00C47Corelib4Init9Datatypes4negbC47Corelib4Init9Datatypes3orbC56Stdlib6ZArith6BinInt1Z3eqbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_statusK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums8positive03K47Corelib4Init9Datatypes4bool02K47Corelib4Init9Datatypes4bool01C47Corelib7Classes9MorphismsMtrans_co_eq_inv_impl_morphismC47Corelib7Classes?RelationClasses>iff_TransitiveI47Corelib4Init5Logic2or00I47Corelib7Numbers7BinNums1Z00C47Corelib7Classes9Morphisms?eq_proper_proxyC46Stdlib4Bool4Bool>negb_false_iffC46Stdlib4Bool4Bool<orb_true_iffC47Corelib7Classes>Morphisms_Prop?or_iff_morphismC47Corelib7Classes9MorphismsFreflexive_proper_proxyC47Corelib7Classes9MorphismsIreflexive_reflexive_proxyC47Corelib7Classes?RelationClasses=iff_ReflexiveC56Stdlib6ZArith6BinInt1Z6eqb_eqC47Corelib7Classes9MorphismsNReflexive_partial_app_morphismC47Corelib7Classes9Morphisms:respectfulK47Corelib4Init5Logic3and01C47Corelib4Init5Logic6or_indK47Corelib4Init5Logic2or01K47Corelib4Init5Logic2or02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z7DeflateAdeflateStateCheckC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<RefInflateKZ>RefDeflateEnd1:dstatus_ok".

Module RefDeflateEnd1.



From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require ZSeqExecP.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ZSeqExecP.BvAux.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Deflate.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).


Definition dstatus_ok (st : Z) : Prop :=
  st = 42 \/ st = 57 \/ st = 69 \/ st = 73 \/ st = 91 \/ st = 103 \/ st = 113 \/ st = 666.

Lemma deflateStateCheck_ok : forall s, deflateStateCheck s = false <-> dstatus_ok (ds_status s).
Proof.
  ltac2:(KReplay.run1 (kr_t_RefInflateKZ ()) [] "p%1p%2p%3p%4p'2g0000g001TS10g001mS11g002GS12g002gS13g003ES14Q14Q14Q14Q14Q14Q14g003bS15g004?S16f0O1g005]S17g006;S18g006`S19Q18Q19Q18g007ES1:O1O1S1;O1S1<O1O1O1S1=O2S1>Q15Q16f0O1Q17Q19Q18Q18Q19Q19Q1:O1O1O1O1S1?O1O1S1@O2S1AO2S1BQ15Q16f0O1Q17Q19Q18Q19Q18Q18Q18Q1:O1O1S1CO1O1O1O1O1S1DO2S1EO2S1FQ15Q16f0O1Q17Q19Q18Q18Q19Q1CO1O1O1O1O1S1GO2S1HO2S1IQ15Q16f0O1Q17Q19Q19Q18Q19Q1;O1O1O1O1O1S1JO2S1KO2S1LQ15Q16f0O1Q17Q19Q19Q19Q18Q18Q19Q1:O1O1O1O1O1O1O1S1MO2S1NO2S1OQ15Q16f0O1Q17Q19Q18Q1?O1O1O1S1PO2S1QO2S1RQ15Q16f0O1Q17Q18Q19Q18Q19Q19Q18Q1<O1O1O1O1O1O1O1S1SO2S1TO2S1UO1g007jS1VO3Q11Q12Q1Ug008JS1WO3S1XO2g008jS1Yp-0Q10g009dS1ZQ11Q12Q13Q14Q14Q14Q14Q14Q14Q14Q15Q16f1O1Q1=O2S1[Q15Q16f1O1Q1@O2S1\O2S1]Q15Q16f1O1Q1DO2S1^O2S1_Q15Q16f1O1Q1GO2S1`O2S1aQ15Q16f1O1Q1JO2S1bO2S1cQ15Q16f1O1Q1MO2S1dO2S1eQ15Q16f1O1Q1PO2S1fO2S1gQ15Q16f1O1Q1SO2S1hO2S1iO1Q1VO3Q11Q12Q1iQ1WO3S1jf0g00:US1kQ11g00:oS1lQ16f1O1Q1=O3S1mQ1kQ11Q1lQ16f1O1Q1@O3S1nQ1kQ11Q1lQ16f1O1Q1DO3S1oQ1kQ11Q1lQ16f1O1Q1GO3S1pQ1kQ11Q1lQ16f1O1Q1JO3S1qQ1kQ11Q1lQ16f1O1Q1MO3S1rQ1kQ11Q1lQ16f1O1Q1PO3S1sQ11Q1lQ16f1O1Q1SO3S1tO2O2O2O2O2O2S1uO2S1vQ1vg00;Mp-0Q1vO2S1wO9i205lemmapB0120g00<9Q1UO1Q10Q1XQ1kQ11Q12Q1RQ1WO3S1xQ11Q12Q1TQ1WO3S1yO2O2Q1Yp-0Q10Q1ZQ1jQ1kQ11Q12Q1gQ1WO3S1zQ11Q12Q1hQ1WO3S1{O2S1|f0Q1vQ1vQ1wO9pB0120g00<[S1}Q1RQ1TO2Q10Q1xQ1kQ11Q12Q1OQ1WO3S1~Q11Q12Q1QQ1WO3S20O2O2Q1Yp-0Q10Q1ZQ1|Q1kQ1kQ11Q12Q1eQ1WO3S21Q11Q12Q1fQ1WO3S22O2S23Q1{O2S24g00=;S25Q1zQ23f0Q1{Q1{g00=lS26p-0Q10g00>_p-0Q10g00?UO3S27Q1{O4S28O6Q1vQ1vQ1wO9pB0120Q1}Q1OQ1QO2Q10Q1~Q1kQ11Q12Q1LQ1WO3S29Q11Q12Q1NQ1WO3S2:O2O2Q1Yp-0Q10Q1ZQ24Q1kQ1kQ1kQ11Q12Q1cQ1WO3S2;Q11Q12Q1dQ1WO3S2<O2S2=Q22O2S2>Q1{O2S2?Q25Q23Q2>Q25Q21Q2=f0Q22Q22Q26p-0Q10Q27Q22O4S2@O6Q1{Q1{Q28O6Q1vQ1vQ1wO9pB0120Q1}Q1LQ1NO2Q10Q29Q1kQ11Q12Q1IQ1WO3S2AQ11Q12Q1KQ1WO3S2BO2O2Q1Yp-0Q10Q1ZQ2?Q1kQ1kQ1kQ1kQ11Q12Q1aQ1WO3S2CQ11Q12Q1bQ1WO3S2DO2S2EQ2<O2S2FQ22O2S2GQ1{O2S2HQ25Q2>Q2GQ25Q2=Q2FQ25Q2;Q2Ef0Q2<Q2<Q26p-0Q10Q27Q2<O4S2IO6Q22Q22Q2@O6Q1{Q1{Q28O6Q1vQ1vQ1wO9pB0120Q1}Q1IQ1KO2Q10Q2AQ1kQ11Q12Q1FQ1WO3S2JQ11Q12Q1HQ1WO3S2KO2O2Q1Yp-0Q10Q1ZQ2HQ1kQ1kQ1kQ1kQ1kQ11Q12Q1_Q1WO3S2LQ11Q12Q1`Q1WO3S2MO2S2NQ2DO2S2OQ2<O2S2PQ22O2S2QQ1{O2S2RQ25Q2GQ2QQ25Q2FQ2PQ25Q2EQ2OQ25Q2CQ2Nf0Q2DQ2DQ26p-0Q10Q27Q2DO4S2SO6Q2<Q2<Q2IO6Q22Q22Q2@O6Q1{Q1{Q28O6Q1vQ1vQ1wO9pB0120Q1}Q1FQ1HO2Q10Q2JQ1kQ11Q12Q1BQ1WO3S2TQ11Q12Q1EQ1WO3S2UO2O2Q1Yp-0Q10Q1ZQ2RQ1kQ1kQ1kQ1kQ1kQ1kQ11Q12Q1]Q1WO3S2VQ11Q12Q1^Q1WO3S2WO2S2XQ2MO2S2YQ2DO2S2ZQ2<O2S2[Q22O2S2\Q1{O2S2]Q25Q2QQ2\Q25Q2PQ2[Q25Q2OQ2ZQ25Q2NQ2YQ25Q2LQ2Xf0Q2MQ2MQ26p-0Q10Q27Q2MO4S2^O6Q2DQ2DQ2SO6Q2<Q2<Q2IO6Q22Q22Q2@O6Q1{Q1{Q28O6Q1vQ1vQ1wO9pB0120Q1}Q1BQ1EO2Q10Q2TQ1kQ11Q12Q1>Q1WO3S2_Q11Q12Q1AQ1WO3S2`O2O2Q1Yp-0Q10Q1ZQ2]Q1kQ1kQ1kQ1kQ1kQ1kQ1kQ11Q12Q1[Q1WO3S2aQ11Q12Q1\Q1WO3S2bO2S2cQ2WO2S2dQ2MO2S2eQ2DO2S2fQ2<O2S2gQ22O2S2hQ1{O2S2iQ25Q2\Q2hQ25Q2[Q2gQ25Q2ZQ2fQ25Q2YQ2eQ25Q2XQ2dQ25Q2VQ2cf0Q2WQ2WQ26p-0Q10Q27Q2WO4S2jO6Q2MQ2MQ2^O6Q2DQ2DQ2SO6Q2<Q2<Q2IO6Q22Q22Q2@O6Q1{Q1{Q28O6Q1vQ1vQ1wO9pB0120Q1}Q1>Q1AO2Q10Q2_Q11Q1lQ16f0O1Q1=O3S2kO2Q1Yp-0Q10Q1ZQ2iQ1kQ1kQ1kQ1kQ1kQ1kQ1kQ1mQ2bO2S2lQ2WO2S2mQ2MO2S2nQ2DO2S2oQ2<O2S2pQ22O2S2qQ1{O2S2rQ25Q2hQ2qQ25Q2gQ2pQ25Q2fQ2oQ25Q2eQ2nQ25Q2dQ2mQ25Q2cQ2lQ25Q2aQ1mf0Q2bQ2bQ26p-0Q10Q27Q2bO4O6Q2WQ2WQ2jO6Q2MQ2MQ2^O6Q2DQ2DQ2SO6Q2<Q2<Q2IO6Q22Q22Q2@O6Q1{Q1{Q28O6Q1vQ1vQ1wO9pB0120g00@ES2sQ16f0O1Q1=O2Q10Q2`Q11Q1lQ16f0O1Q1@O3S2tO2Q1Yp-0Q10Q1ZQ2rQ1kQ1kQ1kQ1kQ1kQ1kQ1kQ1mQ1nO2S2uQ2WO2S2vQ2MO2S2wQ2DO2S2xQ2<O2S2yQ22O2S2zQ1{O2S2{Q25Q2qQ2zQ25Q2pQ2yQ25Q2oQ2xQ25Q2nQ2wQ25Q2mQ2vQ25Q2lQ2ug00@eS2|p-0p-0p-0i211BpB1121Q10g00A`p-0p-0Q10Q10O4S2}Q1kQ25Q1mQ26p-0Q10Q27Q1mO4Q2bQ1nf0O;Q2WQ2WQ2jO6Q2MQ2MQ2^O6Q2DQ2DQ2SO6Q2<Q2<Q2IO6Q22Q22Q2@O6Q1{Q1{Q28O6Q1vQ1vQ1wO9pB0120Q2sQ16f0O1Q1@O2Q10Q2UQ11Q1lQ16f0O1Q1DO3S2~O2Q1Yp-0Q10Q1ZQ2{Q1kQ1kQ1kQ1kQ1kQ1kQ2uQ1oO2S30Q2MO2S31Q2DO2S32Q2<O2S33Q22O2S34Q1{O2S35Q25Q2zQ34Q25Q2yQ33Q25Q2xQ32Q25Q2wQ31Q25Q2vQ30Q2|p-0p-0p-0pB1121Q10Q2}Q1kQ25Q2uQ26p-0Q10Q27Q2uO4Q2WQ1of0O;Q2MQ2MQ2^O6Q2DQ2DQ2SO6Q2<Q2<Q2IO6Q22Q22Q2@O6Q1{Q1{Q28O6Q1vQ1vQ1wO9pB0120Q2sQ16f0O1Q1DO2Q10Q2KQ11Q1lQ16f0O1Q1GO3S36O2Q1Yp-0Q10Q1ZQ35Q1kQ1kQ1kQ1kQ1kQ30Q1pO2S37Q2DO2S38Q2<O2S39Q22O2S3:Q1{O2S3;Q25Q34Q3:Q25Q33Q39Q25Q32Q38Q25Q31Q37Q2|p-0p-0p-0pB1121Q10Q2}Q1kQ25Q30Q26p-0Q10Q27Q30O4Q2MQ1pf0O;Q2DQ2DQ2SO6Q2<Q2<Q2IO6Q22Q22Q2@O6Q1{Q1{Q28O6Q1vQ1vQ1wO9pB0120Q2sQ16f0O1Q1GO2Q10Q2BQ11Q1lQ16f0O1Q1JO3S3<O2Q1Yp-0Q10Q1ZQ3;Q1kQ1kQ1kQ1kQ37Q1qO2S3=Q2<O2S3>Q22O2S3?Q1{O2S3@Q25Q3:Q3?Q25Q39Q3>Q25Q38Q3=Q2|p-0p-0p-0pB1121Q10Q2}Q1kQ25Q37Q26p-0Q10Q27Q37O4Q2DQ1qf0O;Q2<Q2<Q2IO6Q22Q22Q2@O6Q1{Q1{Q28O6Q1vQ1vQ1wO9pB0120Q2sQ16f0O1Q1JO2Q10Q2:Q11Q1lQ16f0O1Q1MO3S3AO2Q1Yp-0Q10Q1ZQ3@Q1kQ1kQ1kQ3=Q1rO2S3BQ22O2S3CQ1{O2S3DQ25Q3?Q3CQ25Q3>Q3BQ2|p-0p-0p-0pB1121Q10Q2}Q1kQ25Q3=Q26p-0Q10Q27Q3=O4Q2<Q1rf0O;Q22Q22Q2@O6Q1{Q1{Q28O6Q1vQ1vQ1wO9pB0120Q2sQ16f0O1Q1MO2Q10Q20Q11Q1lQ16f0O1Q1PO3S3EO2Q1Yp-0Q10Q1ZQ3DQ1kQ1kQ3BQ1sO2S3FQ1{O2S3GQ25Q3CQ3FQ2|p-0p-0p-0pB1121Q10Q2}Q1kQ25Q3BQ26p-0Q10Q27Q3BO4Q22Q1sf0O;Q1{Q1{Q28O6Q1vQ1vQ1wO9pB0120Q2sQ16f0O1Q1PO2Q10Q1yQ11Q1lQ16f0O1Q1SO3S3HO2Q1Yp-0Q10Q1ZQ3GQ1kQ3FQ1tO2S3IQ2|p-0p-0p-0pB1121Q10Q2}Q1kQ25Q3FQ26p-0Q10Q27Q3FO4Q1{Q1tf0O;Q1vQ1vQ1wO9pB0120Q2sQ16f0O1Q1SO2g00BGQ1kQ1kQ1kQ1kQ1kQ1kQ1kQ2kQ2tO2Q2~O2Q36O2Q3<O2Q3AO2Q3EO2Q3HO2S3JQ1vpB1000Q1kQ2kQ1kQ2tQ1kQ2~Q1kQ36Q1kQ3<Q1kQ3AQ1kQ3EQ3HO2O2O2O2O2O2O2S3KQ3IpB1000Q3Jg00BbS3LQ3FQ1tQ1vQ3FQ3LQ1kQ1kQ1kQ1kQ1kQ11Q1lQ16f2O1Q1=O3S3MQ11Q1lQ16f2O1Q1@O3S3NO2S3OQ11Q1lQ16f2O1Q1DO3S3PO2S3QQ11Q1lQ16f2O1Q1GO3S3RO2S3SQ11Q1lQ16f2O1Q1JO3S3TO2S3UQ11Q1lQ16f2O1Q1MO3S3VO2S3WQ11Q1lQ16f2O1Q1PO3S3XQ1kQ3MQ1kQ3NQ1kQ3PQ1kQ3RQ1kQ3TQ1kQ3VQ1kQ3XQ11Q1lQ16f2O1Q1SO3S3YO2S3ZO2S3[O2S3\O2S3]O2S3^O2S3_O2Q3WQ3LQ1kQ1kQ1kQ1kQ11Q1lQ16f3O1Q1=O3S3`Q11Q1lQ16f3O1Q1@O3S3aO2S3bQ11Q1lQ16f3O1Q1DO3S3cO2S3dQ11Q1lQ16f3O1Q1GO3S3eO2S3fQ11Q1lQ16f3O1Q1JO3S3gO2S3hQ11Q1lQ16f3O1Q1MO3S3iQ1kQ3`Q1kQ3aQ1kQ3cQ1kQ3eQ1kQ3gQ1kQ3iQ1kQ11Q1lQ16f3O1Q1PO3S3jQ11Q1lQ16f3O1Q1SO3S3kO2S3lO2S3mO2S3nO2S3oO2S3pO2S3qO2Q3hQ3LQ1kQ1kQ1kQ11Q1lQ16f4O1Q1=O3S3rQ11Q1lQ16f4O1Q1@O3S3sO2S3tQ11Q1lQ16f4O1Q1DO3S3uO2S3vQ11Q1lQ16f4O1Q1GO3S3wO2S3xQ11Q1lQ16f4O1Q1JO3S3yQ1kQ3rQ1kQ3sQ1kQ3uQ1kQ3wQ1kQ3yQ1kQ11Q1lQ16f4O1Q1MO3S3zQ1kQ11Q1lQ16f4O1Q1PO3S3{Q11Q1lQ16f4O1Q1SO3S3|O2S3}O2S3~O2S40O2S41O2S42O2S43O2Q3xQ3LQ1kQ1kQ11Q1lQ16f5O1Q1=O3S44Q11Q1lQ16f5O1Q1@O3S45O2Q11Q1lQ16f5O1Q1DO3S46O2S47Q11Q1lQ16f5O1Q1GO3S48Q1kQ44Q1kQ45Q1kQ46Q1kQ48Q1kQ11Q1lQ16f5O1Q1JO3S49Q1kQ11Q1lQ16f5O1Q1MO3S4:Q1kQ11Q1lQ16f5O1Q1PO3S4;Q11Q1lQ16f5O1Q1SO3S4<O2O2S4=O2S4>O2S4?O2S4@O2S4AO2Q47Q3LQ1kQ11Q1lQ16f6O1Q1=O3S4BQ11Q1lQ16f6O1Q1@O3S4CO2S4DQ11Q1lQ16f6O1Q1DO3S4EQ1kQ4BQ1kQ4CQ1kQ4EQ1kQ11Q1lQ16f6O1Q1GO3S4FQ1kQ11Q1lQ16f6O1Q1JO3S4GQ1kQ11Q1lQ16f6O1Q1MO3S4HQ1kQ11Q1lQ16f6O1Q1PO3S4IQ11Q1lQ16f6O1Q1SO3S4JO2S4KO2O2S4LO2S4MO2S4NO2S4OO2Q4DQ3LQ11Q1lQ16f7O1Q1=O3S4PQ11Q1lQ16f7O1Q1@O3S4QQ1kQ4PQ1kQ4QQ1kQ11Q1lQ16f7O1Q1DO3S4RQ1kQ11Q1lQ16f7O1Q1GO3S4SQ1kQ11Q1lQ16f7O1Q1JO3S4TQ1kQ11Q1lQ16f7O1Q1MO3S4UQ1kQ11Q1lQ16f7O1Q1PO3S4VQ11Q1lQ16f7O1Q1SO3S4WO2O2O2O2S4XO2S4YO2S4ZO2Q4Pg00C>S4[Q11Q1lQ16f8O1Q1=O3S4\Q1kQ11Q1lQ16f8O1Q1@O3S4]Q1kQ11Q1lQ16f8O1Q1DO3S4^Q1kQ11Q1lQ16f8O1Q1GO3S4_Q1kQ11Q1lQ16f8O1Q1JO3S4`Q1kQ11Q1lQ16f8O1Q1MO3S4aQ1kQ11Q1lQ16f8O1Q1PO3S4bQ11Q1lQ16f8O1Q1SO3S4cO2O2O2O2O2S4dO2S4ef0O3i222H0pB0122Q4Qg00CXS4fQ4\Q4eQ4[Q4]Q4df0O3O3pB0122f0O6i231HpB0123Q4EQ4fQ4PQ4ZQ4fQ4QQ4YQ4[Q4RQ4Xf0O3O3O3pB0123f0O6pB0122Q48Q4fQ4BQ4OQ4fQ4CQ4NQ4fQ4EQ4MQ4[Q4FQ4Lf0O3O3O3O3pB0122f0O6pB0123Q3yQ4fQ44Q4AQ4fQ45Q4@Q4fQ46Q4?Q4fQ48Q4>Q4[Q49Q4=f0O3O3O3O3O3pB0123f0O6pB0122Q3iQ4fQ3rQ43Q4fQ3sQ42Q4fQ3uQ41Q4fQ3wQ40Q4fQ3yQ3~Q4[Q3zQ3}f0O3O3O3O3O3O3pB0122f0O6pB0123Q3XQ4fQ3`Q3qQ4fQ3aQ3pQ4fQ3cQ3oQ4fQ3eQ3nQ4fQ3gQ3mQ4fQ3iQ3lQ4[Q3jQ3kf0O3O3O3O3O3O3O3pB0123f0O6pB0122Q1tQ4fQ3MQ3_Q4fQ3NQ3^Q4fQ3PQ3]Q4fQ3RQ3\Q4fQ3TQ3[Q4fQ3VQ3ZQ4fQ3XQ3Yf0O3O3O3O3O3O3O3pB0122f0O6pB0123Q3KQ3LQ1mQ1uQ3IQ1mQ4[Q1kQ3WQ3XO2S4gQ3YQ4[Q3WQ3XQ4[Q3UQ3VQ4[Q3SQ3TQ4[Q3QQ3RQ4[Q3OQ3PQ4[Q3MQ3Nf0O3O3O3O3O3O3O3pB0122Q1uQ3LQ3NQ3^Q1kQ4gQ3YO2Q3NQ4[Q1kQ1kQ3hQ3iO2S4hQ3jO2S4iQ3kQ4[Q4hQ3jQ4[Q3hQ3iQ4[Q3fQ3gQ4[Q3dQ3eQ4[Q3bQ3cQ4fQ3`Q3af0O3O3O3O3O3O3O3pB0123Q3^Q3LQ3cQ3oQ1kQ4iQ3kO2Q3cQ4[Q1kQ1kQ1kQ3xQ3yO2S4jQ3zO2S4kQ3{O2S4lQ3|Q4[Q4kQ3{Q4[Q4jQ3zQ4[Q3xQ3yQ4[Q3vQ3wQ4fQ3tQ3uf0O3O3O3O3O3O3pB0122Q3oQ3LQ3wQ40Q1kQ4lQ3|O2Q3wQ4[Q1kQ1kQ1kQ1kQ47Q48O2S4mQ49O2S4nQ4:O2S4oQ4;O2S4pQ4<Q4[Q4oQ4;Q4[Q4nQ4:Q4[Q4mQ49Q4fQ47Q48f0O3O3O3O3O3pB0123Q40Q3LQ49Q4=Q1kQ4pQ4<O2Q49Q4[Q1kQ1kQ1kQ1kQ1kQ4DQ4EO2Q4FO2S4qQ4GO2S4rQ4HO2S4sQ4IO2S4tQ4JQ4[Q4sQ4IQ4[Q4rQ4HQ4fQ4qQ4Gf0O3O3O3O3pB0122Q4=Q3LQ4HQ4KQ1kQ4tQ4JO2Q4HQ4[Q1kQ1kQ1kQ1kQ1kQ1kQ4PQ4QO2Q4RO2Q4SO2Q4TO2S4uQ4UO2S4vQ4VO2S4wQ4WQ4[Q4vQ4VQ4fQ4uQ4Uf0O3O3O3pB0123Q4KQ3LQ4VQ4WQ1kQ4wQ4WO2Q4VQ4[Q1kQ1kQ1kQ1kQ1kQ1kQ4\Q4]O2Q4^O2Q4_O2Q4`O2Q4aO2S4xQ4bO2S4yQ4cQ4fQ4xQ4bf0O3O3pB0122Q4WQ4fQ4yQ4cf0O3pB0122f0O6pB0123f0O6pB0122f0O6pB0123f0O6pB0122f0O6pB0123f0O6pB0122f0O6pB0123O4O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2Q10Q11Q12g00D2f0O1Q1VO3g00ESQ16f0O1O1O2ei241spB0124o").
Qed.


Definition pcT (k : nat) : Z := nth k [0x17d50; 0x17d68; 0x17d80; 0x17d98; 0x17db0] 0.
Definition offT (k : nat) : Z := nth k [16; 120; 112; 96] 0.
Definition raT (k : nat) : Z := nth k [0x17d60; 0x17d78; 0x17d90; 0x17da8] 0.





Section Entry.


Local Ltac stcase :=
  lazymatch goal with
  | |- _ mod _ = 0 => subst; vm_compute; reflexivity
  | |- _ mod _ <> 0 => subst; vm_compute; discriminate
  | |- ~ (_ mod _ = 0) => subst; vm_compute; discriminate
  | |- 113 < _ => lia
  | |- ~ (113 < _) => lia
  | |- 68 >= _ => lia
  | |- ~ (68 >= _) => lia
  end.
End Entry.





Section Tests.
End Tests.





Section Fin.

Definition dend_rc (st : Z) : Z := if st =? BUSY_STATE then Z_DATA_ERROR else Z_OK.
End Fin.
End RefDeflateEnd1.

Module RefDeflateBound1.



From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require ZSeqExecP.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ZSeqExecP.BvAux.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateKZ.RefDeflateEnd1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Deflate.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).


Definition db_fixed (n : Z) : Z := n / 2 ^ 3 + n + n / 2 ^ 8 + n / 2 ^ 9 + 4.
Definition db_stored (n : Z) : Z := n / 2 ^ 5 + n + n / 2 ^ 7 + n / 2 ^ 11 + 7.

Definition db_wraplen (wrap strstart : Z) : Z :=
  if wrap =? 0 then 0
  else if wrap =? 1 then 6 + (if negb (strstart =? 0) then 4 else 0)
  else if wrap =? 2 then 18 else 6.

Definition db_result (n wl wbits hbits level : Z) : Z :=
  if negb (wbits =? 15) || negb (hbits =? 15)
  then (if (wbits <=? hbits) && negb (level =? 0) then db_fixed n else db_stored n) + wl
  else n / 2 ^ 12 + n + n / 2 ^ 14 + n / 2 ^ 25 + wl + 7.





Section Entry.


Local Ltac stcase :=
  lazymatch goal with
  | |- _ mod _ = 0 => subst; vm_compute; reflexivity
  | |- _ mod _ <> 0 => subst; vm_compute; discriminate
  | |- ~ (_ mod _ = 0) => subst; vm_compute; discriminate
  | |- 113 < _ => lia
  | |- ~ (113 < _) => lia
  | |- 68 >= _ => lia
  | |- ~ (68 >= _) => lia
  end.
End Entry.





Section Wrap.

Lemma sx32_of_int : forall x, - 2 ^ 31 <= x < 2 ^ 31 -> szwrap 32 (x mod 2 ^ 32) = x.
Proof. intros x Hx. rewrite szwrap_mod by lia. apply szwrap_small; [lia|]. change (2 ^ (32 - 1)) with 2147483648. lia. Qed.

Lemma mod64_of_int : forall x, - 2 ^ 31 <= x < 2 ^ 31 -> x mod 2 ^ 64 = (if x <? 0 then x + 2 ^ 64 else x).
Proof.
  intros x Hx. destruct (Z.ltb_spec x 0).
  - rewrite <- (Z.mod_add x 1 (2 ^ 64)) by lia. rewrite Z.mod_small by lia. lia.
  - apply Z.mod_small. lia.
Qed.


Lemma sx32_u_mod64 : forall x, 0 <= x < 2 ^ 32 ->
  szwrap 32 x mod 2 ^ 64 = (if x <? 2 ^ 31 then x else x - 2 ^ 32 + 2 ^ 64).
Proof.
  intros x Hx. unfold szwrap. change (2 ^ (32 - 1)) with 2147483648. change (2 ^ 32) with 4294967296 in *. change (2 ^ 31) with 2147483648.
  destruct (Z.ltb_spec x 2147483648).
  - rewrite (Z.mod_small (x + _)) by lia. rewrite Z.mod_small by lia. lia.
  - replace ((x + 2147483648) mod 4294967296) with (x + 2147483648 - 4294967296)
      by (rewrite <- (Z.mod_add _ (-1)) by lia; symmetry; apply Z.mod_small; lia).
    rewrite <- (Z.mod_add _ 1) by lia. rewrite Z.mod_small by lia. lia.
Qed.
End Wrap.





Section Tail.
End Tail.
End RefDeflateBound1.

Module RefDeflateDict1.



From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require ZSeqExecP.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ZSeqExecP.BvAux.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateKZ.RefDeflateEnd1.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateKZ.RefDeflateBound1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Deflate.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).





Section Entry.


Definition sd_pc1 (st : Z) : Z := if (st =? 42) || (st =? 57) then 0x1528c else 0x1526c.

Local Ltac stcase :=
  lazymatch goal with
  | |- _ mod _ = 0 => subst; vm_compute; reflexivity
  | |- _ mod _ <> 0 => subst; vm_compute; discriminate
  | |- ~ (_ mod _ = 0) => subst; vm_compute; discriminate
  | |- 113 < _ => lia
  | |- ~ (113 < _) => lia
  | |- 68 >= _ => lia
  | |- ~ (68 >= _) => lia
  end.
End Entry.





Section Disp.
End Disp.





Section Disp2.
End Disp2.





Section Epi.
End Epi.
End RefDeflateDict1.

Module RefDeflateDict2.



From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require ZSeqExecP.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ZSeqExecP.BvAux.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateKZ.RefDeflateEnd1.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateKZ.RefDeflateBound1.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateKZ.RefDeflateDict1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).





Definition sd_pc2 (wrap st look : Z) : Z :=
  if wrap =? 2 then 0x153d8
  else if wrap =? 1 then (if (st =? 42) && (look =? 0) then 0x1540c else 0x153d8)
  else 0x152a4.

Section W2.
End W2.





Section Adl.
End Adl.






Definition sd_n (ws dl : Z) : Z := if dl <? ws then dl else ws.
Definition sd_pd (ws dl pd : Z) : Z := if dl <? ws then pd else pd + (dl - ws).

Section PostAdl.
End PostAdl.





Definition sd_pc3 (ws dl wrap : Z) : Z :=
  if dl <? ws then 0x152cc else if wrap =? 0 then 0x15448 else 0x152cc.

Section B152ac.
End B152ac.





Lemma sll32_srl31 : forall x, 0 <= x < 2 ^ 31 -> (x * 2 ^ 32) mod 2 ^ 64 / 2 ^ 31 = 2 * x.
Proof.
  intros x Hx. rewrite Z.mod_small by lia.
  replace (x * 2 ^ 32) with (2 * x * 2 ^ 31) by lia. rewrite Z.div_mul by lia. reflexivity.
Qed.

Section Clear1.
End Clear1.





Section Clear2.
End Clear2.





Section Call1.
End Call1.





Section Head.

Definition sd_head_pc (second : bool) : Z := if second then 0x15388 else 0x152f0.
End Head.





Section Body.
End Body.





Section Call2.
End Call2.





Section Final.
End Final.
End RefDeflateDict2.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section KZF.

  
  Lemma bytes_sep : forall a n b m, 0 < n -> 0 < m ->
    (forall z, b <= z < b + m -> ~ (a <= z < a + n)) -> sep a n b m.
  Proof.
    intros a n b m Hn Hm H. unfold sep.
    destruct (Z_lt_le_dec b a) as [Hba|Hab].
    - destruct (Z_lt_le_dec a (b + m)) as [Ham|Ham]; [| right; lia]. exfalso. apply (H a); lia.
    - left. specialize (H b ltac:(lia)). lia.
  Qed.
End KZF.
