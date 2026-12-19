(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefFlushBlk13.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 2376 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefBuildTree9.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefTrStored_run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefScanTree_run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefTrInit_run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefFlushBlk1.


From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DSLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefTreesApi.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefTreesApi.TreeMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreesTab.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreesRod.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefBuildTree4.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.BuildTreeRod.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BuildTreeModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import GenBitlenModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import CompressModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require SendModel.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ScanModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TrSmallModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require  GenCodesModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateLz.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefTreesApi.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefTreesApi.RefBitsLib.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefSendTree4.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefBitsFwd.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefTreesApi.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefBuildTree4.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefBuildTreeLib.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefBuildTree4.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefBuildTree1.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefBuildTree9.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefTrStored_run.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefScanTree_run.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefTrInit_run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefSendTree4.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefSendTree1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefSendTree4.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefCompressBlk1.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefFlushBlk1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefFlushBlk2 () := "I47Corelib7Numbers7BinNums1Z00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z3oppC56Stdlib6ZArith6BinInt1Z3powK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03K47Corelib7Numbers7BinNums8positive01C56Stdlib6ZArith6BinInt1Z2ltK47Corelib4Init5Logic3and01I47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic3notK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extK47Corelib4Init9Datatypes4list02I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega:ZMicromega;ZArithProof01K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op201K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega7EnvRing5PExpr06K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega=RingMicromega3Op205C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findI47Corelib4Init5Logic5False00K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega=RingMicromega5Psatz07C47Corelib4Init5Logic3iffC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z:SymEx2Expr6szwrap".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).



Section Walk.
Variable F : franges.
Variable S : Z.
Variable p : ds_ptrs.
Variable PBL : Z.
Variable ds : deflate_state.
Variable sp : Z.
Variable buf : option Z.
Variable bufp : Z.
Variable len : Z.
Variable last : Z.
Local Notation PB := (p_pending_buf p).
Local Notation SP := (sp - 80).

Local Ltac nf := cbn [OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefBuildTree1.stF].









Definition FBF : list (nat * Z) :=
  [(0%nat, 65536); (1%nat, 65536); (2%nat, 573); (3%nat, 256); (4%nat, 65536); (5%nat, 16); (6%nat, 65536)].

Definition VBF : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 32); (35%nat, 2 ^ 64); (36%nat, 2); (37%nat, 2 ^ 63);
   (38%nat, 2 ^ 64); (39%nat, 2 ^ 64); (40%nat, 2 ^ 64); (41%nat, 2 ^ 64); (42%nat, 2 ^ 64); (43%nat, 2 ^ 64);
   (44%nat, 65536); (45%nat, 17); (46%nat, 2 ^ 63); (47%nat, 2 ^ 64)].


Definition VBF1 : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 32); (35%nat, 2 ^ 64); (36%nat, 2); (37%nat, 2 ^ 63);
   (38%nat, 2 ^ 64); (39%nat, 2 ^ 64); (40%nat, 2 ^ 64); (41%nat, 2 ^ 64); (42%nat, 2 ^ 64); (43%nat, 2 ^ 64);
   (44%nat, 65536); (45%nat, 2 ^ 32); (46%nat, 2 ^ 63); (47%nat, 2 ^ 64)].


Lemma szwrap32_u64_is2 : forall dt, - 2 ^ 31 <= dt < 2 ^ 31 -> (szwrap 32 (dt mod 2 ^ 32) mod 2 ^ 64 = 2 <-> dt = 2).
Proof.
  ltac2:(KReplay.run1 (kr_t_RefFlushBlk2 ()) [] "p%1p%2p%3p'2g0000S10g000NS11g000iS12g001ES13g001bS14g002?S15g002]S16g003BS17O1O1S18Q15g003gS19Q19Q19Q19Q17O1O1S1:O1O1O1O2S1;O1f0O2g004LS1<f0Q1;O2O2g004hg005CS1=Q10g005]S1>g006=S1?Q1>g006ZS1@Q1>f1Q15Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q17O1O1S1AO1O1O1S1BO1S1CO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1DO1S1EO1S1FO2Q15Q1DO1S1GO2Q1FO2Q1GO2Q15Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q1EO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1HO2Q18O3S1IQ1=Q10f2Q18O3pB1000Q1=Q10f1Q18O3S1JQ1=Q10Q1>Q1?Q1>Q1@Q1>f2Q1FO2Q1GO2Q1FO2Q1GO2S1KQ1HO2Q18O3pB1000Q1Ig0077S1LQ1KQ1HO2S1Mg007XS1NQ1=Q10Q1Hg0081S1OO3S1PO1Q1=Q10Q1?Q1>Q1@Q1>f3Q1FO2Q1GO2Q1FO2Q1GO2S1QQ1@g008OS1RQ1Hg008lS1SQ1QQ1HO2O2Q1>Q1QQ1HO2O2O3pB1000S1Tg009IS1UQ1QQ1HO2S1VQ1<Q1OQ1HO2S1WQ11Q12Q1OQ1>Q1?Q1>Q1@Q1>f4Q1FO2Q1GO2Q1FO2Q1GO2S1XQ1HO2S1YO2Q1<Q1YQ1HO2O2pB1000S1Zg00:0S1[Q1XQ1HO2S1\Q1<Q1HQ1OO2Q11Q1<Q1HQ1>Q1?Q1>Q1@Q1>f5Q1FO2Q1GO2Q1FO2Q1GO2S1]Q1HO2S1^O2Q12Q1^Q1OO2O2pB1000S1_g00:WS1`Q1]Q1HO2S1aQ1PQ1=Q10Q1SQ1?Q1>Q1@Q1>f6Q1FO2Q1GO2Q1FO2Q1GO2S1bQ1HO2Q1OO3pB1000S1cg00;=S1dQ1bQ1HO2S1eQ1PQ1=Q10Q1>Q1?Q1>Q1@Q1>f7Q1FO2Q1GO2Q1FO2Q1GO2S1fQ1HO2Q1fO3pB1000S1gQ1SQ1fQ1HO2S1hQ10Q1>Q1?Q1>Q1@Q1>f8Q1FO2Q1GO2Q1FO2Q1GO2Q1HO2S1iQ10Q1LQ1@Q1>f9Q1FO2Q1GO2Q1FO2S1jQ1NQ1=Q10Q1FQ1OO3S1kO1S1lQ1=Q10Q1@Q1>f:Q1FO2Q1GO2S1mQ1@Q1RQ1FQ1SQ1mQ1FO2O2Q1>Q1mQ1FO2O2O3pB1000S1nQ1UQ1mQ1FO2S1oQ1<Q1OQ1FO2S1pQ11Q12Q1OQ1>Q1@Q1>f;Q1FO2Q1GO2S1qQ1FO2S1rO2Q1<Q1rQ1FO2O2pB1000S1sQ1[Q1qQ1FO2S1tQ1<Q1FQ1OO2S1uQ11Q1<Q1FQ1>Q1@Q1>f<Q1FO2Q1GO2S1vQ1FO2S1wO2Q12Q1wQ1OO2O2pB1000S1xQ1`Q1vQ1FO2S1yQ1kQ1=Q10Q1SQ1@Q1>f=Q1FO2Q1GO2S1zQ1FO2Q1OO3pB1000S1{Q1dQ1zQ1FO2S1|Q1kQ1=Q10Q1>Q1@Q1>f>Q1FO2Q1GO2S1}Q1FO2Q1}O3pB1000S1~Q1SQ1}Q1FO2S20Q10Q1>Q1@Q1>f?Q1FO2Q1GO2Q1FO2S21Q10Q1Lf@Q1FO2S22Q1lQ1=Q10fAQ1@Q1RQ1FQ1SfAQ1FO2O2Q1>fAQ1FO2O2O3pB1000S23Q1UfAQ1FO2S24Q1pQ11Q12Q1OQ1>fBQ1FO2S25O2Q1<Q25Q1FO2O2pB1000S26Q1[fBQ1FO2S27Q1uQ11Q1<Q1FQ1>fCQ1FO2S28O2Q12Q28Q1OO2O2pB1000S29Q1`fCQ1FO2S2:Q1kQ1=Q10Q1SfDQ1FO2Q1OO3pB1000S2;Q1dfDQ1FO2S2<Q1kQ1=Q10Q1>fEQ1FO2fEO3pB1000S2=Q1SfEQ1FO2S2>Q10Q1>fFQ1FO2S2?Q10Q10Q10Q10Q10Q10Q10Q10g00;cS2@g00<CS2Ag00<oS2Bg00=[S2CQ10g00>DS2DQ10g00>mQ10g00?NQ17O1O2S2Eg00?lS2FQ10g00@US2GQ2GQ2GQ2GQ2GQ2Gg00A4S2HO1O1S2IO1S2JO1S2KO1S2LO1S2MO2S2NO3S2OQ2CQ10Q2DQ10Q2EQ2FQ10Q2LO2S2PO3S2QQ2CQ10Q2DQ10Q2EQ2FQ10Q2KO2S2RO3S2SQ2CQ10Q2DQ10Q2EQ2FQ10Q2JO2S2TO3S2UQ2FQ10Q2GQ2HO1O2S2VO3O3O3O3Q2BQ2CQ10Q2FQ10Q2GQ2MO1S2WO2S2XQ2CQ10Q2NQ2CQ10Q2PQ2CQ10Q2RQ2VO3O3O3O3g00ASS2YQ2CQ10Q2VQ2FQ10Q2HO2S2ZO3S2[g00B?S2\O2S2]O2O2Q2@Q2AQ2BQ2CQ10Q2OQ2CQ10Q2QQ2CQ10Q2SQ2CQ10Q2UQ2ZO3O3O3O3Q2BQ2CQ10Q2XQ2CQ10Q2NQ2CQ10Q2PQ2CQ10Q2RQ2TO3O3O3O3Q2]O2O2g00BkS2^Q2AO1O3O3g00CKS2_Q2AO1g00CkS2`Q10Q2`Q10g00DIS2aQ10f4O2f2Q2aQ10f6O2O4f1Q2`Q10Q2aQ10f5O2f3Q2aQ10f7O2O4O4S2bg00DgS2cQ10O1g00EES2dg00EiS2eQ10O1g00FTS2fg00G3S2gQ2gg00GSS2hQ2dQ2eQ10O1Q2fQ2gQ2gQ2hg00H3S2iQ2eQ10O1Q2fQ2gQ2gQ2hg00HWS2jQ2eQ10O1Q2fQ2gQ2gQ2hg00I;S2kQ10g00IfS2lQ10Q1FO2S2mg00JIS2nQ2lQ10Q1OO2S2oO4g00K0S2pO7O6S2qg00KPS2rQ2gO1Q2jQ2eQ10O1Q2fQ2gQ2gQ2hQ2kQ10g00L2S2sQ10Q17O2S2tQ2ng00LUS2uQ10g00M8S2vQ10Q2mQ2sQ10Q1:O2O3Q2sQ10Q19Q16Q17O1O1O2S2wO3S2xO4Q2pO7O8Q2rQ2gO1Q2dQ2eQ10O1Q2fQ2gQ2gQ2hQ2dQ2eQ10O1Q2fQ2gQ2gQ2hQ2qQ2rQ2gO1Q2jQ2eQ10O1Q2fQ2gQ2gQ2hQ2kQ10Q2uQ10Q2wQ2lQ10Q1GO2S2yO3Q2nQ2uQ10Q2vQ10Q2mQ2sQ10Q16Q19Q17O1O1O2O3Q2sQ10Q19Q17O1O2S2zO3O4Q2pO7O8S2{Q2rQ2gO1Q2dQ2eQ10O1Q2fQ2gQ2gQ2hQ2dQ2eQ10O1Q2fQ2gQ2gQ2hQ2iQ2eQ10O1Q2fQ2gQ2gQ2hQ2jQ2eQ10O1Q2fQ2gQ2gQ2hQ2kQ10Q2lQ10Q1HO2S2|Q2nQ2oO4Q2pO7O6S2}Q2rQ2gO1Q2jQ2eQ10O1Q2fQ2gQ2gQ2hQ2kQ10g00M[Q10Q2zQ2yO3S2~Q2nQ2uQ10Q2vQ10Q2|Q2sQ10Q1AO2O3S30Q2sQ10Q16Q17O1O2S31O3O4Q2pO7O8Q2rQ2gO1Q2dQ2eQ10O1Q2fQ2gQ2gQ2hQ2jQ2eQ10O1Q2fQ2gQ2gQ2hQ2kQ10Q31Q2nQ2lQ10Q18O2S32O4Q2pO7S33Q2rQ2gO1Q2dQ2eQ10O1Q2fQ2gQ2gQ2hg00N>S34Q2eQ10O1Q2fQ2gQ2gQ2hQ2jQ2eQ10O1Q2fQ2gQ2gQ2hQ2kQ10g00NbQ10Q2yO2g00OES35Q2tO4Q2pO7Q2jQ2eQ10O1Q2fQ2gQ2gQ2hQ2kQ10Q2tg00OlS36Q2yO4Q2pO7O7Q2rQ2gO1Q2jQ2eQ10O1Q2fQ2gQ2gQ2hQ2kQ10Q2tQ2nQ32O4Q2pO7S37O8O8O8O8O8g00PSQ2eQ10O1Q2hO2S38g00Q5f0f2g00Qgg00RAS39g00RaS3:O2Q1=Q39g00SAf0f2O2Q3:O3dg00SmQ10Q1Of1O3O4S3;i204__ffpB2120i218__varmappB2121i225__witpB2122i234__x1pB0123i244__x2pB0124i254__x3pB0125i264__x4pB0126i274__x5pB0127i284__x6pB0128i294__x7pB0129Q10Q10Q10Q10Q10Q10Q10Q1kg00TLS3<pB1000S3=Q1=Q10f1Q1@Q1RQ1Ff7O2S3>f5O2S3?O3pB1000Q3=Q1=Q10Q1@f6Q1GO2Q1@Q3>f4O2O3pB1000Q1PQ3<pB1000S3@Q1=Q10Q1?f5Q1GO2Q1@Q1RQ1Hf6O2f4O2O3pB1000Q1=Q10f4Q18O3Q11Q12Q13Q1GO1f4O2Q1<f4Q1GO2O2Q1=Q10f5Q18O3pB1000pB1000pB1000pB1000pB1000pB1123pB1124pB1125pB1126pB1127pB1128pB1129f0f2f9f1f@f8f?fHf7f>fEfFfGO<i2:7__arithpB212:i2;2r1pB212;i2<2q1pB212<i2=3H14pB212=i2>3H13pB212>i2?3H12pB212?i2@3H11pB212@i2A3H10pB212Ai2B2r0pB212Bi2C2q0pB212Ci2D2H9pB212Di2E2H8pB212Ei2F2H7pB212Fi2G2H6pB212Gi2H2H5pB212Hi2I1rpB212Ii2J1qpB212Ji2K2H4pB212Ki2L2H3pB212Li2M2H2pB212Mi2N2H1pB212Ni2O2H0pB212Oi2P1HpB012PQ1JQ1MQ1TQ1VQ1ZQ1\Q1_Q1aQ1cQ1eQ1gQ1hQ10Q1iQ10Q1jQ1nQ1oQ1sQ1tQ1xQ1yQ1{Q1|Q1~Q20Q10Q21Q10Q22Q23Q24Q26Q27Q29Q2:Q2;Q2<Q2=Q2>Q10Q2?Q10Q10Q10Q10Q10Q10Q10Q10Q2@Q2AQ2BQ2CQ10Q2DQ10Q2EQ2FQ10Q2GQ2WO1S3AO2S3BO3S3CQ2CQ10Q2QQ2CQ10Q2RQ2CQ10Q2DQ10Q2EQ2FQ10Q2IO2S3DO3S3EQ2VO3S3FO3O3O3Q2BQ2CQ10Q2FQ10Q2GQ3AO1S3GO2S3HQ2CQ10Q2NQ2CQ10Q2TQ3FO3O3O3Q2]O2O2Q2@Q2AQ2BQ2CQ10Q3CQ2CQ10Q2QQ2CQ10Q3EQ2[O3O3O3Q2BQ2CQ10Q2DQ10Q2EQ3HO3Q2CQ10Q3BQ2CQ10Q2OQ3DO3O3O3Q2BQ2[Q2BQ2CQ10Q2FQ10Q2GQ2GQ3GO1S3IO1S3JO2Q2CQ10Q3HQ2CQ10Q3BQ2SO3O3O3Q2BQ2[Q2BQ2CQ10Q2FQ10Q2GQ2GQ3JO1O1O2Q2CQ10Q2FQ10Q3IO2Q2CQ10Q3BQ2CQ10Q2XQ2OO3O3O3O3Q2YQ2CQ10g00TiQ10g00URQ10Q1FO2Q2VO3Q2CQ10Q2RQ2ZO3O3Q2\O2O2O2O2O2O2O2Q2^Q2AO1O3O3Q2_Q2AO1Q2bQ2cQ10O1Q2dQ2eQ10O1Q2fQ2gQ2gQ2hQ2dQ2eQ10O1Q2fQ2gQ2gQ2hQ2qQ2rQ2gO1Q2jQ2eQ10O1Q2fQ2gQ2gQ2hQ2kQ10Q31Q2nQ2xO4Q2pO7O8Q2rQ2gO1Q2dQ2eQ10O1Q2fQ2gQ2gQ2hQ2dQ2eQ10O1Q2fQ2gQ2gQ2hQ2jQ2eQ10O1Q2fQ2gQ2gQ2hQ2kQ10Q2oQ36Q2mO4Q2pO7Q2rQ2gO1Q34Q2eQ10O1Q2fQ2gQ2gQ2hQ2jQ2eQ10O1Q2fQ2gQ2gQ2hQ2kQ10Q2oQ35Q2zO4Q2pO7Q2jQ2eQ10O1Q2fQ2gQ2gQ2hQ2kQ10Q2zQ36Q2mO4Q2pO7O7O8Q2rQ2gO1Q2dQ2eQ10O1Q2fQ2gQ2gQ2hQ2{Q2rQ2gO1Q2dQ2eQ10O1Q2fQ2gQ2gQ2hQ2dQ2eQ10O1Q2fQ2gQ2gQ2hQ2jQ2eQ10O1Q2fQ2gQ2gQ2hQ2kQ10Q2oQ36Q2|O4Q2pO7Q2rQ2gO1Q34Q2eQ10O1Q2fQ2gQ2gQ2hQ2jQ2eQ10O1Q2fQ2gQ2gQ2hQ2kQ10Q2oQ35Q2tO4Q2pO7Q2jQ2eQ10O1Q2fQ2gQ2gQ2hQ2kQ10Q2tQ36Q2|O4Q2pO7O7O8Q2rQ2gO1Q2dQ2eQ10O1Q2fQ2gQ2gQ2hQ2dQ2eQ10O1Q2fQ2gQ2gQ2hQ2}Q2rQ2gO1Q2jQ2eQ10O1Q2fQ2gQ2gQ2hQ2kQ10Q2~Q2nQ2uQ10Q30Q2tO3O4Q2pO7O8Q2rQ2gO1Q2dQ2eQ10O1Q2fQ2gQ2gQ2hQ33Q2rQ2gO1Q37O8O8O8O8O8O8Q38Q3;pB2120pB2121pB2122pB0123pB0124pB0125pB0126pB0127pB0128pB0129Q10Q10Q10Q10Q10Q10Q10Q3=Q1=Q10f2Q3?O3pB1000Q1pQ11Q12Q1Of4O2S3KQ1<f4Q1FO2O2pB1000Q3=Q1=Q10Q1@f7Q1GO2Q1@Q1RQ1Ff8O2f5O2O3pB1000Q1WQ11Q3KQ1<f4Q1HO2O2pB1000Q3@Q1=Q10Q1?f7Q1GO2Q1@Q1RQ1Hf8O2f5O2O3pB1000Q1=Q10f6Q18O3S3LQ3LpB1000pB1000pB1000pB1000pB1000pB1000pB1123pB1124pB1125pB1126pB1127pB1128pB1129f0f2f9f1f@f8fHf?f7f=f>fDfEfFO=pB212:pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB012PO4g00V;Q1=Q10Q1>g00VTQ15Q1BO1S3MQ1>f1Q14Q18Q3MO2O2O2Q14Q18Q15Q1CO1O2O2Q18O3Q1JO2ei2Q3HdtpB012Qi2R2dtpB012Ro").
Qed.

Local Ltac sideF := try solve [ intros; apply (RefBuildTree5.extra_view_bound' TL) ].


Inductive fkind := FOther | FOpt | FStat | FSymNext | FMatches.

End Walk.
