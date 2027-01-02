(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefInflateA_LEN2.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 22 of its 148 lines of code are new or changed and 11 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)



From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZChecksum.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZChkAdl.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require InffastCtx.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.InffastCtx.ISLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InffastMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InffastCtx.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InffastSafe.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InffastModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import AdlerModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require ZSeqExecP.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ZSeqExecP.BvAux.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefUpdWin1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateRel.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateInit1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateKZ.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateCtx.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateLoop.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateCalleeSpec.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateArmLib.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateArmLib2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateA_DIST1.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArmLib3.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateA_FLAGS.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateA_HCRC.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateA_FLAGS.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateA_NAME.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateA_FLAGS.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateA_EXTRA.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateA_FLAGS.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateA_HDR.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateA_FLAGS.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateA_DIST1.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateA_DISTEXT.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateOkb.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateA_DIST2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateA_DIST2.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateA_LEN1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Inflate.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.InflateArms.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Inflate.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefInflateA_LEN2 () := "I47Corelib4Init9Datatypes3nat00C47Corelib4Init9Datatypes7nat_indI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast3ffx00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState=inflate_state00I47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast3ffs00I47Corelib4Init9Datatypes6option00I47Corelib4Init5Logic2eq00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast5fstep00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast6dodistK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast5fstep02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState3BADK47Corelib4Init9Datatypes3nat01C47Corelib4Init5Logic6eq_indI47Corelib4Init5Logic4True00I47Corelib4Init5Logic5False00K47Corelib4Init5Logic4True01C47Corelib4Init5Logic9False_indK47Corelib4Init9Datatypes3nat02C47Corelib4Init9Datatypes4negbC56Stdlib6ZArith6BinInt1Z3eqbC56Stdlib6ZArith6BinInt1Z4landC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState7code_opK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03K47Corelib7Numbers7BinNums1Z01I47Corelib4Init9Datatypes4bool00C56Stdlib6ZArith6BinInt1Z3ltbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface6wrap32C56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast5f_outC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast5fdropC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast9fset_distC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast6f_bitsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState9code_bitsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState8code_valK47Corelib7Numbers7BinNums8positive01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast5fpullC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast6f_distC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast6f_holdC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast5zmaskC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast5x_begC47Corelib4Init9Datatypes4andbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast7x_whaveC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast6x_saneC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast7fset_opK47Corelib4Init9Datatypes6option01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFastTMSG_ff_invalid_distance_too_far_backK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast5fstep01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast9copy_tailC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast;copy_while3C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast7x_wnextC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast4f_opC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast9fset_fromK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast7fromptr01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast7x_wsizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast5f_lenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast7copy_opC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast8fset_lenK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast7fromptr02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast8copy_do3C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState7code_atC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState;is_distcodeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFastLMSG_ff_invalid_distance_codeC47Corelib4Init5Logic7f_equalK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast3ffs01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast4f_inC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast6f_fromC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast4f_obK47Corelib4Init5Logic2eq01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast9fset_holdC56Stdlib6ZArith6BinInt1Z6shiftr".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).






Lemma iterZ_inv : forall {A B} (P : B -> Prop) n (step : A -> A + B) dflt,
  (forall a b, step a = inr b -> P b) -> (forall a, P (dflt a)) -> forall a, P (iterZ n step dflt a).
Proof.
  intros A B P n step dflt Hs Hd.
  assert (G : forall k a, P (match iterK_nat k step a with inl a' => dflt a' | inr b => b end)).
  { induction k as [|k IH]; intros a; cbn [iterK_nat]; [apply Hd|].
    destruct (step a) as [a'|b] eqn:E; [apply IH | exact (Hs _ _ E)]. }
  intros a. rewrite iterZ_nat. apply G.
Qed.

Lemma dodist_break : forall k x s here f f' md mg, dodist k x s here f = FBreak f' md mg -> md = BAD.
Proof.
  ltac2:(KReplay.run1 (kr_t_RefInflateA_LEN2 ()) [] "p%1p%2p%3p%4p'2g0000S10g000OQ10g0010S11g002IS12g003mS13g004KS14Q14Q13g005dS15Q13O1g006FS16g006`S17g008;S18f7f6f5f4f3O5g009US19f2f1f0O3S1:O3Q16Q13f2g00;0S1;O3pB1000i202mgpB1120i212mdpB1121i222f'pB1122i231fpB1123i244herepB1124i251spB1125i261xpB1126S1<i271kpB0127Q11Q12Q13Q14Q14Q13Q15Q13O1Q16Q17Q18g00<HS1=f6f5f4f3O5Q1:O3g00<gS1>Q17Q18Q1=f7f6f5f4O5Q17Q17p-0f0g00=Cg00=_S1?i284modei293msgn0112300021012330123128129i2:1epB012:S1@g00><S1AQ19f3f2f1O3f0O6Q1?g00>XS1BQ16Q13f3Q1;O3f0O2i2;2H0pB212;i2<1HpB012<pB0120pB0121pB0122pB0123pB0124pB0125pB0126Q10Q1<Q11Q12Q13Q14Q14Q13Q15Q13O1Q16Q17Q18g00?7f8O1f6f5f4f3O5Q1:O3g00?VS1Cg00@4S1Dg00@QS1Eg00@oS1Ff5O1g00BKS1Gg00BiS1HQ1HQ1HQ1Hg00CNS1IO1O1O1S1JO1S1KO1O2g00D3S1LO2O1g00DQS1MQ1MQ16Q17Q1MQ17f0Q1MQ17g00E1S1Ng00ENS1Og00FcS1Pg00G@S1Qg00HYS1Rg00J2S1SQ1MQ14Q1Ng00KOS1TQ1SQ1Rf6g00LiS1Uf7O1O2S1Vg00NGS1Wf7O1O2S1XO1Q1EQ1Ff7O1Q1Gg00OdS1YQ1YQ1YQ1IO1O1O1S1ZO1S1[O2S1\O2Q1MQ14Q1NQ1Tg00PIS1]f9Q1XO2S1^O1Q1\O2Q1]f9Q1^O2Q1^n0100000020000Q1Xn0100000020100S1_Q1Og00QbS1`g00R?S1aQ1_O1Q1EQ1Og00SYS1bQ1_O1O1g00U3S1cQ1\O1O2O2O1O2Q1\O2S1dO1S1eg00VLS1ff9O1O2O1S1gQ1aQ1dO1S1hO2S1iQ1MQ17g00WeS1jQ1Ng00XCS1kf9O1Q1OQ1PQ1hQ1gO2O1S1lO2Q1CQ1Dg00Y^S1mf9O1Q1LO2O1O2Q19g00[8S1nQ1dQ1lO2S1oQ1;g00\SS1pQ13g00]5O2S1qO3g00^mS1rg00`HS1sf9g00aeS1tf9Q1MQ14Q1Dg00cDS1uf9O1Q1LO2Q1MQ14Q1Ng00d_S1vg00f7S1wQ1og00gTS1xQ1Pg00i1S1yf9O1Q1vQ1oO1S1zO2O1O2S1{O1S1|g00jLS1}Q1{O1S1~O2Q1wg00keS20f9g00m@S21Q1{Q1OQ1PQ1~Q1|O2O1O2O2S22g00n\S23Q1PQ1QQ22O1Q1aQ22O1O2O1O2Q1{n0100000020101Q1MQ14Q1NQ1uf9O1Q1zO2Q1MQ14Q1NQ1vQ1nQ1wQ1oQ1xQ1PQ1`Q1yf9O1Q1uf9O1O2Q1zO2O1O2S24Q1OQ1PQ1vQ24O1Q1uf9O1O2O1O2S25O1S26Q1}Q25O1S27O2Q1MQ14Q1NQ1uf9O1Q1}Q1wQ20f9Q21Q25Q1OQ1PQ27Q26O2O1O2O2Q1xQ1LO1O2S28O1O2Q1wQ20f9Q21Q1nQ28Q1uf9O1O2S29Q1OQ1PQ1}Q29O1Q1vQ29O1O2O1O2O2S2:Q23Q1PQ1QQ2:O1Q1aQ2:O1O2O1O2Q28n0100000020101Q25n0100000020101Q1MQ14Q1NQ1vQ1wQ1oQ1xQ1PQ1uf9O1Q1zO2O1O2S2;O1S2<Q1}Q2;O1S2=O2Q1wQ20f9Q21Q2;Q1OQ1PQ2=Q2<O2O1O2O2S2>Q23Q1PQ1QQ2>O1Q1aQ2>O1O2O1O2Q2;n0100000020101n0100000020101n0100000020101O2O2O1n0100000020101Q1rQ1sf9g0109S2?f9Q1wQ1dQ23Q1PQ1eQ1hO2O1O2O2O2O1n0100000020101Q1MQ17Q1DQ1EQ1Ff7O1Q1GQ1HQ1HQ1KO1O1O1S2@O2Q1LO2S2AQ18f;f9f8g011US2Bf8g0131S2Cf8O1Q1`Q1Wf7O1Q1EQ1bQ1VO1Q1cQ1Ff7O1O1O2O2O3Q1VO5Q19Q1VQ1;Q1pQ13g014QO2S2DO3n0100000020000n0100000020101Q19f5f4f3O3O3Q16Q13f5Q1;O3pB112<f0Q16Q17Q1MQ17Q1NQ1OQ1PQ1QQ1RQ1SQ1MQ14Q1NQ1TQ1SQ1Rf5Q1Uf6O1O2S2EQ1Wf6O1O2S2FO1Q1EQ1Ff6O1Q1[O2S2GO2Q1MQ14Q1NQ1TQ1]f8Q2FO2S2HO1Q2GO2Q1]f8Q2HO2Q2Hn0100000020000Q2Fn0100000020100S2IQ1OQ1`Q1aQ2IO1Q1EQ1OQ1bQ2IO1O1Q1cQ2GO1O2O2O1O2Q2GO2S2JO1S2KQ1ff8O1O2O1S2LQ1aQ2JO1S2MO2Q1MQ17Q1jQ1NQ1kf8O1Q1OQ1PQ2MQ2LO2O1S2NO2Q1CQ1DQ1mf8O1Q1LO2O1O2Q19Q1nQ2JQ2NO2S2OQ1;Q1qO3Q1rQ1sf8Q1tf8Q1MQ14Q1DQ1uf8O1Q1LO2Q1MQ14Q1NQ1vQ1wQ2OQ1xQ1PQ1yf8O1Q1vQ2OO1S2PO2O1O2S2QO1S2RQ1}Q2QO1S2SO2Q1wQ20f8Q21Q2QQ1OQ1PQ2SQ2RO2O1O2O2S2TQ23Q1PQ1QQ2TO1Q1aQ2TO1O2O1O2Q2Qn0100000020101Q1MQ14Q1NQ1uf8O1Q2PO2Q1MQ14Q1NQ1vQ1nQ1wQ2OQ1xQ1PQ1`Q1yf8O1Q1uf8O1O2Q2PO2O1O2S2UQ1OQ1PQ1vQ2UO1Q1uf8O1O2O1O2S2VO1S2WQ1}Q2VO1S2XO2Q1MQ14Q1NQ1uf8O1Q1}Q1wQ20f8Q21Q2VQ1OQ1PQ2XQ2WO2O1O2O2Q1xQ1LO1O2S2YO1O2Q1wQ20f8Q21Q1nQ2YQ1uf8O1O2S2ZQ1OQ1PQ1}Q2ZO1Q1vQ2ZO1O2O1O2O2S2[Q23Q1PQ1QQ2[O1Q1aQ2[O1O2O1O2Q2Yn0100000020101Q2Vn0100000020101Q1MQ14Q1NQ1vQ1wQ2OQ1xQ1PQ1uf8O1Q2PO2O1O2S2\O1S2]Q1}Q2\O1S2^O2Q1wQ20f8Q21Q2\Q1OQ1PQ2^Q2]O2O1O2O2S2_Q23Q1PQ1QQ2_O1Q1aQ2_O1O2O1O2Q2\n0100000020101n0100000020101n0100000020101O2O2O1n0100000020101Q1rQ1sf8Q2?f8Q1wQ2JQ23Q1PQ2KQ2MO2O1O2O2O2O1n0100000020101Q19f4f3f2O3S2`O3Q1iQ1MQ1MQ16Q17Q1MQ17f0Q1MQ17Q1jQ1NQ1kf;O1Q1OQ1PQ1aQ1RQ1SQ1MQ14Q1NQ1TQ1SQ1Rf8Q1Uf9O1O2S2aQ1Wf9O1O2S2bO1Q1EQ1Ff9O1Q1[O2S2cO2Q1MQ14Q1NQ1TQ1]f;Q2bO2S2dO1Q2cO2Q1]f;Q2dO2Q2dn0100000020000Q2bn0100000020100S2eQ1OQ1`Q1aQ2eO1Q1EQ1OQ1bQ2eO1O1Q1cQ2cO1O2O2O1O2Q2cO2S2fO1S2gQ1OQ1PQ1QQ2fO1S2hQ1ff;O1O2O1O2O1S2iO2Q1CQ1DQ1mf;O1Q1LO2O1O2S2jQ19Q1nQ2fQ2iO2S2kQ1;Q1qO3Q1rQ1sf;Q1tf;Q1MQ14Q1DQ1uf;O1Q1LO2Q1MQ14Q1NQ1vQ1wQ2kQ1xQ1PQ1yf;O1Q1vQ2kO1S2lO2O1O2S2mO1S2nQ1}Q2mO1S2oO2Q1wQ20f;Q21Q2mQ1OQ1PQ2oQ2nO2O1O2O2S2pQ23Q1PQ1QQ2pO1Q1aQ2pO1O2O1O2Q2mn0100000020101Q1MQ14Q1NQ1uf;O1Q2lO2Q1MQ14Q1NQ1vQ1nQ1wQ2kQ1xQ1PQ1`Q1yf;O1Q1uf;O1O2Q2lO2O1O2S2qQ1OQ1PQ1vQ2qO1Q1uf;O1O2O1O2S2rO1S2sQ1}Q2rO1S2tO2Q1MQ14Q1NQ1uf;O1Q1}Q1wQ20f;Q21Q2rQ1OQ1PQ2tQ2sO2O1O2O2Q1xQ1LO1O2S2uO1O2Q1wQ20f;Q21Q1nQ2uQ1uf;O1O2S2vQ1OQ1PQ1}Q2vO1Q1vQ2vO1O2O1O2O2S2wQ23Q1PQ1QQ2wO1Q1aQ2wO1O2O1O2Q2un0100000020101Q2rn0100000020101Q1MQ14Q1NQ1vQ1wQ2kQ1xQ1PQ1uf;O1Q2lO2O1O2S2xO1S2yQ1}Q2xO1S2zO2Q1wQ20f;Q21Q2xQ1OQ1PQ2zQ2yO2O1O2O2S2{Q23Q1PQ1QQ2{O1Q1aQ2{O1O2O1O2Q2xn0100000020101n0100000020101n0100000020101O2O2O1n0100000020101Q1rQ1sf;Q2?f;Q1wQ2fQ23Q1PQ2hQ2gO2O1O2O2O2O1S2|n0100000020101Q19f7f6f5O3S2}O3Q16Q13f7Q1;O3S2~pB112<f0Q16Q17Q1MQ17Q1jQ1NQ1kf:O1Q1OQ1PQ1aQ1RQ1SQ1MQ14Q1NQ1TQ1SQ1Rf7Q1Uf8O1O2S30Q1Wf8O1O2S31O1Q1EQ1Ff8O1Q1[O2S32O2Q1MQ14Q1NQ1TQ1]f:Q31O2S33O1Q32O2Q1]f:Q33O2Q33n0100000020000Q31n0100000020100S34Q1OQ1`Q1aQ34O1Q1EQ1OQ1bQ34O1O1Q1cQ32O1O2O2O1O2Q32O2S35O1S36Q1OQ1PQ1QQ35O1S37Q1ff:O1O2O1O2O1S38O2Q1CQ1DQ1mf:O1Q1LO2O1O2Q19Q1nQ35Q38O2S39Q1;Q1qO3Q1rQ1sf:Q1tf:Q1MQ14Q1DQ1uf:O1Q1LO2Q1MQ14Q1NQ1vQ1wQ39Q1xQ1PQ1yf:O1Q1vQ39O1S3:O2O1O2S3;O1S3<Q1}Q3;O1S3=O2Q1wQ20f:Q21Q3;Q1OQ1PQ3=Q3<O2O1O2O2S3>Q23Q1PQ1QQ3>O1Q1aQ3>O1O2O1O2Q3;n0100000020101Q1MQ14Q1NQ1uf:O1Q3:O2Q1MQ14Q1NQ1vQ1nQ1wQ39Q1xQ1PQ1`Q1yf:O1Q1uf:O1O2Q3:O2O1O2S3?Q1OQ1PQ1vQ3?O1Q1uf:O1O2O1O2S3@O1S3AQ1}Q3@O1S3BO2Q1MQ14Q1NQ1uf:O1Q1}Q1wQ20f:Q21Q3@Q1OQ1PQ3BQ3AO2O1O2O2Q1xQ1LO1O2S3CO1O2Q1wQ20f:Q21Q1nQ3CQ1uf:O1O2S3DQ1OQ1PQ1}Q3DO1Q1vQ3DO1O2O1O2O2S3EQ23Q1PQ1QQ3EO1Q1aQ3EO1O2O1O2Q3Cn0100000020101Q3@n0100000020101Q1MQ14Q1NQ1vQ1wQ39Q1xQ1PQ1uf:O1Q3:O2O1O2S3FO1S3GQ1}Q3FO1S3HO2Q1wQ20f:Q21Q3FQ1OQ1PQ3HQ3GO2O1O2O2S3IQ23Q1PQ1QQ3IO1Q1aQ3IO1O2O1O2Q3Fn0100000020101n0100000020101n0100000020101O2O2O1n0100000020101Q19f6f5f4O3S3JO3Q2jQ1MQ1MQ16Q17Q1MQ17f0Q19Q1nQ1RQ1SQ1MQ14Q1NQ1TQ1SQ1Rf:Q1Uf;O1O2S3KQ1Wf;O1O2S3LO1Q1EQ1Ff;O1Q1[O2S3MO2Q1MQ14Q1NQ1TQ1]f=Q3LO2S3NO1Q3MO2Q1]f=Q3NO2S3OQ3Nn0100000020000Q3Ln0100000020100S3PQ1OQ1`Q1aQ3PO1Q1EQ1OQ1bQ3PO1O1Q1cQ3MO1S3QO2O2O1O2Q3MO2S3RQ1OQ1PQ1aQ3RO1Q1OQ1PQ1QQ3RO1Q1ff=O1O2O1O2O1O2S3SQ1;Q1qO3S3TQ1rQ1sf=Q1tf=Q1MQ14Q1DQ1uf=O1Q1LO2Q1MQ14Q1NQ1vQ1wQ3SQ1xQ1PQ1yf=O1Q1vQ3SO1S3UO2O1O2S3VO1S3WQ1}Q3VO1S3XO2Q1wQ20f=Q21Q3VQ1OQ1PQ3XQ3WO2O1O2O2S3YQ23Q1PQ1QQ3YO1Q1aQ3YO1O2O1O2Q3Vn0100000020101Q1MQ14Q1NQ1uf=O1Q3UO2Q1MQ14Q1NQ1vQ1nQ1wQ3SQ1xQ1PQ1`Q1yf=O1Q1uf=O1O2Q3UO2O1O2S3ZQ1OQ1PQ1vQ3ZO1Q1uf=O1O2O1O2S3[O1S3\Q1}Q3[O1S3]O2Q1MQ14Q1NQ1uf=O1Q1}Q1wQ20f=Q21Q3[Q1OQ1PQ3]Q3\O2O1O2O2Q1xQ1LO1O2S3^O1O2Q1wQ20f=Q21Q1nQ3^Q1uf=O1O2S3_Q1OQ1PQ1}Q3_O1Q1vQ3_O1O2O1O2O2S3`Q23Q1PQ1QQ3`O1Q1aQ3`O1O2O1O2Q3^n0100000020101Q3[n0100000020101Q1MQ14Q1NQ1vQ1wQ3SQ1xQ1PQ1uf=O1Q3UO2O1O2S3aO1S3bQ1}Q3aO1S3cO2Q1wQ20f=Q21Q3aQ1OQ1PQ3cQ3bO2O1O2O2S3dQ23Q1PQ1QQ3dO1Q1aQ3dO1O2O1O2Q3an0100000020101n0100000020101n0100000020101O2O2O1S3en0100000020101Q19f9f8f7O3S3fO3Q16Q13f9Q1;O3S3gpB112<f0Q16Q17Q19Q1nQ1RQ1SQ1MQ14Q1NQ1TQ1SQ1Rf9Q1Uf:O1O2S3hQ1Wf:O1O2S3iO1Q1EQ1Ff:O1Q1[O2S3jO2Q1MQ14Q1NQ1TQ1]f<Q3iO2S3kO1Q3jO2Q1]f<Q3kO2Q3kn0100000020000Q3in0100000020100S3lQ1OQ1`Q1aQ3lO1Q1EQ1OQ1bQ3lO1O1Q1cQ3jO1O2O2O1O2Q3jO2S3mQ1OQ1PQ1aQ3mO1Q1OQ1PQ1QQ3mO1Q1ff<O1O2O1O2O1O2S3nQ1;Q1qO3Q19f8f7f6O3S3oO3g016AS3pQ17Q14Q17Q17Q14f0g016^S3qg0187S3rQ1RQ1SQ1MQ14Q1NQ1TQ1SQ1Rf<Q1Uf=O1O2Q1Wf=O1O2S3sO1Q1EQ1Ff=O1Q1[O2S3tO2Q1MQ14Q1NQ1TQ1]f?Q3sO2S3uO1Q3tO2Q1]f?Q3uO2Q3un0100000020000Q3sn0100000020100S3vQ1OQ1`Q1aQ3vO1Q1EQ1OQ1bQ3vO1O1Q1cQ3tO1O2O2O1O2Q3tO2S3wO1Q1QQ3wO1S3xQ1bQ3wO1Q1TQ3wO1Q1}Q3wO1Q1aQ3wO1S3yQ1OQ1PQ3yQ1OQ1PQ3xQ1ff?O1O2O1O2O1S3zg019OS3{Q3wO1g01:iS3|Q3wO1O9f2n0112300021112330123128129pB012:Q3TQ3ff0O6Q16Q14Q1nQ1RQ1SQ1MQ14Q1NQ1OQ1PQ1Tf:O1Q1Uf;O1O2O1S3}Q3MO2Q1MQ14Q1NQ1OQ1`Q3}Q1GQ1JO1S3~O2O1Q3MO2Q3OQ3Nn0100000020000Q3Ln0100000020100S40Q1OQ1`Q1aQ40O1Q1EQ1OQ1bQ40O1O1Q3QO2O2O1S41O2Q3MO2Q1OQ1PQ41Q1OQ1PQ1QQ40O1Q1ff=O1O2O1O2O1O2f9O3Q3pQ17Q13Q17Q17Q13f0Q1GQ1YQ1HQ1HQ1HQ1YQ1HQ1YQ1HQ1YQ1YQ1ZO1O1O1O1O1O1O1O1O1O1O1f1n0112300021012330123128129pB012:S42Q19Q1nQ1RQ1SQ1MQ14Q1NQ1TQ1SQ1Rf;Q1Uf<O1O2Q1Wf<O1O2S43O1Q1EQ1Ff<O1Q1[O2S44O2Q1MQ14Q1NQ1TQ1]f>Q43O2S45O1Q44O2Q1]f>Q45O2Q45n0100000020000Q43n0100000020100S46Q1OQ1`Q1aQ46O1Q1EQ1OQ1bQ46O1O1Q1cQ44O1O2O2O1O2Q44O2S47Q1OQ1PQ1aQ47O1Q1OQ1PQ1QQ47O1Q1ff>O1O2O1O2O1O2Q1;Q1qO3Q19f:f9f8O3f1O6Q16Q13Q1;f9O3Q3pQ17Q15Q13O1Q17Q17Q15Q13O1f0Q1qf0n0112300021012330123128129pB012:Q19Q1nQ3wQ3zO2Q1;Q1qO3Q19f;f:f9O3f2O6Q16Q15Q13O1Q1qf9O3Q16Q15Q13O1Q1qf:O3Q16Q13Q1;f<O3Q16Q14Q1nQ1RQ1SQ1MQ14Q1NQ1OQ1PQ1Tf?O1Q1Uf@O1O2O1S48Q1EQ1Ff@O1Q1[O2S49O2Q1MQ14Q1NQ1OQ1`Q48Q3~O2O1Q49O2Q1]fBQ1]fBQ1SQ1Rf?Q1Uf@O1O2S4:Q1Wf@O1O2S4;O2S4<O2Q4<n0100000020000Q4;n0100000020100S4=Q1OQ1`Q1aQ4=O1Q1EQ1OQ1bQ4=O1O1Q1cQ49O1O2O2O1S4>O2Q49O2Q1OQ1PQ4>Q1OQ1PQ1QQ4=O1Q1ffBO1O2O1O2O1O2f>O3Q1>Q15Q13O1Q1qQ15Q13O1Q16Q17Q19Q1nQ1RQ1SQ1MQ14Q1NQ1TQ1SQ1RfAQ1UfBO1O2S4?Q1WfBO1O2S4@O1Q1EQ1FfBO1Q1[O2S4AO2Q1MQ14Q1NQ1TQ1]fDQ4@O2S4BO1Q4AO2Q1]fDQ4BO2Q4Bn0100000020000Q4@n0100000020100S4CQ1OQ1`Q1aQ4CO1Q1EQ1OQ1bQ4CO1O1Q1cQ4AO1O2O2O1O2Q4AO2S4DQ1OQ1PQ1aQ4DO1Q1OQ1PQ1QQ4DO1Q1ffDO1O2O1O2O1O2Q1;Q1qO3S4EQ19f@f?f0O3O3Q16Q13f@Q1;O3pB112<pB0120Q16Q17Q19Q1nQ1RQ1SQ1MQ14Q1NQ1TQ1SQ1Rf@Q1UfAO1O2S4FQ1WfAO1O2S4GO1Q1EQ1FfAO1Q1[O2S4HO2Q1MQ14Q1NQ1TQ1]fCQ4GO2S4IO1Q4HO2Q1]fCQ4IO2Q4In0100000020000Q4Gn0100000020100S4JQ1OQ1`Q1aQ4JO1Q1EQ1OQ1bQ4JO1O1Q1cQ4HO1O2O2O1O2Q4HO2S4KQ1OQ1PQ1aQ4KO1Q1OQ1PQ1QQ4KO1Q1ffCO1O2O1O2O1O2Q1;Q1qO3Q19f?f>Q1qO3O3Q1>Q13Q1;Q13Q16Q17Q19Q1nQ1RQ1SQ1MQ14Q1NQ1TQ1SQ1RfBQ1UfCO1O2Q1WfCO1O2S4LO1Q1EQ1FfCO1Q1[O2S4MO2Q1MQ14Q1NQ1TQ1]fEQ4LO2S4NO1Q4MO2Q1]fEQ4NO2S4OQ4Nn0100000020000Q4Ln0100000020100S4PQ1OQ1`Q1aQ4PO1Q1EQ1OQ1bQ4PO1O1Q1cQ4MO1S4QO2O2O1O2Q4MO2S4RQ1OQ1PQ1aQ4RO1Q1OQ1PQ1QQ4RO1Q1ffEO1O2O1O2O1O2Q1;Q1qO3S4SQ19fAf0Q1qO3O3Q16Q13f1Q1;O3S4TpB112<pB0121Q16Q17Q4EQ19f@Q1;Q1qO3O3Q1>Q14Q1nQ1RQ1SQ1MQ14Q1NQ1OQ1PQ1TfBO1Q1UfCO1O2O1S4UQ4MO2Q1MQ14Q1NQ1OQ1`Q4UQ3~O2O1Q4MO2Q4OQ4Nn0100000020000Q4Ln0100000020100S4VQ1OQ1`Q1aQ4VO1Q1EQ1OQ1bQ4VO1O1Q4QO2O2O1S4WO2Q4MO2Q1OQ1PQ4WQ1OQ1PQ1QQ4VO1Q1ffEO1O2O1O2O1O2S4XQ14Q16Q17Q19Q1nQ1RQ1SQ1MQ14Q1NQ1TQ1SQ1RfCQ1UfDO1O2Q1WfDO1O2S4YO1Q1EQ1FfDO1Q1[O2S4ZO2Q1MQ14Q1NQ1TQ1]fFQ4YO2S4[O1Q4ZO2Q1]fFQ4[O2Q4[n0100000020000Q4Yn0100000020100S4\Q1OQ1`Q1aQ4\O1Q1EQ1OQ1bQ4\O1O1Q1cQ4ZO1O2O2O1O2Q4ZO2S4]Q1OQ1PQ1aQ4]O1Q1OQ1PQ1QQ4]O1Q1ffFO1O2O1O2O1O2Q1;Q1qO3Q19f0Q1;Q1qO3O3Q16Q13Q1;Q1;O3S4^pB112<pB0122Q16Q17Q4SQ19Q4XQ1;Q1qO3O3g01<AQ13Q1;O2S4_pB012<fAf2f0O7pB012<f?f2f0O7pB012<f=f2f6O7pB0000pB0000pB0000f0O1pB212;f0O1pB212;f0O1pB212;pB012<Q16Q17Q1rQ1sf<Q1tf<Q1MQ14Q1DQ1uf<O1Q1LO2Q1MQ14Q1NQ1vQ1wQ3nQ1xQ1PQ1yf<O1Q1vQ3nO1S4`O2O1O2S4aO1S4bQ1}Q4aO1S4cO2Q1wQ20f<Q21Q4aQ1OQ1PQ4cQ4bO2O1O2O2S4dQ23Q1PQ1QQ4dO1Q1aQ4dO1O2O1O2Q4an0100000020101Q1MQ14Q1NQ1uf<O1Q4`O2Q1MQ14Q1NQ1vQ1nQ1wQ3nQ1xQ1PQ1`Q1yf<O1Q1uf<O1O2Q4`O2O1O2S4eQ1OQ1PQ1vQ4eO1Q1uf<O1O2O1O2S4fO1S4gQ1}Q4fO1S4hO2Q1MQ14Q1NQ1uf<O1Q1}Q1wQ20f<Q21Q4fQ1OQ1PQ4hQ4gO2O1O2O2Q1xQ1LO1O2S4iO1O2Q1wQ20f<Q21Q1nQ4iQ1uf<O1O2S4jQ1OQ1PQ1}Q4jO1Q1vQ4jO1O2O1O2O2S4kQ23Q1PQ1QQ4kO1Q1aQ4kO1O2O1O2Q4in0100000020101Q4fn0100000020101Q1MQ14Q1NQ1vQ1wQ3nQ1xQ1PQ1uf<O1Q4`O2O1O2S4lO1S4mQ1}Q4lO1S4nO2Q1wQ20f<Q21Q4lQ1OQ1PQ4nQ4mO2O1O2O2S4oQ23Q1PQ1QQ4oO1Q1aQ4oO1O2O1O2Q4ln0100000020101n0100000020101n0100000020101O2O2O1Q3oO3Q1>Q17Q3eQ1@Q1AQ3ff0O6Q1?Q1BQ3gf0O2pB212;pB012<i2=1bn0112=01020101f1O1pB212=pB012<Q16Q17Q1rQ1sf:Q2?f:Q1wQ35Q23Q1PQ37Q36O2O1O2O2O2O1Q3JO3Q1>Q17Q2|Q1@Q1AQ2}f0O6Q1?Q1BQ2~f0O2pB212;pB012<n0112=01020101f1O1pB212=pB012<Q16Q17Q1MQ17Q1DQ1EQ1Ff6O1Q2@O2Q1LO2Q18f:f8f7Q2Bf7Q2Cf7O1Q1`Q1Wf6O1Q1EQ1bQ2EO1Q1cQ1Ff6O1O1O2O2O3Q2EO5Q19Q2EQ1;Q2DO3n0100000020000Q2`O3Q2AQ1MQ1MQ16Q17Q1MQ17f0Q18f=f;f:Q2Bf:Q2Cf:O1Q1`Q1Wf9O1Q1EQ1bQ2aO1Q1cQ1Ff9O1O1O2O2O3S4pQ2aO5Q19Q2aQ1;Q2DO3S4qn0100000020000Q2}O3Q2~pB112<f0Q16Q17Q18f<f:f9Q2Bf9Q2Cf9O1Q1`Q1Wf8O1Q1EQ1bQ30O1Q1cQ1Ff8O1O1O2O2O3Q30O5Q3JO3f<f;f:Q4pQ2af7f6f5f0O8pB012<Q16Q17Q19Q30Q1;Q2DO3Q3JO3Q3pQ17Q14Q17Q17Q14f0Q3qQ3rg01<[f:g01>8Q1bf:O1Q1Uf;O1O2O2S4rO1Q1QQ4rO1Q1bQ4rO1Q3}Q1}Q4rO1Q1aQ4rO1Q1vQ4rO1Q3{Q4rO1Q3|Q4rO1O9f2n0112300021112330123128129pB012:Q4qQ2}f0O6Q16Q14Q2af7O3Q3pQ17Q13Q42Q19Q3hQ1;Q2DO3Q3of1O6Q16Q13Q1;f7O3Q3pQ17Q15Q13O1Q17Q17Q15Q13O1f0Q2Df0n0112300021012330123128129pB012:Q19Q3KQ1;Q2DO3Q3ff2O6Q16Q15Q13O1Q2Df7O3Q16Q15Q13O1Q2Df8O3Q16Q13Q1;f:O3Q16Q14Q1Rf=Q1Uf>O1O2f<O3Q1>Q15Q13O1Q2DQ15Q13O1Q16Q17Q19Q4:Q1;Q2DO3S4sQ19f>f=f0O3O3Q16Q13f>Q1;O3pB112<pB0120Q16Q17Q19Q1Rf>Q1Uf?O1O2Q1;Q2DO3Q19f=f<Q2DO3O3Q1>Q13Q1;Q13Q16Q17Q19Q4FQ1;Q2DO3S4tQ19f?f0Q2DO3O3Q4TpB112<pB0121Q16Q17Q4sQ19f>Q1;Q2DO3O3Q1>Q14Q4FQ14Q16Q17Q19Q4?Q1;Q2DO3Q19f0Q1;Q2DO3O3Q4^pB112<pB0122Q16Q17Q4tQ4tO3Q4_pB012<f?f2f0O7pB012<f=f2f0O7pB012<f;f2f6O7pB0000pB0000pB0000f0O1pB212;f0O1pB212;f0O1pB212;pB012<n0112=01020101f1O1pB212=pB012<n0112=01020101f1O1pB212=pB012<pB0120pB0121pB0122pB0123pB0124pB0125pB0126i2>2IHpB012>pB0127f0O4pB0127o").
Qed.

Lemma dolen_break : forall k x s here f f' md mg, dolen k x s here f = FBreak f' md mg -> md = TYPE \/ md = BAD.
Proof.
  induction k as [|k IH]; intros x s here f f' md mg H; [discriminate H|].
  cbn [dolen] in H. cbv zeta in H.
  destruct (code_op here =? 0); [discriminate H|].
  destruct (negb (Z.land (code_op here) 16 =? 0)); [right; exact (dodist_break _ _ _ _ _ _ _ _ H)|].
  destruct (Z.land (code_op here) 64 =? 0); [exact (IH _ _ _ _ _ _ _ H)|].
  destruct (negb (Z.land (code_op here) 32 =? 0)); injection H; intros; subst; [left | right]; reflexivity.
Qed.


Definition lf_loop (s : inflate_state) (c : icall) (r : iregs) : ffs * option (Z * option Z) :=
  iterZ (8 * ic_avail_in c + ic_avail_out c + 80)
    (fun f => match fast_trip (ffx_of s c r) s f with
              | FCont f' => if (f_in f' <? x_last (ffx_of s c r)) && (f_out f' <? x_end (ffx_of s c r)) then inl f'
                            else inr (f', None)
              | FBreak f' mode msg => inr (f', Some (mode, msg))
              end)
    (fun f => (f, None)) (ff0_of s c).
Definition lf_fin (f : ffs) : ffs :=
  let len := Z.shiftr (f_bits f) 3 in
  let f := fset_in f (f_in f - len) in
  let f := fset_bits f (wrap32 (f_bits f - Z.shiftl len 3)) in
  fset_hold f (Z.land (f_hold f) (zmask (f_bits f))).
Definition lf_post (s : inflate_state) (c : icall) (r : iregs) (x : ffx) (f : ffs) (mm : option (Z * option Z)) : iw :=
  let c := icset_outbuf c (f_ob f) in
  let c := icset_next_in c (f_in f) in
  let c := icset_next_out c (f_out f) in
  let c := icset_avail_in c (wrap32 (if f_in f <? x_last x then 5 + (x_last x - f_in f) else 5 - (f_in f - x_last x))) in
  let c := icset_avail_out c (wrap32 (if f_out f <? x_end x then 257 + (x_end x - f_out f) else 257 - (f_out f - x_end x))) in
  let s := iset_hold s (f_hold f) in
  let s := iset_bits s (f_bits f) in
  let '(s, c) := match mm with
                 | Some (mode, Some msg) => (iset_mode s mode, icset_msg c msg)
                 | Some (mode, None) => (iset_mode s mode, c)
                 | None => (s, c)
                 end in
  mkW s c r.
Lemma lf_eq : forall s c r, inflate_fast (mkW s c r) = let '(f, mm) := lf_loop s c r in lf_post s c r (ffx_of s c r) (lf_fin f) mm.
Proof. intros. reflexivity. Qed.

Lemma lf_loop_mode : forall s c r, match snd (lf_loop s c r) with Some (md, _) => md = TYPE \/ md = BAD | None => True end.
Proof.
  intros s c r. unfold lf_loop.
  apply (iterZ_inv (fun p : ffs * option (Z * option Z) => match snd p with Some (md, _) => md = TYPE \/ md = BAD | None => True end)).
  - intros a b H. destruct (fast_trip (ffx_of s c r) s a) as [f'|f' mode msg] eqn:E.
    + destruct (_ && _); [discriminate H|]. injection H as <-. exact I.
    + injection H as <-. cbn [snd]. unfold fast_trip in E. exact (dolen_break _ _ _ _ _ _ _ _ E).
  - intros a. exact I.
Qed.


Lemma lf_shape : forall s c r,
  exists fh fb (om : option Z) ob fi fo ai ao (omsg : option Z),
    (om = None \/ om = Some TYPE \/ om = Some BAD)
    /\ w_s (inflate_fast (mkW s c r)) = match om with Some md => iset_mode (iset_bits (iset_hold s fh) fb) md | None => iset_bits (iset_hold s fh) fb end
    /\ w_r (inflate_fast (mkW s c r)) = r
    /\ w_c (inflate_fast (mkW s c r)) =
         let c1 := icset_avail_out (icset_avail_in (icset_next_out (icset_next_in (icset_outbuf c ob) fi) fo) ai) ao in
         match omsg with Some mg => icset_msg c1 mg | None => c1 end.
Proof.
  intros s c r. pose proof (lf_loop_mode s c r) as X. rewrite lf_eq. destruct (lf_loop s c r) as [f mm]. cbn [snd] in X.
  unfold lf_post.
  set (ai := wrap32 (if f_in (lf_fin f) <? x_last (ffx_of s c r) then 5 + (x_last (ffx_of s c r) - f_in (lf_fin f)) else 5 - (f_in (lf_fin f) - x_last (ffx_of s c r)))).
  set (ao := wrap32 (if f_out (lf_fin f) <? x_end (ffx_of s c r) then 257 + (x_end (ffx_of s c r) - f_out (lf_fin f)) else 257 - (f_out (lf_fin f) - x_end (ffx_of s c r)))).
  destruct mm as [[md mg]|].
  - exists (f_hold (lf_fin f)), (f_bits (lf_fin f)), (Some md), (f_ob (lf_fin f)), (f_in (lf_fin f)), (f_out (lf_fin f)), ai, ao, mg.
    split; [destruct X as [-> | ->]; [right; left | right; right]; reflexivity|].
    destruct mg as [mg|]; cbn [w_s w_r w_c]; (split; [reflexivity|]); (split; [reflexivity|]); destruct c; reflexivity.
  - exists (f_hold (lf_fin f)), (f_bits (lf_fin f)), (@None Z), (f_ob (lf_fin f)), (f_in (lf_fin f)), (f_out (lf_fin f)), ai, ao, (@None Z).
    split; [left; reflexivity|]. cbn [w_s w_r w_c]. split; [reflexivity|]. split; [reflexivity|]. destruct c; reflexivity.
Qed.
