(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefInffast17.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ItableMem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ItableMem2.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ISLayout.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InffastModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InffastMem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InffastCtx.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InffastSafe.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInffast1.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInffast2.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInffast3.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInffast4.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInffast5.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInffast6.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInffast8.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInffast10.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInffast12.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInffast14.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInffast16.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefInffast17 () := "I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2ltK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C47Corelib4Init5Logic8eq_ind_rC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z3powI47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z4landC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface6wrap32C56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith4Zdiv1Z>mod_mod_divideK47Corelib4Init5Logic2ex01C56Stdlib6ZArith6BinInt1Z3mulC47Corelib4Init5Logic6eq_indC56Stdlib6ZArith6BinInt1Z3addK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula04I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes4unit01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC47Corelib4Init5Logic8eq_transC57Corelib7BinNums6IntDef1Z3powC57Corelib7BinNums6IntDef1Z3addC57Corelib7BinNums6IntDef1Z3subC47Corelib4Init5Logic7f_equalC56Stdlib6ZArith6BinInt1Z9pow_add_rK46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega=RingMicromega3Op205K47Corelib4Init9Datatypes6option02K46Stdlib9micromega=RingMicromega3Op203C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface:wrap32_modC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z:InffastMem=land_ones_modC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z;InflateFast5zmaskC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InffastModel:zmask_pow2".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Lemma land_wrap32_zmask : forall h e, 0 <= h -> 0 <= e < 32 -> Z.land (wrap32 h) (zmask e) = h mod 2 ^ e.
Proof.
  ltac2:(KReplay.run1 (kr_t_RefInffast17 ()) [] "p%1p'2g0000S10Q10g000NS11g000jS12f1O2S13g001HS14Q13g001cS15f1g002?S16g002]S17Q17Q17Q17Q17g003BS18O1O1O1O1O1O1S19O2O2S1:g003gS1;Q10g004ES1<g004bS1=Q16Q17Q18O1O1S1>f2O2S1?Q16Q18O1O2S1@Q10g005?S1AQ10g005YS1Bg0067S1Cf4O1f0O2g007MS1Df4Q1=Q1>f3O2S1EO2S1FO3i201zpB0120Q1;Q10Q1DQ1Cf3O1Q1?O2Q10Q1AQ10f0Q1FO3pB0120Q1;Q10Q1Df3Q1=Q1>Q19O2S1GO2Q10Q1AQ10Q1Df0Q1EO2Q1FO3pB0120g007mf3Q1GQ1?g008SQ10Q10Q1AQ10Q1Gg008mS1Hf0Q1EO2O3pB0120Q1=Q1>Q1<Q19f2O2S1IO2S1Jg009JQ10Q1=Q1>g009fS1KQ1If2O2S1LO2Q10Q1AQ10Q1Gf0O3pB0120Q10g00:CS1Mg00:cS1NO1g00;OS1OQ1NO1g00;oQ10f1O2S1Pg00<MS1QQ10O1g00<kS1Rg00=OS1SQ10O1g00>:S1Tg00>YS1UQ1Ug00?9S1Vg00?YS1WQ10g00@DS1XQ10Q19O2S1Yg00@gg00ANQ10g00B1Q10Q1Yg00BTQ10Q18O2S1ZO3S1[Q1ZO3O4g00C7S1\O7g00CWQ1SQ10O1Q1VO2S1]g00D9f0f2g00DkS1^g00EES1_g00EeS1`O2Q1AQ1_g00FEf0f2O2Q1`O3dg00G1Q10Q12f1O3O4S1ai214__ffpB2121i228__varmappB2122i235__witpB2123i244__x1pB0124Q10Q1AQ10Q19Q1KQ1<Q19f0O2f0O2O3pB1124f0f3O1i257__arithpB2125Q1AQ10Q19Q1LO3Q1^Q10Q1>O2Q1AQ10Q1>Q1>O3S1bQ1bQ1AQ10Q19Q1KQ1<Q19f5O2f5O2O3g00GPQ10g00GnS1cQ1>Q19O2S1dQ1dQ1cQ1>g00HMg00HlQ19f6O2f6O2S1eO2g00IKS1fQ10Q10i261ypB1126Q10Q10Q10pB1126f0Q19O1i271fpB0127Q1cQ1>O1S1gQ1gQ1^Q10Q10pB1126Q1gO2O6Q1fQ10Q10Q1gQ19Q1ef0O6O6i282H0pB0128i291HpB0129f0O1pB2129f0O1pB2129Q1HQ1JQ1?O2g00IhQ1>Q1If2p-0Q10Q1MQ1NO1Q1OQ1NO1Q1PQ1QQ10O1g00JKS1hQ1SQ10O1Q1TQ1UQ1UQ1Vg00JoS1iQ1SQ10O1Q1TQ1UQ1UQ1Vg00KSQ1SQ10O1Q1TQ1UQ1UQ1Vf3O6S1jQ1RQ1SQ10O1Q1TQ1UQ1UQ1VQ1WQ10Q1Zg00L7Q1YO4Q1\O7S1kO7g00L^S1lQ1UO1Q1RQ1SQ10O1Q1TQ1UQ1UQ1VQ1WQ10Q1XQ10Q12O2S1mg00M@S1nQ1[O4Q1\O7O8Q1]Q1apB2121pB2122pB2123pB0124i2:4__p1pB012:p-0Q10Q14f1Q15f0Q19O2S1oO2Q11Q12Q1<Q19f1O2O2pB1000pB1124pB112:f0Q11Q12f3O2f3f1O3pB2125p-0Q10Q1MQ1NO1Q1OQ1NO1Q1PQ1QQ10O1Q1hQ1SQ10O1Q1TQ1UQ1UQ1VQ1iQ1SQ10O1Q1TQ1UQ1UQ1VQ1RQ1SQ10O1Q1TQ1UQ1UQ1VQ1WQ10Q1mQ1nQ1ZO4Q1\O7S1pQ1jO7Q1lQ1UO1Q1pO8Q1]Q1apB2121pB2122pB2123pB0124pB012:p-0Q10Q14Q11Q12f0O2S1qf1O2Q13pB1000pB1124pB112:f0Q15f3Q19O2f3f1O3pB2125S1rO5O6O4O4Q1Cf3O1g00Mgf3O1O6Q1BQ1Cf3O1Q1@O2g00OAQ1Cf3O1f2Q1rO3O6g00Pbf2O1g00R<f2Q10Q1MQ1NO1Q1OQ1NO1Q1PQ1QQ10O1Q1hQ1SQ10O1Q1TQ1UQ1UQ1VQ1iQ1SQ10O1Q1TQ1UQ1UQ1VQ1pQ1kO7S1sQ1lQ1UO1Q1sO8Q1]Q1apB2121pB2122pB2123pB0124Q10Q14Q1qQ1oO2Q1:pB1000pB1124f0f3f1O2pB2125O2O6i2;2HepB012;i2<2HhpB012<i2=1epB012=i2>1hpB012>o").
Qed.

Lemma land_zmask : forall h e, 0 <= e < 32 -> Z.land h (zmask e) = h mod 2 ^ e.
Proof. intros h e He. rewrite zmask_pow2, land_ones_mod by lia. reflexivity. Qed.

Definition ffmsg_addr (a : Z) : Z :=
  if a =? MSG_invalid_literal_length_code then 0x2dd60
  else if a =? MSG_invalid_distance_code then 0x2dd80 else 0x2dd98.

Section Walk.

Local Ltac brc :=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
  rewrite ?mod64_id by lia; rewrite ?mod32_id by lia; lia.

Local Ltac mlia := Z.to_euclidean_division_equations; lia.

Local Ltac nf :=
  cbn [f_in f_out f_hold f_bits f_len f_dist f_op f_from f_ob fset_in fset_out fset_hold fset_bits fset_len fset_dist fset_op fset_from fset_ob x_window x_input x_wsize x_wnext x_whave ffx_of];
  rewrite ?cpn_in, ?cpn_out, ?cpn_hold, ?cpn_bits, ?cpn_len, ?cpn_dist, ?cpn_ob, ?cpn_from, ?fr_add_win, ?fr_add_out;
  cbn [f_in f_out f_hold f_bits f_len f_dist f_op f_from f_ob fset_in fset_out fset_hold fset_bits fset_len fset_dist fset_op fset_from fset_ob x_window x_input x_wsize x_wnext x_whave ffx_of].

End Walk.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
