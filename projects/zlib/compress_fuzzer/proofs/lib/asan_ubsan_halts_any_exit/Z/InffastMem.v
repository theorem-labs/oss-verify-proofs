(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/InffastMem.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ItableMem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import BvAux.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_InffastMem () := "I47Corelib7Numbers7BinNums1Z00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3powK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z:InffastMem8pow2_posC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega5Tauto8GFormula03K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I47Corelib4Init5Logic2eq00C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC56Stdlib6ZArith6BinInt1ZBdiv_lt_upper_boundC56Stdlib6ZArith6BinInt1Z3subK46Stdlib9micromega=RingMicromega3Op205C47Corelib4Init5Logic6eq_indC56Stdlib6ZArith6BinInt1Z3addK46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr04C56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z9pow_add_r".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma pow2_pos : forall n, 0 <= n -> 0 < 2 ^ n.
Proof. intros n Hn. apply Z.pow_pos_nonneg; lia. Qed.

Lemma shiftr_lt_pow2 : forall h b n, 0 <= h < 2 ^ b -> 0 <= n <= b -> h / 2 ^ n < 2 ^ (b - n).
Proof.
  ltac2:(KReplay.run1 (kr_t_InffastMem ()) [] "p%1p%2p'2g0000S10Q10Q10g000NS11g000iS12g001ES13f2O2g001cS14f2g002?S15g002\g003:S16g003_S17O1O1S18f1O2O2O2Q11Q12Q13f1O2S19Q12f1f2O2O2g004Df2g005`S1:Q18f3O2S1;Q14Q13Q18O2S1<Q12Q13f4O2Q14Q13Q15Q18f5O2S1=O2pB1000pB1000S1>Q12Q13Q18O2S1?g006HS1@g006dS1AQ18f6f1O3pB0000i202HapB0120S1BQ1?Q1@Q12Q13Q15Q18f6O2S1CO2pB1000pB1120S1DQ11Q12Q13f6O2Q14f6Q1=O2Q12Q13f5O2S1Ef3Q12Q13f8O2S1FQ14f9Q15Q18f8O2S1GO2S1Hp-0Q10g007HS1Ig007hS1JO1g008TS1KQ1JO1g0094S1LQ10f1O2S1Mg009RS1NQ10O1g00:0S1Og00:TS1PQ10O1g00;?S1Qg00;^S1RQ1Rg00<>S1Sg00<^S1TQ1PQ10O1Q1QQ1RQ1RQ1Sg00=BS1UQ1PQ10O1Q1QQ1RQ1RQ1Sg00=fS1VQ10g00>QQ10Q13O2S1Wg00?4S1Xg00?[S1YQ10Q17O2S1ZO4g00@>S1[O7S1\g00@^S1]Q1PQ10O1Q1QQ1RQ1RQ1Sf3O6O7g00ABS1^Q1RO1Q1\O8g00AdQ1PQ10O1Q1SO2S1_g00BFf0f2g00C8g00CRS1`g00D2S1aO2g00DRS1bQ1`g00Dlf0f2O2Q1aO3dg00EXQ10Q13f1O3O4S1ci214__ffpB2121i228__varmappB2122i235__witpB2123i244__x1pB0124i254__p1pB0125S1dp-0Q10Q11Q12Q13f0O2f1O2Q19pB1000pB1124pB1125S1ef0Q12f9f:O2f9f7O3i267__arithpB2126i272H0pB0127i281HpB0128f1f0O2n2001000000121000000i296__sat0pB2129i2:6__sat1pB212:O2Q14Q13Q15Q18f2O2O2g00F7f5Q15Q18f3O2S1fQ15Q18g00FcS1gf4f3O2S1hO2S1iQ1;Q1>Q1BQ1DQ1:Q18f6O2S1jQ1<Q12Q13f7O2Q14Q13Q1GO2S1kpB1000pB1000S1lQ1?Q1@Q1AQ18f9f1O3pB0000pB0120S1mQ1?Q1@Q12Q13Q15Q18f9O2S1nO2pB1000pB1120S1oQ11Q12Q13f9O2S1pQ1HQ1kf6Q12Q13f;O2S1qQ14f<Q15Q18f;O2O2S1rQ10Q1IQ1JO1Q1KQ1JO1Q1MQ1NQ10O1Q1OQ1PQ10O1Q1QQ1RQ1RQ1SQ1UQ1PQ10O1Q1QQ1RQ1RQ1SQ1VQ10Q1Wg00G@S1sQ1ZO4Q1[O7S1tQ1^Q1RO1Q1tO8Q1_Q1cpB2121pB2122pB2123pB0124Q10Q14Q13f0O2Q14Q13f1O2pB1000pB1124f0Q15Q18f<O2S1uf9O2pB2126i2;2H1pB012;pB0127f1f0O2n2001000000121000000pB2129pB212:i2<6__sat2pB212<i2=6__sat3pB212=g00GgS1vQ10Q15Q18g00HCS1wf3Q1hO2S1xO2Q10Q14f6f0O2i2>1zpB012>Q1;Q1>Q1BQ1DQ1jQ1lQ1mQ1oQ11Q1pQ1HQ1bQ10f9Q1wf8Q1gf9f8O2S1yO2O3f6Q1qQ1rQ10Q10Q1IQ1JO1Q1KQ1JO1g00H`Q10Q1LQ10f2O2f1g00I>Q10O1O4S1zQ1NQ10O1Q1UQ1PQ10O1Q1QQ1RQ1RQ1SQ1VQ10Q1Zg00I\g00JCQ10Q1YQ10Q16Q17O1O2S1{g00JfQ10Q1ZQ1{O3S1|O3O4Q1[O7Q1_Q1cpB2121pB2122pB2123pB0124i2?4__x2pB012?Q10Q10Q1bQ10f0Q1wf1Q1gf0f1O2O2O3pB1124pB112?f0f<f=O2pB2126pB012;pB0127f1f0O2n2001000000121000000pB2129pB212:pB212<pB212=Q1bQ10f4Q1xO3Q1vQ10f5Q10Q14f7Q15Q18f0O2O2pB012>Q1:Q18f4O2Q1<Q1EQ14Q13Q1CO2pB1000pB1000Q1?Q1@Q1AQ18f7f1O3pB0000pB0120Q1?Q1@Q12Q13Q15Q18f7O2O2pB1000pB1120Q1:Q18f7O2Q1<Q1FQ14Q13Q1nO2pB1000pB1000Q1?Q1@Q1AQ18f:f1O3pB0000pB0120Q1?Q1@Q12Q13Q15Q18f:O2S1}O2pB1000pB1120Q11Q12Q13f:O2Q14f:Q1nO2Q14f;Q1}O2f7Q12Q13f<O2S1~Q14f=Q1uO2Q10Q10Q1IQ1JO1Q1KQ1JO1Q1zQ1NQ10O1Q1OQ1PQ10O1Q1QQ1RQ1RQ1SQ1UQ1PQ10O1Q1QQ1RQ1RQ1SQ1VQ10Q1ZQ1sQ1{O4Q1[O7S20Q1^Q1RO1Q20O8Q1_Q1cpB2121pB2122pB2123pB0124pB012?Q10Q10Q14f0f1O2Q14f1f2O2pB1000pB1124pB112?f0Q15Q18f>O2f?f1O3pB2126pB012;pB0127f1f0O2n2001000000121000000pB2129pB212:pB212<pB212=Q1wf4Q1gf5f4O2O2f0O6pB2127g00KIQ1fQ1iO2g00KfQ18f3Q1hQ1;Q1>Q1BQ1DQ1jQ1lQ1mQ1oQ11Q1pQ1HQ1Ff6Q1qQ1rQ1dQ1ef0Q12f<f=O2f<f:O3pB2126pB012;pB0127f1f0O2n2001000000121000000pB2129pB212:pB212<pB212=Q1;Q1>Q1BQ1DQ1jQ1lQ1mQ1oQ11Q1pQ1HQ12Q13Q1yO2f6Q1qQ1rp-0Q10Q10Q1IQ1JO1Q1KQ1JO1Q1zQ1NQ10O1Q1OQ1PQ10O1Q1QQ1RQ1RQ1SQ1TQ1PQ10O1Q1QQ1RQ1RQ1SQ1]Q1PQ10O1Q1QQ1RQ1RQ1Sf4O6Q1UQ1PQ10O1Q1QQ1RQ1RQ1SQ1VQ10Q1{Q1XQ1ZO4Q1[O7O7Q1^Q1RO1Q1UQ1PQ10O1Q1QQ1RQ1RQ1SQ1VQ10Q1WQ1XQ1|O4Q1[O7O8Q1_Q1cpB2121pB2122pB2123pB0124pB012?pB0125p-0Q10Q10Q11f2Q12f1f0O2O2Q12Q13Q1gf1f2O2O2pB1000pB1124pB112?pB1125f0Q1~f<f=f:O4pB2126pB012;pB0127f1f0O2n2001000000121000000pB2129pB212:pB212<pB212=O5O6O5pB2128i2@2HnpB012@i2A2HhpB012Ai2B1npB012Bi2C1bpB012Ci2D1hpB012Do").
Qed.

Lemma mod64_id : forall a, 0 <= a < 2 ^ 64 -> a mod 2 ^ 64 = a.
Proof. intros a Ha. apply Z.mod_small. exact Ha. Qed.
Lemma mod32_id : forall a, 0 <= a < 2 ^ 32 -> a mod 2 ^ 32 = a.
Proof. intros a Ha. apply Z.mod_small. exact Ha. Qed.

Lemma land_ones_mod : forall h n, 0 <= n -> Z.land h (2 ^ n - 1) = h mod 2 ^ n.
Proof.
  intros h n Hn. replace (2 ^ n - 1) with (Z.ones n) by (unfold Z.ones; rewrite Z.shiftl_1_l; lia).
  apply Z.land_ones. exact Hn.
Qed.
Lemma land_ones_range : forall h n, 0 <= n -> 0 <= Z.land h (2 ^ n - 1) < 2 ^ n.
Proof. intros h n Hn. rewrite land_ones_mod by lia. apply Z.mod_pos_bound. apply pow2_pos. lia. Qed.

Lemma code_op_eq : forall v, code_op v = v mod 256.
Proof. intros v. unfold code_op. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma code_bits_eq : forall v, code_bits v = (v / 256) mod 256.
Proof.
  intros v. unfold code_bits. change 255 with (Z.ones 8). rewrite Z.land_ones, Z.shiftr_div_pow2 by lia. reflexivity.
Qed.
Lemma code_val_eq : forall v, code_val v = (v / 65536) mod 65536.
Proof.
  intros v. unfold code_val. change 65535 with (Z.ones 16). rewrite Z.land_ones, Z.shiftr_div_pow2 by lia. reflexivity.
Qed.
Lemma code_op_range : forall v, 0 <= code_op v < 256.
Proof. intros v. rewrite code_op_eq. apply Z.mod_pos_bound. lia. Qed.
Lemma code_bits_range : forall v, 0 <= code_bits v < 256.
Proof. intros v. rewrite code_bits_eq. apply Z.mod_pos_bound. lia. Qed.
Lemma code_val_range : forall v, 0 <= code_val v < 65536.
Proof. intros v. rewrite code_val_eq. apply Z.mod_pos_bound. lia. Qed.

Section WithSegs.

Definition tab_u32 (f : Z -> Z) (n : nat) : bool :=
  forallb (fun j => (0 <=? f (Z.of_nat j)) && (f (Z.of_nat j) <? 4294967296)) (seq 0 n).

End WithSegs.
