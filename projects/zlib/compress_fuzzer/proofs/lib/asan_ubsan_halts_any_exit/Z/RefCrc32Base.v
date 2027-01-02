(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefCrc32Base.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZChkCrc.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ListFacts.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZChecksum.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZChkAdl.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import CrcBraid.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import CrcRod.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefCrcRod.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefCrc32Base () := "I47Corelib7Numbers7BinNums1Z00C47Corelib4Init5Logic6eq_indC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z3powK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03I47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z2ltK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z2leI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z=mod_pos_boundI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula04I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op201K47Corelib4Init9Datatypes4unit01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib6ZArith:Znumtheory<Zmod_div_modK46Stdlib9micromega6VarMap1t01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega7EnvRing5PExpr07K47Corelib7Numbers7BinNums1N02K47Corelib4Init5Logic2ex01".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Local Set Warnings "-abstract-large-number".

Definition FT : nat -> Z -> Z := fun f x =>
  match f with 0%nat => crc_tab (x mod 256) | S k => braid_tab k (x mod 256) end.

Lemma In_skipn_w {A} (x : A) : forall i (l : list A), In x (skipn i l) -> In x l.
Proof.
  induction i as [|i IH]; intros [|y l] H; cbn in H; try exact H.
  right. apply IH. exact H.
Qed.

Lemma mod64_mod32 : forall a, (a mod 2 ^ 64) mod 2 ^ 32 = a mod 2 ^ 32.
Proof.
  ltac2:(KReplay.run1 (kr_t_RefCrc32Base ()) [] "p%1p'2g0000S10g000NQ10g000jS11f0g001JS12g001gS13g002ES14g002jS15O1O1S16Q13Q14Q14Q14Q14Q14Q15O1O1O1O1O1S17O1S18O2S19O2Q10g003OS1:Q10f0Q11f1Q19O2O3i201zpB0120g003iS1;Q16Q18O2S1<g004QS1=g004mS1>Q16O2S1?g005KS1@Q1>Q18O2Q1=Q1>Q19O2S1ApB1000pB1000S1BQ1@Q1>Q16O2S1Cg005gS1Dg006CS1EQ16Q18f1O3pB0000i212HapB0121S1FQ1CQ1DQ1@Q1>Q19O2S1GpB1000pB1121S1Hg006gf2Q19O2Q1@Q1>f2O2Q1GQ1@Q1>Q11f4Q19O2S1IO2pB1000pB1000g007Xf3Q19O2g0089Q1:Q10Q19Q1>O3S1JO1Q1:Q10f4g008Rg008oS1KQ19g009LS1Lf4Q19O2O2Q1IO2O3pB1000g009if4Q19O2Q1Ag00:PS1MQ1@Q1>Q11f5Q19O2S1NO2Q1=Q1NQ19O2O2pB1000g00:kf5Q19O2Q1=Q19Q1>O2Q1MQ1=Q19Q11f6Q19O2S1OO2Q1@Q1OQ1>O2O2pB1000g00;Rf6Q19O2Q1JQ1:Q10Q1Lf7Q19O2Q1>O3pB1000g00<8f7Q19O2Q1JQ1:Q10Q11f8Q19O2f8O3pB1000Q1Lf8Q19O2Q10Q11f9Q19O2Q10Q10g00<^S1Pg00=>S1QO1g00=jS1RQ1QO1g00>JQ10f1O2g00>hS1SQ10O1g00?FS1Tg00?jS1UQ10O1g00@US1Vg00A4S1WQ1Wg00ATS1Xg00B4S1YQ10g00B_Q10Q15O2S1Zg00CBQ1ZO4g00CiS1[O7g00DIQ1UQ10O1Q1XO2S1\g00Dkf0f2g00E]S1]g00F7S1^g00FWS1_O2Q1:Q1^g00G7f0f2O2Q1_O3dg00GcQ10Q1>f1O3O4S1`i224__ffpB2122i238__varmappB2123i245__witpB2124i254__x1pB0125Q10Q1:Q10f0f0O3pB1125f0f1O1i267__arithpB2126i271rpB2127i281qpB2128i292H3pB2129i2:2H2pB212:i2;2H1pB212;i2<2H0pB212<i2=1HpB212=i2>6__sat0pB212>i2?6__sat1pB212?i2@6__sat2pB212@Q11Q11f0Q12Q16Q13Q14Q17O1S1aO1S1bO2S1cO2Q19O2g00HBQ19Q1cf0Q1<Q1BQ1FQ1HQ1PQ1QO1Q1RQ1QO1g00HjS1dQ10O1Q1SQ10O1Q1TQ1UQ10O1Q1VQ1WQ1WQ1XQ1YQ10g00IHS1eQ10Q1>O2S1fg00IkS1gg00JRS1hQ10Q1eQ10Q16O2S1ig00K5S1jQ17O1O3O4Q1[O7Q1\Q1`pB2122pB2123pB2124Q1Af0pB2126pB212>pB212?Q1;Q16Q1bO2Q1?Q1@Q1>Q1bO2Q1=Q1>Q1cO2S1kpB1000pB1000Q1CQ1DQ1EQ16Q1bf1O3pB0000pB0121Q1CQ1DQ1@Q1>Q1cO2pB1000pB1121Q1PQ1QO1Q1RQ1QO1Q1dQ10O1Q1SQ10O1Q1TQ1UQ10O1Q1VQ1WQ1WQ1XQ1YQ10Q1fQ1gQ1hQ10Q1iQ1jQ1aO1O3O4Q1[O7Q1\Q1`pB2122pB2123pB2124Q1kf0pB2126pB212>pB212?g00KSQ10Q10Q1:Q10Q1cQ1Kf0Q19O2O3pB0120Q19Q1]Q10Q1KQ19Q19O2O2O4O6O6i2A1apB012Ao").
Qed.

Definition c0_of (crc : Z) : Z := (Z.lxor crc (-1)) mod 2 ^ 32.

Definition MASK : Z := 4294967295.

Definition hide (Q : Prop) : Prop := Q.
