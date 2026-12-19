(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Z/TreesRod.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)



From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreesTab.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require ZSeqExecP.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ZSeqExecP.BvAux.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_TreesRod () := "C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6MemRel7frangesI47Corelib7Numbers7BinNums1Z00C47Corelib4Init9Datatypes8list_indI47Corelib4Init9Datatypes4prod00I47Corelib4Init9Datatypes4list00I47Corelib4Init5Logic2or00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6MemRel:in_frangesC47Corelib4Init5Logic3notK47Corelib4Init5Logic2or02K47Corelib4Init9Datatypes4list01K47Corelib4Init9Datatypes4list02C46Stdlib6ZArith:ZArith_dec;Z_le_gt_decI47Corelib4Init6Specif7sumbool00C56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z2gtI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3addC46Stdlib6ZArith:ZArith_dec;Z_lt_ge_decC56Stdlib6ZArith6BinInt1Z2geK47Corelib4Init5Logic2or01I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega7EnvRing5PExpr03K47Corelib7Numbers7BinNums8positive01K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega5Tauto8GFormula05C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I47Corelib4Init5Logic2eq00C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findK47Corelib7Numbers7BinNums1Z01I47Corelib4Init5Logic5False00K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega=RingMicromega3Op204K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega=RingMicromega3Op206K47Corelib4Init9Datatypes4prod01".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.





Definition A_length_code : Z := 0x2ea60.
Definition A_extra_lbits : Z := 0x2eb60.
Definition A_base_length : Z := 0x2ebd8.
Definition A_dist_code : Z := 0x2ec50.
Definition A_extra_dbits : Z := 0x2ee50.
Definition A_base_dist : Z := 0x2eec8.
Definition A_static_l_desc : Z := 0x2ef40.
Definition A_static_d_desc : Z := 0x2ef60.
Definition A_static_bl_desc : Z := 0x2ef80.
Definition A_static_dtree : Z := 0x2efa0.
Definition A_static_ltree : Z := 0x2f018.
Definition A_bl_order : Z := 0x2f498.
Definition A_extra_blbits : Z := 0x2f4b0.
Definition TREES_ROD_LO : Z := 0x2ea60.
Definition TREES_ROD_HI : Z := 0x2f4fc.


Lemma in_franges_dec : forall F x, in_franges F x \/ ~ in_franges F x.
Proof.
  ltac2:(KReplay.run1 (kr_t_TreesRod ()) [] "p%1p%2p'2g0000g001FS10g001dg002FS11Q10Q10O2S12g002fS13Q12O1S14g003FS15g003`S16f0f1O2S17g0059S18Q17O1O2i201FpB0120g005RS19Q16g005lS1:Q12O1f0O2S1;Q18Q1;O1S1<Q1;f0i211HpB0121Q1<eO3Q12Q11Q10Q10Q14Q15Q16f0f3O2S1=Q18Q1=O1O2Q15Q16g006LS1>Q12f2f1O3f4O2S1?Q18Q1?O1O2pB1000i221lpB1122f0Q10Q10Q14Q15Q16f0f6O2S1@Q18Q1@O1O2g006lf3f7O2g007SS1Ag0083S1Bf3f7O2g008OS1Cf3f7O2O2Q1AQ1Bf4f8O2Q1Cf4f8O2Q15Q15g008kS1DQ1Bf5f9O2S1Eg009FS1Ff9g009bS1Gf5f4O2O2O2Q16f3f9O2O2S1HQ18Q1HO1O2f0Q1Eg00:?f:Q1Gf6f5O2S1IO2S1JQ1AQ1Ff:Q1IO2g00:fS1Kf:Q1IO2O2S1LQ1AQ1Ff;Q1Gf7f6O2S1MO2S1NQ1Kf;Q1MO2S1OQ15Q15Q1DQ1Bf8f<O2Q1Ff<Q1Gf8f7O2S1PO2S1QO2Q16f6f<O2O2S1RQ18Q1RO1O2S1Sf0Q1QQ15Q16f7f=O2S1TQ18Q1TO1S1UQ15Q15Q1DQ1Bf:f>O2Q1Ff>Q1Gf:f9O2O2O2Q16f8f>O2S1VO2S1WQ18Q1WO1O2S1Xf6Q1Vg00;BS1YQ15Q1DQ1Bf;f?O2Q1Ff?Q1Gf;f:O2O2O2S1ZQ16f9f?O2S1[O2S1\Q18Q1\O1S1]Q1YQ1ZQ1[Q10Q10Q10Q1:g00;\S1^O1Q13Q1^O1g00<HS1_Q10g00<fS1`Q10f2O2S1af1Q1`Q10f3O2O4S1bg00=DS1cQ10O1g00=bS1dg00>FS1eQ10O1g00?1S1fg00?PS1gQ1gg00@0S1hg00@PS1iQ1eQ10O1Q1fQ1gQ1gQ1hg00A4S1jQ10g00A_S1kQ10g00BBg00BgS1lO1O2S1mg00CLg00D3Q10Q1kQ10Q1lO2S1nQ1kQ10g00DVQ1lO1O2O3S1oO4g00E;S1pO7S1qg00E[S1rQ1gO1Q1dQ1eQ10O1Q1fQ1gQ1gQ1hQ1iQ1eQ10O1Q1fQ1gQ1gQ1hQ1jQ10Q1ng00F=Q1mO4Q1pO7S1sQ1rQ1gO1g00FdS1tQ1eQ10O1Q1fQ1gQ1gQ1hQ1sQ1qO7O8O8g00GHQ1eQ10O1Q1hO2S1ug00Gjf0f2g00H\g00I6S1vg00IVS1wO2g00J6Q1vg00JPf0f2O2Q1wO3dg00K<Q10g00K[f1O3O4S1xi234__ffpB2123i248__varmappB2124i255__witpB2125i264__x1pB0126i274__x2pB0127i284__x3pB0128Q10Q10Q10Q1Ff1Q1Gf0f2O2O2S1yQ1Bf1f2O2Q1DQ1Bf2f3O2Q1Ff3Q1Gf2f4O2O2O2pB1000pB1000pB1126pB1127pB1128f0f;f@f<f3f6O5i297__arithpB2129O3O3S1zpB0121f0O1Q18Q1VO1S1{Q1zpB0121f0O1n200100000021100011000i2:2l0pB012:f0O1Q1Kf<Q1PO2S1|Q15Q1TQ1UQ1Xf6Q1VQ1YQ1\Q1]Q19Q1ZQ1[f0O3O3pB0121f0O1S1}Q1{Q19Q1\Q1]Q1\Q15Q1DQ1Bf<f@O2Q1Ff@Q1Gf<f;O2O2O2S1~Q16f:f@O2S20g00L9S21f0Q1DQ1Bf=fAO2Q1FfAQ1Gf=f<O2O2O2S22p-0p-0Q10Q10Q10Q1:Q1^O1Q13Q1^O1Q1bQ1cQ10O1Q1dQ1eQ10O1Q1fQ1gQ1gQ1hQ1tQ1eQ10O1Q1fQ1gQ1gQ1hg00LVS23Q1eQ10O1Q1fQ1gQ1gQ1hf5O6S24Q1qO7Q1rQ1gO1Q1dQ1eQ10O1Q1fQ1gQ1gQ1hQ1iQ1eQ10O1Q1fQ1gQ1gQ1hQ1jQ10Q1mg00M:Q1oO4Q1pO7Q1rQ1gO1Q23Q1eQ10O1Q1fQ1gQ1gQ1hf6O6O8O8Q1uQ1xpB2123pB2124pB2125pB0126pB0127pB0128i2;4__p1pB012;i2<4__p2pB012<p-0p-0Q10Q10Q10Q1Df3Q1yO2Q1Kf2Q1Gf1f3O2O2f6pB1000pB1000pB1126pB1127pB1128pB112;pB112<f0Q21Q1Bf?fCO2f>fCf?f1f6O7pB2129i2=2H'pB012=f0O1Q16f;fAO2f3f0O1pB012=f0O1S25n200100000021100010000i2>2H0pB012>Q1]eO3pB0121f0O1n200100000021100011000S26i2?1gpB012?f0O1i2@1sn200112@0002111221112?pB212@pB0122f0O1Q1Cf5f9O2Q1JQ1LQ1AQ1NQ1OQ1Sf0Q1QQ15Q1TQ1UQ1Xf6Q1}Q1{Q19Q1\Q1]Q1\Q15Q1~Q20Q21f0Q22p-0p-0Q10Q10Q1:Q1^O1Q13Q1^O1Q1_Q10Q1af1g00MaQ10O1O4Q1cQ10O1Q1dQ1eQ10O1Q1fQ1gQ1gQ1hQ1tQ1eQ10O1Q1fQ1gQ1gQ1hQ1sQ23Q1eQ10O1Q1fQ1gQ1gQ1hf4O6O7Q1rQ1gO1Q1dQ1eQ10O1Q1fQ1gQ1gQ1hQ1iQ1eQ10O1Q1fQ1gQ1gQ1hQ1jQ10Q1ng00N?Q1mO4Q1pO7Q1rQ1gO1Q24O8O8Q1uQ1xpB2123pB2124pB2125pB0126pB0127pB012;pB012<p-0p-0Q10Q10Q1DQ1Bf0f1O2f2O2Q1Cf1f2O2f5pB1000pB1000pB1126pB1127pB112;pB112<f0Q21Q1FfCQ1Gf?f>O2O2fCf?f1f9O6pB2129pB012=f0O1Q25n200100000021100010000pB012>Q1]eO3pB0121f0O1n200100000021100011000pB0122f0O1Q1|Q26i2A2g0pB012Af0O1n200112@0002111221112?pB212@pB012?f0O1n200112@0002111221112?pB212@Q15Q16Q1>Q12g00NfQ10Q10f3f2O4f1O3f7O2S27Q18Q27O1O2ei2B2IHpB012Bi2C2F'pB012Ci2D1npB012Di2E2lopB012Ef1f0O2i2F1pi2G1zn200112F00012112G12Gi2H1apB012Hf1O5i2I1xpB012IpB0120o").
Qed.

Lemma divmod4 : forall i k, 0 <= i -> 0 <= k < 4 -> (4 * i + k) mod 4 = k /\ (4 * i + k) / 4 = i.
Proof.
  intros i k Hi Hk. split.
  - rewrite Z.add_comm, Z.mul_comm, Z.mod_add, Z.mod_small; lia.
  - rewrite Z.add_comm, Z.mul_comm, Z.div_add, Z.div_small; lia.
Qed.

Section Rod.

End Rod.





Section RefReads.

Local Ltac ua := unfold TREES_ROD_LO, TREES_ROD_HI,
    A_length_code, A_extra_lbits, A_base_length, A_dist_code, A_extra_dbits, A_base_dist,
    A_static_dtree, A_static_ltree, A_bl_order, A_extra_blbits in *.

End RefReads.
