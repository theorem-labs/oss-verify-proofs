(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/bignum/proofs/lib/Malloc/MallocKit_A.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 1 line of the source is left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)




From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep SFModel ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import MallocRep F_malloc_free F_malloc_fast F_malloc_enframe MallocTree MallocFacts_A.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import STree Malloc MallocCtrl Monad Prog.
Import ListNotations.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_MallocKit_A () := "C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc7CeilWinAceil_window_holdsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc7CeilWin;ceil_windowI47Corelib7Numbers7BinNums1Z00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3powK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C47Corelib4Init5Logic8eq_ind_rI47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes4list00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02C4ELinuxProcessSemantics?LinuxProcessSem6BvBase=Z_to_le_bytesK47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K47Corelib4Init9Datatypes4list02C45stdpp9bitvector;definitions7Z_to_bvC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z3divK47Corelib4Init9Datatypes4list01C56Stdlib6ZArith6BinInt1Z6shiftrC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem<Z_to_bv8_modK47Corelib4Init5Logic2eq01C56Stdlib6ZArith6BinInt1Z7mod_modC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegI47Corelib4Init9Datatypes:comparison00C56Stdlib6ZArith6BinInt1Z7compareI46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula07I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op201K47Corelib4Init9Datatypes4unit01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findI47Corelib4Init5Logic5False00C47Corelib7Classes9MorphismsMtrans_co_eq_inv_impl_morphismC47Corelib7Classes?RelationClasses=eq_TransitiveC47Corelib7Classes9Morphisms@reflexive_properC47Corelib7Classes9Morphisms:respectfulC47Corelib7Classes9MorphismsIreflexive_reflexive_proxyC47Corelib7Classes9MorphismsJreflexive_eq_dom_reflexiveC47Corelib7Classes?RelationClasses<eq_ReflexiveC47Corelib7Classes9Morphisms?eq_proper_proxyC47Corelib7Classes9MorphismsNReflexive_partial_app_morphismC56Stdlib6ZArith6BinInt1Z?shiftr_div_pow2K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr03C56Stdlib6ZArith6BinInt1Z=shiftr_shiftrC45stdpp9bitvector;definitions;bv_unsignedC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib6MState<unsigned_litK46Stdlib9micromega6VarMap1t02K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega7EnvRing5PExpr07K47Corelib4Init9Datatypes6option02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem3le4C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9MallocRep2wzC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9MallocRep2b8".
Open Scope Z_scope.




From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Section WithCeiling0. Context {CE__ : Ceiling}.
Lemma ticks_ok_upd_meta st g f : ticks_ok st -> ticks_ok (upd_meta g f st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros T; exact T. Qed.
Lemma ticks_ok_wr16 st p v : ticks_ok st -> ticks_ok (wr16 p v st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros T. unfold wr16. apply ticks_ok_wr8, ticks_ok_wr8, T. Qed.
Lemma s_regions_wr8 st p v : s_regions (wr8 p v st) = s_regions st.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). reflexivity. Qed.
Lemma s_groups_wr8 st p v : s_groups (wr8 p v st) = s_groups st.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). reflexivity. Qed.
Lemma conc_havoc st p n q : conc (havoc p n st) q = conc st q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold havoc. destruct (n <=? 0); reflexivity. Qed.
Lemma conc_set_size p e n b st q : conc (set_size p e n b st) q = conc st q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold set_size. destruct (5 <=? _); destruct (negb _); reflexivity. Qed.
Lemma conc_enframe_at st g k n off q : conc (fst (enframe_at st g k n off)) q = conc st q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold enframe_at. destruct (negb (off =? 0)); cbn [fst]; rewrite conc_set_size; reflexivity. Qed.




Lemma le4_bytes : forall v, 0 <= v < 2^32 ->
  le4 (wz v) = [b8 (v mod 256); b8 ((v / 256) mod 256); b8 ((v / 65536) mod 256); b8 (v / 16777216)].
Proof. ltac2:(KReplay.run1 (kr_t_MallocKit_A ()) [] "p%1p%2p'2g0000p,4CE__O1g001Vp,4CE__O1g0036S10g003TS11g003oS12g004KS13f0O2g004iS14f0g005ES15g005bS16g006@S17g006eS18O1O1S19Q16Q17Q17Q17Q17Q17Q18O1O1O1S1:O1O1S1;O1S1<O2S1=O2O2S1>g007JS1?Q10f1Q10g007hS1@g008BS1Ag008bg009ES1BQ1:O1S1CO1S1DO1S1Eg009cS1Fg00:`S1GQ1GQ1GQ1Gg00;?O1O1O1O1S1Hf0O2g00;^S1IQ1Dg00<>S1JQ1Cg00<dS1Kf2Q16Q17Q17Q17Q1;O1S1LO1O1S1MO1S1NO2O2S1OQ1IQ1DQ1JQ1CQ1Kg00=DS1Pf2Q1NO2S1QQ1NO2O2S1RQ1IQ1DQ1JQ1CQ1KQ1Pf2Q16Q17Q17Q17Q17Q17Q17Q17Q17Q1MO1O1O1O1O1O1O1O1S1SO1S1TO2S1UQ1NO2O2S1VQ1IQ1DQ1JQ1CQ1Pf2Q16Q17Q17Q17Q17Q17Q17Q17Q17Q1SO1O1O1O1O1O1O1O1O1S1WO2O2g00=aS1XQ1DO1S1YO3O3O3O3S1ZO3i201zpB0120Q1?Q10g00>AS1[f1g00>aS1\Q16Q1:O1S1]Q1]O2S1^O2S1_Q10Q1@Q1EQ1IQ1DQ1JQ1Cf2O2S1`Q1IQ1DQ1JQ1CQ1[f2Q1]O2O2S1aQ1IQ1DQ1JQ1Cf0O2S1bQ1IQ1DQ1JQ1CQ1[f0Q1]O2O2Q1YO3O3O3O3Q1ZO3pB0120Q1?Q10Q1[f1Q1\Q1^Q1]O2S1cO2S1dQ10Q1@Q1EQ1IQ1DQ1`Q1IQ1DQ1aQ1IQ1DQ1JQ1CQ1[f2Q1^O2O2S1eQ1IQ1DQ1bQ1YO3S1fO3O3O3Q1ZO3pB0120Q1?Q10Q1Pf1Q15Q19Q1]O2S1gO2Q10Q1@Q1EQ1IQ1DQ1`Q1IQ1DQ1bQ1IQ1DQ1eQ1IQ1DQ1JQ1CQ1[f2Q1cO2O2Q1YO3S1hO3O3O3Q1ZO3pB0120Q1?Q10Q1Pf1Q15Q19Q1^O2S1iO2Q10Q1@Q1EQ1IQ1DQ1`Q1IQ1DQ1JQ1CQ1Pf2Q1gO2O2S1jQ1IQ1DQ1bQ1hO3O3O3Q1ZO3pB0120Q1?Q10Q1Pf1Q15Q19Q1cO2O2Q10Q1@Q1EQ1IQ1DQ1`Q1IQ1DQ1jQ1IQ1DQ1JQ1CQ1Pf2Q1iO2O2Q1fO3O3O3Q1ZO3pB0120Q10g00?>f0Q1Kf0Q1NO2S1kQ1?Q10Q1kQ10Q1@Q10Q1Kf1Q1NO2S1lf0O3pB0120g00@XS1mQ10Q1kO2Q1KQ1kQ1NO2g00A2f0Q1Ng00ASS1nQ19Q1<O2S1oQ14Q13Q19O2S1pQ12Q13Q1<O2Q14Q13Q1=O2pB1000S1qpB1000S1rQ12Q13Q19O2S1sg00B;S1tg00BWS1uQ19Q1<f1O3pB0000i212HapB0121S1vQ1sQ1tQ12Q13Q1=O2pB1000pB1121S1wf1Q1mg00C;g00CaQ13Q19O2O2Q1peS1xO1S1yQ1qQ1Xg00DBS1zO1Q1AQ1zO1g00DnS1{Q10O1g00ELS1|Q10O1g00Ejg00FNS1}Q10O1g00G9S1~g00GXS20Q20g00H8S21g00HXS22Q1}Q10O1Q1~Q20Q20Q21g00I<S23Q10g00IgS24Q10Q1NO2g00JJQ24Q10Q13O2S25O4g00K1S26O7O6g00KQQ1}Q10O1Q21O2S27g00L3f0f2Q1mg00LeS28g00MES29O2Q1@Q28g00Mef0f2O2Q29O3dg00NQQ10Q13f1O3O4S2:i224__ffpB2122i238__varmappB2123i245__witpB2124Q1@Q10Q1NQ13O3g00O0pB1000f0i257__arithpB2125i266__sat1pB2126i276__sat0pB2127pB2126O3O6O3i281xpB0128Q10Q1@Q1DQ1bQ1JQ1CQ1kO2O3pB1128Q1@Q1DQ1`Q1OO3g00OMS2;Q1EQ1@Q1EO1S2<g00PGQ1EO1S2=Q1IQ1DQ1JQ1Cf3O2S2>Q1IQ1DQ1JQ1CQ1Pf3Q1NO2S2?O2S2@Q1IQ1DQ1JQ1CQ1Pf3Q1TO2S2AO2S2BQ1IQ1DQ1JQ1CQ1Pf3Q1WO2O2Q1YO3S2CO3S2DO3S2EO3Q1IQ1DQ1JQ1CQ1Kf3Q1NO2O2S2FQ2EO3S2Gg00Q7S2HQ1DQ1EQ1Ei291lpB1129S2Ii2:1apB112:S2Jg00QdS2KQ1DQ2IQ1@Q1DO1S2LQ2KQ1EQ1EQ2<Q2<O4S2MO4S2Ng00RKS2OQ2JQ2Ng00SAS2PQ1DQ2IQ2MQ2PQ1EQ1EQ2<g00T8Q1EO1O4O4S2QO3S2RQ1IQ1DO1S2SQ2>Q2Ff0Q2EQ2Eg00TgS2TQ1EQ2EO2O:Q1IQ1DQ2FQ1IQ1DQ1JQ1CQ1KQ2?Q1NO2O2S2UQ1IQ1DQ1JQ1CQ1KQ2AQ1NO2O2S2VQ2CO3S2WO3S2XO3S2YQ2YQ2TQ1EQ2YO2S2ZO9i2;5lemmapB012;f0f2O1Q1@Q1DQ1JQ1CQ1QO2Q1RO3Q2;Q1EQ2<Q2=Q2GQ1IQ1DQ2FQ1IQ1DQ2UQ2DO3S2[O3S2\g00USS2]Q1DQ2IQ2LQ2MQ2SQ2HQ1DQ2IpB1000S2^Q2NQ2OQ2^Q2NQ2QO3Q2SO4S2_Q2FQ2TQ1DQ2FO2S2`Q2EQ2[Q2HQ2JQ2NQ2RQ2SQ2@Q2Uf0Q2DQ2DQ2TQ1EQ2DO2O:O;Q2YQ2YQ2ZO9pB012;f0Q1QO1Q1@Q1DQ1JQ1CQ1UO2Q1VO3Q2;Q1EQ2<Q2=Q2\Q2YQ2]Q1DQ2IQ2LQ2MQ2SQ2_Q2FQ2`Q2[Q2XQ2]Q1DQ2IQ2LQ2MQ2SQ2_Q2UQ2TQ1DQ2UO2Q2DQ2WQ2HQ2JQ2NQ2RQ2SQ2BQ2Vf0Q2CQ2CQ2TQ1EQ2CO2O:O;O;Q2YQ2YQ2ZO9pB012;f0Q1UO1Q1mQ1EQ1ZO2O2O2O2i2<1EpB212<Q1dg00VNS2af1Q1cQ1oQ1rQ1vQ1wQ1yQ1qQ1XQ1zO1Q1AQ1zO1Q1{Q10O1Q1|Q10O1Q22Q1}Q10O1Q1~Q20Q20Q21Q23Q10Q25g00W7S2bg00W^S2cQ10Q2cQ10Q24Q10Q1]O2S2dQ2dO3S2eQ2dO3O4Q26O7Q27Q2:pB2122pB2123pB2124Q12Q13Q1cO2f0pB2125pB2126pB2127pB2126O3O6Q1_Q2af1Q1^Q1oQ1rQ1vQ1wQ1yQ1qQ1XQ1zO1Q1AQ1zO1Q1{Q10O1Q1|Q10O1Q22Q1}Q10O1Q1~Q20Q20Q21Q23Q10Q25Q2bQ2eO4Q26O7Q27Q2:pB2122pB2123pB2124Q12Q13Q1^O2f0pB2125pB2126pB2127pB2126O3O6Q1[f1Q1]O2S2fQ2af1Q1]Q1oQ1rQ1vQ1wQ1yQ1qQ1XQ1zO1Q1AQ1zO1Q1{Q10O1Q1|Q10O1Q22Q1}Q10O1Q1~Q20Q20Q21Q23Q10Q25Q2bQ2dO4Q26O7Q27Q2:pB2122pB2123pB2124Q12Q13Q1]O2f0pB2125pB2126pB2127pB2126S2gO3O6Q1[Q1_Q1]O2g00XAS2hf1Q1^Q1]Q2gO4O6Q1[Q2fQ1]O2Q2hf1Q1]Q1]Q2gO4O6Q1@Q1EQ1FQ1Hf1O2Q1IQ1DQ1JQ1CQ1lO2Q1IQ1DQ1JQ1CQ1KQ1Pf1Q1NO2Q1NO2S2iO2Q1IQ1DQ1JQ1CQ1KQ1Pf1Q1TO2Q1NO2S2jO2Q1IQ1DQ1JQ1CQ1Pf1Q1WO2S2kO2Q1YO3O3O3O3O3eg00XhQ1BQ1LO1S2lQ1JQ2lf1O2O2g00YRf1Q1oQ1rQ1vQ1wQ1nQ19Q16Q1LO1S2mO2Q1pQ12Q13Q2mO2Q14Q13Q15Q19Q2mO2S2nO2pB1000S2opB1000Q1sQ1tQ1uQ19Q2mf1O3pB0000pB0121Q1sQ1tQ12Q13Q2nO2pB1000pB1121Q1yQ2of4Q1xO1Q1qQ10Q1XQ1zO1Q1AQ1zO1g00ZoQ10f1O2Q1|Q10O1g00[MQ1}Q10O1Q1~Q20Q20Q21g00\1S2pQ1}Q10O1Q1~Q20Q20Q21Q22Q1}Q10O1Q1~Q20Q20Q21Q23Q10Q25Q2bg00\UQ10Q18O2S2qO4Q26O7S2rQ22Q1}Q10O1Q1~Q20Q20Q21Q23Q10Q2qg00]8S2sg00]_S2tQ10Q24Q10Q19O2S2uQ1BQ1;O1O3O4Q26O7O7g00^BQ20O1Q2pQ1}Q10O1Q1~Q20Q20Q21Q2rQ22Q1}Q10O1Q1~Q20Q20Q21Q23Q10Q2qQ2sQ2tQ10Q2uQ2lO3O4Q26O7O7O8Q27Q2:pB2122pB2123pB2124i2=4__x1pB012=Q10Q1>Q11Q12Q13f1O2Q14f1Q2nO2O2pB1000pB112=f0f8f7O2pB2125i2>6__sat3pB212>pB2126pB2127pB2126i2?6__sat2pB212?pB212>O2O6Q1@Q1Eg00^dg00`5f1O1O1Q1IQ1Dg00aNS2vQ1lO1Q1IQ1DQ2vQ2iO1Q1IQ1DQ2vQ2jO1Q1IQ1DQ2vQ2kO1Q1YO3O3O3O3O3ei2@2HvpB012@i2A1vpB012Ai2B<CEIL_RANGE__pB212Bo").
Qed.




Lemma lowbit_facts : forall v, 0 < v < 2^32 -> exists k, 0 <= k < 32 /\ lowbit v = 2 ^ k.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros v Hv. destruct (lowbit_pow2 v ltac:(lia)) as (k & Hk & E & Hle). exists k.
  split; [|unfold lowbit; exact E]. split; [exact Hk|].
  destruct (Z.lt_ge_cases k 32) as [?|GE]; [assumption|].
  assert (2 ^ 32 <= 2 ^ k) by (apply Z.pow_le_mono_r; lia). lia.
Qed.

Lemma b8_of_byte : forall x : byte, b8 (bv_unsigned x) = x.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros x. unfold b8. apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range. Qed.

Lemma byte_range : forall x : byte, 0 <= bv_unsigned x < 256.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros x. pose proof (bv_unsigned_in_range 8 x) as H. unfold bv_modulus in H. cbn in H. lia. Qed.
End WithCeiling0.
