(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefInflateA_DIST1.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 344 lines of the source are left out. *)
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
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateArmLib.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateArmLib2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateA_FLAGS.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateA_HCRC.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateA_FLAGS.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateA_NAME.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateA_FLAGS.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateA_EXTRA.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateA_FLAGS.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateA_HDR.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateA_FLAGS.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Inflate.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.InflateArms.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Inflate.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateOkb.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefInflateA_DISTEXT () := "I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z3addK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C47Corelib4Init5Logic3notI47Corelib4Init5Logic2eq00K47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extK47Corelib4Init9Datatypes4list02I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega:ZMicromega;ZArithProof01K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op201K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr02K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr04C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findI47Corelib4Init5Logic5False00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z:SymEx2Expr6szwrapC56Stdlib6ZArith6BinInt1Z3pow".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).








Lemma arm_DISTEXT_off : forall s c r, is_extra s = 0 ->
  arm_DISTEXT ivar_ref (mkW s c r) = arm_MATCH ivar_ref (mkW (iset_mode s MATCH) c r).
Proof.
  intros s c r H. unfold arm_DISTEXT. mstep1 (@gs_eq inflate_state). rewrite H. cbn [Z.eqb negb].
  mstep1 (@aret_eq unit). mstep1 set_mode_eq. reflexivity.
Qed.

Lemma arm_DISTEXT_on : forall s c r, is_extra s <> 0 ->
  arm_DISTEXT ivar_ref (mkW s c r) =
    match NEEDBITS (is_extra s) (mkW s c r) with
    | ARun _ (mkW s1 c1 r1) => arm_MATCH ivar_ref (mkW (iset_mode (dx_s s (ir_hold r1)) MATCH) c1 (dx_r r1 (is_extra s)))
    | ALeave w1 => ALeave w1
    | ARet rc w1 => ARet rc w1
    end.
Proof.
  intros s c r H. unfold arm_DISTEXT. mstep1 (@gs_eq inflate_state). rewrite (proj2 (Z.eqb_neq _ _) H). cbn [negb].
  rewrite abind_run. rewrite abind_run.
  destruct (NEEDBITS (is_extra s) (mkW s c r)) as [[] [s1 c1 r1] | w1 | rc w1] eqn:HN; try reflexivity.
  destruct (NEEDBITS_k_run 8 _ s c r s1 c1 r1 HN) as [-> ->].
  mstep1 BITS_eq. mstep1 us_eq. mstep1 DROPBITS_eq. unfold add_back, aux. cbn [iv_aux ivar_ref]. rewrite us_eq. cbv beta iota.
  mstep1 set_mode_eq. reflexivity.
Qed.

Lemma dx_s_facts : forall s h,
  is_mode (dx_s s h) = is_mode s /\ is_flags (dx_s s h) = is_flags s /\ is_wrap (dx_s s h) = is_wrap s /\ is_check (dx_s s h) = is_check s
  /\ is_lens (dx_s s h) = is_lens s /\ is_work (dx_s s h) = is_work s /\ is_codes (dx_s s h) = is_codes s
  /\ is_window (dx_s s h) = is_window s /\ is_window_blk (dx_s s h) = is_window_blk s
  /\ is_wsize (dx_s s h) = is_wsize s /\ is_self_blk (dx_s s h) = is_self_blk s /\ is_wbits (dx_s s h) = is_wbits s.
Proof. intros s h. unfold dx_s. repeat split; reflexivity. Qed.
Lemma dx_r_facts : forall r e,
  ir_next (dx_r r e) = ir_next r /\ ir_have (dx_r r e) = ir_have r /\ ir_put (dx_r r e) = ir_put r /\ ir_left (dx_r r e) = ir_left r
  /\ ir_hold (dx_r r e) = Z.shiftr (ir_hold r) e /\ ir_bits (dx_r r e) = wrap32 (ir_bits r - e)
  /\ ir_in (dx_r r e) = ir_in r /\ ir_out (dx_r r e) = ir_out r /\ ir_ret (dx_r r e) = ir_ret r.
Proof. intros r e. unfold dx_r. destruct r; repeat split; reflexivity. Qed.

Lemma iwf_set_offset : forall st v, 0 <= v < 2 ^ 32 -> iwf st -> iwf (iset_offset st v).
Proof.
  intros st v Hv H. unfold iwf, iwfx in *. destruct st; cbn -[Z.pow Z.le Z.lt Z.add Z.sub Z.mul Z.opp arr_get arr_len HEAD SYNC] in *.
  decompose [and] H. repeat apply conj; first [assumption | lia].
Qed.
Lemma iwf_set_back : forall st v, - 2 ^ 31 <= v < 2 ^ 31 -> iwf st -> iwf (iset_back st v).
Proof.
  intros st v Hv H. unfold iwf, iwfx in *. destruct st; cbn -[Z.pow Z.le Z.lt Z.add Z.sub Z.mul Z.opp arr_get arr_len HEAD SYNC] in *.
  decompose [and] H. repeat apply conj; first [assumption | lia].
Qed.
Lemma dx_s_iwf : forall s h, iwf s -> iwf (dx_s s h).
Proof.
  intros s h H. unfold dx_s. apply iwf_set_back; [apply swrap32_range|]. apply iwf_set_offset; [apply wrap32_range | exact H].
Qed.
Lemma szwrap32_congr : forall x, szwrap 32 x mod 2 ^ 32 = x mod 2 ^ 32.
Proof.
  ltac2:(KReplay.run1 (kr_t_RefInflateA_DISTEXT ()) [] "p%1p%2p'2g0000S10g000NS11g000oS12g001LS13g001lS14f0g002IS15g002gS16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16g003LS17O1O1S18O1O1O1S19O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1:O1S1;O2Q15Q16Q1:O1O1S1<O2Q1;O2Q1<O2g0041g004JS1=Q10Q1<g004dS1>O3S1?O1S1@Q1=Q10Q12Q13Q14f1Q1;O2Q1<O2Q1;O2S1AQ14g005BS1BQ1<g005_S1CQ1AQ1<O2O2Q13Q1AQ1<O2O2O3pB1000g006<S1DQ1AQ1<O2g006cS1EQ1>Q1<O2S1Fg007?S1Gg007ZS1HQ1>Q13Q12Q13Q14f2Q1;O2Q1<O2Q1;O2S1IQ1<O2S1JO2Q1EQ1JQ1<O2O2pB1000g0086S1KQ1IQ1<O2Q1EQ1<Q1>O2S1LQ1GQ1EQ1<Q13Q12Q13Q14f3Q1;O2Q1<O2Q1;O2S1MQ1<O2S1NO2Q1HQ1NQ1>O2O2pB1000g008]S1OQ1MQ1<O2Q1?Q1=Q10Q1CQ12Q13Q14f4Q1;O2Q1<O2Q1;O2S1PQ1<O2Q1>O3pB1000g009CS1QQ1PQ1<O2Q1?Q1=Q10Q13Q12Q13Q14f5Q1;O2S1RQ1<O2Q1;O2S1SQ1<O2Q1SO3pB1000Q1CQ1SQ1<O2Q10Q13Q12Q13Q14f6Q1;O2Q1<O2Q1;O2Q1<O2Q10Q11f7Q1<O2Q1@Q1=Q10f8Q14Q1BQ1<Q1Cf8Q1<O2O2Q13f8Q1<O2O2O3pB1000Q1Df8Q1<O2Q1FQ1GQ1HQ1>Q13f9Q1<O2S1TO2Q1EQ1TQ1<O2O2pB1000Q1Kf9Q1<O2Q1LQ1GQ1EQ1<Q13f:Q1<O2S1UO2Q1HQ1UQ1>O2O2pB1000Q1Of:Q1<O2Q1?Q1=Q10Q1Cf;Q1<O2Q1>O3pB1000Q1Qf;Q1<O2Q1?Q1=Q10Q13f<Q1<O2f<O3pB1000Q1Cf<Q1<O2Q10Q13f=Q1<O2Q10Q11Q14f>Q1;O2Q1<O2Q1@Q1=Q10Q14f?Q1;O2S1VQ14Q1BQ1<Q1CQ1VQ1<O2O2Q13Q1VQ1<O2O2O3pB1000Q1DQ1VQ1<O2Q1FQ1GQ1HQ1>Q13Q14f@Q1;O2S1WQ1<O2S1XO2Q1EQ1XQ1<O2O2pB1000Q1KQ1WQ1<O2Q1LQ1GQ1EQ1<Q13Q14fAQ1;O2S1YQ1<O2S1ZO2Q1HQ1ZQ1>O2O2pB1000Q1OQ1YQ1<O2Q1?Q1=Q10Q1CQ14fBQ1;O2S1[Q1<O2Q1>O3pB1000Q1QQ1[Q1<O2Q1?Q1=Q10Q13Q14fCQ1;O2S1\Q1<O2Q1\O3pB1000Q1CQ1\Q1<O2Q10Q13Q14fDQ1;O2Q1<O2Q10Q10Q10Q10Q10Q10Q10Q10g009iS1]g00:IS1^g00;5S1_g00;aS1`Q10g00<JS1aQ10g00=3Q10g00=TQ17O1O2S1bg00>2S1cQ10g00>[S1dQ1dQ1dQ1dQ1dQ1dQ1dg00?:S1eO1O1S1fO1S1gO1S1hO1S1iO1S1jO1S1kO2S1lO3Q1`Q10Q1cQ10Q1hO2S1mQ1`Q10Q1aQ10Q1bQ1cQ10Q1dQ1eO1O2S1nO3Q1cQ10Q1eO2S1oO3O3O3g00?YS1pQ1`Q10g00@EQ10g00@nQ10Q1<O2Q1oO3S1qQ1`Q10Q1cQ10Q1dQ1kO1O2S1rQ1`Q10Q1lQ1`Q10Q1aQ10Q1bQ1cQ10Q1iO2S1sO3Q1`Q10Q1cQ10Q1gO2Q1cQ10Q1fO2S1tO3O3O3O3O3g00AWS1uO2O2Q1]Q1^Q1_Q1`Q10Q1lQ1`Q10Q1aQ10Q1bQ1mO3Q1`Q10Q1nQ1oO3O3O3Q1pQ1`Q10Q1qQ1`Q10Q1aQ10Q1bQ1rO3Q1`Q10Q1cQ10Q1jO2Q1`Q10Q1sQ1`Q10Q1mQ1aQ10Q1bQ1tO3O3O3O3O3O3Q1uO2O2g00BCQ1^O1O3O3g00BcQ1^O1g00CCS1vQ10Q1vQ10g00CaS1wQ10f4O2f2Q1wQ10f6O2O4f1Q1vQ10Q1wQ10f5O2f3Q1wQ10f7O2O4O4g00D?Q10O1g00D]S1xg00EAS1yQ10O1g00ElS1zg00FKS1{Q1{g00FkS1|Q1xQ1yQ10O1Q1zQ1{Q1{Q1|g00GKQ1yQ10O1Q1zQ1{Q1{Q1|g00GoS1}Q1yQ10O1Q1zQ1{Q1{Q1|g00HSS1~Q10g00I>S20Q10Q1<O2S21g00IaS22Q20Q10Q1>O2S23O4g00JHS24O7O6S25g00JhS26Q1{O1Q1}Q1yQ10O1Q1zQ1{Q1{Q1|Q1~Q10g00KJS27Q10g00KmS28Q10g00LPS29Q16Q17O1O1O2S2:Q20Q10Q1;O2S2;O3Q22Q27Q10g00M5S2<Q10Q21Q28Q10Q29Q29Q17O1O1O2O3Q28Q10Q29Q17O1O2S2=O3O4Q24O7O8Q26Q1{O1Q1xQ1yQ10O1Q1zQ1{Q1{Q1|Q1xQ1yQ10O1Q1zQ1{Q1{Q1|Q1}Q1yQ10O1Q1zQ1{Q1{Q1|Q1~Q10Q23g00MXS2>Q21O4Q24O7S2?Q26Q1{O1g00N?S2@Q1yQ10O1Q1zQ1{Q1{Q1|Q1}Q1yQ10O1Q1zQ1{Q1{Q1|Q1~Q10Q23g00NcS2AQ28Q10Q16Q17O1O2S2BO4Q24O7Q1}Q1yQ10O1Q1zQ1{Q1{Q1|Q1~Q10Q2BQ2>Q21O4Q24O7O7O8Q26Q1{O1Q1xQ1yQ10O1Q1zQ1{Q1{Q1|Q1xQ1yQ10O1Q1zQ1{Q1{Q1|Q25Q26Q1{O1Q1}Q1yQ10O1Q1zQ1{Q1{Q1|Q1~Q10Q2:Q22Q27Q10Q2<Q10Q21Q28Q10Q16Q29Q17O1O1O2O3Q2BO3O4Q24O7O8Q26Q1{O1Q1xQ1yQ10O1Q1zQ1{Q1{Q1|Q1xQ1yQ10O1Q1zQ1{Q1{Q1|Q2?Q26Q1{O1Q2@Q1yQ10O1Q1zQ1{Q1{Q1|Q1}Q1yQ10O1Q1zQ1{Q1{Q1|Q1~Q10Q23Q2AQ28Q10Q17O2S2CO4Q24O7Q1}Q1yQ10O1Q1zQ1{Q1{Q1|Q1~Q10Q2CQ2>Q21O4Q24O7O7O8Q26Q1{O1Q1xQ1yQ10O1Q1zQ1{Q1{Q1|Q1xQ1yQ10O1Q1zQ1{Q1{Q1|Q25Q26Q1{O1Q1}Q1yQ10O1Q1zQ1{Q1{Q1|Q1~Q10g00OJQ10Q2=Q2;O3Q22Q27Q10Q2<Q10Q21Q28Q10Q18O2O3Q2CO3O4Q24O7O8Q26Q1{O1Q1}Q1yQ10O1Q1zQ1{Q1{Q1|Q1~Q10Q2CQ22Q2BO4Q24O7O8O8O8O8O8g00OmQ1yQ10O1Q1|O2g00POf0f2g00QAg00Q[S2Dg00R;S2EO2Q1=Q2Dg00R[f0f2O2Q2EO3dg00SGQ10Q1>f1O3O4i204__ffpB2120i218__varmappB2121i225__witpB2122i234__x1pB0123i244__x2pB0124i254__x3pB0125i264__x4pB0126i274__x5pB0127i284__x6pB0128i294__x7pB0129Q10Q10Q10Q10Q10Q10Q10Q1?g00SfpB1000S2FQ1=Q10Q1RQ14Q1BQ1<f7O2f3O2O3pB1000Q1FQ1GQ1HQ1>f3O2Q1Ef3Q1<O2O2pB1000Q2FQ1=Q10f7Q14Q1BQ1<f8O2S2Gf4O2O3pB1000Q1FQ1GQ1HQ1>f4O2Q1Ef4Q1<O2O2pB1000Q2FQ1=Q10Q12f7Q1;O2Q14Q2Gf5O2O3pB1000Q1=Q10f5f6O3pB1000pB1000pB1000pB1000pB1000pB1123pB1124pB1125pB1126pB1127pB1128pB1129f0f2f9fFf@f1f8f?f7f=f>fDfEO<i2:7__arithpB212:i2;2r1pB212;i2<2q1pB212<i2=3H13pB212=i2>3H12pB212>i2?3H11pB212?i2@3H10pB212@i2A2H9pB212Ai2B2r0pB212Bi2C2q0pB212Ci2D2H8pB212Di2E2H7pB212Ei2F2H6pB212Fi2G2H5pB212Gi2H2H4pB212Hi2I1rpB212Ii2J1qpB212Ji2K2H3pB212Ki2L2H2pB212Li2M2H1pB212Mi2N2H0pB212Ni2O1HpB212OQ1=Q10Q13g00TCQ15Q19O1S2Hf0O2g00U\Q15Q16Q17O1O1Q2HO2S2IO2Q13f0Q2IO2O3ei2P1xpB012Po").
Qed.
Local Ltac inl_tac := cbn; repeat (first [left; reflexivity | right]).

Section ArmDISTEXT.
  Variable arm_ok : Z -> iw -> bool.
  Hypothesis OK_DISTEXT : forall flush w, is_mode (w_s w) = DISTEXT -> arm_ok flush w = true ->
    leave_okb (w_s w) = true /\ distext_okb (w_s w) = true.
  
  
  Hypothesis OK_DISTEXT_next : forall flush w w2, is_mode (w_s w) = DISTEXT -> arm_ok flush w = true ->
    distext_next w = Some w2 -> arm_ok flush w2 = true.
End ArmDISTEXT.
