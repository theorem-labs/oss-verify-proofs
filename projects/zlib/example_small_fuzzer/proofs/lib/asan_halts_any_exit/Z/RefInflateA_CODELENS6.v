(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefInflateA_CODELENS11.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 1535 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateA_LENLENS2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateA_CODELENS1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateA_CODELENS2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateA_CODELENS3.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateA_CODELENS4.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateA_CODELENS5.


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
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DSLayout.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.DSLayout.ItableRod.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateCalleeSpec.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateCalleeSpec.ItableCtx.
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
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateA_FLAGS.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateOkb.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateA_DIST1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateA_DIST2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateA_LENLENS1.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateA_LENLENS2.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateA_CODELENS1.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateA_CODELENS2.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateA_CODELENS3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateA_CODELENS4.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateA_CODELENS5.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Inflate.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.InflateArms.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Inflate.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItGen.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefInflateA_CODELENS6 () := "I47Corelib7Numbers7BinNums1Z00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3powK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03K47Corelib7Numbers7BinNums8positive01C56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3mulC47Corelib4Init5Logic3notI47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extK47Corelib4Init9Datatypes4list02I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega:ZMicromega;ZArithProof03K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op205K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr05C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findI47Corelib4Init5Logic5False00".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Ltac inl_tac := cbn; repeat (first [left; reflexivity | right]).

Definition pat4 (len : Z) : Z := Z.lor (Z.lor (Z.lor len (len * 2 ^ 16)) (len * 2 ^ 32)) (len * 2 ^ 48).





Lemma fill_S_snoc : forall j lens i v, fill (S j) lens i v = arr_set (fill j lens i v) (i + Z.of_nat j) v.
Proof.
  induction j as [|j IH]; intros lens i v.
  - cbn. rewrite Z.add_0_r. reflexivity.
  - change (fill (S (S j)) lens i v) with (fill (S j) (arr_set lens i v) (i + 1) v). rewrite IH.
    change (fill (S j) lens i v) with (fill j (arr_set lens i v) (i + 1) v). f_equal. rewrite Nat2Z.inj_succ. lia.
Qed.


Definition fst_j (s : inflate_state) (len : Z) (j : nat) : inflate_state :=
  iset_lens s (fill j (is_lens s) (is_have s) len).

Lemma fst_j_O : forall s len, fst_j s len O = iset_lens s (is_lens s).
Proof. reflexivity. Qed.
Lemma iset_lens_same : forall s, iset_lens s (is_lens s) = s.
Proof. intros s. destruct s; reflexivity. Qed.
Lemma fst_j_facts : forall s len j,
  is_have (fst_j s len j) = is_have s /\ is_mode (fst_j s len j) = is_mode s /\ is_window (fst_j s len j) = is_window s
  /\ is_window_blk (fst_j s len j) = is_window_blk s /\ is_wsize (fst_j s len j) = is_wsize s /\ is_lens (fst_j s len j) = fill j (is_lens s) (is_have s) len
  /\ is_nlen (fst_j s len j) = is_nlen s /\ is_ndist (fst_j s len j) = is_ndist s /\ is_self_blk (fst_j s len j) = is_self_blk s /\ is_wbits (fst_j s len j) = is_wbits s.
Proof. intros. repeat split; reflexivity. Qed.
Lemma fst_j_S : forall s len j, fst_j s len (S j) = iset_lens (fst_j s len j) (arr_set (is_lens (fst_j s len j)) (is_have s + Z.of_nat j) len).
Proof. intros s len j. unfold fst_j. rewrite fill_S_snoc. destruct s; reflexivity. Qed.

Lemma fst_j_iwf : forall s len j, 0 <= len < 2 ^ 16 -> iwf s -> iwf (fst_j s len j).
Proof.
  intros s len j Hl Hwf. induction j as [|j IH].
  - unfold fst_j. cbn [fill]. rewrite iset_lens_same. exact Hwf.
  - rewrite fst_j_S. pose proof (iwf_x _ IH) as X. unfold iwfx in X.
    destruct X as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Xll & _ & _ & Xlb & _).
    apply iwf_set_lens; [rewrite arr_len_set; exact Xll | | exact IH].
    intros i Hi. rewrite arr_get_set. destruct (_ && _); [exact Hl | apply Xlb; exact Hi].
Qed.


Lemma cl_rep_fst : forall s copy len, 0 <= is_have s -> 0 <= copy -> is_have s + copy < 2 ^ 32 -> 0 <= len < 2 ^ 16 ->
  cl_rep s copy len = iset_have (fst_j s len (Z.to_nat copy)) (is_have s + copy).
Proof.
  intros s copy len Hh Hc Hhc Hl. rewrite cl_rep_fill by assumption. unfold fst_j. rewrite (wrap16_id len) by exact Hl. reflexivity.
Qed.

Section ArmCL6.

  
  Lemma zx2_lit : forall h, 0 <= h < 2 ^ 30 ->
    (h * 2 ^ 32 + 8589934592) / 2 ^ 31 = (h + 2) * 2 /\ (h * 2 ^ 32 + 12884901888) / 2 ^ 31 = (h + 3) * 2
    /\ (h * 2 ^ 32 + 17179869184) / 2 ^ 31 = (h + 4) * 2 /\ (h * 2 ^ 32 + 21474836480) / 2 ^ 31 = (h + 5) * 2.
  Proof. ltac2:(KReplay.run1 (kr_t_RefInflateA_CODELENS6 ()) [] "p%1p%2p'2g0000S10g000NS11g000iS12g001ES13f0O2g001cS14f0g002?g002\S15g003:S16g003_S17O1O1S18Q15Q16g004DS19Q19Q19Q17O1O1S1:O1O1O1O2O2O2g004iS1;g005JS1<g005gS1=f1Q15Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q17O1O1S1>O1S1?O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1@O1S1AO1S1BO1S1CO2Q15Q16Q1BO1S1DO1S1EO2Q15Q1AO1S1FO2g006Dg006]S1GQ10Q1FQ13O3S1HO1S1IQ1GQ10Q1<Q1=f2Q1CO2Q1EO2S1JQ1<Q1=Q1Fg0077S1KQ1JQ1FO2O2g007TS1LQ1JQ1FO2O2O3pB1000g0084S1MQ1JQ1FO2Q14Q13Q1FO2S1NQ11Q12Q13Q1LQ1<Q1=f3Q1CO2S1OQ1EO2S1PQ1FO2S1QO2Q14Q1QQ1FO2O2pB1000g008[S1RQ1PQ1FO2Q14Q1FQ13O2S1SQ11Q14Q1FQ1LQ1<Q1=f4Q1CO2Q1EO2S1TQ1FO2S1UO2Q12Q1UQ13O2O2pB1000g009BS1VQ1TQ1FO2Q1HQ1GQ10Q1KQ1<Q1=f5Q1CO2S1WQ1EO2S1XQ1FO2Q13O3pB1000g009hS1YQ1XQ1FO2Q1HQ1GQ10Q1LQ1<Q1=f6Q1CO2Q1EO2S1ZQ1FO2Q1ZO3pB1000Q1KQ1ZQ1FO2Q10Q1LQ1<Q1=f7Q1CO2S1[Q1EO2Q1FO2Q10Q1;Q1<Q1=f8Q1CO2Q15Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q19Q17O1O1S1\O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1]O2Q1FO2Q1IQ1GQ10Q1<Q1=f9Q1CO2S1^Q1]O2S1_Q1<Q1=Q1FQ1KQ1_Q1FO2O2Q1LQ1_Q1FO2O2O3pB1000Q1MQ1_Q1FO2Q1NQ11Q12Q13Q1LQ1<Q1=f:Q1CO2Q1]O2S1`Q1FO2S1aO2Q14Q1aQ1FO2O2pB1000Q1RQ1`Q1FO2Q1SQ11Q14Q1FQ1LQ1<Q1=f;Q1CO2Q1]O2S1bQ1FO2S1cO2Q12Q1cQ13O2O2pB1000Q1VQ1bQ1FO2Q1HQ1GQ10Q1KQ1<Q1=f<Q1CO2Q1]O2S1dQ1FO2Q13O3pB1000Q1YQ1dQ1FO2Q1HQ1GQ10Q1LQ1<Q1=f=Q1CO2Q1]O2S1eQ1FO2Q1eO3pB1000Q1KQ1eQ1FO2Q10Q1LQ1<Q1=f>Q1CO2Q1]O2Q1FO2Q10Q1;Q1<Q1=f?Q1CO2Q15Q16Q1DO1O1S1fO2Q1FO2Q1IQ1GQ10Q1<Q1=f@Q1CO2Q1fO2S1gQ1<Q1=Q1FQ1KQ1gQ1FO2O2Q1LQ1gQ1FO2O2O3pB1000Q1MQ1gQ1FO2Q1NQ11Q12Q13Q1LQ1<Q1=fAQ1CO2Q1fO2S1hQ1FO2S1iO2Q14Q1iQ1FO2O2pB1000Q1RQ1hQ1FO2Q1SQ11Q14Q1FQ1LQ1<Q1=fBQ1CO2Q1fO2S1jQ1FO2S1kO2Q12Q1kQ13O2O2pB1000Q1VQ1jQ1FO2Q1HQ1GQ10Q1KQ1<Q1=fCQ1CO2Q1fO2S1lQ1FO2Q13O3pB1000Q1YQ1lQ1FO2Q1HQ1GQ10Q1LQ1<Q1=fDQ1CO2Q1fO2S1mQ1FO2Q1mO3pB1000Q1KQ1mQ1FO2Q10Q1LQ1<Q1=fEQ1CO2Q1fO2Q1FO2Q10Q1;Q1<Q1=fFQ1CO2Q15Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q19Q16Q17O1O1S1nO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1oO2Q1FO2Q1IQ1GQ10Q1<Q1=fGQ1CO2Q1oO2S1pQ1<Q1=Q1FQ1KQ1pQ1FO2O2Q1LQ1pQ1FO2O2O3pB1000Q1MQ1pQ1FO2Q1NQ11Q12Q13Q1LQ1<Q1=fHQ1CO2Q1oO2S1qQ1FO2S1rO2Q14Q1rQ1FO2O2pB1000Q1RQ1qQ1FO2Q1SQ11Q14Q1FQ1LQ1<Q1=fIQ1CO2Q1oO2S1sQ1FO2S1tO2Q12Q1tQ13O2O2pB1000Q1VQ1sQ1FO2Q1HQ1GQ10Q1KQ1<Q1=fJQ1CO2Q1oO2S1uQ1FO2Q13O3pB1000Q1YQ1uQ1FO2Q1HQ1GQ10Q1LQ1<Q1=fKQ1CO2Q1oO2S1vQ1FO2Q1vO3pB1000Q1KQ1vQ1FO2Q10Q1LQ1<Q1=fLQ1CO2Q1oO2Q1FO2Q10Q11Q12Q13fMO2Q14fMQ15Q1@O1S1wO2Q11Q1GQ10fGQ1=Q1<fNQ18O2Q18O2O3Q11Q1GQ10f@Q1=Q1<fNQ15Q19Q17O1O1S1xO2Q18O2O3Q11Q1GQ10f9Q1=Q1<fNQ15Q1>O1S1yO2Q18O2O3Q1GQ10f2Q1=Q1<fNQ15Q1nO1S1zO2Q18O2O3O2O2O2fLQ12Q13fOO2Q14fPQ1wO2Q10Q10Q10Q10Q10Q10Q10Q10Q10g00:NS1{g00:nS1|g00;ZS1}g00<FS1~Q10g00<oS20Q10g00=XS21Q21Q21g00>7S22O1O1S23O1S24O2Q1~Q10g00>VS25Q10g00??Q10g00?`Q17O1O2S26Q20Q10Q21Q22O1O2S27O3g00@>Q10g00@gQ10Q1FO2Q20Q10Q22O2S28O3S29O3O3g00APS2:O2Q1{Q1|g00B<S2;Q1~Q10Q20Q10Q23O2Q27O3Q1}Q1~Q10Q28Q27O3Q2:O2S2<O2Q1{Q1|Q1}Q1~Q10Q20Q10Q21Q21Q21Q24O1S2=O1S2>O1S2?O2Q1~Q10Q25Q10Q26Q20Q10Q2=O2S2@O3Q29O3O3Q2:O2Q1{Q1|Q2;Q1~Q10Q20Q10Q2>O2Q2@O3Q2<O2Q1{Q1|Q1}Q1~Q10Q20Q10Q21Q21Q21Q2?O1S2AO1S2BO1S2CO2Q1~Q10Q25Q10Q26Q20Q10Q2AO2S2DO3Q29O3O3Q2:O2Q1{Q1|Q2;Q1~Q10Q20Q10Q2BO2Q2DO3Q2<O2Q1{Q1|Q2;Q1~Q10Q20Q10Q21Q21Q2CO1S2EO1S2FO2Q20Q10Q2EO2S2GO3Q2<O2Q1{Q1|Q1}Q1~Q10Q20Q10Q21Q2FO1O2Q1~Q10Q25Q10Q26Q2GO3Q29O3O3Q2:O2g00BhQ1|O1O3O3O3O3O3O3O3O3g00CHQ1|O1g00ChS2HQ10Q2HQ10Q2HQ10g00DFS2IQ10f8O2f4g00DdS2JQ10O1O4f2Q2IQ10f6O2O4f1Q2HQ10Q2HQ10Q2IQ10f9O2f5Q2JQ10O1O4f3Q2IQ10f7O2O4O4g00EBQ10O1g00E`S2Kg00FDS2LQ10O1g00FoS2Mg00GNS2NQ2Ng00GnS2OQ2KQ2LQ10O1Q2MQ2NQ2NQ2Og00HNS2PQ2LQ10O1Q2MQ2NQ2NQ2Og00I2S2QQ10g00I]S2RQ10Q13O2S2Sg00J@S2TQ2RQ10Q1FO2S2UO4g00JgS2VO7S2Wg00KGS2XQ2NO1g00KiS2YQ2LQ10O1Q2MQ2NQ2NQ2OQ2PQ2LQ10O1Q2MQ2NQ2NQ2OQ2QQ10Q2Sg00LMS2Zg00M4S2[Q10Q19Q1>O1O2S2\O4Q2VO7Q2PQ2LQ10O1Q2MQ2NQ2NQ2OQ2QQ10Q2\Q2TQ2UO4Q2VO7O7O8Q2XQ2NO1Q2KQ2LQ10O1Q2MQ2NQ2NQ2OQ2KQ2LQ10O1Q2MQ2NQ2NQ2Og00MWQ2LQ10O1Q2MQ2NQ2NQ2OQ2PQ2LQ10O1Q2MQ2NQ2NQ2OQ2QQ10Q2Ug00N;S2]Q2SO4Q2VO7O6S2^Q2XQ2NO1Q2PQ2LQ10O1Q2MQ2NQ2NQ2OQ2QQ10g00NbS2_Q10g00OES2`Q10Q2[Q10Q16Q17O1O2S2aQ2RQ10Q1CO2O3S2bQ2RQ10Q1oO2O3Q2]Q2_Q10Q2`Q10Q2UQ2[Q10Q1nO2S2cO3Q2\O3O4Q2VO7O8Q2XQ2NO1Q2KQ2LQ10O1Q2MQ2NQ2NQ2OQ2KQ2LQ10O1Q2MQ2NQ2NQ2OQ2WQ2XQ2NO1Q2YQ2LQ10O1Q2MQ2NQ2NQ2OQ2PQ2LQ10O1Q2MQ2NQ2NQ2OQ2QQ10Q2SQ2ZQ2[Q10Q1?O2S2dO4Q2VO7Q2PQ2LQ10O1Q2MQ2NQ2NQ2OQ2QQ10Q2dQ2TQ2UO4Q2VO7O7O8Q2XQ2NO1Q2KQ2LQ10O1Q2MQ2NQ2NQ2OQ2KQ2LQ10O1Q2MQ2NQ2NQ2OQ2^Q2XQ2NO1Q2PQ2LQ10O1Q2MQ2NQ2NQ2OQ2QQ10Q2_Q10Q2bQ2RQ10Q1fO2O3Q2]Q2_Q10Q2`Q10Q2UQ2[Q10Q1>O2S2eO3Q2dO3O4Q2VO7O8Q2XQ2NO1Q2KQ2LQ10O1Q2MQ2NQ2NQ2OQ2KQ2LQ10O1Q2MQ2NQ2NQ2OQ2WQ2XQ2NO1Q2YQ2LQ10O1Q2MQ2NQ2NQ2OQ2PQ2LQ10O1Q2MQ2NQ2NQ2OQ2QQ10Q2SQ2ZQ2[Q10Q1:O2S2fO4Q2VO7Q2PQ2LQ10O1Q2MQ2NQ2NQ2OQ2QQ10Q2fQ2TQ2UO4Q2VO7O7O8Q2XQ2NO1Q2KQ2LQ10O1Q2MQ2NQ2NQ2OQ2KQ2LQ10O1Q2MQ2NQ2NQ2OQ2^Q2XQ2NO1Q2PQ2LQ10O1Q2MQ2NQ2NQ2OQ2QQ10Q2_Q10Q2bQ2RQ10Q1]O2O3Q2]Q2_Q10Q2`Q10Q2UQ2[Q10Q19Q17O1O2S2gO3Q2fO3O4Q2VO7O8Q2XQ2NO1Q2KQ2LQ10O1Q2MQ2NQ2NQ2OQ2KQ2LQ10O1Q2MQ2NQ2NQ2OQ2WQ2XQ2NO1Q2YQ2LQ10O1Q2MQ2NQ2NQ2OQ2PQ2LQ10O1Q2MQ2NQ2NQ2OQ2QQ10Q2SQ2ZQ2[Q10Q1\O2S2hO4Q2VO7Q2PQ2LQ10O1Q2MQ2NQ2NQ2OQ2QQ10Q2hQ2TQ2UO4Q2VO7O7O8Q2XQ2NO1Q2KQ2LQ10O1Q2MQ2NQ2NQ2OQ2KQ2LQ10O1Q2MQ2NQ2NQ2OQ2^Q2XQ2NO1Q2PQ2LQ10O1Q2MQ2NQ2NQ2OQ2QQ10Q2_Q10Q2bQ2RQ10Q1EO2O3Q2]Q2_Q10Q2`Q10Q2UQ2[Q10Q17O2S2iO3Q2hO3O4Q2VO7O8Q2XQ2NO1Q2YQ2LQ10O1Q2MQ2NQ2NQ2OQ2PQ2LQ10O1Q2MQ2NQ2NQ2OQ2QQ10Q2iQ2]Q2`Q10Q2_Q10Q2aQ2RQ10Q18O2S2jO3Q2jO3O4Q2VO7Q2YQ2LQ10O1Q2MQ2NQ2NQ2OQ2PQ2LQ10O1Q2MQ2NQ2NQ2OQ2QQ10Q2gQ2]Q2`Q10Q2_Q10Q2aQ2RQ10Q1xO2O3Q2jO3O4Q2VO7Q2YQ2LQ10O1Q2MQ2NQ2NQ2OQ2PQ2LQ10O1Q2MQ2NQ2NQ2OQ2QQ10Q2eQ2]Q2`Q10Q2_Q10Q2aQ2RQ10Q1yO2O3Q2jO3O4Q2VO7Q2PQ2LQ10O1Q2MQ2NQ2NQ2OQ2QQ10Q2cQ2]Q2`Q10Q2_Q10Q2aQ2RQ10Q1zO2O3Q2jO3O4Q2VO7O7O7O7O8O8O8O8O8O8O8O8g00OhQ2LQ10O1Q2OO2g00PJf0f2g00Q<g00QVS2kg00R6S2lO2Q1GQ2kg00RVf0f2O2Q2lO3dg00SBQ10Q13f1O3O4i204__ffpB2120i218__varmappB2121i225__witpB2122i234__x1pB0123i244__x2pB0124i254__x3pB0125i264__x4pB0126i274__x5pB0127i284__x6pB0128i294__x7pB0129i2:4__x8pB012:i2;4__x9pB012;Q10Q10Q10Q10Q10Q10Q10Q10Q10Q1NQ11Q12Q13f9O2Q14f9Q1FO2O2pB1000Q1Hg00SapB1000S2mQ1GQ10Q1<Q1OQ1oO2Q1<Q1=Q1Ff6O2f:O2O3pB1000Q1NQ11Q12Q13f:O2Q14f:Q1FO2O2pB1000Q2mQ1GQ10Q1<Q1WQ1fO2Q1<Q1=Q1Ff7O2f;O2O3pB1000Q1NQ11Q12Q13f;O2Q14f;Q1FO2O2pB1000Q2mQ1GQ10Q1<Q1[Q1]O2Q1<Q1=Q1Ff8O2S2nf<O2O3pB1000Q1NQ11Q12Q13f<O2Q14f<Q1FO2O2pB1000Q2mQ1GQ10Q1<Q1^Q1EO2Q1<Q2nf=O2O3pB1000Q11Q1GQ10f8Q1=Q1<f9Q18O2Q18O2O3Q11Q1GQ10f:Q1=Q1<f9Q1xO2Q18O2O3Q11Q1GQ10f;Q1=Q1<f9Q1yO2Q18O2O3Q1GQ10f<Q1=Q1<f9Q1zO2Q18O2O3O2O2O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1123pB1124pB1125pB1126pB1127pB1128pB1129pB112:pB112;f0f5f<fCfJf6f=fDfRfKf:f;fAfBfHfIfOfPOAi2<7__arithpB212<i2=3H20pB012=i2>3H19pB012>f1f0O2n2011000010121000000i2?2r2pB212?i2@2q2pB212@i2A3H18pB212Ai2B3H17pB212Bi2C3H16pB212Ci2D3H15pB212Di2E3H14pB212Ei2F2r1pB212Fi2G2q1pB212Gi2H3H13pB212Hi2I3H12pB212Ii2J3H11pB212Ji2K3H10pB212Ki2L2H9pB212Li2M2r0pB212Mi2N2q0pB212Ni2O2H8pB212Oi2P2H7pB212Pi2Q2H6pB212Qi2R2H5pB212Ri2S2H4pB212Si2T1rpB212Ti2U1qpB212Ui2V2H3pB212Vi2W2H2pB212Wi2X2H1pB212Xi2Y2H0pB212Yi2Z1HpB212Zi2[2HhpB012[i2\1hpB012\o").
Qed.

  Lemma land_2_eq : forall n, Z.land n 2 = n mod 4 - n mod 2.
  Proof.
    intros n.
    assert (H3 : Z.land n 3 = n mod 4) by (change 3 with (Z.ones 2); rewrite Z.land_ones by lia; reflexivity).
    assert (H1 : Z.land n 1 = n mod 2) by (change 1 with (Z.ones 1); rewrite Z.land_ones by lia; reflexivity).
    assert (D : Z.land (Z.land n 2) (Z.land n 1) = 0).
    { apply Z.bits_inj'. intros k Hk. rewrite !Z.land_spec, Z.bits_0.
      destruct (Z.eq_dec k 0) as [->|K0]; [cbn; rewrite Bool.andb_false_r; reflexivity|].
      destruct (Z.eq_dec k 1) as [->|K1]; [cbn; rewrite !Bool.andb_false_r; reflexivity|].
      replace (Z.testbit 2 k) with false; [rewrite Bool.andb_false_r; reflexivity|].
      symmetry. change 2 with (2 ^ 1). apply Z.pow2_bits_false. lia. }
    assert (E : Z.land n 3 = Z.land n 2 + Z.land n 1).
    { change 3 with (Z.lor 2 1). rewrite Z.land_lor_distr_r. rewrite (lor_lxor_disj _ _ D). symmetry. apply Z.add_nocarry_lxor. exact D. }
    lia.
  Qed.
End ArmCL6.
