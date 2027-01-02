(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_tr_fbpure.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 2 of its 92 lines of code are new or changed and 13 lines of the source are left out. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees SendModel ScanModel TreeModel FlushBlockModel RefSendTree3 RefSendTree4.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Z_tr_fbpure () := "C5ARocqVerifyHarness?AgentSubmission1Z6ZIface3arrC47Corelib4Init5Logic8eq_ind_rK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z2leC5ARocqVerifyHarness?AgentSubmission1Z9SendModel4BINVC5ARocqVerifyHarness?AgentSubmission1Z9SendModel<send_tree_okC5ARocqVerifyHarness?AgentSubmission1Z5Trees>send_tree_loopK47Corelib4Init9Datatypes3nat02C56Stdlib6ZArith6BinInt1Z3lebC56Stdlib6ZArith6BinInt1Z3addC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState3LenC56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z3eqbC47Corelib4Init9Datatypes4andbC5ARocqVerifyHarness?AgentSubmission1Z5Trees;tree_countsC5ARocqVerifyHarness?AgentSubmission1Z9SendModel8st_callsC5ARocqVerifyHarness?AgentSubmission1Z9SendModel7sbs_runC5ARocqVerifyHarness?AgentSubmission1Z9SendModel6sbs_okI47Corelib4Init5Logic3and00I47Corelib4Init9Datatypes4prod00K47Corelib4Init5Logic2eq01I47Corelib4Init5Logic2eq00K47Corelib4Init9Datatypes4prod01C5ARocqVerifyHarness?AgentSubmission1Z9ScanModelAtree_counts_rangeK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list01K47Corelib4Init9Datatypes4list02I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula06K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula08C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC5ARocqVerifyHarness?AgentSubmission1Z9SendModel8sbs_BINVC5ARocqVerifyHarness?AgentSubmission1Z9SendModel;send_loop_SC47Corelib4Init9Datatypes7nat_indI47Corelib4Init5Logic2or00K46Stdlib9micromega5Tauto8GFormula04K47Corelib7Numbers7BinNums1Z01I47Corelib7Numbers7BinNums1Z00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I47Corelib4Init9Datatypes3nat00I5ARocqVerifyHarness?AgentSubmission1Z<DeflateState=deflate_state00I5ARocqVerifyHarness?AgentSubmission1Z<DeflateState7tree_id00K47Corelib7Numbers7BinNums8positive03K47Corelib4Init9Datatypes3nat01I47Corelib4Init9Datatypes4bool00I47Corelib4Init5Logic4True00I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4bool01C5ARocqVerifyHarness?AgentSubmission1Z<RefSendTree4>send_tree_safeK46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr04C56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z6to_natK46Stdlib9micromega6VarMap1t01c5ARocqVerifyHarness?AgentSubmission1U;Z_tr_fbpure>send_loop_BINVC5ARocqVerifyHarness?AgentSubmission1Z5Trees9send_treeC47Corelib4Init9Datatypes3fstC47Corelib4Init9Datatypes3sndC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z7testbitC47Corelib4Init9Datatypes4negbC56Stdlib6ZArith6BinInt1Z3b2zC56Stdlib6ZArith6BinInt1Z8bit0_modC47Corelib4Init5Logic6eq_indC56Stdlib6ZArith6BinInt1Z4onesC56Stdlib6ZArith6BinInt1Z4landC56Stdlib6ZArith6BinInt1Z9land_onesK47Corelib4Init9Datatypes4bool02I47Corelib4Init5Logic2ex00C56Stdlib6ZArith6BinInt1Z6of_natI47Corelib4Init9Datatypes6option00K47Corelib4Init9Datatypes6option01C47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses7rew_iffK46Stdlib9micromega6VarMap1t03C56Stdlib6ZArith6BinInt1Z6shiftrC5ARocqVerifyHarness?AgentSubmission1Z5Trees<detect_loop1C56Stdlib6ZArith6BinInt1Z6eq_decC47Corelib4Init5Logic3notI47Corelib4Init6Specif7sumbool00C56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z7eqb_neqC47Corelib4Init5Logic5proj2C56Stdlib6ZArith6BinInt1Z;shiftr_specK47Corelib4Init5Logic3and01K47Corelib4Init5Logic2ex01C46Stdlib4Bool4Bool?negb_involutivec5ARocqVerifyHarness?AgentSubmission1U;Z_tr_fbpure=land1_testbitC56Stdlib6ZArith6BinInt1Z6leb_leC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState4FreqC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses5mkrelK46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula07K5ARocqVerifyHarness?AgentSubmission1Z<DeflateState7tree_id01C56Stdlib6ZArith4Znat5Nat2Z8inj_succC5ARocqVerifyHarness?AgentSubmission1Z6ZIface8Z_BINARYI47Corelib4Init5Logic5False00C56Stdlib6ZArith6BinInt1Z8leb_specC56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init9Datatypes8BoolSpec00C5ARocqVerifyHarness?AgentSubmission1Z5Trees<detect_loop2C56Stdlib6ZArith6BinInt1Z6ltb_ltC5ARocqVerifyHarness?AgentSubmission1Z6ZIface6Z_TEXTK46Stdlib9micromega=RingMicromega3Op205C5ARocqVerifyHarness?AgentSubmission1Z<DeflateState8LITERALSC56Stdlib6ZArith6BinInt1Z8ltb_specC47Corelib4Init9Datatypes3orbC46Stdlib9micromega;ZifyClasses;rew_iff_revc5ARocqVerifyHarness?AgentSubmission1U;Z_tr_fbpure8dl1_someC5ARocqVerifyHarness?AgentSubmission1Z5Trees@detect_data_typec5ARocqVerifyHarness?AgentSubmission1U;Z_tr_fbpure7DD_MASKc5ARocqVerifyHarness?AgentSubmission1U;Z_tr_fbpure8dl1_noneC46Stdlib4Bool4Bool:orb_true_r".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma send_loop_BINV : forall f P s t mc n p q c mx mn, 1 <= mn -> BINV P s ->
  send_tree_ok P f s t mc n p q c mx mn -> BINV P (send_tree_loop f s t mc n p q c mx mn).
Proof.
  induction f as [|f IH]; intros P s t mc n p q c mx mn Hmn BI OK; [exact BI|].
  rewrite send_loop_S by exact Hmn. cbn [send_tree_ok] in OK. cbv zeta in OK.
  destruct (n <=? mc); [|exact BI]. cbv zeta.
  destruct ((c + 1 <? mx) && (q =? Len s t (n + 1))); [apply IH; assumption|].
  destruct (tree_counts q (Len s t (n + 1))) as [mx' mn'] eqn:E.
  pose proof (tree_counts_range _ _ _ _ E) as [_ Hmn']. destruct OK as [OK1 OK2].
  apply IH; [lia| apply sbs_BINV; assumption| exact OK2].
Qed.

Lemma send_tree_BINV : forall P s t mc, BINV P s -> send_tree_safe P s t mc -> BINV P (send_tree s t mc).
Proof.
  intros P s t mc BI SAFE. unfold send_tree_safe, RefSendTree4.OK, RefSendTree3.cnts0 in SAFE. unfold send_tree.
  replace (mc + 1 - 0) with (mc + 1) in SAFE by lia.
  destruct (Len s t 0 =? 0); cbn [fst snd] in SAFE; apply send_loop_BINV; try assumption; lia.
Qed.

Lemma land1_testbit : forall m, (Z.land m 1 =? 0) = negb (Z.testbit m 0).
Proof.
  intros m. change 1 with (Z.ones 1). rewrite Z.land_ones by lia. change (2 ^ 1) with 2. rewrite <- Z.bit0_mod.
  destruct (Z.testbit m 0); reflexivity.
Qed.

Lemma dl1_some : forall f s n mask,
  (exists k, n <= k <= 31 /\ Z.testbit mask (k - n) = true /\ Freq s TL k <> 0) -> 32 - n <= Z.of_nat f ->
  detect_loop1 f s n mask = Some Z_BINARY.
Proof.
  induction f as [|f IH]; intros s n mask (k & Hk & Hb & Hf) Hfu; [lia|].
  cbn [detect_loop1]. rewrite (proj2 (Z.leb_le n 31)) by lia. rewrite land1_testbit, Bool.negb_involutive.
  destruct (Z.eq_dec k n) as [->|NE].
  - replace (n - n) with 0 in Hb by lia. rewrite Hb, (proj2 (Z.eqb_neq _ _) Hf). reflexivity.
  - destruct (Z.testbit mask 0 && negb (Freq s TL n =? 0)); [reflexivity|].
    apply IH; [|lia]. exists k. split; [lia|]. split; [|exact Hf].
    rewrite Z.shiftr_spec by lia. replace (k - (n + 1) + 1) with (k - n) by lia. exact Hb.
Qed.

Lemma dl1_none : forall f s n mask, 0 <= n ->
  (forall k, n <= k <= 31 -> Z.testbit mask (k - n) = true -> Freq s TL k = 0) ->
  detect_loop1 f s n mask = None.
Proof.
  induction f as [|f IH]; intros s n mask Hn H; [reflexivity|].
  cbn [detect_loop1]. destruct (Z.leb_spec n 31) as [Hle|Hgt]; [|reflexivity].
  rewrite land1_testbit, Bool.negb_involutive.
  destruct (Z.testbit mask 0) eqn:Eb.
  - rewrite (H n ltac:(lia)) by (replace (n - n) with 0 by lia; exact Eb). cbn [Z.eqb negb andb].
    apply IH; [lia|]. intros k Hk Hbk. apply H; [lia|]. rewrite Z.shiftr_spec in Hbk by lia. replace (k - (n + 1) + 1) with (k - n) in Hbk by lia. exact Hbk.
  - cbn [andb]. apply IH; [lia|]. intros k Hk Hbk. apply H; [lia|]. rewrite Z.shiftr_spec in Hbk by lia. replace (k - (n + 1) + 1) with (k - n) in Hbk by lia. exact Hbk.
Qed.

Lemma dl2_some : forall f s n, (exists k, n <= k < 256 /\ Freq s TL k <> 0) -> 256 - n <= Z.of_nat f -> detect_loop2 f s n = Some Z_TEXT.
Proof.
  induction f as [|f IH]; intros s n (k & Hk & Hf) Hfu; [lia|].
  cbn [detect_loop2]. unfold LITERALS. rewrite (proj2 (Z.ltb_lt n 256)) by lia.
  destruct (Z.eq_dec k n) as [->|NE].
  - rewrite (proj2 (Z.eqb_neq _ _) Hf). reflexivity.
  - destruct (negb (Freq s TL n =? 0)); [reflexivity|]. apply IH; [|lia]. exists k. split; [lia| exact Hf].
Qed.

Lemma dl2_none : forall f s n, (forall k, n <= k < 256 -> Freq s TL k = 0) -> detect_loop2 f s n = None.
Proof.
  induction f as [|f IH]; intros s n H; [reflexivity|].
  cbn [detect_loop2]. unfold LITERALS. destruct (Z.ltb_spec n 256) as [Hlt|Hge]; [|reflexivity].
  rewrite (H n ltac:(lia)). cbn [Z.eqb negb]. apply IH. intros k Hk. apply H. lia.
Qed.

Definition DD_MASK : Z := 4093624447.
Lemma ddt_binary : forall s k, 0 <= k <= 31 -> Z.testbit DD_MASK k = true -> Freq s TL k <> 0 -> detect_data_type s = Z_BINARY.
Proof.
  intros s k Hk Hb Hf. unfold detect_data_type. fold DD_MASK.
  rewrite (dl1_some 32 s 0 DD_MASK); [reflexivity| |cbn; lia]. exists k. replace (k - 0) with k by lia. auto.
Qed.
Lemma ddt_text1 : forall s, (forall k, 0 <= k <= 31 -> Z.testbit DD_MASK k = true -> Freq s TL k = 0) ->
  (Freq s TL 9 <> 0 \/ Freq s TL 10 <> 0 \/ Freq s TL 13 <> 0) -> detect_data_type s = Z_TEXT.
Proof.
  intros s H0 H1. unfold detect_data_type. fold DD_MASK.
  assert (E1 : detect_loop1 32 s 0 DD_MASK = None).
  { apply dl1_none; [lia|]. intros k Hk Hb. apply H0; [lia|]. replace (k - 0) with k in Hb by lia. exact Hb. }
  rewrite E1.
  destruct H1 as [H1|[H1|H1]]; rewrite (proj2 (Z.eqb_neq _ _) H1); cbn [negb orb]; rewrite ?Bool.orb_true_r; reflexivity.
Qed.
Lemma ddt_rest : forall s, (forall k, 0 <= k <= 31 -> Z.testbit DD_MASK k = true -> Freq s TL k = 0) ->
  Freq s TL 9 = 0 -> Freq s TL 10 = 0 -> Freq s TL 13 = 0 ->
  detect_data_type s = match detect_loop2 224%nat s 32 with Some r => r | None => Z_BINARY end.
Proof.
  intros s H0 H9 H10 H13. unfold detect_data_type. fold DD_MASK.
  assert (E1 : detect_loop1 32 s 0 DD_MASK = None).
  { apply dl1_none; [lia|]. intros k Hk Hb. apply H0; [lia|]. replace (k - 0) with k in Hb by lia. exact Hb. }
  rewrite E1.
  rewrite H9, H10, H13. reflexivity.
Qed.
