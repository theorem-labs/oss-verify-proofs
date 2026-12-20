(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefInflateSafeTY.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 2 of its 1326 lines of code are new or changed and 1 line of the source is left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)


From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Inflate.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.InflateArms.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Inflate.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ModelRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateSafeD.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateSafeH.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefInflateSafeTY () := "I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees5ItCtx00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees4ItSt00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z@RefInflateSafeTY4ty32C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees5t_tblC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z@RefInflateSafeTY4ty16C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees6t_workI47Corelib4Init9Datatypes4bool00I47Corelib4Init9Datatypes4prod00I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_getC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees5t_symK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees8it_matchC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees4x_tyK47Corelib4Init9Datatypes4prod01K47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z3lebC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface5wrap8C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees8it_extraC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees7it_baseK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive01I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees6ItStep00C47Corelib4Init9Datatypes4andbC56Stdlib6ZArith6BinInt1Z3eqbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface6wrap16C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees7t_countC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees5t_lenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees5x_maxK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees6ItStep02K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees4ItSt01C47Corelib4Init9Datatypes4negbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees<it_incr_backC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees6t_huffC56Stdlib6ZArith6BinInt1Z4landC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface6wrap32C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees6x_lensC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees:x_lens_ofsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees6t_nextC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees6t_currC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees6t_dropC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees5t_lowC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees6t_usedC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface5shl32C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_setC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees7it_fillC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState9code_packC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees6x_rootC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees6x_maskC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees=it_not_enoughC56Stdlib6ZArith6BinInt1Z6shiftlC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees@it_subtable_currK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees6ItStep03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees5t_minK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees6ItStep01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees7x_tableI47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z@RefInflateSafeTY:it_fill_tyC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z@RefInflateSafeTY<code_pack_tyK47Corelib4Init5Logic3and01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z@RefInflateSafeTY8ty32_setC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees7it_step".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Strategy 100 [inflate_fast inflate_table it_step it_loop it_fill it_sort NEEDBITS_k DECODE_k codelens_while lenlens_while1 lenlens_while2].





Lemma iterZ_ind2 : forall {A B} (P : A -> Prop) (Q : B -> Prop) (step : A -> A + B) (dflt : A -> B),
  (forall a, P a -> match step a with inl a' => P a' | inr b => Q b end) ->
  (forall a, P a -> Q (dflt a)) ->
  forall n a, P a -> Q (iterZ n step dflt a).
Proof.
  intros A B P Q step dflt Hs Hd n a Ha. rewrite iterZ_nat.
  revert a Ha. generalize (Z.to_nat n) as k. induction k as [|k IH]; intros a Ha; cbn [iterK_nat].
  - exact (Hd a Ha).
  - pose proof (Hs a Ha) as H. destruct (step a) as [a'|b]; [exact (IH a' H) | exact H].
Qed.

Lemma loopZ_ind : forall {A} (P : A -> Prop) (step : A -> bool * A),
  (forall a, P a -> P (snd (step a))) ->
  forall n a, P a -> P (loopZ n step a).
Proof.
  intros A P step Hs n a Ha. unfold loopZ.
  apply (iterZ_ind2 P P); [|intros a0 H0; exact H0|exact Ha].
  intros a0 H0. pose proof (Hs a0 H0) as H1. destruct (step a0) as [c a1]. cbn [snd] in H1. destruct c; exact H1.
Qed.

Lemma forZ_ind : forall {A} (P : A -> Prop) lo hi (body : Z -> A -> A),
  (forall i a, P a -> P (body i a)) -> forall a, P a -> P (forZ lo hi body a).
Proof.
  intros A P lo hi body Hb a Ha. unfold forZ.
  apply (loopZ_ind (fun ia : Z * A => P (snd ia))); [|cbn [snd]; exact Ha].
  intros [i x] Hx. cbn [snd] in Hx. destruct (i <? hi); cbn [snd]; [apply Hb; exact Hx | exact Hx].
Qed.





Definition ty16 (a : arr) : Prop := forall i, 0 <= arr_get a i < 2 ^ 16.
Definition ty32 (a : arr) : Prop := forall i, 0 <= arr_get a i < 2 ^ 32.

Lemma ty16_set : forall a i v, ty16 a -> 0 <= v < 2 ^ 16 -> ty16 (arr_set a i v).
Proof. intros a i v H Hv j. rewrite arr_get_set. destruct (_ && _); [exact Hv | apply H]. Qed.
Lemma ty32_set : forall a i v, ty32 a -> 0 <= v < 2 ^ 32 -> ty32 (arr_set a i v).
Proof. intros a i v H Hv j. rewrite arr_get_set. destruct (_ && _); [exact Hv | apply H]. Qed.
Lemma wrap16_ty : forall z, 0 <= wrap16 z < 2 ^ 16.
Proof. intros z. pose proof (wrap16_range z). change (2 ^ 16) with 65536 in *. lia. Qed.
Lemma code_pack_ty : forall op bits val, 0 <= code_pack op bits val < 2 ^ 32.
Proof.
  intros op bits val. unfold code_pack.
  pose proof (wrap8_range op). pose proof (wrap8_range bits). pose proof (wrap16_range val).
  change (2 ^ 8) with 256 in *. change (2 ^ 16) with 65536 in *. change (2 ^ 32) with 4294967296. lia.
Qed.
Lemma ty16_init : forall g base n, ty16 (iarr_u16_of g base n).
Proof.
  intros g base n i. unfold iarr_u16_of. rewrite arr_get_init. unfold init_u16.
  pose proof (wrap8_range (g (base + 2 * i))). pose proof (wrap8_range (g (base + 2 * i + 1))).
  change (2 ^ 8) with 256 in *. change (2 ^ 16) with 65536. lia.
Qed.
Lemma ty32_init : forall g base n, ty32 (iarr_u32_of g base n).
Proof.
  intros g base n i. unfold iarr_u32_of. rewrite arr_get_init. unfold init_u32, init_u16.
  pose proof (wrap8_range (g (base + 2 * (2 * i)))). pose proof (wrap8_range (g (base + 2 * (2 * i) + 1))).
  pose proof (wrap8_range (g (base + 2 * (2 * i + 1)))). pose proof (wrap8_range (g (base + 2 * (2 * i + 1) + 1))).
  change (2 ^ 8) with 256 in *. change (2 ^ 32) with 4294967296. lia.
Qed.





Lemma it_fill_ty : forall here incr huff drop next fill tbl,
  0 <= here < 2 ^ 32 -> ty32 tbl -> ty32 (it_fill here incr huff drop next fill tbl).
Proof.
  intros here incr huff drop next fill tbl Hh Ht. unfold it_fill.
  apply (loopZ_ind (fun ft : Z * arr => ty32 (snd ft))); [|cbn [snd]; exact Ht].
  intros [fl tb] H. cbn [snd] in H. cbv zeta. destruct (negb _); cbn [snd]; apply ty32_set; assumption.
Qed.

Lemma it_step_ty : forall x st, ty32 (t_tbl st) -> ty16 (t_work st) ->
  match it_step x st with
  | ItCont st' | ItBreak st' | ItFail st' => ty32 (t_tbl st') /\ ty16 (t_work st')
  end.
Proof.
  ltac2:(KReplay.run1 (kr_t_RefInflateSafeTY ()) [] "p%1p%2p%3p'2g0000g001Hg002_S10g004<S11f0O1O1S12g005RS13g006oS14f1O1O1g008FS15g008fS16g009FS17Q17O2S18g009dS19g00:AS1:g00:^S1;Q17Q14f2O1g00<4S1<f2O1O3S1=g00=JS1>g00=hS1?O1O2g00>Mg00?fS1@f3O1O1S1AO2g00A;S1BQ17Q17g00A[S1CQ1=O4Q15Q18g00B9Q1AQ1=O2Q1BQ17Q17g00BVS1Dg00CjQ1@f3O1Q14f2O1g00ECS1EQ1=Q1AO2S1FO3O1g00E`Q1@f3O1Q14f2O1Q1FO3O4Q1BQ17Q17Q1>g00G8S1GQ1GQ1GQ1GQ1Gg00G]Q1?O1O1O1O1O1O1O1Q1CO4n0100000020000n0100000020001Q18Q16Q17Q17g00HBS1Hp-0Q16Q17Q17Q1Hf0Q15Q1Hg00I[S1Ig00J9S1Jg00JVS1KQ1EQ1;Q17g00KkS1Lf6O1g00MCS1Mf6O1O3Q1>Q1?O1O2O1S1NQ1CO2S1OQ1JQ1Mf6O1g00NYS1Pf7O1O2S1QO2g00OoS1Rg00QHS1SQ15Q17g00R_S1TQ1Jg00S=S1Ug00TZS1Vf6O1Q1Mf6O1O2S1WQ1CO2O1Q1:g00V1S1XQ1Vf6O1Q1EQ1WQ1>Q1?O1O2O2Q1WO2Q1Cn0100000020000S1Yg00VOS1ZQ1:Q1<f6O1Q1>Q1?O1O2O1S1[Q15Q17Q1IQ1OQ1TQ1QO1O2Q1;Q17g00WdS1\f7O1Q1:g00Y;S1]f7O1Q1;Q17Q14f6O1Q1[O3O2O3Q1Mf6O1n0100000020000S1^g00ZVS1_f6O1g00[mS1`f6O1g00]DS1af6O1g00^[S1bf6O1g00`1S1cf6O1g00aHS1dQ1>Q1?O1Q1`f6O1O2S1eg00b\S1fQ17Q1Lf6O1Q1Mf6O1Q1NO4S1gg00d2S1hg00eJS1if1Q1DQ1EQ1Mf6O1Q1af6O1O2S1jO1f0O3Q1dQ1>Q1?O1Q1jO2Q1Vf6O1Q1af6O1Q1_f6O1Q1eQ11f6O1O7S1kQ14f6O1O<S1lO1Q15Q1HQ1IQ19g00fhS1mf7O1Q1^O2Q1TQ1JQ1XQ1Yg00h?S1nf7O1O2S1oQ1bQ1lO1S1pO2O1O2Q15Q1Hg00iVS1qQ1@f7O1Q1ZQ1:Q1cQ1lO1g00k4S1rQ1>Q1?O1g00kTS1sQ1gQ1^Q15Q17Q1JQ1aQ1lO1S1tQ1CO2Q1mf7O1Q1tn0100000020001S1uQ1Pf7O1O4S1vO2O2O1S1wO2g00m5S1xQ1SQ1YQ1[Q1^Q1:Q1_Q1lO1g00nNS1yQ1lO1S1zO2S1{Q1vQ1uQ1pQ1wQ1zQ1gQ1kQ14Q1lO1O<S1|O1g00odS1}Q1SQ1YQ1[Q1^Q1{Q1vQ1uQ1oQ1wQ1yQ1|O1Q1gQ1fQ17Q1kQ1:g011=S1~f7O1Q1oO2Q1iQ1vQ1mf7O1Q1EQ1{Q1~f7O1O2O3O4Q14Q1|O1O<O1n0100000020101Q1}Q1lO1n0100000020101i203brkn0112000020101i211xi227here_opi238here_valn2001121000121122123g012US20Q12Q13Q14f0O1O1O2S21Q21Q21i243st'n011210003101241012410124f0Q17Q17g0130Q1if1Q1DQ1EQ1Mf7O1Q1af7O1O2S22O1S23f0O3S24Q1dQ1>Q1?O1Q22O2S25Q1Vf7O1Q1af7O1Q1_f7O1Q1dQ1>Q1?O1Q1`f7O1O2S26Q11f7O1g014SS27f1Q23f0O3f6O9Q10Q1hQ24Q25Q1Vf7O1Q1af7O1Q1_f7O1Q26Q11f7O1O7S28O1Q1IQ1JQ1KQ1EQ1;Q17Q1Lf8O1Q1Mf8O1O3Q1>Q1?O1O2O1Q1CO2Q1JQ1Mf8O1Q1Pf9O1O2O2Q15Q15Q1Hp-0Q15Q1Hf0Q1RQ1SQ15Q17Q1TQ1JQ1UQ1Vf:O1Q1Mf:O1O2S29Q1CO2O1Q1:Q1XQ1Vf:O1Q1EQ29Q1>Q1?O1O2O2Q29O2Q1Cn0100000020000S2:Q1ZQ1:Q1<f:O1Q1>Q1?O1O2O1S2;Q15Q17Q1IQ1JQ1KQ1EQ1;Q17Q1Lf:O1Q1Mf:O1O3Q1>Q1?O1O2O1S2<Q1CO2Q1TQ1JQ1Mf:O1Q1Pf;O1O2O1O2Q1;Q17Q1\f;O1Q1:Q1]f;O1Q1;Q17Q14f:O1Q2;O3O2O3Q1Mf:O1n0100000020000S2=Q1_f:O1Q1`f:O1Q1af:O1Q1bf:O1Q1cf:O1Q1dQ1>Q1?O1Q1`f:O1O2S2>Q1fQ17Q1Lf:O1Q1Mf:O1Q2<O4S2?Q1hQ1if4Q1DQ1EQ1Mf:O1Q1af:O1O2S2@O1f3O3Q1dQ1>Q1?O1Q2@O2Q1Vf:O1Q1af:O1Q1_f:O1Q2>Q11f:O1O7S2AQ14f:O1O<S2BO1Q15Q1HQ1IQ19Q1mf;O1Q2=O2Q1TQ1JQ1XQ2:Q1nf;O1O2S2CQ1bQ2BO1S2DO2O1O2Q15Q1HQ1qQ1@f;O1Q1ZQ1:Q1cQ2BO1Q1rQ1>Q1?O1Q1sQ2?Q2=Q15Q17Q1JQ1aQ2BO1S2EQ1CO2Q1mf;O1Q2En0100000020001S2FQ1Pf;O1O4S2GO2O2O1S2HO2S2IQ1xQ1SQ2:Q2;Q2=Q1:Q1_Q2BO1Q1yQ2BO1S2JO2S2KQ2GQ2FQ2DQ2HQ2JQ2?Q2AQ14Q2BO1S2LO<S2MO1Q1}Q1SQ2:Q2;Q2=Q2KQ2GQ2FQ2CQ2HQ1yQ2MO1Q2?Q1fQ17Q2AQ1:Q1~f;O1Q2CO2Q1iQ2GQ1mf;O1Q1EQ2KQ1~f;O1O2O3O4Q14Q2MO1O<O1n0100000020101Q1}Q2BO1n0100000020101n0112000020101Q21Q21Q21n011210003101241012410124f0g0168S2NQ10Q1hQ1if3Q1DQ1EQ1Mf9O1Q1af9O1O2S2OO1f2O3Q1dQ1>Q1?O1Q2OO2Q1Vf9O1Q1af9O1Q1_f9O1Q1dQ1>Q1?O1Q1`f9O1O2S2PQ11f9O1O7S2QO1Q13Q14f9O1O1f1f7O4Q20Q10Q11Q1SQ15Q17Q1TQ1JQ1UQ1Vf9O1Q1Mf9O1O2S2RQ1CO2O1Q1:Q1XQ1Vf9O1Q1EQ2RQ1>Q1?O1O2O2Q2RO2Q1Cn0100000020000S2SQ1ZQ1:Q1<f9O1Q1>Q1?O1O2O1S2TQ15Q17Q1IQ1JQ1KQ1EQ1;Q17Q1Lf9O1Q1Mf9O1O3Q1>Q1?O1O2O1S2UQ1CO2Q1TQ1JQ1Mf9O1Q1Pf:O1O2O1O2Q1;Q17Q1\f:O1Q1:Q1]f:O1Q1;Q17Q14f9O1Q2TO3O2O3Q1Mf9O1n0100000020000S2VQ1_f9O1Q1`f9O1Q1af9O1Q1bf9O1Q1cf9O1Q2PQ1fQ17Q1Lf9O1Q1Mf9O1Q2UO4Q2QQ14f9O1O<S2WO1O1Q13Q14Q2WO1O1O2eQ1IQ19Q1mf:O1Q2VO2Q1TQ1JQ1XQ2SQ1nf:O1O2Q1bQ2WO1O2O1O2Q15Q15Q1Hp-0Q15Q1Hf0Q15Q1HQ1qQ1@f<O1Q1ZQ1:Q1cQ1SQ15Q17Q1TQ1JQ1UQ1Vf;O1Q1Mf;O1O2S2XQ1CO2O1Q1:Q1XQ1Vf;O1Q1EQ2XQ1>Q1?O1O2O2Q2XO2Q1Cn0100000020000S2YQ1ZQ1:Q1<f;O1Q1>Q1?O1O2O1S2ZQ15Q17Q1IQ1JQ1KQ1EQ1;Q17Q1Lf;O1Q1Mf;O1O3Q1>Q1?O1O2O1S2[Q1CO2Q1TQ1JQ1Mf;O1Q1Pf<O1O2O1O2Q1;Q17Q1\f<O1Q1:Q1]f<O1Q1;Q17Q14f;O1Q2ZO3O2O3Q1Mf;O1n0100000020000S2\Q1_f;O1Q1`f;O1Q1af;O1Q1bf;O1Q1cf;O1Q1dQ1>Q1?O1Q1`f;O1O2S2]Q1fQ17Q1Lf;O1Q1Mf;O1Q2[O4S2^Q1hQ1if5Q1DQ1EQ1Mf;O1Q1af;O1O2S2_O1f4O3Q1dQ1>Q1?O1Q2_O2Q1Vf;O1Q1af;O1Q1_f;O1Q2]Q11f;O1O7S2`Q14f;O1O<S2aO1Q1rQ1>Q1?O1Q1sQ2^Q2\Q15Q17Q1JQ1aQ2aO1S2bQ1CO2Q1mf<O1Q2bn0100000020001S2cQ1Pf<O1O4S2dO2O2O1S2eO2Q1xQ1SQ2YQ2ZQ2\Q1:Q1_Q2aO1Q1yQ2aO1S2fO2S2gQ2dQ2cQ1bQ2aO1Q2eQ2fQ2^Q2`Q14Q2aO1O<S2hO1Q1}Q1SQ2YQ2ZQ2\Q2gQ2dQ2cQ1XQ2YQ1nf<O1O2S2iQ2eQ1yQ2hO1Q2^Q1fQ17Q2`Q1:Q1~f<O1Q2iO2S2jQ1iQ2dQ1mf<O1Q1EQ2gQ1~f<O1O2S2kO3S2lO4S2mQ14Q2hO1S2nO<S2oO1n0100000020101Q1}Q2aO1n0100000020101Q21Q21Q21n011210003101241012410124f0Q2IQ15Q15Q1Hp-0Q15Q1Hf0Q1xQ1SQ15Q17Q1TQ1JQ1UQ1Vf<O1Q1Mf<O1O2S2pQ1CO2O1Q1:Q1XQ1Vf<O1Q1EQ2pQ1>Q1?O1O2O2Q2pO2Q1Cn0100000020000S2qQ1ZQ1:Q1<f<O1Q1>Q1?O1O2O1S2rQ15Q17Q1IQ1JQ1KQ1EQ1;Q17Q1Lf<O1Q1Mf<O1O3Q1>Q1?O1O2O1S2sQ1CO2Q1TQ1JQ1Mf<O1Q1Pf=O1O2O1O2Q1;Q17Q1\f=O1Q1:Q1]f=O1Q1;Q17Q14f<O1Q2rO3O2O3Q1Mf<O1n0100000020000S2tQ1:Q1_Q1SQ2qQ2rQ2tQ1_f<O1Q1`f<O1Q1af<O1Q1bf<O1Q1cf<O1Q1dQ1>Q1?O1Q1`f<O1O2S2uQ1fQ17Q1Lf<O1Q1Mf<O1Q2sO4S2vQ1hQ1if6Q1DQ1EQ1Mf<O1Q1af<O1O2S2wO1f5O3Q1dQ1>Q1?O1Q2wO2Q1Vf<O1Q1af<O1Q1_f<O1Q2uQ11f<O1O7S2xQ14f<O1O<S2yO1Q1yQ2yO1S2zO2S2{Q1sQ2vQ2tQ15Q17Q1JQ1aQ2yO1S2|Q1CO2Q1mf=O1Q2|n0100000020001S2}Q1Pf=O1O4S2~Q2}Q1bQ2yO1Q1ZQ1:Q1cQ2yO1Q1rQ1>Q1?O1Q2~O2O2O1S30Q2zQ2vQ2xQ14Q2yO1O<S31O1Q1}Q1SQ2qQ2rQ2tQ2{Q2~Q2}Q1XQ2qQ1nf=O1O2S32Q30Q1yQ31O1Q2vQ1fQ17Q2xQ1:Q1~f=O1Q32O2Q1iQ2~Q1mf=O1Q1EQ2{Q1~f=O1O2O3O4Q14Q31O1O<O1n0100000020101Q21Q21Q21n011210003101241012410124f0Q2NQ10Q2`O1Q13Q14f;O1O1S33f3f9O4Q20Q10Q11Q2hO1O1Q13Q2nO1O2eQ2NQ10Q2mO1Q33g016SQ2`Q2jQ2lf3Q27Q2dQ1mf<O1Q2kO3O5f9O4Q20Q10Q11Q2oO1O1Q13Q14Q2oO1O1O2ei251bn0112501020101pB2125Q2NQ10Q2AO1Q13Q14f:O1O1f2f8O4Q20Q10Q11Q2BO1O1Q13Q2LO1O2en0112501020101pB2125n0112501020101pB2125i261FpB2126Q1Hp-0Q15Q1HQ1IQ1JQ1KQ1EQ1;Q17Q1Lf7O1Q1Mf7O1O3Q1>Q1?O1O2O1S34Q1CO2S35Q1JQ1Mf7O1Q1Pf8O1O2S36O2Q1RQ1SQ15Q17Q1TQ1JQ1UQ1Vf7O1Q1Mf7O1O2S37Q1CO2O1Q1:Q1XQ1Vf7O1Q1EQ37Q1>Q1?O1O2O2Q37O2Q1Cn0100000020000S38Q1ZQ1:Q1<f7O1Q1>Q1?O1O2O1S39Q15Q17Q1IQ35Q1TQ36O1O2Q1;Q17Q1\f8O1Q1:Q1]f8O1Q1;Q17Q14f7O1Q39O3O2O3Q1Mf7O1n0100000020000S3:Q1_f7O1Q1`f7O1Q1af7O1Q1bf7O1Q1cf7O1Q26Q1fQ17Q1Lf7O1Q1Mf7O1Q34O4S3;Q28Q14f7O1O<S3<O1Q15Q1HQ1IQ19Q1mf8O1Q3:O2Q1TQ1JQ1XQ38Q1nf8O1O2S3=Q1bQ3<O1S3>O2O1O2Q15Q1HQ1qQ1@f8O1Q1ZQ1:Q1cQ3<O1Q1rQ1>Q1?O1Q1sQ3;Q3:Q15Q17Q1JQ1aQ3<O1S3?Q1CO2Q1mf8O1Q3?n0100000020001S3@Q1Pf8O1O4S3AO2O2O1S3BO2Q1xQ1SQ38Q39Q3:Q1:Q1_Q3<O1Q1yQ3<O1S3CO2S3DQ3AQ3@Q3>Q3BQ3CQ3;Q28Q14Q3<O1O<S3EO1Q1}Q1SQ38Q39Q3:Q3DQ3AQ3@Q3=Q3BQ1yQ3EO1Q3;Q1fQ17Q28Q1:Q1~f8O1Q3=O2Q1iQ3AQ1mf8O1Q1EQ3DQ1~f8O1O2O3O4Q14Q3EO1O<O1n0100000020101Q1}Q3<O1n0100000020101n0112000020101Q21Q21Q21n011210003101241012410124ei274hvalpB0127i283hoppB0128f1f0O2i291pi2:1zn200112901012112:12:i2;1ypB212;Q1Hp-0g0184f3f2O2Q21Q21Q21n011210003101241012410124ei2<2HwpB012<i2=2HtpB012=i2>2stpB012>pB0121o").
Qed.

Lemma it_loop_ty : forall x codes st, ty32 (t_tbl st) -> ty16 (t_work st) ->
  match it_loop x codes st with inl st' | inr st' => ty32 (t_tbl st') /\ ty16 (t_work st') end.
Proof.
  intros x codes st Ht Hw. unfold it_loop.
  apply (iterZ_ind2 (fun st => ty32 (t_tbl st) /\ ty16 (t_work st))
                    (fun r : ItSt + ItSt => match r with inl st' | inr st' => ty32 (t_tbl st') /\ ty16 (t_work st') end));
    [| intros a Ha; exact Ha | split; assumption].
  intros a [Ha1 Ha2]. pose proof (it_step_ty x a Ha1 Ha2) as S. destruct (it_step x a); exact S.
Qed.

Lemma it_sort_ty : forall lens lens_ofs codes offs work, ty16 work -> ty16 (snd (it_sort lens lens_ofs codes (offs, work))).
Proof.
  intros lens lens_ofs codes offs work Hw. unfold it_sort.
  apply (forZ_ind (fun ow : arr * arr => ty16 (snd ow))); [|cbn [snd]; exact Hw].
  intros i [o w] H. cbn [snd] in H. cbv zeta. destruct (negb _); cbn [snd]; [apply ty16_set; [exact H | apply wrap16_ty] | exact H].
Qed.

Theorem inflate_table_typed : forall ty lens lens_ofs codes tbl table bits work,
  ty32 tbl -> ty16 work ->
  let '(ret, tbl', toff, bits', work') := inflate_table ty lens lens_ofs codes tbl table bits work in
  ty32 tbl' /\ ty16 work'.
Proof.
  intros ty lens lens_ofs codes tbl table bits work Ht Hw. unfold inflate_table. cbv zeta.
  destruct (it_find_max _ =? 0).
  { split; [apply ty32_set; [apply ty32_set; [exact Ht|]|]; apply code_pack_ty | exact Hw]. }
  destruct (it_left_check _) as [lft|]; [|split; assumption].
  destruct ((0 <? lft) && _); [split; assumption|].
  lazymatch goal with |- context [it_sort ?l ?o ?n (?f, ?w)] =>
    pose proof (it_sort_ty l o n f w Hw) as SW; destruct (it_sort l o n (f, w)) as [offs' work1] end.
  cbn [snd] in SW.
  destruct (it_not_enough _ _); [split; assumption|].
  lazymatch goal with |- context [it_loop ?x ?n ?st] =>
    pose proof (it_loop_ty x n st ltac:(cbn [t_tbl]; exact Ht) ltac:(cbn [t_work]; exact SW)) as L;
    destruct (it_loop x n st) as [st'|st'] end.
  - destruct L as [L1 L2]. split; [|exact L2]. destruct (negb (t_huff st' =? 0)); [apply ty32_set; [exact L1 | apply code_pack_ty] | exact L1].
  - exact L.
Qed.





Definition ATY (s : inflate_state) : Prop := ty16 (is_lens s) /\ ty16 (is_work s) /\ ty32 (is_codes s).

Definition wof {A} (res : ares A) : iw := match res with ARun _ w => w | ALeave w => w | ARet _ w => w end.
Definition ATYr {A} (res : ares A) : Prop := ATY (w_s (wof res)).

Lemma ATY_same : forall s s', ATY s -> is_lens s' = is_lens s -> is_work s' = is_work s -> is_codes s' = is_codes s -> ATY s'.
Proof. intros s s' H E1 E2 E3. unfold ATY. rewrite E1, E2, E3. exact H. Qed.

Section Rules.
  Context {A B : Type}.
  Lemma ATYr_bind : forall (m : AM A) (f : A -> AM B) w,
    ATYr (m w) -> (forall a w', ATY (w_s w') -> ATYr (f a w')) -> ATYr (abind m f w).
  Proof. intros m f w Hm Hf. unfold abind. unfold ATYr, wof in Hm. destruct (m w) as [a w'|w'|rc w']; [exact (Hf a w' Hm) | exact Hm | exact Hm]. Qed.
  Lemma ATYr_bind_run : forall (m : AM A) (f : A -> AM B) w a w',
    m w = ARun a w' -> ATYr (f a w') -> ATYr (abind m f w).
  Proof. intros m f w a w' E H. unfold abind. rewrite E. exact H. Qed.
End Rules.


Lemma inflate_fast_arrs : forall w,
  is_lens (w_s (inflate_fast w)) = is_lens (w_s w) /\ is_work (w_s (inflate_fast w)) = is_work (w_s w)
  /\ is_codes (w_s (inflate_fast w)) = is_codes (w_s w).
Proof.
  intros [s c r]. unfold inflate_fast. cbn [w_s w_c w_r]. cbv zeta.
  lazymatch goal with |- context [iterZ ?n ?st ?d ?a] => generalize (iterZ n st d a); intros [f mm] end.
  destruct mm as [[md [mg|]]|]; cbn [w_s]; repeat split; reflexivity.
Qed.
Lemma fast_aty : forall w, ATY (w_s w) -> ATYr (amodify (fun w0 => LOAD (inflate_fast (RESTORE w0))) w).
Proof.
  intros w H. unfold ATYr, wof, amodify, LOAD. cbn [w_s wset_r].
  destruct (inflate_fast_arrs (RESTORE w)) as (E1 & E2 & E3).
  apply (ATY_same (w_s (RESTORE w))); [|exact E1|exact E2|exact E3].
  destruct w as [s c r]. unfold RESTORE. cbn [w_s w_c w_r]. cbn [w_s] in H. apply (ATY_same s _ H); reflexivity.
Qed.
Lemma restore_aty : forall w, ATY (w_s w) -> ATYr (amodify RESTORE w).
Proof. intros [s c r] H. unfold ATYr, wof, amodify, RESTORE. cbn [w_s w_c w_r]. cbn [w_s] in H. apply (ATY_same s _ H); reflexivity. Qed.






Ltac aty_arr :=
  first [ assumption
        | match goal with HA : ATY _ |- _ => first [exact (proj1 HA) | exact (proj1 (proj2 HA)) | exact (proj2 (proj2 HA))] end
        | apply ty16_set; [aty_arr | first [apply wrap16_ty | assumption]]
        | apply ty32_set; [aty_arr | first [apply code_pack_ty | assumption]]
        | apply ty16_init | apply ty32_init ].
Ltac aty_state := first [ assumption | unfold ATY; sacc; split; [aty_arr | split; aty_arr] ].


Ltac aty_known := fail.


Ltac aty_step :=
  cbv beta zeta;
  lazymatch goal with
  | |- forall a w, ATY (w_s w) -> _ => intros ? ? ?
  | |- ATYr (ARun _ _) => unfold ATYr, wof; aty_state
  | |- ATYr (ALeave _) => unfold ATYr, wof; aty_state
  | |- ATYr (ARet _ _) => unfold ATYr, wof; aty_state
  | |- ATYr (abind (gs _) _ _) => eapply ATYr_bind_run; [reflexivity|]
  | |- ATYr (abind (gr _) _ _) => eapply ATYr_bind_run; [reflexivity|]
  | |- ATYr (abind (gc _) _ _) => eapply ATYr_bind_run; [reflexivity|]
  | |- ATYr (abind aget _ _) => eapply ATYr_bind_run; [reflexivity|]
  | |- ATYr (abind (BITS _) _ _) => eapply ATYr_bind_run; [reflexivity|]
  | |- ATYr (abind HOLD _ _) => eapply ATYr_bind_run; [reflexivity|]
  | |- ATYr (abind _ _ _) => apply ATYr_bind; [| repeat match goal with HA : ATY _ |- _ => clear HA end]
  | |- ATYr ((if ?b then _ else _) _) => destruct b
  | |- ATYr (if ?b then _ else _) => destruct b
  | |- ATYr ((match inflate_table ?ty ?l ?o ?n ?t ?tb ?b ?wk with _ => _ end) _) =>
      let IT := fresh "IT" in
      pose proof (inflate_table_typed ty l o n t tb b wk ltac:(aty_arr) ltac:(aty_arr)) as IT;
      destruct (inflate_table ty l o n t tb b wk) as [[[[? ?] ?] ?] ?]; destruct IT as [? ?]
  | |- ATYr (match inflate_table ?ty ?l ?o ?n ?t ?tb ?b ?wk with _ => _ end) =>
      let IT := fresh "IT" in
      pose proof (inflate_table_typed ty l o n t tb b wk ltac:(aty_arr) ltac:(aty_arr)) as IT;
      destruct (inflate_table ty l o n t tb b wk) as [[[[? ?] ?] ?] ?]; destruct IT as [? ?]
  | |- ATYr ((match ?x with _ => _ end) _) => destruct x
  | |- ATYr (match ?x with _ => _ end) => destruct x
  | |- ATYr (amodify RESTORE _) => apply restore_aty; aty_state
  | |- ATYr (amodify _ _) => apply fast_aty; aty_state
  | |- ATYr _ =>
      first [ aty_known
            | match goal with K : forall w0, ATY (w_s w0) -> ATYr _ |- _ => apply K; aty_state end
            | match goal with K : forall x w0, ATY (w_s w0) -> ATYr _ |- _ => apply K; aty_state end
            | match goal with K : forall x y w0, ATY (w_s w0) -> ATYr _ |- _ => apply K; aty_state end
            | match goal with K : forall x y z w0, ATY (w_s w0) -> ATYr _ |- _ => apply K; aty_state end
            | progress (cbv beta zeta delta [aret aleave areturn aget agets gs gc gr us uc ur BITS HOLD DROPBITS INITBITS BYTEBITS
                                            set_mode set_msg go_bad set_adler_check CRC2 CRC4 aux set_back add_back set_lens
                                            PULLBYTE crc_input NEEDBITS DECODE1 DECODE2]) ]
  end.
Ltac aty := repeat aty_step.





Lemma NEEDBITS_k_aty : forall k n w, ATY (w_s w) -> ATYr (NEEDBITS_k k n w).
Proof. induction k as [|k IH]; intros n w HA; cbn [NEEDBITS_k]; aty. Qed.
Lemma NEEDBITS_aty : forall n w, ATY (w_s w) -> ATYr (NEEDBITS n w).
Proof. intros n w HA. unfold NEEDBITS. apply NEEDBITS_k_aty. exact HA. Qed.

Lemma DECODE_k_aty : forall k p index need w, ATY (w_s w) -> ATYr (DECODE_k k p index need w).
Proof. induction k as [|k IH]; intros p index need w HA; cbn [DECODE_k]; aty. Qed.
Lemma DECODE1_aty : forall p n w, ATY (w_s w) -> ATYr (DECODE1 p n w).
Proof. intros p n w HA. unfold DECODE1. apply DECODE_k_aty. exact HA. Qed.
Lemma DECODE2_aty : forall p l w, ATY (w_s w) -> ATYr (DECODE2 p l w).
Proof. intros p l w HA. unfold DECODE2. apply DECODE_k_aty. exact HA. Qed.

Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  end.

Ltac aty_state ::= first [ assumption | unfold ATY; cbv delta [fixedtables]; sacc; split; [aty_arr | split; aty_arr] ].

Lemma lens_repeat_aty : forall copy len w, ATY (w_s w) -> ATYr (lens_repeat copy len w).
Proof.
  intros copy len w HA. unfold lens_repeat, us, ATYr, wof. cbn [w_s wset_s].
  lazymatch goal with |- context [loopZ ?n ?st ?a] =>
    assert (L : ty16 (fst (fst (loopZ n st a))));
    [ apply (loopZ_ind (fun x : arr * Z * Z => ty16 (fst (fst x))));
      [ intros [[l h] cp] H; cbn [fst] in H; destruct (negb (cp =? 0)); cbn [fst snd]; [apply ty16_set; [exact H | apply wrap16_ty] | exact H]
      | cbn [fst]; aty_arr ]
    | destruct (loopZ n st a) as [[l h] cp]; cbn [fst] in L ] end.
  aty_state.
Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  end.



Lemma arm_DONE_aty : forall w, ATY (w_s w) -> ATYr (arm_DONE w).
Proof. intros w HA. unfold arm_DONE. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  end.
Lemma arm_LENGTH_aty : forall w, ATY (w_s w) -> ATYr (arm_LENGTH w).
Proof. intros w HA. unfold arm_LENGTH. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  end.
Lemma arm_CHECK_aty : forall w, ATY (w_s w) -> ATYr (arm_CHECK w).
Proof. intros w HA. unfold arm_CHECK. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  end.
Lemma arm_LIT_aty : forall w, ATY (w_s w) -> ATYr (arm_LIT w).
Proof. intros w HA. unfold arm_LIT. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  end.
Lemma arm_MATCH_aty : forall iv w, ATY (w_s w) -> ATYr (arm_MATCH iv w).
Proof. intros iv w HA. unfold arm_MATCH. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  end.
Lemma arm_DISTEXT_aty : forall iv w, ATY (w_s w) -> ATYr (arm_DISTEXT iv w).
Proof. intros iv w HA. unfold arm_DISTEXT. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  end.
Lemma arm_DIST_aty : forall iv w, ATY (w_s w) -> ATYr (arm_DIST iv w).
Proof. intros iv w HA. unfold arm_DIST. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  end.
Lemma arm_LENEXT_aty : forall iv w, ATY (w_s w) -> ATYr (arm_LENEXT iv w).
Proof. intros iv w HA. unfold arm_LENEXT. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  end.
Lemma arm_LEN_aty : forall iv w, ATY (w_s w) -> ATYr (arm_LEN iv w).
Proof. intros iv w HA. unfold arm_LEN. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  end.
Lemma arm_LEN__aty : forall iv w, ATY (w_s w) -> ATYr (arm_LEN_ iv w).
Proof. intros iv w HA. unfold arm_LEN_. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  end.
Lemma codelens_body_aty : forall w, ATY (w_s w) -> ATYr (codelens_body w).
Proof. intros w HA. unfold codelens_body. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  end.
Lemma codelens_while_aty : forall k w, ATY (w_s w) -> ATYr (codelens_while k w).
Proof. induction k as [|k IH]; intros w HA; cbn [codelens_while]; aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  end.
Lemma arm_CODELENS_aty : forall iv flush w, ATY (w_s w) -> ATYr (arm_CODELENS iv flush w).
Proof. intros iv flush w HA. unfold arm_CODELENS. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  end.
Lemma lenlens_while1_aty : forall k w, ATY (w_s w) -> ATYr (lenlens_while1 k w).
Proof. induction k as [|k IH]; intros w HA; cbn [lenlens_while1]; aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  | |- ATYr (lenlens_while1 _ _) => apply lenlens_while1_aty; aty_state
  end.
Lemma lenlens_while2_aty : forall k w, ATY (w_s w) -> ATYr (lenlens_while2 k w).
Proof. induction k as [|k IH]; intros w HA; cbn [lenlens_while2]; aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  | |- ATYr (lenlens_while1 _ _) => apply lenlens_while1_aty; aty_state
  | |- ATYr (lenlens_while2 _ _) => apply lenlens_while2_aty; aty_state
  end.
Lemma arm_LENLENS_aty : forall iv flush w, ATY (w_s w) -> ATYr (arm_LENLENS iv flush w).
Proof. intros iv flush w HA. unfold arm_LENLENS. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  | |- ATYr (lenlens_while1 _ _) => apply lenlens_while1_aty; aty_state
  | |- ATYr (lenlens_while2 _ _) => apply lenlens_while2_aty; aty_state
  | |- ATYr (arm_LENLENS _ _ _) => apply arm_LENLENS_aty; aty_state
  end.
Lemma arm_TABLE_aty : forall iv flush w, ATY (w_s w) -> ATYr (arm_TABLE iv flush w).
Proof. intros iv flush w HA. unfold arm_TABLE. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  | |- ATYr (lenlens_while1 _ _) => apply lenlens_while1_aty; aty_state
  | |- ATYr (lenlens_while2 _ _) => apply lenlens_while2_aty; aty_state
  | |- ATYr (arm_LENLENS _ _ _) => apply arm_LENLENS_aty; aty_state
  | |- ATYr (arm_TABLE _ _ _) => apply arm_TABLE_aty; aty_state
  end.
Lemma arm_COPY_aty : forall w, ATY (w_s w) -> ATYr (arm_COPY w).
Proof. intros w HA. unfold arm_COPY. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  | |- ATYr (lenlens_while1 _ _) => apply lenlens_while1_aty; aty_state
  | |- ATYr (lenlens_while2 _ _) => apply lenlens_while2_aty; aty_state
  | |- ATYr (arm_LENLENS _ _ _) => apply arm_LENLENS_aty; aty_state
  | |- ATYr (arm_TABLE _ _ _) => apply arm_TABLE_aty; aty_state
  | |- ATYr (arm_COPY _) => apply arm_COPY_aty; aty_state
  end.
Lemma arm_COPY__aty : forall w, ATY (w_s w) -> ATYr (arm_COPY_ w).
Proof. intros w HA. unfold arm_COPY_. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  | |- ATYr (lenlens_while1 _ _) => apply lenlens_while1_aty; aty_state
  | |- ATYr (lenlens_while2 _ _) => apply lenlens_while2_aty; aty_state
  | |- ATYr (arm_LENLENS _ _ _) => apply arm_LENLENS_aty; aty_state
  | |- ATYr (arm_TABLE _ _ _) => apply arm_TABLE_aty; aty_state
  | |- ATYr (arm_COPY _) => apply arm_COPY_aty; aty_state
  | |- ATYr (arm_COPY_ _) => apply arm_COPY__aty; aty_state
  end.
Lemma arm_STORED_aty : forall iv flush w, ATY (w_s w) -> ATYr (arm_STORED iv flush w).
Proof. intros iv flush w HA. unfold arm_STORED. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  | |- ATYr (lenlens_while1 _ _) => apply lenlens_while1_aty; aty_state
  | |- ATYr (lenlens_while2 _ _) => apply lenlens_while2_aty; aty_state
  | |- ATYr (arm_LENLENS _ _ _) => apply arm_LENLENS_aty; aty_state
  | |- ATYr (arm_TABLE _ _ _) => apply arm_TABLE_aty; aty_state
  | |- ATYr (arm_COPY _) => apply arm_COPY_aty; aty_state
  | |- ATYr (arm_COPY_ _) => apply arm_COPY__aty; aty_state
  | |- ATYr (arm_STORED _ _ _) => apply arm_STORED_aty; aty_state
  end.
Lemma arm_TYPEDO_aty : forall iv flush w, ATY (w_s w) -> ATYr (arm_TYPEDO iv flush w).
Proof. intros iv flush w HA. unfold arm_TYPEDO. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  | |- ATYr (lenlens_while1 _ _) => apply lenlens_while1_aty; aty_state
  | |- ATYr (lenlens_while2 _ _) => apply lenlens_while2_aty; aty_state
  | |- ATYr (arm_LENLENS _ _ _) => apply arm_LENLENS_aty; aty_state
  | |- ATYr (arm_TABLE _ _ _) => apply arm_TABLE_aty; aty_state
  | |- ATYr (arm_COPY _) => apply arm_COPY_aty; aty_state
  | |- ATYr (arm_COPY_ _) => apply arm_COPY__aty; aty_state
  | |- ATYr (arm_STORED _ _ _) => apply arm_STORED_aty; aty_state
  | |- ATYr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_aty; aty_state
  end.
Lemma arm_TYPE_aty : forall iv flush w, ATY (w_s w) -> ATYr (arm_TYPE iv flush w).
Proof. intros iv flush w HA. unfold arm_TYPE. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  | |- ATYr (lenlens_while1 _ _) => apply lenlens_while1_aty; aty_state
  | |- ATYr (lenlens_while2 _ _) => apply lenlens_while2_aty; aty_state
  | |- ATYr (arm_LENLENS _ _ _) => apply arm_LENLENS_aty; aty_state
  | |- ATYr (arm_TABLE _ _ _) => apply arm_TABLE_aty; aty_state
  | |- ATYr (arm_COPY _) => apply arm_COPY_aty; aty_state
  | |- ATYr (arm_COPY_ _) => apply arm_COPY__aty; aty_state
  | |- ATYr (arm_STORED _ _ _) => apply arm_STORED_aty; aty_state
  | |- ATYr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_aty; aty_state
  | |- ATYr (arm_TYPE _ _ _) => apply arm_TYPE_aty; aty_state
  end.
Lemma arm_DICT_aty : forall iv flush w, ATY (w_s w) -> ATYr (arm_DICT iv flush w).
Proof. intros iv flush w HA. unfold arm_DICT. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  | |- ATYr (lenlens_while1 _ _) => apply lenlens_while1_aty; aty_state
  | |- ATYr (lenlens_while2 _ _) => apply lenlens_while2_aty; aty_state
  | |- ATYr (arm_LENLENS _ _ _) => apply arm_LENLENS_aty; aty_state
  | |- ATYr (arm_TABLE _ _ _) => apply arm_TABLE_aty; aty_state
  | |- ATYr (arm_COPY _) => apply arm_COPY_aty; aty_state
  | |- ATYr (arm_COPY_ _) => apply arm_COPY__aty; aty_state
  | |- ATYr (arm_STORED _ _ _) => apply arm_STORED_aty; aty_state
  | |- ATYr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_aty; aty_state
  | |- ATYr (arm_TYPE _ _ _) => apply arm_TYPE_aty; aty_state
  | |- ATYr (arm_DICT _ _ _) => apply arm_DICT_aty; aty_state
  end.
Lemma arm_DICTID_aty : forall iv flush w, ATY (w_s w) -> ATYr (arm_DICTID iv flush w).
Proof. intros iv flush w HA. unfold arm_DICTID. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  | |- ATYr (lenlens_while1 _ _) => apply lenlens_while1_aty; aty_state
  | |- ATYr (lenlens_while2 _ _) => apply lenlens_while2_aty; aty_state
  | |- ATYr (arm_LENLENS _ _ _) => apply arm_LENLENS_aty; aty_state
  | |- ATYr (arm_TABLE _ _ _) => apply arm_TABLE_aty; aty_state
  | |- ATYr (arm_COPY _) => apply arm_COPY_aty; aty_state
  | |- ATYr (arm_COPY_ _) => apply arm_COPY__aty; aty_state
  | |- ATYr (arm_STORED _ _ _) => apply arm_STORED_aty; aty_state
  | |- ATYr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_aty; aty_state
  | |- ATYr (arm_TYPE _ _ _) => apply arm_TYPE_aty; aty_state
  | |- ATYr (arm_DICT _ _ _) => apply arm_DICT_aty; aty_state
  | |- ATYr (arm_DICTID _ _ _) => apply arm_DICTID_aty; aty_state
  end.
Lemma arm_HCRC_aty : forall w, ATY (w_s w) -> ATYr (arm_HCRC w).
Proof. intros w HA. unfold arm_HCRC. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  | |- ATYr (lenlens_while1 _ _) => apply lenlens_while1_aty; aty_state
  | |- ATYr (lenlens_while2 _ _) => apply lenlens_while2_aty; aty_state
  | |- ATYr (arm_LENLENS _ _ _) => apply arm_LENLENS_aty; aty_state
  | |- ATYr (arm_TABLE _ _ _) => apply arm_TABLE_aty; aty_state
  | |- ATYr (arm_COPY _) => apply arm_COPY_aty; aty_state
  | |- ATYr (arm_COPY_ _) => apply arm_COPY__aty; aty_state
  | |- ATYr (arm_STORED _ _ _) => apply arm_STORED_aty; aty_state
  | |- ATYr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_aty; aty_state
  | |- ATYr (arm_TYPE _ _ _) => apply arm_TYPE_aty; aty_state
  | |- ATYr (arm_DICT _ _ _) => apply arm_DICT_aty; aty_state
  | |- ATYr (arm_DICTID _ _ _) => apply arm_DICTID_aty; aty_state
  | |- ATYr (arm_HCRC _) => apply arm_HCRC_aty; aty_state
  end.
Lemma name_like_aty : forall f w, ATY (w_s w) -> ATYr (name_like f w).
Proof. intros f w HA. unfold name_like. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  | |- ATYr (lenlens_while1 _ _) => apply lenlens_while1_aty; aty_state
  | |- ATYr (lenlens_while2 _ _) => apply lenlens_while2_aty; aty_state
  | |- ATYr (arm_LENLENS _ _ _) => apply arm_LENLENS_aty; aty_state
  | |- ATYr (arm_TABLE _ _ _) => apply arm_TABLE_aty; aty_state
  | |- ATYr (arm_COPY _) => apply arm_COPY_aty; aty_state
  | |- ATYr (arm_COPY_ _) => apply arm_COPY__aty; aty_state
  | |- ATYr (arm_STORED _ _ _) => apply arm_STORED_aty; aty_state
  | |- ATYr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_aty; aty_state
  | |- ATYr (arm_TYPE _ _ _) => apply arm_TYPE_aty; aty_state
  | |- ATYr (arm_DICT _ _ _) => apply arm_DICT_aty; aty_state
  | |- ATYr (arm_DICTID _ _ _) => apply arm_DICTID_aty; aty_state
  | |- ATYr (arm_HCRC _) => apply arm_HCRC_aty; aty_state
  | |- ATYr (name_like _ _) => apply name_like_aty; aty_state
  end.
Lemma arm_COMMENT_aty : forall w, ATY (w_s w) -> ATYr (arm_COMMENT w).
Proof. intros w HA. unfold arm_COMMENT. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  | |- ATYr (lenlens_while1 _ _) => apply lenlens_while1_aty; aty_state
  | |- ATYr (lenlens_while2 _ _) => apply lenlens_while2_aty; aty_state
  | |- ATYr (arm_LENLENS _ _ _) => apply arm_LENLENS_aty; aty_state
  | |- ATYr (arm_TABLE _ _ _) => apply arm_TABLE_aty; aty_state
  | |- ATYr (arm_COPY _) => apply arm_COPY_aty; aty_state
  | |- ATYr (arm_COPY_ _) => apply arm_COPY__aty; aty_state
  | |- ATYr (arm_STORED _ _ _) => apply arm_STORED_aty; aty_state
  | |- ATYr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_aty; aty_state
  | |- ATYr (arm_TYPE _ _ _) => apply arm_TYPE_aty; aty_state
  | |- ATYr (arm_DICT _ _ _) => apply arm_DICT_aty; aty_state
  | |- ATYr (arm_DICTID _ _ _) => apply arm_DICTID_aty; aty_state
  | |- ATYr (arm_HCRC _) => apply arm_HCRC_aty; aty_state
  | |- ATYr (name_like _ _) => apply name_like_aty; aty_state
  | |- ATYr (arm_COMMENT _) => apply arm_COMMENT_aty; aty_state
  end.
Lemma arm_NAME_aty : forall w, ATY (w_s w) -> ATYr (arm_NAME w).
Proof. intros w HA. unfold arm_NAME. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  | |- ATYr (lenlens_while1 _ _) => apply lenlens_while1_aty; aty_state
  | |- ATYr (lenlens_while2 _ _) => apply lenlens_while2_aty; aty_state
  | |- ATYr (arm_LENLENS _ _ _) => apply arm_LENLENS_aty; aty_state
  | |- ATYr (arm_TABLE _ _ _) => apply arm_TABLE_aty; aty_state
  | |- ATYr (arm_COPY _) => apply arm_COPY_aty; aty_state
  | |- ATYr (arm_COPY_ _) => apply arm_COPY__aty; aty_state
  | |- ATYr (arm_STORED _ _ _) => apply arm_STORED_aty; aty_state
  | |- ATYr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_aty; aty_state
  | |- ATYr (arm_TYPE _ _ _) => apply arm_TYPE_aty; aty_state
  | |- ATYr (arm_DICT _ _ _) => apply arm_DICT_aty; aty_state
  | |- ATYr (arm_DICTID _ _ _) => apply arm_DICTID_aty; aty_state
  | |- ATYr (arm_HCRC _) => apply arm_HCRC_aty; aty_state
  | |- ATYr (name_like _ _) => apply name_like_aty; aty_state
  | |- ATYr (arm_COMMENT _) => apply arm_COMMENT_aty; aty_state
  | |- ATYr (arm_NAME _) => apply arm_NAME_aty; aty_state
  end.
Lemma arm_EXTRA_aty : forall w, ATY (w_s w) -> ATYr (arm_EXTRA w).
Proof. intros w HA. unfold arm_EXTRA. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  | |- ATYr (lenlens_while1 _ _) => apply lenlens_while1_aty; aty_state
  | |- ATYr (lenlens_while2 _ _) => apply lenlens_while2_aty; aty_state
  | |- ATYr (arm_LENLENS _ _ _) => apply arm_LENLENS_aty; aty_state
  | |- ATYr (arm_TABLE _ _ _) => apply arm_TABLE_aty; aty_state
  | |- ATYr (arm_COPY _) => apply arm_COPY_aty; aty_state
  | |- ATYr (arm_COPY_ _) => apply arm_COPY__aty; aty_state
  | |- ATYr (arm_STORED _ _ _) => apply arm_STORED_aty; aty_state
  | |- ATYr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_aty; aty_state
  | |- ATYr (arm_TYPE _ _ _) => apply arm_TYPE_aty; aty_state
  | |- ATYr (arm_DICT _ _ _) => apply arm_DICT_aty; aty_state
  | |- ATYr (arm_DICTID _ _ _) => apply arm_DICTID_aty; aty_state
  | |- ATYr (arm_HCRC _) => apply arm_HCRC_aty; aty_state
  | |- ATYr (name_like _ _) => apply name_like_aty; aty_state
  | |- ATYr (arm_COMMENT _) => apply arm_COMMENT_aty; aty_state
  | |- ATYr (arm_NAME _) => apply arm_NAME_aty; aty_state
  | |- ATYr (arm_EXTRA _) => apply arm_EXTRA_aty; aty_state
  end.
Lemma arm_EXLEN_aty : forall w, ATY (w_s w) -> ATYr (arm_EXLEN w).
Proof. intros w HA. unfold arm_EXLEN. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  | |- ATYr (lenlens_while1 _ _) => apply lenlens_while1_aty; aty_state
  | |- ATYr (lenlens_while2 _ _) => apply lenlens_while2_aty; aty_state
  | |- ATYr (arm_LENLENS _ _ _) => apply arm_LENLENS_aty; aty_state
  | |- ATYr (arm_TABLE _ _ _) => apply arm_TABLE_aty; aty_state
  | |- ATYr (arm_COPY _) => apply arm_COPY_aty; aty_state
  | |- ATYr (arm_COPY_ _) => apply arm_COPY__aty; aty_state
  | |- ATYr (arm_STORED _ _ _) => apply arm_STORED_aty; aty_state
  | |- ATYr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_aty; aty_state
  | |- ATYr (arm_TYPE _ _ _) => apply arm_TYPE_aty; aty_state
  | |- ATYr (arm_DICT _ _ _) => apply arm_DICT_aty; aty_state
  | |- ATYr (arm_DICTID _ _ _) => apply arm_DICTID_aty; aty_state
  | |- ATYr (arm_HCRC _) => apply arm_HCRC_aty; aty_state
  | |- ATYr (name_like _ _) => apply name_like_aty; aty_state
  | |- ATYr (arm_COMMENT _) => apply arm_COMMENT_aty; aty_state
  | |- ATYr (arm_NAME _) => apply arm_NAME_aty; aty_state
  | |- ATYr (arm_EXTRA _) => apply arm_EXTRA_aty; aty_state
  | |- ATYr (arm_EXLEN _) => apply arm_EXLEN_aty; aty_state
  end.
Lemma arm_OS_aty : forall w, ATY (w_s w) -> ATYr (arm_OS w).
Proof. intros w HA. unfold arm_OS. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  | |- ATYr (lenlens_while1 _ _) => apply lenlens_while1_aty; aty_state
  | |- ATYr (lenlens_while2 _ _) => apply lenlens_while2_aty; aty_state
  | |- ATYr (arm_LENLENS _ _ _) => apply arm_LENLENS_aty; aty_state
  | |- ATYr (arm_TABLE _ _ _) => apply arm_TABLE_aty; aty_state
  | |- ATYr (arm_COPY _) => apply arm_COPY_aty; aty_state
  | |- ATYr (arm_COPY_ _) => apply arm_COPY__aty; aty_state
  | |- ATYr (arm_STORED _ _ _) => apply arm_STORED_aty; aty_state
  | |- ATYr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_aty; aty_state
  | |- ATYr (arm_TYPE _ _ _) => apply arm_TYPE_aty; aty_state
  | |- ATYr (arm_DICT _ _ _) => apply arm_DICT_aty; aty_state
  | |- ATYr (arm_DICTID _ _ _) => apply arm_DICTID_aty; aty_state
  | |- ATYr (arm_HCRC _) => apply arm_HCRC_aty; aty_state
  | |- ATYr (name_like _ _) => apply name_like_aty; aty_state
  | |- ATYr (arm_COMMENT _) => apply arm_COMMENT_aty; aty_state
  | |- ATYr (arm_NAME _) => apply arm_NAME_aty; aty_state
  | |- ATYr (arm_EXTRA _) => apply arm_EXTRA_aty; aty_state
  | |- ATYr (arm_EXLEN _) => apply arm_EXLEN_aty; aty_state
  | |- ATYr (arm_OS _) => apply arm_OS_aty; aty_state
  end.
Lemma arm_TIME_aty : forall w, ATY (w_s w) -> ATYr (arm_TIME w).
Proof. intros w HA. unfold arm_TIME. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  | |- ATYr (lenlens_while1 _ _) => apply lenlens_while1_aty; aty_state
  | |- ATYr (lenlens_while2 _ _) => apply lenlens_while2_aty; aty_state
  | |- ATYr (arm_LENLENS _ _ _) => apply arm_LENLENS_aty; aty_state
  | |- ATYr (arm_TABLE _ _ _) => apply arm_TABLE_aty; aty_state
  | |- ATYr (arm_COPY _) => apply arm_COPY_aty; aty_state
  | |- ATYr (arm_COPY_ _) => apply arm_COPY__aty; aty_state
  | |- ATYr (arm_STORED _ _ _) => apply arm_STORED_aty; aty_state
  | |- ATYr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_aty; aty_state
  | |- ATYr (arm_TYPE _ _ _) => apply arm_TYPE_aty; aty_state
  | |- ATYr (arm_DICT _ _ _) => apply arm_DICT_aty; aty_state
  | |- ATYr (arm_DICTID _ _ _) => apply arm_DICTID_aty; aty_state
  | |- ATYr (arm_HCRC _) => apply arm_HCRC_aty; aty_state
  | |- ATYr (name_like _ _) => apply name_like_aty; aty_state
  | |- ATYr (arm_COMMENT _) => apply arm_COMMENT_aty; aty_state
  | |- ATYr (arm_NAME _) => apply arm_NAME_aty; aty_state
  | |- ATYr (arm_EXTRA _) => apply arm_EXTRA_aty; aty_state
  | |- ATYr (arm_EXLEN _) => apply arm_EXLEN_aty; aty_state
  | |- ATYr (arm_OS _) => apply arm_OS_aty; aty_state
  | |- ATYr (arm_TIME _) => apply arm_TIME_aty; aty_state
  end.
Lemma arm_FLAGS_aty : forall w, ATY (w_s w) -> ATYr (arm_FLAGS w).
Proof. intros w HA. unfold arm_FLAGS. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  | |- ATYr (lenlens_while1 _ _) => apply lenlens_while1_aty; aty_state
  | |- ATYr (lenlens_while2 _ _) => apply lenlens_while2_aty; aty_state
  | |- ATYr (arm_LENLENS _ _ _) => apply arm_LENLENS_aty; aty_state
  | |- ATYr (arm_TABLE _ _ _) => apply arm_TABLE_aty; aty_state
  | |- ATYr (arm_COPY _) => apply arm_COPY_aty; aty_state
  | |- ATYr (arm_COPY_ _) => apply arm_COPY__aty; aty_state
  | |- ATYr (arm_STORED _ _ _) => apply arm_STORED_aty; aty_state
  | |- ATYr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_aty; aty_state
  | |- ATYr (arm_TYPE _ _ _) => apply arm_TYPE_aty; aty_state
  | |- ATYr (arm_DICT _ _ _) => apply arm_DICT_aty; aty_state
  | |- ATYr (arm_DICTID _ _ _) => apply arm_DICTID_aty; aty_state
  | |- ATYr (arm_HCRC _) => apply arm_HCRC_aty; aty_state
  | |- ATYr (name_like _ _) => apply name_like_aty; aty_state
  | |- ATYr (arm_COMMENT _) => apply arm_COMMENT_aty; aty_state
  | |- ATYr (arm_NAME _) => apply arm_NAME_aty; aty_state
  | |- ATYr (arm_EXTRA _) => apply arm_EXTRA_aty; aty_state
  | |- ATYr (arm_EXLEN _) => apply arm_EXLEN_aty; aty_state
  | |- ATYr (arm_OS _) => apply arm_OS_aty; aty_state
  | |- ATYr (arm_TIME _) => apply arm_TIME_aty; aty_state
  | |- ATYr (arm_FLAGS _) => apply arm_FLAGS_aty; aty_state
  end.
Lemma arm_HEAD_aty : forall iv w, ATY (w_s w) -> ATYr (arm_HEAD iv w).
Proof. intros iv w HA. unfold arm_HEAD. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  | |- ATYr (lenlens_while1 _ _) => apply lenlens_while1_aty; aty_state
  | |- ATYr (lenlens_while2 _ _) => apply lenlens_while2_aty; aty_state
  | |- ATYr (arm_LENLENS _ _ _) => apply arm_LENLENS_aty; aty_state
  | |- ATYr (arm_TABLE _ _ _) => apply arm_TABLE_aty; aty_state
  | |- ATYr (arm_COPY _) => apply arm_COPY_aty; aty_state
  | |- ATYr (arm_COPY_ _) => apply arm_COPY__aty; aty_state
  | |- ATYr (arm_STORED _ _ _) => apply arm_STORED_aty; aty_state
  | |- ATYr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_aty; aty_state
  | |- ATYr (arm_TYPE _ _ _) => apply arm_TYPE_aty; aty_state
  | |- ATYr (arm_DICT _ _ _) => apply arm_DICT_aty; aty_state
  | |- ATYr (arm_DICTID _ _ _) => apply arm_DICTID_aty; aty_state
  | |- ATYr (arm_HCRC _) => apply arm_HCRC_aty; aty_state
  | |- ATYr (name_like _ _) => apply name_like_aty; aty_state
  | |- ATYr (arm_COMMENT _) => apply arm_COMMENT_aty; aty_state
  | |- ATYr (arm_NAME _) => apply arm_NAME_aty; aty_state
  | |- ATYr (arm_EXTRA _) => apply arm_EXTRA_aty; aty_state
  | |- ATYr (arm_EXLEN _) => apply arm_EXLEN_aty; aty_state
  | |- ATYr (arm_OS _) => apply arm_OS_aty; aty_state
  | |- ATYr (arm_TIME _) => apply arm_TIME_aty; aty_state
  | |- ATYr (arm_FLAGS _) => apply arm_FLAGS_aty; aty_state
  | |- ATYr (arm_HEAD _ _) => apply arm_HEAD_aty; aty_state
  end.
Lemma arm_BAD_aty : forall w, ATY (w_s w) -> ATYr (arm_BAD w).
Proof. intros w HA. unfold arm_BAD. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  | |- ATYr (lenlens_while1 _ _) => apply lenlens_while1_aty; aty_state
  | |- ATYr (lenlens_while2 _ _) => apply lenlens_while2_aty; aty_state
  | |- ATYr (arm_LENLENS _ _ _) => apply arm_LENLENS_aty; aty_state
  | |- ATYr (arm_TABLE _ _ _) => apply arm_TABLE_aty; aty_state
  | |- ATYr (arm_COPY _) => apply arm_COPY_aty; aty_state
  | |- ATYr (arm_COPY_ _) => apply arm_COPY__aty; aty_state
  | |- ATYr (arm_STORED _ _ _) => apply arm_STORED_aty; aty_state
  | |- ATYr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_aty; aty_state
  | |- ATYr (arm_TYPE _ _ _) => apply arm_TYPE_aty; aty_state
  | |- ATYr (arm_DICT _ _ _) => apply arm_DICT_aty; aty_state
  | |- ATYr (arm_DICTID _ _ _) => apply arm_DICTID_aty; aty_state
  | |- ATYr (arm_HCRC _) => apply arm_HCRC_aty; aty_state
  | |- ATYr (name_like _ _) => apply name_like_aty; aty_state
  | |- ATYr (arm_COMMENT _) => apply arm_COMMENT_aty; aty_state
  | |- ATYr (arm_NAME _) => apply arm_NAME_aty; aty_state
  | |- ATYr (arm_EXTRA _) => apply arm_EXTRA_aty; aty_state
  | |- ATYr (arm_EXLEN _) => apply arm_EXLEN_aty; aty_state
  | |- ATYr (arm_OS _) => apply arm_OS_aty; aty_state
  | |- ATYr (arm_TIME _) => apply arm_TIME_aty; aty_state
  | |- ATYr (arm_FLAGS _) => apply arm_FLAGS_aty; aty_state
  | |- ATYr (arm_HEAD _ _) => apply arm_HEAD_aty; aty_state
  | |- ATYr (arm_BAD _) => apply arm_BAD_aty; aty_state
  end.
Lemma arm_MEM_aty : forall w, ATY (w_s w) -> ATYr (arm_MEM w).
Proof. intros w HA. unfold arm_MEM. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  | |- ATYr (lenlens_while1 _ _) => apply lenlens_while1_aty; aty_state
  | |- ATYr (lenlens_while2 _ _) => apply lenlens_while2_aty; aty_state
  | |- ATYr (arm_LENLENS _ _ _) => apply arm_LENLENS_aty; aty_state
  | |- ATYr (arm_TABLE _ _ _) => apply arm_TABLE_aty; aty_state
  | |- ATYr (arm_COPY _) => apply arm_COPY_aty; aty_state
  | |- ATYr (arm_COPY_ _) => apply arm_COPY__aty; aty_state
  | |- ATYr (arm_STORED _ _ _) => apply arm_STORED_aty; aty_state
  | |- ATYr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_aty; aty_state
  | |- ATYr (arm_TYPE _ _ _) => apply arm_TYPE_aty; aty_state
  | |- ATYr (arm_DICT _ _ _) => apply arm_DICT_aty; aty_state
  | |- ATYr (arm_DICTID _ _ _) => apply arm_DICTID_aty; aty_state
  | |- ATYr (arm_HCRC _) => apply arm_HCRC_aty; aty_state
  | |- ATYr (name_like _ _) => apply name_like_aty; aty_state
  | |- ATYr (arm_COMMENT _) => apply arm_COMMENT_aty; aty_state
  | |- ATYr (arm_NAME _) => apply arm_NAME_aty; aty_state
  | |- ATYr (arm_EXTRA _) => apply arm_EXTRA_aty; aty_state
  | |- ATYr (arm_EXLEN _) => apply arm_EXLEN_aty; aty_state
  | |- ATYr (arm_OS _) => apply arm_OS_aty; aty_state
  | |- ATYr (arm_TIME _) => apply arm_TIME_aty; aty_state
  | |- ATYr (arm_FLAGS _) => apply arm_FLAGS_aty; aty_state
  | |- ATYr (arm_HEAD _ _) => apply arm_HEAD_aty; aty_state
  | |- ATYr (arm_BAD _) => apply arm_BAD_aty; aty_state
  | |- ATYr (arm_MEM _) => apply arm_MEM_aty; aty_state
  end.
Lemma arm_SYNC_aty : forall w, ATY (w_s w) -> ATYr (arm_SYNC w).
Proof. intros w HA. unfold arm_SYNC. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  | |- ATYr (lenlens_while1 _ _) => apply lenlens_while1_aty; aty_state
  | |- ATYr (lenlens_while2 _ _) => apply lenlens_while2_aty; aty_state
  | |- ATYr (arm_LENLENS _ _ _) => apply arm_LENLENS_aty; aty_state
  | |- ATYr (arm_TABLE _ _ _) => apply arm_TABLE_aty; aty_state
  | |- ATYr (arm_COPY _) => apply arm_COPY_aty; aty_state
  | |- ATYr (arm_COPY_ _) => apply arm_COPY__aty; aty_state
  | |- ATYr (arm_STORED _ _ _) => apply arm_STORED_aty; aty_state
  | |- ATYr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_aty; aty_state
  | |- ATYr (arm_TYPE _ _ _) => apply arm_TYPE_aty; aty_state
  | |- ATYr (arm_DICT _ _ _) => apply arm_DICT_aty; aty_state
  | |- ATYr (arm_DICTID _ _ _) => apply arm_DICTID_aty; aty_state
  | |- ATYr (arm_HCRC _) => apply arm_HCRC_aty; aty_state
  | |- ATYr (name_like _ _) => apply name_like_aty; aty_state
  | |- ATYr (arm_COMMENT _) => apply arm_COMMENT_aty; aty_state
  | |- ATYr (arm_NAME _) => apply arm_NAME_aty; aty_state
  | |- ATYr (arm_EXTRA _) => apply arm_EXTRA_aty; aty_state
  | |- ATYr (arm_EXLEN _) => apply arm_EXLEN_aty; aty_state
  | |- ATYr (arm_OS _) => apply arm_OS_aty; aty_state
  | |- ATYr (arm_TIME _) => apply arm_TIME_aty; aty_state
  | |- ATYr (arm_FLAGS _) => apply arm_FLAGS_aty; aty_state
  | |- ATYr (arm_HEAD _ _) => apply arm_HEAD_aty; aty_state
  | |- ATYr (arm_BAD _) => apply arm_BAD_aty; aty_state
  | |- ATYr (arm_MEM _) => apply arm_MEM_aty; aty_state
  | |- ATYr (arm_SYNC _) => apply arm_SYNC_aty; aty_state
  end.
Lemma dispatch_aty : forall iv flush w, ATY (w_s w) -> ATYr (dispatch iv flush w).
Proof. intros iv flush w HA. unfold dispatch. aty. Qed.
Ltac aty_known ::=
  lazymatch goal with
  | |- ATYr (NEEDBITS _ _) => apply NEEDBITS_aty; aty_state
  | |- ATYr (DECODE1 _ _ _) => apply DECODE1_aty; aty_state
  | |- ATYr (DECODE2 _ _ _) => apply DECODE2_aty; aty_state
  | |- ATYr (lens_repeat _ _ _) => apply lens_repeat_aty; aty_state
  | |- ATYr (arm_DONE _) => apply arm_DONE_aty; aty_state
  | |- ATYr (arm_LENGTH _) => apply arm_LENGTH_aty; aty_state
  | |- ATYr (arm_CHECK _) => apply arm_CHECK_aty; aty_state
  | |- ATYr (arm_LIT _) => apply arm_LIT_aty; aty_state
  | |- ATYr (arm_MATCH _ _) => apply arm_MATCH_aty; aty_state
  | |- ATYr (arm_DISTEXT _ _) => apply arm_DISTEXT_aty; aty_state
  | |- ATYr (arm_DIST _ _) => apply arm_DIST_aty; aty_state
  | |- ATYr (arm_LENEXT _ _) => apply arm_LENEXT_aty; aty_state
  | |- ATYr (arm_LEN _ _) => apply arm_LEN_aty; aty_state
  | |- ATYr (arm_LEN_ _ _) => apply arm_LEN__aty; aty_state
  | |- ATYr (codelens_body _) => apply codelens_body_aty; aty_state
  | |- ATYr (codelens_while _ _) => apply codelens_while_aty; aty_state
  | |- ATYr (arm_CODELENS _ _ _) => apply arm_CODELENS_aty; aty_state
  | |- ATYr (lenlens_while1 _ _) => apply lenlens_while1_aty; aty_state
  | |- ATYr (lenlens_while2 _ _) => apply lenlens_while2_aty; aty_state
  | |- ATYr (arm_LENLENS _ _ _) => apply arm_LENLENS_aty; aty_state
  | |- ATYr (arm_TABLE _ _ _) => apply arm_TABLE_aty; aty_state
  | |- ATYr (arm_COPY _) => apply arm_COPY_aty; aty_state
  | |- ATYr (arm_COPY_ _) => apply arm_COPY__aty; aty_state
  | |- ATYr (arm_STORED _ _ _) => apply arm_STORED_aty; aty_state
  | |- ATYr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_aty; aty_state
  | |- ATYr (arm_TYPE _ _ _) => apply arm_TYPE_aty; aty_state
  | |- ATYr (arm_DICT _ _ _) => apply arm_DICT_aty; aty_state
  | |- ATYr (arm_DICTID _ _ _) => apply arm_DICTID_aty; aty_state
  | |- ATYr (arm_HCRC _) => apply arm_HCRC_aty; aty_state
  | |- ATYr (name_like _ _) => apply name_like_aty; aty_state
  | |- ATYr (arm_COMMENT _) => apply arm_COMMENT_aty; aty_state
  | |- ATYr (arm_NAME _) => apply arm_NAME_aty; aty_state
  | |- ATYr (arm_EXTRA _) => apply arm_EXTRA_aty; aty_state
  | |- ATYr (arm_EXLEN _) => apply arm_EXLEN_aty; aty_state
  | |- ATYr (arm_OS _) => apply arm_OS_aty; aty_state
  | |- ATYr (arm_TIME _) => apply arm_TIME_aty; aty_state
  | |- ATYr (arm_FLAGS _) => apply arm_FLAGS_aty; aty_state
  | |- ATYr (arm_HEAD _ _) => apply arm_HEAD_aty; aty_state
  | |- ATYr (arm_BAD _) => apply arm_BAD_aty; aty_state
  | |- ATYr (arm_MEM _) => apply arm_MEM_aty; aty_state
  | |- ATYr (arm_SYNC _) => apply arm_SYNC_aty; aty_state
  | |- ATYr (dispatch _ _ _) => apply dispatch_aty; aty_state
  end.
