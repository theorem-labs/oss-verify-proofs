(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/ItShape.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 8 of its 149 lines of code are new or changed and 4 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require ItMath.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require ItSort.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require ItCover.



From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeD.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateSafeD.InftreesCoverage.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItDefs.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItGen.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ItMath.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ItSort.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ItCover.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_ItShape () := "I47Corelib4Init9Datatypes4list00I47Corelib7Numbers7BinNums1Z00I47Corelib4Init9Datatypes3nat00I47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes4bool00C46Stdlib5Lists4List7forallbC47Corelib4Init9Datatypes4andbC56Stdlib6ZArith6BinInt1Z3lebC56Stdlib6ZArith6BinInt1Z3ltbK47Corelib4Init9Datatypes4bool01I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z2ltC56Stdlib5Arith8PeanoNat3Nat;lt_ge_casesC47Corelib4Init9Datatypes6lengthI47Corelib4Init5Logic2or00C47Corelib4Init5Peano2ltI47Corelib4Init5Peano2le00C47Corelib5Lists7ListDef3nthC47Corelib4Init5Logic5proj1C46Stdlib5Lists4List2InC46Stdlib5Lists4List>forallb_forallC46Stdlib5Lists4List6nth_InC46Stdlib4Bool4Bool=andb_true_iffC56Stdlib6ZArith6BinInt1Z6leb_leC56Stdlib6ZArith6BinInt1Z6ltb_ltC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith6BinInt1Z6of_natC46Stdlib9micromega;ZifyClasses5mkrelC56Stdlib6ZArith4Znat5Nat2Z6inj_ltK47Corelib4Init5Logic2eq01C56Stdlib6ZArith4Znat5Nat2Z9is_nonnegK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03K46Stdlib9micromega=RingMicromega3Op205K47Corelib7Numbers7BinNums8positive01K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega5Tauto8GFormula05C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC47Corelib4Init5Logic8eq_ind_rC56Stdlib6ZArith4Znat5Nat2Z6inj_leK46Stdlib9micromega6VarMap1t01K46Stdlib9micromega7EnvRing5PExpr01C46Stdlib5Lists4List<nth_overflowC46Stdlib9micromega;ZifyClasses;rew_iff_revI47Corelib4Init9Datatypes4prod00K47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItDefs<trips_writesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItDefs2NZC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItMath6NZ_posK47Corelib7Numbers7BinNums1Z02I47Corelib4Init5Logic2ex00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItDefs;trip_writesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z7ItCover?In_trips_writesK47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01C47Corelib4Init5Logic7iff_symC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItDefs4MAXLC56Stdlib6ZArith6BinInt1Z3powI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z?RefInflateSafeD@InftreesCoverage;entry_shapeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItDefs4usedC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItDefs;fill_writesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItDefs;link_writesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z7ItCover>In_trip_writesC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z7ItShape5Shape:fill_shapeC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z7ItShape5Shape:link_shape".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).







Lemma nth_bounded : forall (l : list Z) lo hi k, forallb (fun v => (lo <=? v) && (v <? hi)) l = true ->
  lo <= 0 < hi -> lo <= nth k l 0 < hi.
Proof.
  ltac2:(KReplay.run1 (kr_t_ItShape ()) [] "p%1p%2p'2g0000S10g000PS11O1Q11Q11g000nS12g001MS13g001gS14g002GS15Q11Q11g002cS16g003AS17f3f0O2g003^S18f0f2O2O2i201vpB0120f3O3g004;S19O3g004[S1:g0056S1;f3g005RS1<O2g0060S1=Q1<f2O2S1>O2g006Lf2g0074S1?Q11f5O2S1@O2g007TS1Ag007nS1Bf2Q1@O2g008FS1CQ1@f2O2O2Q1AQ1Bf3Q1?Q11f6O2S1DO2Q1CQ1Df3O2Q1:Q1;f6g008`S1EQ11f4f7Q1<O4S1FO2Q1=Q1Ff5O2O2f0Q1Bf4Q1?Q11f7O2S1GO2g009<Q13Q14Q15Q11Q11Q16Q17f8f0O2Q18f0f7O2O2pB0120S1Hf8O3Q19O3Q11g009WS1IQ11f0f:O3Q13Q14Q16Q17f:f1O2Q18f1f9O2O2Q19O3pB1000i211xpB1121pB1000Q11Q1IQ11f0f9O3Q13Q14Q16Q17f9f1O2Q18f1f8O2O2Q19O3pB1000pB1121Q13Q14Q15Q11Q11Q16Q17f9f0O2Q18f0f8O2O2pB0120f9O3Q19O3pB1000g009nQ11Q1Hf8O3f4Q1EQ11f5f8Q1<O4S1Jg00:QQ11f5f8Q1<f0O5O6Q13Q14Q16Q17f7Q1JO2Q18Q1Jf6O2O2Q19O3Q14Q14Q1:Q13Q14Q16f1f0O2Q19O3Q1:Q13Q14f2Q19O3S1KQ13Q14f1Q19O3S1LO2pB1000S1MQ1:Q1LQ13Q14f0Q19O3O2Q13Q14Q16f2f1O2Q19O3S1NpB1000Q1NQ1:Q13Q14f3Q19O3Q1KO2pB1000g00:lf1f0O2f1n2001000000120000000i222b2pB0122i232b1pB0123Q14Q14Q1MpB1122pB1123f0Q17f9Q1EQ11f7f:Q1<O4S1OO2S1PQ18Q1Of8O2S1Qf1O3Q1:Q13Q14Q1PQ19O3Q13Q14Q1QQ19O3O2Q1:Q13Q14Q17f:Q1EQ11f8f;Q1<O4S1RO2Q19O3Q13Q14Q18Q1Rf9O2Q19O3Q1:Q1;f;Q1EQ11f9f<Q1<O4S1SO2Q1=Q1Sf:O2O2f0Q13Q14Q17f<Q1EQ11f:f=Q1<O4O2Q19O3Q13Q14Q18Q1EQ11f;f>Q1<O4f<O2Q19O3Q11Q11Q1:Q13Q14Q17f1f0O2Q19O3Q1;f2f1O2pB1000S1TQ1;f1f0O2Q13Q14Q17f2f1O2Q19O3S1UpB1000Q1UQ1;f3f2O2pB1000g00;Mf1f0O2f1n2001000000120000000i241mpB0124i251npB0125Q11Q11Q1TpB1124pB1125f0f?Q1EQ11f=f@Q1<O4S1Vf2O3Q1;f?Q1VO2Q11Q11Q1:Q13Q14Q18f1f0O2Q19O3Q1=f2f1O2pB1000S1WQ1=f1f0O2Q13Q14Q18f2f1O2Q19O3S1XpB1000Q1XQ1=f3f2O2pB1000g00;mf1f0O2f1n2001000000120000000pB0124pB0125Q11Q11Q1WpB1124pB1125f0Q1EQ11f?fBQ1<O4S1Yf@f3O3Q1=Q1Yf@O2g00<MS1ZQ1Bf@Q1?Q11fCO2S1[O2Q1=g00=4S1\f@O1Q1\Q1[O1S1]O2S1^g00=TS1_Q12Q11Q1BQ1\Q1=g00>9f@Q1\f@O1g00>[S1`Q11Q1\f@O1O2Q1[Q1]Q1`Q11Q1]O2O<f;O4Q1^g00?5S1afAO1Q1;Q1<Q1\fAO1O2Q1aQ1?Q11fEO2S1bO1Q1;Q1<Q1\Q1bO1O2Q11Q11Q11g00?ZS1cg00@:S1dO1Q10Q1dO1g00@fS1eQ11g00ADS1fQ11f2O2S1gf1Q1fQ11f3O2O4g00AbS1hQ11O1g00B@S1ig00BdS1jQ11O1g00COS1kg00CnS1lQ1lg00DNS1mg00DnS1nQ1jQ11O1Q1kQ1lQ1lQ1mg00ERS1oQ11g00F=S1pQ11g00F`g00GES1qO1O2S1rg00GjS1sQ1pQ11g00HQQ1qO1O2O4g00I6S1tO7S1ug00IVS1vQ1lO1Q1iQ1jQ11O1Q1kQ1lQ1lQ1mQ1nQ1jQ11O1Q1kQ1lQ1lQ1mQ1oQ11Q1pQ11Q1qO2S1wg00J8S1xQ1rO4Q1tO7S1yQ1vQ1lO1g00J_S1zQ1jQ11O1Q1kQ1lQ1lQ1mQ1yQ1uO7O8O8g00KCQ1jQ11O1Q1mO2S1{g00Kef0f2Q1`Q14Q19O2Q13Q14g00LWf0f2O2Q19O3dg00MCQ11Q1<f1O3O4S1|i264__ffpB2126i278__varmappB2127i285__witpB2128i294__x1pB0129i2:4__x2pB012:i2;4__x3pB012;Q11Q11Q11Q1=f1f2O2Q1;f1f2O2S1}Q1:Q1;f2f3O2Q1=f3f4O2O2pB1000pB1000pB1129pB112:pB112;f0fEQ1EQ11fDfGQ1<O4fFf4f6O5i2<7__arithpB212<i2=5cstr0pB212=i2>4cstrpB212>i2?3Hk0pB212?i2@1BpB212@i2A1HpB212Ai2B1ApB212BpB212ApB012@pB012Bf1f0O2n2001000000121000000pB212Ai2C2H0pB212CpB212Ai2D2HkpB012Df0O1Q1CQ1Gf4O2g00MbQ11Q1<Q11Q1:Q1;f8f0O2Q1=f0f7O2O2i2E1zpB012EQ1ZQ1CQ1?Q11f8O2S1~f5O2S20Q1;Q1\Q1~O1S21Q1\f5O1O2S22Q1_Q12Q11Q1CQ1\Q1;g00N@Q1~Q21Q1`Q11Q21O2f5Q1\f5O1Q1`Q11Q1\f5O1O2O<S23f0O4S24Q22Q1af6O1Q1;Q1<Q1\f6O1O2S25Q1aQ1?Q11f:O2S26O1S27Q1;Q1<Q1\Q26O1O2S28Q11Q11Q1cQ1dO1Q10Q1dO1Q1eQ11Q1gf1g00NbQ11O1O4S29Q1hQ11O1Q1iQ1jQ11O1Q1kQ1lQ1lQ1mQ1zQ1jQ11O1Q1kQ1lQ1lQ1mQ1nQ1jQ11O1Q1kQ1lQ1lQ1mQ1oQ11Q1wQ1xg00O@Q11Q1<O2S2:O4Q1tO7Q1nQ1jQ11O1Q1kQ1lQ1lQ1mQ1oQ11Q2:Q1sQ1rO4Q1tO7O7S2;Q1vQ1lO1Q2;O8Q1{Q1|pB2126pB2127pB2128pB0129pB012:Q11Q11Q1:Q1;f0Q1<O2Q1=Q1<f1O2O2Q1:Q1;f1Q1<O2Q1>O2pB1000pB1129pB112:f0f:f;f7O3pB212<pB212=pB212>pB212?Q1Jg00OcQ11f8f5Q1<g00PDQ20Q22Q23Q24Q22Q1af6O1Q25Q27Q28Q11Q11Q1cQ1dO1Q10Q1dO1Q29Q1hQ11O1Q1iQ1jQ11O1Q1kQ1lQ1lQ1mQ1yQ1vQ1lO1Q1yO8Q1{Q1|pB2126pB2127pB2128pB0129pB012:Q11Q11Q1;f0f1O2Q1}pB1000pB1129pB112:f0Q1\f9O1Q1\Q1?Q11f<O2O1f3O3pB212<pB212=pB212>pB212?O4O5O6pB012Df0O1n200100000021100011000i2F1opB212Fi2G2HzpB012GpB012Ai2H1kpB012Hi2I2hipB012Ii2J2lopB012Ji2K1lpB012Ko").
Qed.

Lemma lext_byte : forall k, 0 <= nth k lext_l 0 < 256.
Proof. intros k. apply nth_bounded; [vm_compute; reflexivity | lia]. Qed.
Lemma dext_byte : forall k, 0 <= nth k dext_l 0 < 256.
Proof. intros k. apply nth_bounded; [vm_compute; reflexivity | lia]. Qed.
Lemma lbase_short : forall k, 0 <= nth k lbase_l 0 < 65536.
Proof. intros k. apply nth_bounded; [vm_compute; reflexivity | lia]. Qed.
Lemma dbase_short : forall k, 0 <= nth k dbase_l 0 < 65536.
Proof. intros k. apply nth_bounded; [vm_compute; reflexivity | lia]. Qed.

Lemma sym_entry_range : forall ty s, 0 <= s < nsyms ty ->
  0 <= fst (sym_entry ty s) < 256 /\ 0 <= snd (sym_entry ty s) < 65536.
Proof.
  intros ty s Hs. destruct ty; cbn [sym_entry nsyms] in *.
  - cbn. lia.
  - destruct (Z.ltb_spec s 256); [cbn; lia|]. destruct (Z.eqb_spec s 256); [cbn; lia|].
    cbn [fst snd]. pose proof (lext_byte (Z.to_nat (s - 257))). pose proof (lbase_short (Z.to_nat (s - 257))). lia.
  - cbn [fst snd]. pose proof (dext_byte (Z.to_nat s)). pose proof (dbase_short (Z.to_nat s)). lia.
Qed.

Lemma wrap8_idem : forall z, wrap8 (wrap8 z) = wrap8 z.
Proof.
  intros z. apply wrap8_small. unfold wrap8. change 255 with (2 ^ 8 - 1). rewrite land_ones' by lia. apply Z.mod_pos_bound. lia.
Qed.


Lemma entry_sym_entry : forall ty s, 0 <= s ->
  wrap8 (fst (entry ty s)) = fst (sym_entry ty s) /\ snd (entry ty s) = snd (sym_entry ty s).
Proof.
  intros ty s Hs. destruct ty; cbn [entry sym_entry].
  - cbn [fst snd]. rewrite wrap8_small by lia. split; reflexivity.
  - destruct (Z.ltb_spec (s + 1) 257), (Z.ltb_spec s 256); try lia.
    + cbn [fst snd]. rewrite wrap8_small by lia. split; reflexivity.
    + destruct (Z.leb_spec 257 s), (Z.eqb_spec s 256); try lia; cbn [fst snd].
      * rewrite wrap8_idem. rewrite wrap8_small by apply lext_byte. split; reflexivity.
      * rewrite wrap8_small by lia. split; reflexivity.
  - cbn [fst snd]. rewrite wrap8_idem. rewrite wrap8_small by apply dext_byte. split; reflexivity.
Qed.





Section Shape.
  Variable wl : list Z.
Variable ll : list Z.
Variable root : Z.
Variable ty : codetype.
Variable table : Z.
  Hypothesis Hll : Forall (fun l => 0 <= l <= 15) ll.
  Hypothesis Ewl : wl = wl_of ll.
  Hypothesis Hroot : MINL wl <= root <= MAXL wl.
  Hypothesis HM1 : 1 <= MAXL wl.
  Hypothesis HK : TM wl (MAXL wl) <= 2 ^ MAXL wl.
  Hypothesis Hns : NC ll <= nsyms ty.
  Hypothesis HU : used wl root (NZ wl - 1) < 65536.
  #[local] Set Default Proof Using "Hll Ewl Hroot HM1 HK Hns HU".

  Lemma HW' : forall l, 0 <= W wl l.
  Proof. rewrite Ewl. apply (W_of_nonneg ll Hll). Qed.
  Lemma HL' : length wl = 16%nat.
  Proof. rewrite Ewl. apply (wl_of_length ll Hll). Qed.
  Let HW := HW'.
  Let HL := HL'.

  Local Notation NZ := (NZ wl).
  Local Notation MAXL := (MAXL wl).
  Local Notation len_at := (len_at wl).
  Local Notation used := (used wl root).
  Local Notation noff := (noff wl root).
  Local Notation curr := (curr wl root).
  Local Notation drop := (drop wl root).
  Local Notation islong := (islong wl root).
  Local Notation newtable := (newtable wl root).
  Local Notation wsym := (wsym wl ll).

  Lemma wsym_ok : forall k, 0 <= k < NZ -> 0 <= wsym k < nsyms ty /\ LofS ll (wsym k) = len_at k.
  Proof.
    intros k Hk. pose proof (wsym_spec ll Hll k) as WS. rewrite <- Ewl in WS. specialize (WS Hk). destruct WS as [A B].
    split; [lia | exact B].
  Qed.

  Lemma here_shape : forall k x, 0 <= k < NZ ->
    (islong k = false -> x < 2 ^ root) -> (islong k = true -> 2 ^ root <= x) ->
    entry_shape ty root (used (NZ - 1)) x (here wl ll root ty k).
  Proof.
    intros k x Hk Hs Hlg. pose proof (root_range wl HW HL root Hroot HM1) as RR.
    pose proof (wsym_ok k Hk) as [SR SL]. pose proof (len_at_spec wl HW HL k Hk) as [L _].
    unfold here. destruct (entry ty (wsym k)) as [op val] eqn:E.
    pose proof (entry_sym_entry ty (wsym k) ltac:(lia)) as [E1 E2]. rewrite E in E1, E2. cbn [fst snd] in E1, E2.
    pose proof (sym_entry_range ty (wsym k) SR) as [B1 B2].
    left. exists (wsym k), (len_at k). split; [exact SR|]. split; [exact L|].
    rewrite code_op_pack, code_val_pack, code_bits_pack. rewrite E1. split; [reflexivity|].
    rewrite <- E2. split; [apply wrap16_small; rewrite E2; lia|].
    unfold ItDefs.drop. destruct (islong k) eqn:HLg.
    - right. pose proof HLg as H'. unfold ItDefs.islong in H'. apply Z.ltb_lt in H'.
      rewrite wrap8_small by lia. specialize (Hlg eq_refl). repeat split; lia.
    - left. pose proof HLg as H'. unfold ItDefs.islong in H'. apply Z.ltb_ge in H'.
      rewrite Z.sub_0_r, wrap8_small by lia. specialize (Hs eq_refl). repeat split; lia.
  Qed.

  Lemma fill_shape : forall k i v, 0 <= k < NZ -> In (i, v) (fill_writes wl ll root ty table k) ->
    entry_shape ty root (used (NZ - 1)) (i - table) v.
  Proof.
    intros k i v Hk Hin. pose proof (fill_writes_range wl ll root ty table HW HL Hroot HM1 HK k i v Hk Hin) as R.
    pose proof (curr_range wl HW HL root Hroot HM1 k Hk) as [C1 [C2 C3]].
    apply (In_fill_writes wl ll root ty table HW HL Hroot HM1 HK k i v ltac:(lia)) in Hin as [-> _].
    pose proof (lay_inv wl HW HL root Hroot HM1 k Hk) as [LS LL].
    apply here_shape; [exact Hk| |].
    - intros HS. destruct (LS HS) as [En [Ec Eu]]. rewrite En, Ec in R. lia.
    - intros HLg. destruct (LL HLg) as [N1 _]. lia.
  Qed.

  Lemma link_shape : forall k i v, 0 <= k < NZ -> In (i, v) (link_writes wl root ty table k) ->
    entry_shape ty root (used (NZ - 1)) (i - table) v.
  Proof.
    intros k i v Hk Hin. pose proof (root_range wl HW HL root Hroot HM1) as RR. pose proof (MAXL_spec wl HW HL) as [MM _].
    apply (In_link_writes wl root ty table HW HL Hroot HM1 HK) in Hin as (Hk1 & N & _ & -> & ->).
    pose proof (newtable_long wl HW HL root Hroot HM1 (k + 1) N) as Lg.
    pose proof (lay_inv wl HW HL root Hroot HM1 (k + 1) ltac:(lia)) as [_ LL]. destruct (LL Lg) as (N1 & N2 & N3 & N4 & N5).
    pose proof (used_mono wl HW HL root Hroot HM1 (k + 1) (NZ - 1) ltac:(lia) ltac:(lia)) as UM.
    pose proof (Pfx_bound wl HW HL root Hroot HM1 HK (k + 1) ltac:(lia)). pose proof (Pfx_nonneg wl HW HL root Hroot HM1 (k + 1) ltac:(lia)).
    pose proof (rev_bound root (Pfx wl root (k + 1)) ltac:(lia)) as RB.
    pose proof (pow2_le_15 (curr (k + 1)) ltac:(lia)).
    right; left. rewrite code_op_pack, code_val_pack, code_bits_pack.
    rewrite !wrap8_small by lia. rewrite wrap16_small by lia. repeat split; lia.
  Qed.

  Lemma trips_shape : forall i v, In (i, v) (trips_writes wl ll root ty table NZ) ->
    entry_shape ty root (used (NZ - 1)) (i - table) v.
  Proof.
    ltac2:(KReplay.run1 (kr_t_ItShape ()) [] "p%1p'2g000PS10Q10g009WS11g00PoQ10Q10O2S12g00QOS13Q10Q10f1f0O4g00Qop,2wlp,2llp,4rootp,2typ,5tableg00SJS14p,2wlO1O6S15O3g00T[p,2wlp,2HWp,2HLp,3HM1O4g0056S16g00V0S17g00GES18O1Q14p,2wlO1O2g004[S19Q11Q12Q13Q10Q10f3f2O4S1:Q15O3g00VNS1;Q10Q10Q19Q19Q16g005RS1<f0O2g0060S1=f0Q14p,2wlO1O2O2S1>Q11Q12Q13Q10Q10f5f4O4g00VhS1?p,2wlp,2llp,4rootp,2typ,5tablef0O6S1@O3O2i201kpB0120O2S1ApB1000S1BQ1;Q10Q10Q19Q1>Q11Q12Q13Q10Q10f4f3O4S1CQ1@O3O2pB0120O2Q11Q12Q1CQ15O3S1DpB1000Q1DQ1;Q10Q10Q19Q1>Q11Q12Q13Q10Q10f6f5O4Q1@O3O2pB0120S1EO2pB1000g00XBp,2wlp,2llp,4rootp,2typ,5tablep,2HWp,2HLp,5Hrootp,3HM1p,2HKQ14p,2wlO1Q1:g00<Mg001MS1Fg000nS1Gg0074Q10p,2wlO2S1Hg00YaS1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1Ig00Z@O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1JO3Q1FQ10g00=4S1KQ1HO1S1LQ17g00F`S1MQ1MQ1MQ1MQ18O1O1O1O1O1S1NO3S1Og00=TQ1GQ10Q1FQ1GO1Q1KQ1FQ10O1Q1GQ1Gg00Z_Q1FQ10Q1Kf1O1Q1Kf0O1O3Q1FQ1Gf1f0O3g00[<f1f0O2O3i211ypB0121i221xpB0122Q1HQ1Lg00>[S1PQ10Q1LO2Q1JQ1NQ1PQ10Q1NO2O<p,2HLO4Q1Og00?5Q1HO1Q16Q1<Q1LO2g00[_Q17Q1MQ18O1O1S1Qg00\GS1Rp,2wlO1O2Q1=Q1<Q1QO2Q16Q1<Q1Rp,2wlO1O2Q1=Q1<g00]ZQ1QQ1Rp,2wlO1O2S1SO2pB1000pB1000Q16Q1<Q1QO2S1Tg00^7S1Ug00^SQ1QQ1Rp,2wlO1f1O3pB0000i232HapB0123Q1TQ1UQ16Q1<Q1SO2pB1000pB1123Q10g00?Zg00@:S1VO1g0000Q1VO1g00ADQ10f1O2g00AbQ10O1g00B@g00BdS1WQ10O1g00COS1Xg00CnS1YQ1Yg00DNS1Zg00DnS1[Q1WQ10O1Q1XQ1YQ1YQ1Zg00ERS1\Q10g00O@S1]Q10Q17Q18O1O2g00J8S1^g00F=Q10Q18O2S1_O4g00I6S1`O7g00IVQ1YO1Q1[Q1WQ10O1Q1XQ1YQ1YQ1ZQ1\Q10Q1]Q10Q1<O2Q1^Q1_O4Q1`O7O8g00KCQ1WQ10O1Q1ZO2g00Kef0f2Q1Pg001gS1ag004;S1bO2Q1FQ1ag00LWf0f2O2Q1bO3dg00MCQ10Q1<f1O3O4i244__ffpB2124i258__varmappB2125i265__witpB2126i274__x1pB0127Q10Q16Q17Q18O1f0O2Q16Q1<f1O2S1cpB1000pB1127f0Q14p,2wlO1f5O2i287__arithpB2128i296__sat2pB2129i2:6__sat3pB212:i2;4cstrpB212;i2<3HL0pB212<O=f1n2001000000120000000Q1Bf0f2O1Q1AQ1;Q10Q1Eg00_7S1dp,2typ,4rootg00`kp,2wlp,4rootg00b>S1eQ14p,2wlO1Q17Q18O1O2O3S1fQ1ef6p,5tableO2f5O5f0Q10Q19Q1>Q11Q12Q13Q10Q10f8f7O4Q1@O3O2Q19Q19Q1cQ1=f1Q14p,2wlO1O2O2Q11Q12Q13Q10Q10f9f8O4Q1?p,2wlp,2llp,4rootp,2typ,5tablef1O6S1gO3Q1dp,2typ,4rootQ1fQ1ef:p,5tableO2f9O5f0Q19Q16Q1<f3O2Q1=f3Q14p,2wlO1O2O2Q11Q12Q13Q10Q10f<f;O4Q1?p,2wlp,2llp,4rootp,2typ,5tablef4O6O3Q10Q12Q19Q11Q12f0Q1gO3g007TS1hQ11Q12f1g00b[S1ip,2wlp,2llp,4rootp,2typ,5tablef2O6O3Q11Q12f1g00d5S1jp,2wlp,4rootp,2typ,5tablef2O5O3O2pB1000S1kQ1hQ11Q12f0Q1ip,2wlp,2llp,4rootp,2typ,5tablef1O6O3Q11Q12f0Q1jp,2wlp,4rootp,2typ,5tablef1O5O3O2Q11Q12f1Q1?p,2wlp,2llp,4rootp,2typ,5tablef2O6O3S1lpB1000Q1lQ1hQ11Q12f2Q1ip,2wlp,2llp,4rootp,2typ,5tablef3O6O3Q11Q12f2Q1jp,2wlp,4rootp,2typ,5tablef3O5O3O2pB1000g00eOp,2wlp,2llp,4rootp,2typ,5tablep,2HWp,2HLp,5Hrootp,3HM1p,2HKf1f0O<f1n2001000000120000000i2=1ppB012=pB0120Q10Q12Q1kpB112=pB1120f0f6Q13Q10Q10f>f=O4S1mf1O3Q1hQ11Q12Q1mQ1ip,2wlp,2llp,4rootp,2typ,5tablef6O6O3Q11Q12Q1mQ1jp,2wlp,4rootp,2typ,5tablef6O5O3O2Q1hQ11Q12Q13Q10Q10f?f>O4S1nQ1ip,2wlp,2llp,4rootp,2typ,5tablef7O6O3Q11Q12Q1nQ1jp,2wlp,4rootp,2typ,5tablef7O5O3Q1dp,2typ,4rootQ1fQ1ef@p,5tableO2f?O5f0Q11Q12Q13Q10Q10f@f?O4S1oQ1ip,2wlp,2llp,4rootp,2typ,5tablef8O6O3g00fmf9fAf@f5f0O5i2>3HinpB012>f0O1Q11Q12Q1oQ1jp,2wlp,4rootp,2typ,5tablef8O5O3g00hMf9fAf@f5f0O5pB012>f0O1n200100000021000010000pB212>i2?2H0pB212?pB012>i2@2HkpB012@f1f0O2n2001000000121000000pB012?pB0120f1f0O2n2001000000121122000pB212>pB212?i2A1HpB212ApB012>i2B1vpB012Bi2C1ipB012Co").
Qed.
End Shape.
