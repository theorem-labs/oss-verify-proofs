(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/ItShape.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InftreesCoverage.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ItDefs.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ItGen.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ItMath.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ItSort.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ItCover.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_ItShape () := "I47Corelib7Numbers7BinNums1Z00C46Stdlib5Lists4List2InI47Corelib4Init9Datatypes4prod00K47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ItDefs<trips_writesC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ItDefs2NZC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ItMath6NZ_posC56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive03I47Corelib4Init5Logic3and00I47Corelib4Init5Logic2ex00K47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z2ltC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ItDefs;trip_writesC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z7ItCover?In_trips_writesC46Stdlib9micromega;ZifyClasses7rew_iffI47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes3nat00C47Corelib4Init9Datatypes6lengthK47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01C56Stdlib6ZArith6BinInt1Z6of_natK47Corelib7Numbers7BinNums8positive02C46Stdlib9micromega;ZifyClasses5mkrelC47Corelib4Init5Logic7iff_symC56Stdlib6ZArith4Znat5Nat2Z7inj_iffK47Corelib4Init5Logic2eq01C56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ItDefs4MAXLC56Stdlib6ZArith6BinInt1Z3powI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z@InftreesCoverage;entry_shapeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ItDefs4usedC56Stdlib6ZArith6BinInt1Z3subI47Corelib4Init5Logic2or00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ItDefs;fill_writesC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ItDefs;link_writesC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z7ItCover>In_trip_writesC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z7ItShape5Shape:fill_shapeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z7ItShape5Shape:link_shape".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Lemma nth_bounded : forall (l : list Z) lo hi k, forallb (fun v => (lo <=? v) && (v <? hi)) l = true ->
  lo <= 0 < hi -> lo <= nth k l 0 < hi.
Proof.
  intros l lo hi k H Hz. destruct (Nat.lt_ge_cases k (length l)) as [Hk|Hk].
  - apply (proj1 (forallb_forall _ _)) with (x := nth k l 0) in H; [|apply nth_In; exact Hk].
    apply Bool.andb_true_iff in H as [A B]. apply Z.leb_le in A. apply Z.ltb_lt in B. lia.
  - rewrite nth_overflow by lia. lia.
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
    ltac2:(KReplay.run1 (kr_t_ItShape ()) [] "p%1p'2g0000S10Q10g000NS11g000eQ10Q10O2S12g001ES13Q10Q10f1f0O4g001ep,2wlp,2llp,4rootp,2typ,5tableg003AS14p,2wlO1O6S15O3g004Sp,2wlp,2HWp,2HLp,3HM1O4g005iS16g006ES17g006cS18O1Q14p,2wlO1O2g007HS19Q11Q12Q13Q10Q10f3f2O4S1:Q15O3g007cS1;Q10Q10Q19Q19Q16g008=S1<f0O2g008[S1=f0Q14p,2wlO1O2O2S1>Q11Q12Q13Q10Q10f5f4O4g0097S1?p,2wlp,2llp,4rootp,2typ,5tablef0O6S1@O3O2i201kpB0120O2S1ApB1000S1BQ1;Q10Q10Q19Q1>Q11Q12Q13Q10Q10f4f3O4S1CQ1@O3O2pB0120O2Q11Q12Q1CQ15O3S1DpB1000Q1DQ1;Q10Q10Q19Q1>Q11Q12Q13Q10Q10f6f5O4Q1@O3O2pB0120S1EO2pB1000g00:Rp,2wlp,2llp,4rootp,2typ,5tablep,2HWp,2HLp,5Hrootp,3HM1p,2HKQ14p,2wlO1Q1:g00<2g00<YS1Fg00=3S1Gg00=RQ10p,2wlO2S1Hg00>2S1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1Ig00>QO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1JO3Q1FQ10g00?0S1KQ1HO1S1LQ17g00?PS1MQ1MQ1MQ1MQ18O1O1O1O1O1S1NO3S1Og00@5Q1GQ10Q1FQ1GO1Q1KQ1FQ10O1Q1GQ1Gg00@ZQ1FQ10Q1Kf1O1Q1Kf0O1O3Q1FQ1Gf1f0O3g00A7f1f0O2O3i211ypB0121i221xpB0122Q1HQ1Lg00AZS1PQ10Q1LO2Q1JQ1NQ1PQ10Q1NO2O<p,2HLO4Q1Og00B4Q1HO1Q16Q1<Q1LO2g00BYQ17Q1MQ18O1O1S1Qg00CAS1Rp,2wlO1O2Q1=Q1<Q1QO2Q16Q1<Q1Rp,2wlO1O2Q1=Q1<g00DUQ1QQ1Rp,2wlO1O2S1SO2pB1000pB1000Q16Q1<Q1QO2S1Tg00E2S1Ug00ENQ1QQ1Rp,2wlO1f1O3pB0000i232HapB0123Q1TQ1UQ16Q1<Q1SO2pB1000pB1123Q10g00F2g00FRS1VO1g00G>Q1VO1g00G^Q10f1O2g00H<Q10O1g00HZg00I>S1WQ10O1g00IiS1Xg00JHS1YQ1Yg00JhS1Zg00KHS1[Q1WQ10O1Q1XQ1YQ1YQ1Zg00KlS1\Q10g00LWS1]Q10Q17Q18O1O2g00M:S1^g00MaQ10Q18O2S1_O4g00NDS1`O7g00NdQ1YO1Q1[Q1WQ10O1Q1XQ1YQ1YQ1ZQ1\Q10Q1]Q10Q1<O2Q1^Q1_O4Q1`O7O8g00OFQ1WQ10O1Q1ZO2g00Ohf0f2Q1Pg00PZS1ag00Q:S1bO2Q1FQ1ag00QZf0f2O2Q1bO3dg00RFQ10Q1<f1O3O4i244__ffpB2124i258__varmappB2125i265__witpB2126i274__x1pB0127Q10Q16Q17Q18O1f0O2Q16Q1<f1O2S1cpB1000pB1127f0Q14p,2wlO1f5O2i287__arithpB2128i296__sat2pB2129i2:6__sat3pB212:i2;4cstrpB212;i2<3HL0pB212<O=f1n2001000000120000000Q1Bf0f2O1Q1AQ1;Q10Q1Eg00ReS1dp,2typ,4rootg00TJp,2wlp,4rootg00U^S1eQ14p,2wlO1Q17Q18O1O2O3S1fQ1ef6p,5tableO2f5O5f0Q10Q19Q1>Q11Q12Q13Q10Q10f8f7O4Q1@O3O2Q19Q19Q1cQ1=f1Q14p,2wlO1O2O2Q11Q12Q13Q10Q10f9f8O4Q1?p,2wlp,2llp,4rootp,2typ,5tablef1O6S1gO3Q1dp,2typ,4rootQ1fQ1ef:p,5tableO2f9O5f0Q19Q16Q1<f3O2Q1=f3Q14p,2wlO1O2O2Q11Q12Q13Q10Q10f<f;O4Q1?p,2wlp,2llp,4rootp,2typ,5tablef4O6O3Q10Q12Q19Q11Q12f0Q1gO3g00V;S1hQ11Q12f1g00VUS1ip,2wlp,2llp,4rootp,2typ,5tablef2O6O3Q11Q12f1g00X0S1jp,2wlp,4rootp,2typ,5tablef2O5O3O2pB1000S1kQ1hQ11Q12f0Q1ip,2wlp,2llp,4rootp,2typ,5tablef1O6O3Q11Q12f0Q1jp,2wlp,4rootp,2typ,5tablef1O5O3O2Q11Q12f1Q1?p,2wlp,2llp,4rootp,2typ,5tablef2O6O3S1lpB1000Q1lQ1hQ11Q12f2Q1ip,2wlp,2llp,4rootp,2typ,5tablef3O6O3Q11Q12f2Q1jp,2wlp,4rootp,2typ,5tablef3O5O3O2pB1000g00YKp,2wlp,2llp,4rootp,2typ,5tablep,2HWp,2HLp,5Hrootp,3HM1p,2HKf1f0O<f1n2001000000120000000i2=1ppB012=pB0120Q10Q12Q1kpB112=pB1120f0f6Q13Q10Q10f>f=O4S1mf1O3Q1hQ11Q12Q1mQ1ip,2wlp,2llp,4rootp,2typ,5tablef6O6O3Q11Q12Q1mQ1jp,2wlp,4rootp,2typ,5tablef6O5O3O2Q1hQ11Q12Q13Q10Q10f?f>O4S1nQ1ip,2wlp,2llp,4rootp,2typ,5tablef7O6O3Q11Q12Q1nQ1jp,2wlp,4rootp,2typ,5tablef7O5O3Q1dp,2typ,4rootQ1fQ1ef@p,5tableO2f?O5f0Q11Q12Q13Q10Q10f@f?O4S1oQ1ip,2wlp,2llp,4rootp,2typ,5tablef8O6O3g00Zjf9fAf@f5f0O5i2>3HinpB012>f0O1Q11Q12Q1oQ1jp,2wlp,4rootp,2typ,5tablef8O5O3g00\Kf9fAf@f5f0O5pB012>f0O1n200100000021000010000pB212>i2?2H0pB212?pB012>i2@2HkpB012@f1f0O2n2001000000121000000pB012?pB0120f1f0O2n2001000000121122000pB212>pB212?i2A1HpB212ApB012>i2B1vpB012Bi2C1ipB012Co").
Qed.
End Shape.
