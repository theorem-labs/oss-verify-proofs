(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_drep.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 77 of its 561 lines of code are new or changed and 77 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 4 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)




From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image Arr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P Require Import Z_kit Z_dview.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_Z_drep () := "I47Corelib7Numbers7BinNums1Z00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z2ltK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P6Z_drep8Z_tr_rod:zforall_ltC47Corelib4Init9Datatypes4andbC56Stdlib6ZArith6BinInt1Z3lebC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_getC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=length_code_aC56Stdlib6ZArith6BinInt1Z3ltbK47Corelib7Numbers7BinNums8positive01K47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I47Corelib4Init5Logic2eq00C46Stdlib5Lists4List7forallbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P7Z_dview4zseqC46Stdlib4Bool4Bool=andb_true_iffC56Stdlib6ZArith6BinInt1Z6leb_leC56Stdlib6ZArith6BinInt1Z6ltb_ltK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega7EnvRing5PExpr01K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega5Tauto8GFormula05C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;dist_code_aC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=base_length_aK46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t01C56Stdlib6ZArith6BinInt1Z8ltb_specI47Corelib4Init9Datatypes8BoolSpec00C56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z6shiftrC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;base_dist_aK46Stdlib9micromega5Tauto8GFormula03C47Corelib4Init5Logic8eq_ind_rC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z3powK47Corelib4Init5Logic3and01C56Stdlib6ZArith6BinInt1Z7div_posC56Stdlib6ZArith6BinInt1ZBdiv_lt_upper_boundK46Stdlib9micromega7EnvRing5PExpr05C56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z:mul_div_leC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegK47Corelib4Init9Datatypes4list02K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01C56Stdlib6ZArith6BinInt1Z?shiftr_div_pow2C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState6d_code".

Module Z_tr_rod.


From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image Arr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P Require Import Z_kit Z_dview.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface DeflateState.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).


Definition Z_DIST_CODE : Z := 0x11ab0.        
Definition Z_LENGTH_CODE : Z := 0x11cb0.      
Definition Z_STATIC_LTREE : Z := 0x11db0.     
Definition Z_STATIC_DTREE : Z := 0x12230.     
Definition Z_EXTRA_LBITS : Z := 0x122a8.      
Definition Z_EXTRA_DBITS : Z := 0x1231c.      
Definition Z_BL_ORDER : Z := 0x123e0.         
Definition Z_BASE_LENGTH : Z := 0x123f4.      
Definition Z_BASE_DIST : Z := 0x12468.        


Lemma u16ro_read : forall m A ws (i : Z) w a,
  bytes_at psegs m A (u16s ws) -> nth_error ws (Z.to_nat i) = Some w -> 0 <= i -> a = wa (A + 2 * i) ->
  ov_read_bytes psegs m a 2 = Some (le2 w).
Proof.
  intros m A ws i w a Hb Hn Hi ->.
  destruct (u16s_split _ _ _ Hn) as (pre & post & E & Hlen & Eu & Hlu).
  replace (2 * i) with (Z.of_nat (2 * Z.to_nat i)) by lia.
  rewrite (bytes_at_ov_read psegs m A (u16s ws) (2 * Z.to_nat i) 2 Hb).
  2:{ rewrite Eu, !length_app, length_le2, Hlu. lia. }
  rewrite Eu, skipn_app, skipn_all2, Hlu, Nat.sub_diag by lia. rewrite skipn_O, app_nil_l.
  rewrite firstn_app, firstn_all2 by (rewrite length_le2; lia).
  rewrite length_le2, Nat.sub_diag, firstn_O, app_nil_r. reflexivity.
Qed.

Lemma u32ro_read : forall m A ws (i : Z) w a,
  bytes_at psegs m A (u32s ws) -> nth_error ws (Z.to_nat i) = Some w -> 0 <= i -> a = wa (A + 4 * i) ->
  ov_read_bytes psegs m a 4 = Some (le4 w).
Proof.
  intros m A ws i w a Hb Hn Hi ->.
  destruct (u32s_split _ _ _ Hn) as (pre & post & E & Hlen & Eu & Hlu).
  replace (4 * i) with (Z.of_nat (4 * Z.to_nat i)) by lia.
  rewrite (bytes_at_ov_read psegs m A (u32s ws) (4 * Z.to_nat i) 4 Hb).
  2:{ rewrite Eu, !length_app, length_le4, Hlu. lia. }
  rewrite Eu, skipn_app, skipn_all2, Hlu, Nat.sub_diag by lia. rewrite skipn_O, app_nil_l.
  rewrite firstn_app, firstn_all2 by (rewrite length_le4; lia).
  rewrite length_le4, Nat.sub_diag, firstn_O, app_nil_r. reflexivity.
Qed.


Ltac rod_tac := intros m MI; apply ro_bytes_at; [exact MI| unfold Z_DIST_CODE, Z_LENGTH_CODE, Z_STATIC_LTREE, Z_STATIC_DTREE, Z_EXTRA_LBITS, Z_EXTRA_DBITS, Z_BL_ORDER, Z_BASE_LENGTH, Z_BASE_DIST; lia
  | vm_compute; intros; discriminate | apply ro_bytes_b_sound; vm_compute; reflexivity].

Lemma rod_dist_code : forall m, mem_inv psegs m -> bytes_at psegs m Z_DIST_CODE (av8 dist_code_a 512).
Proof. rod_tac. Qed.
Lemma rod_length_code : forall m, mem_inv psegs m -> bytes_at psegs m Z_LENGTH_CODE (av8 length_code_a 256).
Proof. rod_tac. Qed.
Lemma rod_bl_order : forall m, mem_inv psegs m -> bytes_at psegs m Z_BL_ORDER (av8 bl_order_a 19).
Proof. rod_tac. Qed.
Lemma rod_static_ltree : forall m, mem_inv psegs m -> bytes_at psegs m Z_STATIC_LTREE (u16s (avct static_ltree_fc static_ltree_dl 288)).
Proof. rod_tac. Qed.
Lemma rod_static_dtree : forall m, mem_inv psegs m -> bytes_at psegs m Z_STATIC_DTREE (u16s (avct static_dtree_fc static_dtree_dl 30)).
Proof. rod_tac. Qed.
Lemma rod_extra_lbits : forall m, mem_inv psegs m -> bytes_at psegs m Z_EXTRA_LBITS (u32s (av32 extra_lbits_a 29)).
Proof. rod_tac. Qed.
Lemma rod_extra_dbits : forall m, mem_inv psegs m -> bytes_at psegs m Z_EXTRA_DBITS (u32s (av32 extra_dbits_a 30)).
Proof. rod_tac. Qed.
Lemma rod_base_length : forall m, mem_inv psegs m -> bytes_at psegs m Z_BASE_LENGTH (u32s (av32 base_length_a 29)).
Proof. rod_tac. Qed.
Lemma rod_base_dist : forall m, mem_inv psegs m -> bytes_at psegs m Z_BASE_DIST (u32s (av32 base_dist_a 30)).
Proof. rod_tac. Qed.




Lemma zforall_lt : forall (P : Z -> bool) n, forallb P (zseq n) = true -> forall i, 0 <= i < n -> P i = true.
Proof.
  intros P n H i Hi. rewrite forallb_forall in H. apply H. eapply nth_error_In. apply (zseq_nth n i Hi).
Qed.

Ltac ztab_tac n P H :=
  let X := fresh "X" in
  pose proof (zforall_lt P n ltac:(vm_compute; reflexivity) _ H) as X; cbv beta in X;
  repeat (apply andb_true_iff in X; let Y := fresh "Y" in destruct X as [X Y]);
  repeat match goal with
  | Y : (_ <=? _) = true |- _ => apply Z.leb_le in Y
  | Y : (_ <? _) = true |- _ => apply Z.ltb_lt in Y
  | Y : Bool.eqb _ _ = true |- _ => apply Bool.eqb_prop in Y
  end.

Lemma length_code_range : forall lc, 0 <= lc < 256 -> 0 <= arr_get length_code_a lc < 29.
Proof. ltac2:(KReplay.run1 (kr_t_Z_drep ()) [] "p%1p'2g0000S10g000NS11g000iS12g001ES13f0O2g001cS14f0g002?S15g002]S16Q16Q16Q16Q16Q16Q16Q16g003BS17O1O1O1O1O1O1O1O1O1S18O2O2g003gQ10g005IS19g005gS1:Q13g006DS1;Q10g007ZS1<f0O3S1=O2g009<S1>Q1=Q15g009YS1?Q16Q1?Q1?Q17O1O1O1O1O1S1@O2O2i201ipB0120S1AQ18g00:>g00:XS1Bg00;8S1CO2S1Dg00;XS1EQ1Bg00<2Q10Q1Ag00<NQ18O1O3Q1CO3df1f0O5Q1EQ1BQ1Af1O1Q1CO3Q1BQ1BQ11Q1EQ1BQ19f1f0O2Q1CO3Q11Q1EQ1Bf2Q1CO3S1FQ1EQ1Bf1Q1CO3S1GO2pB1000S1HQ11Q1GQ1EQ1Bf0Q1CO3O2Q1EQ1BQ19f2f1O2Q1CO3S1IpB1000Q1IQ11Q1EQ1Bf3Q1CO3Q1FO2pB1000g00=bf1f0O2f1n2001000000120000000i212b2pB0121i222b1pB0122Q1BQ1BQ1HpB1121pB1122f0Q1:Q13Q1;Q10Q1<f3O3S1JO2S1KQ1>Q1JQ1@O2S1Lf1O3Q11Q1EQ1BQ1KQ1CO3Q1EQ1BQ1LQ1CO3O2Q11Q1EQ1BQ1:Q13Q1;Q10Q1<f4O3S1MO2Q1CO3Q1EQ1BQ1>Q1MQ1@O2Q1CO3Q11Q12Q13Q1;Q10Q1<f5O3S1NO2Q14Q1NQ1@O2O2f0Q1EQ1BQ1:Q13Q1;Q10Q1<f6O3O2Q1CO3Q1EQ1BQ1>Q1;Q10Q1<f7O3Q1@O2Q1CO3Q10Q10Q11Q1EQ1BQ1:f1f0O2Q1CO3Q12f2f1O2pB1000S1OQ12f1f0O2Q1EQ1BQ1:f2f1O2Q1CO3S1PpB1000Q1PQ12f3f2O2pB1000g00>Cf1f0O2f1n2001000000120000000i231mpB0123i241npB0124Q10Q10Q1OpB1123pB1124f0Q13Q1;Q10Q1<f9O3S1Qf2O3Q12Q13Q1QO2Q10Q10Q11Q1EQ1BQ1>f1f0O2Q1CO3Q14f2f1O2pB1000S1RQ14f1f0O2Q1EQ1BQ1>f2f1O2Q1CO3S1SpB1000Q1SQ14f3f2O2pB1000g00>cf1f0O2f1n2001000000120000000pB0123pB0124Q10Q10Q1RpB1123pB1124f0Q1;Q10Q1<f;O3S1TQ1@f3O3Q14Q1TQ1@O2Q10g00?Cg00?cS1UO1g00@OQ1UO1g00@oQ10f1O2g00AMQ10O1g00AkS1Vg00BOS1WQ10O1g00C:S1Xg00CYS1YQ1Yg00D9S1Zg00DYS1[Q1WQ10O1Q1XQ1YQ1YQ1Zg00E=S1\Q10g00EhQ10Q17O2S1]g00FKg00G2S1^Q10Q1@O2O4g00GUS1_O7S1`g00H5S1aQ1YO1Q1VQ1WQ10O1Q1XQ1YQ1YQ1ZQ1[Q1WQ10O1Q1XQ1YQ1YQ1ZQ1\Q10Q1^Q10Q13O2g00HWQ1]O4Q1_O7S1bQ1aQ1YO1g00I>Q1WQ10O1Q1XQ1YQ1YQ1ZQ1bQ1`O7O8O8g00IbQ1WQ10O1Q1ZO2g00JDf0f2Q1DQ1EQ1Bg00K6f0f2O2Q1CO3dg00KbQ10Q13f1O3O4i254__ffpB2125i268__varmappB2126i275__witpB2127i284__x1pB0128Q10Q14f0Q1@O2Q12Q13f1O2Q11Q12Q13f2O2Q14f2Q1@O2O2pB1000pB1000pB1128f0Q1;Q10Q1<f=O3f1f3O3i297__arithpB2129i2:1YpB212:i2;2H0pB212;i2<1XpB212<pB212;pB012:pB012<f1f0O2n2001000000121000000pB212<pB212;pB212<i2=1HpB012=i2>2lcpB012>o").
Qed.

Lemma dist_code_range : forall i, 0 <= i < 512 -> 0 <= arr_get dist_code_a i < 30.
Proof. ltac2:(KReplay.run1 (kr_t_Z_drep ()) [] "p%1p'2g0000S10g000NS11g000iS12g001ES13f0O2g001cS14f0g002?S15g002]S16Q16Q16Q16Q16Q16Q16Q16Q16g003BS17O1O1O1O1O1O1O1O1O1O1S18O2O2g003gQ10g005IS19g005gS1:Q13g006DS1;Q10g00LAS1<f0O3S1=O2g009<S1>Q1=Q15Q16g009YS1?Q1?Q1?Q17O1O1O1O1O1S1@O2O2i201ipB0120S1AQ18g00:>g00:XS1Bg00;8S1CO2S1Dg00;XS1EQ1Bg00<2Q10Q1Ag00<NQ18O1O3Q1CO3df1f0O5Q1EQ1BQ1Af1O1Q1CO3Q1BQ1BQ11Q1EQ1BQ19f1f0O2Q1CO3Q11Q1EQ1Bf2Q1CO3S1FQ1EQ1Bf1Q1CO3S1GO2pB1000S1HQ11Q1GQ1EQ1Bf0Q1CO3O2Q1EQ1BQ19f2f1O2Q1CO3S1IpB1000Q1IQ11Q1EQ1Bf3Q1CO3Q1FO2pB1000g00=bf1f0O2f1n2001000000120000000i212b2pB0121i222b1pB0122Q1BQ1BQ1HpB1121pB1122f0Q1:Q13Q1;Q10Q1<f3O3S1JO2S1KQ1>Q1JQ1@O2S1Lf1O3Q11Q1EQ1BQ1KQ1CO3Q1EQ1BQ1LQ1CO3O2Q11Q1EQ1BQ1:Q13Q1;Q10Q1<f4O3S1MO2Q1CO3Q1EQ1BQ1>Q1MQ1@O2Q1CO3Q11Q12Q13Q1;Q10Q1<f5O3S1NO2Q14Q1NQ1@O2O2f0Q1EQ1BQ1:Q13Q1;Q10Q1<f6O3O2Q1CO3Q1EQ1BQ1>Q1;Q10Q1<f7O3Q1@O2Q1CO3Q10Q10Q11Q1EQ1BQ1:f1f0O2Q1CO3Q12f2f1O2pB1000S1OQ12f1f0O2Q1EQ1BQ1:f2f1O2Q1CO3S1PpB1000Q1PQ12f3f2O2pB1000g00>Cf1f0O2f1n2001000000120000000i231mpB0123i241npB0124Q10Q10Q1OpB1123pB1124f0Q13Q1;Q10Q1<f9O3S1Qf2O3Q12Q13Q1QO2Q10Q10Q11Q1EQ1BQ1>f1f0O2Q1CO3Q14f2f1O2pB1000S1RQ14f1f0O2Q1EQ1BQ1>f2f1O2Q1CO3S1SpB1000Q1SQ14f3f2O2pB1000g00>cf1f0O2f1n2001000000120000000pB0123pB0124Q10Q10Q1RpB1123pB1124f0Q1;Q10Q1<f;O3S1TQ1@f3O3Q14Q1TQ1@O2Q10g00?Cg00?cS1UO1g00@OQ1UO1g00@oQ10f1O2g00AMQ10O1g00AkS1Vg00BOS1WQ10O1g00C:S1Xg00CYS1YQ1Yg00D9S1Zg00DYS1[Q1WQ10O1Q1XQ1YQ1YQ1Zg00E=S1\Q10g00EhQ10Q17O2S1]g00FKg00G2S1^Q10Q1@O2O4g00GUS1_O7S1`g00H5S1aQ1YO1Q1VQ1WQ10O1Q1XQ1YQ1YQ1ZQ1[Q1WQ10O1Q1XQ1YQ1YQ1ZQ1\Q10Q1^Q10Q13O2g00HWQ1]O4Q1_O7S1bQ1aQ1YO1g00I>Q1WQ10O1Q1XQ1YQ1YQ1ZQ1bQ1`O7O8O8g00IbQ1WQ10O1Q1ZO2g00JDf0f2Q1DQ1EQ1Bg00K6f0f2O2Q1CO3dg00KbQ10Q13f1O3O4i254__ffpB2125i268__varmappB2126i275__witpB2127i284__x1pB0128Q10Q14f0Q1@O2Q12Q13f1O2Q11Q12Q13f2O2Q14f2Q1@O2O2pB1000pB1000pB1128f0Q1;Q10Q1<f=O3f1f3O3i297__arithpB2129i2:1YpB212:i2;2H0pB212;i2<1XpB212<pB212;pB012:pB012<f1f0O2n2001000000121000000pB212<pB212;pB212<i2=1HpB012=pB0120o").
Qed.


Lemma extra_lbits_facts : forall c, 0 <= c < 29 ->
  0 <= arr_get extra_lbits_a c <= 5 /\ 0 <= arr_get base_length_a c <= 255
  /\ (negb (arr_get extra_lbits_a c =? 0) = ((8 <=? c) && (c <=? 27))).
Proof.
  intros c H.
  ztab_tac 29 (fun c => (0 <=? arr_get extra_lbits_a c) && (arr_get extra_lbits_a c <=? 5) && (0 <=? arr_get base_length_a c) && (arr_get base_length_a c <=? 255)
                        && Bool.eqb (negb (arr_get extra_lbits_a c =? 0)) ((8 <=? c) && (c <=? 27))) H.
  split; [lia|]. split; [lia|]. assumption.
Qed.


Lemma extra_dbits_facts : forall c, 0 <= c < 30 ->
  0 <= arr_get extra_dbits_a c <= 13 /\ 0 <= arr_get base_dist_a c <= 24576
  /\ (negb (arr_get extra_dbits_a c =? 0) = (4 <=? c)).
Proof.
  intros c H.
  ztab_tac 30 (fun c => (0 <=? arr_get extra_dbits_a c) && (arr_get extra_dbits_a c <=? 13) && (0 <=? arr_get base_dist_a c) && (arr_get base_dist_a c <=? 24576)
                        && Bool.eqb (negb (arr_get extra_dbits_a c =? 0)) (4 <=? c)) H.
  split; [lia|]. split; [lia|]. assumption.
Qed.

Lemma length_base_le : forall lc, 0 <= lc < 256 -> arr_get base_length_a (arr_get length_code_a lc) <= lc.
Proof. ltac2:(KReplay.run1 (kr_t_Z_drep ()) [] "p%1p'2g0000S10g000NS11g000iS12g001ES13f0O2g001cf0g002?g002]S14Q14Q14Q14Q14Q14Q14Q14g003BS15O1O1O1O1O1O1O1O1O1S16O2O2g003gQ10g005gS17g006DS18Q10g00MaS19Q18Q10g007ZS1:f0O3O3f0O2i201ipB0120S1;Q16g00:>g00:XS1<g00;8S1=O2S1>g00;XS1?Q1<g00<2Q10Q1;g00<NQ16O1O3Q1=O3df1f0O5Q1?Q1<Q1;f1O1Q1=O3Q10Q10Q11Q1?Q1<Q17f1f0O2Q1=O3Q12f2f1O2pB1000S1@Q12f1f0O2Q1?Q1<Q17f2f1O2Q1=O3S1ApB1000Q1AQ12f3f2O2pB1000g00>Cf1f0O2f1n2001000000120000000i211mpB0121i221npB0122Q10Q10Q1@pB1121pB1122f0Q18Q10Q19Q18Q10Q1:f3O3O3S1Bf3f1O3Q12Q1Bf3O2Q10Q10g00?Cg00?cS1CO1g00@OQ1CO1g00OCQ10g00@oQ10f2O2f1g00OaQ10O1O4g00AMQ10O1g00Akg00BOS1DQ10O1g00C:S1Eg00CYS1FQ1Fg00D9S1Gg00DYQ1DQ10O1Q1EQ1FQ1FQ1Gg00E=Q10g00EhS1HQ10Q15O2g00HWQ1HQ10Q14Q15O1O2O4g00GUO7S1Ig00H5Q1FO1Q1IO8g00IbQ1DQ10O1Q1GO2g00JDf0f2Q1>Q1?Q1<g00K6f0f2O2Q1=O3dg00KbQ10Q13f1O3O4i234__ffpB2123i248__varmappB2124i255__witpB2125i264__x1pB0126i274__x2pB0127Q10Q10Q12f0f1O2Q12f1f2O2pB1000pB1126pB1127f0f5Q18Q10Q19Q18Q10Q1:f5O3O3f1O3i287__arithpB2128i291XpB2129i2:2H0pB212:pB2129i2;1HpB012;i2<2lcpB012<o").
Qed.

Lemma dist_base_le : forall d, 0 <= d < 32768 -> 0 <= d_code d < 30 /\ arr_get base_dist_a (d_code d) <= d.
Proof.
  ltac2:(KReplay.run1 (kr_t_Z_drep ()) [] "p%1p%2p'2g0000S10g000NS11g000iS12g001ES13f0O2S14g001cS15f0g002?S16g002]S17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17g003BS18O1O1S19O1O1O1O1O1S1:O1S1;O1O1O1O1O1O1O1O1S1<O2S1=O2g00P?f1Q16Q1;O1S1>O2g00PaS1?Q15f1Q1>O2Q12Q1>f1O2g009<S1@f1Q1>O2O3Q1@f2Q1>O2g00:XS1AQ1?Q15f3Q1>O2Q12Q1>f3O2Q11Q11Q12Q13Q1AQ10f1g006DS1BQ10g00LAS1Cf5O3Q1BQ10Q1Cg00QES1DQ1>g00Qbf5Q16g009YS1EQ1EQ18O1O1S1FO1S1GO2S1HO2O3n0100000020000S1IO2Q15Q1IQ16Q17Q1EQ1FO1O1O1S1JO2O2Q12Q1BQ10g00RBS1KQ1IO3f5O2O2f1Q15f4Q1>O2p-0Q10g00?CS1Lg00?cS1MO1g00@OS1NQ1MO1g00@oS1OQ10f1O2S1Pg00AMS1QQ10O1g00AkS1Rg00BOS1SQ10O1g00C:S1Tg00CYS1UQ1Ug00D9S1Vg00DYS1WQ1SQ10O1Q1TQ1UQ1UQ1Vg00E=S1XQ10g00EhS1YQ10Q18O2S1Zg00FKS1[g00G2S1\Q10Q1>O2S1]O4g00GUS1^O7S1_g00H5S1`Q1UO1Q1RQ1SQ10O1Q1TQ1UQ1UQ1Vg00I>S1aQ1SQ10O1Q1TQ1UQ1UQ1VQ1WQ1SQ10O1Q1TQ1UQ1UQ1VQ1XQ10Q1\Q10Q13O2S1bg00HWS1cQ1ZO4Q1^O7S1dg00SbS1eQ1SQ10O1Q1TQ1UQ1UQ1Vf3O6S1fO7S1gQ1`Q1UO1Q1aQ1SQ10O1Q1TQ1UQ1UQ1VQ1dQ1_O7O8O8g00IbQ1SQ10O1Q1VO2S1hg00JDf0f2g00:>Q1Ag00;8S1iO2S1jg00;XS1kQ1Ag00K6f0f2O2Q1iO3dg00KbQ10Q13f1O3O4S1li204__ffpB2120i218__varmappB2121i225__witpB2122i234__x1pB0123i244__p1pB0124p-0Q10Q15f0Q1>O2Q11Q12Q13f1O2S1mf2O2Q11Q12Q13f2O2S1nQ15f2Q1>O2O2pB1000pB1000pB1123pB1124f0Q15f6Q1<O2S1of6f1f5O4i257__arithpB2125Q11Q12Q13f5O2S1pQ15f5Q1>O2O2g003gS1qQ10g005IS1rQ1rg005gS1sQ13Q1BQ10Q1Cf0O3S1tO2Q1@Q1tQ1JO2O2Q1sQ1BQ10Q1KQ1tO3f0O2O2i261ipB0126S1uQ1>Q1jQ1kQ1Ag00<2S1vQ10Q1ug00<NQ1>O1S1wO3Q1iO3df6f0O5Q1kQ1AQ1uf6O1Q1iO3Q1AQ1AQ11Q1kQ1AQ1rf1f0O2Q1iO3Q11Q1kQ1Af2Q1iO3S1xQ1kQ1Af1Q1iO3S1yO2pB1000S1zQ11Q1yQ1kQ1Af0Q1iO3O2Q1kQ1AQ1rf2f1O2Q1iO3S1{pB1000Q1{Q11Q1kQ1Af3Q1iO3Q1xO2pB1000g00=bf1f0O2f1n2001000000120000000i272b2pB0127i282b1pB0128S1|Q1AQ1AQ1zpB1127pB1128S1}f0Q1rQ1sQ13Q1BQ10Q1Cf8O3S1~O2Q1@Q1~Q1JO2O2S20Q1sQ1BQ10Q1KQ1~O3f8O2S21f1O3Q11Q1kQ1AQ20Q1iO3Q1kQ1AQ21Q1iO3O2Q11Q1kQ1AQ1rQ1sQ13Q1BQ10Q1Cf9O3S22O2Q1@Q22Q1JO2O2Q1iO3Q1kQ1AQ1sQ1BQ10Q1KQ22O3f9O2Q1iO3Q11Q11Q12Q13Q1BQ10Q1Cf:O3S23O2Q15Q23Q1JO2O2Q12Q1BQ10Q1KQ23O3f:O2O2f0Q1kQ1AQ1rQ1sQ13Q1BQ10Q1Cf;O3S24O2Q1@Q24Q1JO2O2Q1iO3Q1kQ1AQ1sQ1BQ10Q1KQ1BQ10Q1Cf<O3O3f<O2Q1iO3Q1|Q1}f0Q1sQ13Q1BQ10Q1Cf>O3S25O2S26Q1@Q25Q1JO2S27f2O3Q11Q1kQ1AQ26Q1iO3Q1kQ1AQ27Q1iO3O2Q11Q1kQ1AQ1sQ13Q1BQ10Q1Cf?O3S28O2Q1iO3Q1kQ1AQ1@Q28Q1JO2Q1iO3Q11Q11Q12Q13Q1BQ10Q1Cf@O3S29O2Q15Q29Q1JO2O2Q12Q1BQ10Q1KQ29O3f@O2O2f0Q1kQ1AQ1sQ13Q1BQ10Q1CfAO3O2Q1iO3Q1kQ1AQ1@Q1BQ10Q1CfBO3Q1JO2Q1iO3Q10Q10Q11Q1kQ1AQ1sf1f0O2Q1iO3Q12f2f1O2pB1000S2:Q12f1f0O2Q1kQ1AQ1sf2f1O2Q1iO3S2;pB1000Q2;Q12f3f2O2pB1000g00>Cf1f0O2f1n2001000000120000000i291mpB0129i2:1npB012:S2<Q10Q10Q2:pB1129pB112:S2=f0Q1BQ10Q1KQ1BQ10Q1CfDO3O3S2>fDf7O3Q12Q2>fDO2Q2<Q2=f0Q13Q1BQ10Q1CfFO3S2?f4O3Q12Q13Q2?O2Q10Q10Q11Q1kQ1AQ1@f1f0O2Q1iO3Q15f2f1O2pB1000S2@Q15f1f0O2Q1kQ1AQ1@f2f1O2Q1iO3S2ApB1000Q2AQ15f3f2O2pB1000g00>cf1f0O2f1n2001000000120000000pB0129pB012:S2BQ10Q10Q2@pB1129pB112:S2Cf0Q1BQ10Q1CfHO3S2DQ1Jf5O3Q15Q2DQ1JO2Q10Q10Q10Q1LQ1MO1Q1NQ1MO1g00OCS2EQ10Q1OQ10f2O2f1Q1OQ10f3O2S2FO4Q1QQ10O1Q1RQ1SQ10O1Q1TQ1UQ1UQ1VQ1WQ1SQ10O1Q1TQ1UQ1UQ1VQ1XQ10Q1YQ10Q17Q18O1O2S2GQ1cQ1YQ10Q1EQ18O1O2S2HO4Q1^O7S2IQ1`Q1UO1Q1RQ1SQ10O1Q1TQ1UQ1UQ1VQ1WQ1SQ10O1Q1TQ1UQ1UQ1VQ1XQ10Q1ZQ1[Q1\Q10Q1JO2O4Q1^O7S2JQ1`Q1UO1Q1RQ1SQ10O1Q1TQ1UQ1UQ1VQ1dQ1`Q1UO1Q1aQ1SQ10O1Q1TQ1UQ1UQ1VQ1aQ1SQ10O1Q1TQ1UQ1UQ1VQ1dQ2JO7Q2IO7S2KO8O8O8Q1hQ1lpB2120pB2121pB2122pB0123i2;4__x2pB012;i2<4__x3pB012<Q10Q10Q10Q12f1f2O2Q15f1Q1JO2S2LQ1nQ11Q11Q12Q13f3O2Q15f3Q1JO2O2Q12f4f5O2O2pB1000pB1000pB1000pB1123pB112;pB112<f0fJQ1BQ10Q1KQ1BQ10Q1CfJO3S2MO3Q2Mf5f1f3O6pB2125i2=2Y0pB212=i2>2H0pB212>i2?1XpB212?pB212>i2@1YpB212@pB212>pB012=pB012?f1f0O2n2001000000121000000pB212?pB212>pB012@pB012?f1f0O2n2001000000121000000pB212?pB212>pB212?i2A2H1pB212Ai2B1CpB012Bf0O1Q12Q1>f4O2g00TFQ10g00TdS2Nf5g00UAQ16Q17Q18O1O1Q1GO2O2Q10Q11Q11Q12Q13Q1BQ10Q1CQ1DQ1>f0O2O3S2OO2Q15Q2OQ1JO2O2Q12Q1BQ10Q1KQ2OO3S2Pf6O2O2i2C1zpB012Cg00U^Q12Q13Q2Nf5Q16Q1:O1S2QO2S2RO2S2SQ15Q2RQ1>O2S2Tg00V9f5Q2Qp-0Q10Q1LQ1MO1Q1NQ1MO1Q1PQ1QQ10O1Q1RQ1SQ10O1Q1TQ1UQ1UQ1VQ1gQ1`Q1UO1Q1dO8Q1hQ1lpB2120pB2121pB2122pB0123pB0124p-0Q10Q11Q14f1O2Q1mpB1000pB1123pB1124f0Q1of6f5O3pB2125Q1LQ1MO1Q1NQ1MO1g00OaS2UQ10O1Q1QQ10O1Q1WQ1SQ10O1Q1TQ1UQ1UQ1VQ1XQ10Q1bQ1[Q1\Q10Q2QO2S2VO4Q1^O7Q1hQ1lpB2120pB2121pB2122Q15Q13Q2QO2f0pB2125S2WO4g00VZf5Q2QQ1>Q2Wp-0Q10Q1LQ1MO1Q1NQ1MO1Q1PQ1QQ10O1Q1RQ1SQ10O1Q1TQ1UQ1UQ1VQ1aQ1SQ10O1Q1TQ1UQ1UQ1VQ1fQ1WQ1SQ10O1Q1TQ1UQ1UQ1VQ1XQ10Q1ZQ1[Q1\Q10Q1<O2O4Q1^O7O7Q1`Q1UO1Q1WQ1SQ10O1Q1TQ1UQ1UQ1VQ1XQ10Q1ZQ1[g00WFS2XQ10Q2VQ1]O3O4Q1^O7O8Q1hQ1lpB2120pB2121pB2122pB0123pB0124p-0Q10Q11f1Q1=O2Q15f1g00WiS2YQ2QQ1>O2O2pB1000pB1123pB1124f0Q12Q13f6O2S2Zf6f5O3pB2125O5O4Q11Q2SQ2TO2g00XFf6Q2Qg00XjS2[f6Q2QO2Q2ZQ12Q13Q2QO2S2\Q12Q13Q2Nf8Q2QO2O2pB1000pB1000Q2Wi2D6__sat2pB212DO3Q12Q2YQ2QQ2Nf6Q2QO2O2f6O2Q1qQ10Q1rQ1rQ1sQ13Q2OO2Q1@Q2OQ1JO2O2Q1sQ2PQ2YQ2Qf0O2O2O2pB0126S2]Q1>Q1jQ1kQ1AQ1vQ10Q2]Q1wO3Q1iO3dQ2Nf7Q2QO2S2^f1O5Q1kQ1AQ2]Q2^O1Q1iO3Q1|Q1}f0Q1rQ1sQ13Q1BQ10Q1CQ1DQ1>Q2Nf9Q2QO2S2_O2O3S2`O2Q1@Q2`Q1JO2O2S2aQ1sQ1BQ10Q1KQ2`O3Q2YQ2QQ2_O2O2S2bf1O3Q11Q1kQ1AQ2aQ1iO3Q1kQ1AQ2bQ1iO3O2Q11Q1kQ1AQ1rQ1sQ13Q1BQ10Q1CQ1DQ1>Q2Nf:Q2QO2S2cO2O3S2dO2Q1@Q2dQ1JO2O2Q1iO3Q1kQ1AQ1sQ1BQ10Q1KQ2dO3Q2YQ2QQ2cO2O2Q1iO3Q11Q11Q12Q13Q1BQ10Q1CQ1DQ1>Q2Nf;Q2QO2O2O3S2eO2Q15Q2eQ1JO2O2Q12Q1BQ10Q1KQ2eO3f;O2O2f0Q1kQ1AQ1rQ1sQ13Q1BQ10Q1CQ1DQ1>Q2Nf<Q2QO2O2O3S2fO2Q1@Q2fQ1JO2O2Q1iO3Q1kQ1AQ1sQ1BQ10Q1KQ1BQ10Q1CQ1DQ1>Q2Nf=Q2QO2S2gO2O3O3Q2YQ2QQ2gO2O2Q1iO3Q1|Q1}f0Q1sQ13Q1BQ10Q1CQ1DQ1>Q2Nf?Q2QO2O2O3S2hO2S2iQ1@Q2hQ1JO2S2jf2O3Q11Q1kQ1AQ2iQ1iO3Q1kQ1AQ2jQ1iO3O2Q11Q1kQ1AQ1sQ13Q1BQ10Q1CQ1DQ1>Q2Nf@Q2QO2O2O3S2kO2Q1iO3Q1kQ1AQ1@Q2kQ1JO2Q1iO3Q11Q11Q12Q13Q1BQ10Q1CQ1DQ1>Q2NfAQ2QO2O2O3S2lO2Q15Q2lQ1JO2O2Q12Q1BQ10Q1KQ2lO3fAO2O2f0Q1kQ1AQ1sQ13Q1BQ10Q1CQ1DQ1>Q2NfBQ2QO2O2O3O2Q1iO3Q1kQ1AQ1@Q1BQ10Q1CQ1DQ1>Q2NfCQ2QO2O2O3Q1JO2Q1iO3Q2<Q2=f0Q1BQ10Q1KQ1BQ10Q1CQ1DQ1>Q2NfEQ2QO2S2mO2O3O3S2nQ2YQ2QQ2mO2S2of7O3Q12Q2nQ2oO2Q2<Q2=f0Q13Q1BQ10Q1CQ1DQ1>Q2NfGQ2QO2O2O3S2pf4O3Q12Q13Q2pO2Q2BQ2Cf0Q1BQ10Q1CQ1DQ1>Q2NfIQ2QO2O2O3S2qQ1Jf5O3Q15Q2qQ1JO2Q2[fJQ2QO2Q12Q13fJO2Q2\Q12Q13Q2NfLQ2QO2S2rO2pB1000pB1000p-0Q10Q10Q10Q10g00Y[Q1Mg00Z;g00ZgS2sQ10g00[PS2tQ10g00\9S2uQ2uQ2uQ2uQ2ug00\XS2vO1O1S2wO1O1O1O2Q2sQ10Q2tQ10Q2wO2Q2tQ10Q2vO2O3O3g00]7O2Q1LQ1MO1O3Q1NQ1MO1Q2EQ10Q2EQ10Q1OQ10f4O2f2Q2UQ10O1O4f1Q2FO4Q1QQ10O1Q1RQ1SQ10O1Q1TQ1UQ1UQ1VQ1WQ1SQ10O1Q1TQ1UQ1UQ1VQ1XQ10Q2GQ1cQ2XQ10Q2VQ1YQ10Q19O2O3S2xO4Q1^O7Q1`Q1UO1Q1RQ1SQ10O1Q1TQ1UQ1UQ1VQ2JQ1`Q1UO1Q1RQ1SQ10O1Q1TQ1UQ1UQ1VQ1dQ1`Q1UO1Q1RQ1SQ10O1Q1TQ1UQ1UQ1VQ1WQ1SQ10O1Q1TQ1UQ1UQ1VQ1XQ10Q2xQ1cQ2HO4Q1^O7Q1`Q1UO1Q1RQ1SQ10O1Q1TQ1UQ1UQ1VQ1aQ1SQ10O1Q1TQ1UQ1UQ1VQ1WQ1SQ10O1Q1TQ1UQ1UQ1VQ1XQ10Q1bQ1cQ2HO4Q1^O7Q1eQ1SQ10O1Q1TQ1UQ1UQ1Vf6O6O7Q1`Q1UO1Q2KO8O8O8O8O8Q1hQ1lpB2120pB2121pB2122pB0123pB012;pB012<i2E4__x4pB012EpB0124p-0Q10Q10Q10Q10Q12f1Q2YQ2Qf3O2O2Q2LQ1nQ12Q2YQ2Qf6O2f5O2Q11Q2Zf8O2Q11Q11Q1pQ15f5Q1JO2O2Q12f6f7O2O2pB1000pB1000pB1000pB1000pB1000pB1123pB112;pB112<pB112EpB1124f0Q15fLQ1<O2Q2rfLQ1BQ10Q1KQ1BQ10Q1CQ1DQ1>Q2rO2O3S2yO3Q2yf6f2f4fEfKO:pB2125pB212DpB212=pB212>pB212?pB212>pB212@pB212>pB012=pB012?f1f0O2n2001000010121000000pB212?pB212>pB012@pB012?f1f0O2n2111000010121000000pB212?pB212>pB212?i2F2LEpB212FpB212AQ1Hg00]cf5Q1GQ1LQ1MO1Q1NQ1MO1Q2UQ10O1Q1QQ10O1Q1WQ1SQ10O1Q1TQ1UQ1UQ1VQ1XQ10Q1bQ1cQ1\Q10Q1GO2O4Q1^O7Q1hQ1lpB2120pB2121pB2122Q12Q13Q1GO2f0pB2125O3O6pB012Bf0O1i2G1bn200212G00001021100011000i2H2b0pB212HpB212GQ11Q11Q12Q13g00^LS2zf1O1O2Q15Q2zf1O1Q1JO2O2Q12Q1BQ10Q1KQ2zf1O1O3f1O2O2ei2I1HpB012Ii2J1dpB012Jo").
Qed.
End Z_tr_rod.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).




Definition Z_ZCALLOC : Z := 0x19f7c.       
Definition Z_ZCFREE : Z := 0x19f8c.        
Definition Z_SL_DESC : Z := 0x29008.       
Definition Z_SD_DESC : Z := 0x29028.       
Definition Z_SBL_DESC : Z := 0x29048.      

Notation DS_SIZE := 5968 (only parsing).
Notation DS_WIN := 65536 (only parsing).            
Notation DS_NPREV := 32768 (only parsing).          
Notation DS_NHEAD := 32768 (only parsing).          
Notation DS_PEND := 65536 (only parsing).           


Definition Z_ERRMSG_PTRS : list Z := [0x1040a; 0x105fc; 0x1038c; 0x10486; 0x103f5; 0x1030d; 0x104c9; 0x104bc; 0x10583; 0x1038c].
Definition msg_ptr (k : Z) : Z := if k <? 0 then 0 else nth (Z.to_nat k) Z_ERRMSG_PTRS 0.




Definition cell_sim (c c' : cell) : Prop :=
  match c, c' with
  | C8 v, C8 v' => v = v'
  | C4 v, C4 v' => le4 v = le4 v'
  
  | C4 v, CB n' bs' => n' = 4%nat /\ bs' = le4 v
  | C2 v, C2 v' => le2 v = le2 v'
  | C1 b, C1 b' => b = b'
  | CB n bs, CB n' bs' => n = n' /\ bs = bs'
  | _, _ => False
  end.
Fixpoint cells_sim (cs cs' : list cell) : Prop :=
  match cs, cs' with
  | [], [] => True
  | c :: r, c' :: r' => cell_sim c c' /\ cells_sim r r'
  | _, _ => False
  end.

Lemma cell_sim_props : forall c c', cell_sim c c' -> cbytes c' = cbytes c /\ csize c' = csize c /\ (cell_wf c -> cell_wf c').
Proof.
  intros [v|v|v|b|n bs] [v'|v'|v'|b'|n' bs'] H; unfold cell_sim in H; try (exfalso; exact H); cbn [cbytes csize cell_wf].
  - subst. auto.
  - rewrite H. auto.
  - destruct H as [-> ->]. split; [reflexivity|]. split; [reflexivity|]. intros _. apply length_le4.
  - rewrite H. auto.
  - subst. auto.
  - destruct H as [-> ->]. auto.
Qed.

Lemma cells_sim_props : forall cs cs', cells_sim cs cs' ->
  cells_bytes cs' = cells_bytes cs /\ cells_size cs' = cells_size cs /\ (cells_wf cs -> cells_wf cs').
Proof.
  induction cs as [|c cs IH]; intros [|c' cs'] H; cbn [cells_sim] in H; try (exfalso; exact H); [auto|].
  destruct H as [H1 H2]. destruct (cell_sim_props _ _ H1) as (A1 & A2 & A3). destruct (IH _ H2) as (B1 & B2 & B3).
  cbn [cells_bytes cells_size cells_wf]. rewrite A1, A2, B1, B2.
  split; [reflexivity|]. split; [reflexivity|]. intros [W1 W2]. split; [apply A3; exact W1| apply B3; exact W2].
Qed.

Lemma rw_cells_sim : forall m A cs cs', rw_cells psegs m A cs -> cells_sim cs cs' -> rw_cells psegs m A cs'.
Proof.
  intros m A cs cs' H S. destruct (cells_sim_props _ _ S) as (B & Z & W).
  destruct H as [[Hwf Hb] Hw]. split; [split; [apply W; exact Hwf| rewrite B; exact Hb]| rewrite Z; exact Hw].
Qed.




Record dlay : Type := mkDL {
  dl_S : Z;      
  dl_As : Z;     
  dl_Aw : Z;     
  dl_Ap : Z;     
  dl_Ah : Z;     
  dl_Ab : Z;     
  dl_NI : Z;     
  dl_NO : Z      
}.


Definition dfoot (L : dlay) : list ivl :=
  [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + DS_SIZE); (dl_Aw L, dl_Aw L + DS_WIN); (dl_Ap L, dl_Ap L + 2 * DS_NPREV);
   (dl_Ah L, dl_Ah L + 2 * DS_NHEAD); (dl_Ab L, dl_Ab L + DS_PEND)].


Definition blk_ok (A n : Z) : Prop := 0 < A /\ A mod 16 = 0 /\ A + n < 2^62 /\ (A + n <= 0x10000 \/ 0x5b000 <= A).
Definition apart (A n B k : Z) : Prop := A + n <= B \/ B + k <= A.

Record dlay_ok (L : dlay) : Prop := mkDLok {
  lo_s : blk_ok (dl_As L) DS_SIZE;
  lo_w : blk_ok (dl_Aw L) DS_WIN;
  lo_p : blk_ok (dl_Ap L) (2 * DS_NPREV);
  lo_h : blk_ok (dl_Ah L) (2 * DS_NHEAD);
  lo_b : blk_ok (dl_Ab L) DS_PEND;
  lo_S : 0 < dl_S L /\ dl_S L mod 8 = 0 /\ dl_S L + 112 < 2^63;
  lo_sw : apart (dl_As L) DS_SIZE (dl_Aw L) DS_WIN;
  lo_sp : apart (dl_As L) DS_SIZE (dl_Ap L) (2 * DS_NPREV);
  lo_sh : apart (dl_As L) DS_SIZE (dl_Ah L) (2 * DS_NHEAD);
  lo_sb : apart (dl_As L) DS_SIZE (dl_Ab L) DS_PEND;
  lo_wp : apart (dl_Aw L) DS_WIN (dl_Ap L) (2 * DS_NPREV);
  lo_wh : apart (dl_Aw L) DS_WIN (dl_Ah L) (2 * DS_NHEAD);
  lo_wb : apart (dl_Aw L) DS_WIN (dl_Ab L) DS_PEND;
  lo_ph : apart (dl_Ap L) (2 * DS_NPREV) (dl_Ah L) (2 * DS_NHEAD);
  lo_pb : apart (dl_Ap L) (2 * DS_NPREV) (dl_Ab L) DS_PEND;
  lo_hb : apart (dl_Ah L) (2 * DS_NHEAD) (dl_Ab L) DS_PEND;
  lo_Ss : apart (dl_S L) 112 (dl_As L) DS_SIZE;
  lo_Sw : apart (dl_S L) 112 (dl_Aw L) DS_WIN;
  lo_Sp : apart (dl_S L) 112 (dl_Ap L) (2 * DS_NPREV);
  lo_Sh : apart (dl_S L) 112 (dl_Ah L) (2 * DS_NHEAD);
  lo_Sb : apart (dl_S L) 112 (dl_Ab L) DS_PEND
}.


Definition dlay_below (L : dlay) (lo hi : Z) : Prop :=
  0x5b000 <= lo /\ dl_As L + DS_SIZE <= lo /\ dl_Aw L + DS_WIN <= lo /\ dl_Ap L + 2 * DS_NPREV <= lo /\ dl_Ah L + 2 * DS_NHEAD <= lo
  /\ dl_Ab L + DS_PEND <= lo /\ hi <= dl_S L.


Definition RELRO_LO : Z := 0x28f18.
Definition RELRO_HI : Z := 0x29100.
Definition relro_clean (m : mem) : Prop := forall a : word, RELRO_LO <= bv_unsigned a < RELRO_HI -> m a = None.

Lemma relro_clean_munch : forall W m m', relro_clean m -> munch W m m' -> disjoint_from W RELRO_LO (RELRO_HI - RELRO_LO) -> relro_clean m'.
Proof.
  intros W m m' H MU D a Ha. rewrite (MU a); [apply H; exact Ha|].
  eapply disjoint_outside; [exact D| lia].
Qed.




Section Groups.
Variable m : mem.
Variable L : dlay.
Variable s : deflate_state.


Definition dsA_cells (h1 h2 h3 h4 h5 : list byte) : list cell :=
  [C8 (wz (dl_S L));                        
   C4 (wz (ds_status s)); CB 4 h1;          
   C8 (wz (dl_Ab L));                       
   C8 (wz (ds_pending_buf_size s));         
   C8 (wz (dl_Ab L + ds_pending_out s));    
   C8 (wz (ds_pending s));                  
   C4 (wz (ds_wrap s)); CB 4 h2;            
   C8 (wz (ds_gzhead s));                   
   C8 (wz (ds_gzindex s));                  
   C1 (Z_to_bv 8 (ds_method s)); CB 3 h3;   
   C4 (wz (ds_last_flush s));               
   C4 (wz (ds_w_size s));                   
   C4 (wz (ds_w_bits s));                   
   C4 (wz (ds_w_mask s)); CB 4 h4;          
   C8 (wz (dl_Aw L));                       
   C8 (wz (ds_window_size s));              
   C8 (wz (dl_Ap L));                       
   C8 (wz (dl_Ah L));                       
   C4 (wz (ds_ins_h s));                    
   C4 (wz (ds_hash_size s));                
   C4 (wz (ds_hash_bits s));                
   C4 (wz (ds_hash_mask s));                
   C4 (wz (ds_hash_shift s)); CB 4 h5;      
   C8 (wz (ds_block_start s));              
   C4 (wz (ds_match_length s));             
   C4 (wz (ds_prev_match s));               
   C4 (wz (ds_match_available s));          
   C4 (wz (ds_strstart s));                 
   C4 (wz (ds_match_start s));              
   C4 (wz (ds_lookahead s));                
   C4 (wz (ds_prev_length s));              
   C4 (wz (ds_max_chain_length s));         
   C4 (wz (ds_max_lazy_match s));           
   C4 (wz (ds_level s));                    
   C4 (wz (ds_strategy s));                 
   C4 (wz (ds_good_match s));               
   C4 (wz (ds_nice_match s))].              
Definition dsA : Prop := exists h1 h2 h3 h4 h5, rw_cells psegs m (dl_As L) (dsA_cells h1 h2 h3 h4 h5).


Definition dsB_cells (h1 h2 h3 : list byte) : list cell :=
  [C8 (wz (dl_As L + 212));  C4 (wz (ds_l_max_code s));  CB 4 h1; C8 (wz Z_SL_DESC);     
   C8 (wz (dl_As L + 2504)); C4 (wz (ds_d_max_code s));  CB 4 h2; C8 (wz Z_SD_DESC);     
   C8 (wz (dl_As L + 2748)); C4 (wz (ds_bl_max_code s)); CB 4 h3; C8 (wz Z_SBL_DESC)].   
Definition dsB : Prop := exists h1 h2 h3, rw_cells psegs m (dl_As L + 2904) (dsB_cells h1 h2 h3).

Definition dsBi_cells (d1 d2 d3 d4 d5 d6 : word) (h1 h2 h3 : list byte) : list cell :=
  [C8 d1; C4 (wz (ds_l_max_code s));  CB 4 h1; C8 d2;
   C8 d3; C4 (wz (ds_d_max_code s));  CB 4 h2; C8 d4;
   C8 d5; C4 (wz (ds_bl_max_code s)); CB 4 h3; C8 d6].
Definition dsBi : Prop := exists d1 d2 d3 d4 d5 d6 h1 h2 h3, rw_cells psegs m (dl_As L + 2904) (dsBi_cells d1 d2 d3 d4 d5 d6 h1 h2 h3).


Definition dsC_cells : list cell := [C4 (wz (ds_heap_len s)); C4 (wz (ds_heap_max s))].
Definition dsC : Prop := rw_cells psegs m (dl_As L + 5300) dsC_cells.



Definition dsD_cells (h0 h1 h2 h3 h4 : list byte) : list cell :=
  [CB 7 h0;
   C8 (wz (dl_Ab L + ds_lit_bufsize s));    
   C4 (wz (ds_lit_bufsize s));              
   C4 (wz (ds_sym_next s));                 
   C4 (wz (ds_sym_end s)); CB 4 h1;         
   C8 (wz (ds_opt_len s));                  
   C8 (wz (ds_static_len s));               
   C4 (wz (ds_matches s));                  
   C4 (wz (ds_insert s));                   
   C2 (wz (ds_bi_buf s)); CB 2 h2;          
   C4 (wz (ds_bi_valid s));                 
   CB 4 h3; C4 (wz 0);
   C8 (wz (ds_high_water s));               
   CB 4 h4; C4 (wz 0)].
Definition dsD : Prop := exists h0 h1 h2 h3 h4, rw_cells psegs m (dl_As L + 5881) (dsD_cells h0 h1 h2 h3 h4).


Definition dlt : Prop := u16arr psegs m (dl_As L + 212) (avct (ds_dyn_ltree_fc s) (ds_dyn_ltree_dl s) 573).
Definition ddt : Prop := u16arr psegs m (dl_As L + 2504) (avct (ds_dyn_dtree_fc s) (ds_dyn_dtree_dl s) 61).
Definition dbt : Prop := u16arr psegs m (dl_As L + 2748) (avct (ds_bl_tree_fc s) (ds_bl_tree_dl s) 39).
Definition dblc : Prop := u16arr psegs m (dl_As L + 2976) (av16 (ds_bl_count s) 16).
Definition dheap : Prop := u32arr psegs m (dl_As L + 3008) (av32 (ds_heap s) 573).
Definition ddep : Prop := u8arr psegs m (dl_As L + 5308) (av8 (ds_depth s) 573).


Definition dwin : Prop := u8arr psegs m (dl_Aw L) (av8 (ds_window s) DS_WIN).
Definition dprev : Prop := u16arr psegs m (dl_Ap L) (av16 (ds_prev s) DS_NPREV).
Definition dhead : Prop := u16arr psegs m (dl_Ah L) (av16 (ds_head s) DS_NHEAD).
Definition dpend : Prop := u8arr psegs m (dl_Ab L) (av8 (ds_pending_buf s) DS_PEND).
End Groups.


Record dlens (s : deflate_state) : Prop := mkDLens {
  ln_ltf : arr_len (ds_dyn_ltree_fc s) = 573; ln_ltd : arr_len (ds_dyn_ltree_dl s) = 573;
  ln_dtf : arr_len (ds_dyn_dtree_fc s) = 61;  ln_dtd : arr_len (ds_dyn_dtree_dl s) = 61;
  ln_btf : arr_len (ds_bl_tree_fc s) = 39;    ln_btd : arr_len (ds_bl_tree_dl s) = 39;
  ln_blc : arr_len (ds_bl_count s) = 16;      ln_heap : arr_len (ds_heap s) = 573;
  ln_dep : arr_len (ds_depth s) = 573;
  ln_win : arr_len (ds_window s) = DS_WIN;    ln_prev : arr_len (ds_prev s) = DS_NPREV;
  ln_head : arr_len (ds_head s) = DS_NHEAD;   ln_pend : arr_len (ds_pending_buf s) = DS_PEND
}.


Record DSTx (B : mem -> dlay -> deflate_state -> Prop) (m : mem) (L : dlay) (s : deflate_state) : Prop := mkDST {
  st_A : dsA m L s; st_B : B m L s; st_C : dsC m L s; st_D : dsD m L s;
  st_lt : dlt m L s; st_dt : ddt m L s; st_bt : dbt m L s; st_blc : dblc m L s; st_heap : dheap m L s; st_dep : ddep m L s;
  st_win : dwin m L s; st_prev : dprev m L s; st_head : dhead m L s; st_pend : dpend m L s;
  st_lens : dlens s;
  st_lay : dlay_ok L
}.
Definition DST := DSTx dsB.
Definition DSTi := DSTx dsBi.





Definition zs_priv_cells (L : dlay) (msg dt adler : Z) (p3 : list byte) (resv : word) : list cell :=
  [C8 (wz (msg_ptr msg)); C8 (wz (dl_As L)); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0);
   C4 (wz dt); CB 4 p3; C8 (wz adler); C8 resv].


Definition zs_call_cells (L : dlay) (c : cstrm) (p1 p2 p3 : list byte) (resv : word) : list cell :=
  [C8 (wz (dl_NI L + cs_next_in c)); C4 (wz (cs_avail_in c)); CB 4 p1; C8 (wz (cs_total_in c));
   C8 (wz (dl_NO L + Z.of_nat (length (cs_out_rev c)))); C4 (wz (cs_avail_out c)); CB 4 p2; C8 (wz (cs_total_out c))]
  ++ zs_priv_cells L (cs_msg c) (cs_data_type c) (cs_adler c) p3 resv.
Definition dzs (m : mem) (L : dlay) (c : cstrm) : Prop :=
  exists p1 p2 p3 resv, rw_cells psegs m (dl_S L) (zs_call_cells L c p1 p2 p3 resv).


Definition dzq (m : mem) (L : dlay) (z : zstrm) : Prop :=
  exists p3 resv, rw_cells psegs m (dl_S L + 48) (zs_priv_cells L (zs_msg z) (zs_data_type z) (zs_adler z) p3 resv).


Definition zb8 (l : list Z) : list byte := map (Z_to_bv 8) l.
Definition din (m : mem) (L : dlay) (inp : list Z) : Prop := bytes_at psegs m (dl_NI L) (zb8 inp).
Definition outv (rest0 : list byte) (c : cstrm) : list byte := zb8 (rev (cs_out_rev c)) ++ skipn (length (cs_out_rev c)) rest0.
Definition dout (m : mem) (L : dlay) (rest0 : list byte) (c : cstrm) : Prop := u8arr psegs m (dl_NO L) (outv rest0 c).


Lemma outv_emit : forall rest0 c l, (length (cs_out_rev c) + length l <= length rest0)%nat ->
  outv rest0 (cs_emit c l)
  = firstn (length (cs_out_rev c)) (outv rest0 c) ++ zb8 l ++ skipn (length (cs_out_rev c) + length l) (outv rest0 c).
Proof.
  intros rest0 c l H. unfold outv, cs_emit. destruct c as [ci cn ca o cao cti cto cm cd cad]; cbn [cs_out_rev cset_out_rev] in *.
  set (k := length o) in *.
  assert (Lk : length (zb8 (rev o)) = k) by (unfold zb8; rewrite length_map, length_rev; reflexivity).
  rewrite rev_append_rev, rev_app_distr, rev_involutive, length_app, length_rev.
  unfold zb8 at 1. rewrite map_app. fold (zb8 (rev o)). fold (zb8 l).
  rewrite ?firstn_app, ?Lk, ?Nat.sub_diag, ?firstn_O, ?app_nil_r, ?firstn_all2 by lia.
  rewrite skipn_app, Lk, (skipn_all2 (zb8 (rev o))) by lia. cbn [app].
  replace (k + length l - k)%nat with (length l) by lia. rewrite skipn_skipn.
  subst k. rewrite <- app_assoc. reflexivity.
Qed.

Lemma zb8_length : forall l, length (zb8 l) = length l.
Proof. intros. unfold zb8. apply length_map. Qed.
Lemma outv_length : forall rest0 c, (length (cs_out_rev c) <= length rest0)%nat -> length (outv rest0 c) = length rest0.
Proof. intros rest0 c H. unfold outv. rewrite length_app, zb8_length, length_rev, length_skipn. lia. Qed.


Record dio_sep (L : dlay) (nin nout lo : Z) : Prop := mkDio {
  io_ni : 0 < dl_NI L /\ 0 <= nin /\ dl_NI L + nin <= lo;
  io_no : 0 < dl_NO L /\ 0 <= nout /\ dl_NO L + nout <= lo;
  io_img : dl_NO L + nout <= 0x10000 \/ 0x5b000 <= dl_NO L;
  io_io : apart (dl_NI L) nin (dl_NO L) nout;
  io_is : apart (dl_NI L) nin (dl_As L) DS_SIZE;  io_iw : apart (dl_NI L) nin (dl_Aw L) DS_WIN;
  io_ip : apart (dl_NI L) nin (dl_Ap L) (2 * DS_NPREV);  io_ih : apart (dl_NI L) nin (dl_Ah L) (2 * DS_NHEAD);
  io_ib : apart (dl_NI L) nin (dl_Ab L) DS_PEND;
  io_os : apart (dl_NO L) nout (dl_As L) DS_SIZE;  io_ow : apart (dl_NO L) nout (dl_Aw L) DS_WIN;
  io_op : apart (dl_NO L) nout (dl_Ap L) (2 * DS_NPREV);  io_oh : apart (dl_NO L) nout (dl_Ah L) (2 * DS_NHEAD);
  io_ob : apart (dl_NO L) nout (dl_Ab L) DS_PEND
}.

Definition DREP (m : mem) (L : dlay) (s : deflate_state) : Prop := dzs m L (ds_strm s) /\ DST m L s.
Definition DREPq (m : mem) (L : dlay) (s : deflate_state) (z : zstrm) : Prop := dzq m L z /\ DST m L s.




Lemma agree_on_of_munch : forall W m m' A n, munch W m m' -> wmono psegs m m' -> 0 <= A -> A + n <= 2^64 ->
  disjoint_from W A n -> agree_on A (A + n) m m'.
Proof.
  intros W m m' A n MU WM HA Hn D. eapply agree_on_munch; [exact MU| exact WM| exact HA| exact Hn|].
  replace (A + n - A) with n by lia. exact D.
Qed.

Lemma u16arr_bound : forall m A ws, u16arr psegs m A ws -> 0 <= A /\ A + 2 * Z.of_nat (length ws) <= 2^64.
Proof. intros m A ws H. pose proof (u8arr_bound psegs m A _ H) as B. rewrite u16s_length in B. lia. Qed.

Section Frame.
Variables (m m' : mem) (L : dlay) (s : deflate_state).

Lemma dsA_agree : dsA m L s -> agree_on (dl_As L) (dl_As L + 212) m m' -> dsA m' L s.
Proof. intros (h1 & h2 & h3 & h4 & h5 & H) AG. exists h1, h2, h3, h4, h5. apply (rw_cells_agree m); [exact H| exact AG]. Qed.
Lemma dsA_munch : forall W, dsA m L s -> munch W m m' -> wmono psegs m m' -> disjoint_from W (dl_As L) 212 -> dsA m' L s.
Proof.
  intros W H MU WM D. apply dsA_agree; [exact H|]. destruct H as (h1 & h2 & h3 & h4 & h5 & H). pose proof (rw_cells_bound psegs m _ _ H) as B.
  match type of B with context [Z.of_nat ?n] => let v := eval vm_compute in (Z.of_nat n) in change (Z.of_nat n) with v in B end.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.

Lemma dsB_agree : dsB m L s -> agree_on (dl_As L + 2904) (dl_As L + 2904 + 72) m m' -> dsB m' L s.
Proof. intros (h1 & h2 & h3 & H) AG. exists h1, h2, h3. apply (rw_cells_agree m); [exact H| exact AG]. Qed.
Lemma dsB_munch : forall W, dsB m L s -> munch W m m' -> wmono psegs m m' -> disjoint_from W (dl_As L + 2904) 72 -> dsB m' L s.
Proof.
  intros W H MU WM D. apply dsB_agree; [exact H|]. destruct H as (h1 & h2 & h3 & H). pose proof (rw_cells_bound psegs m _ _ H) as B.
  match type of B with context [Z.of_nat ?n] => let v := eval vm_compute in (Z.of_nat n) in change (Z.of_nat n) with v in B end.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.

Lemma dsBi_agree : dsBi m L s -> agree_on (dl_As L + 2904) (dl_As L + 2904 + 72) m m' -> dsBi m' L s.
Proof. intros (d1 & d2 & d3 & d4 & d5 & d6 & h1 & h2 & h3 & H) AG. exists d1, d2, d3, d4, d5, d6, h1, h2, h3. apply (rw_cells_agree m); [exact H| exact AG]. Qed.
Lemma dsBi_munch : forall W, dsBi m L s -> munch W m m' -> wmono psegs m m' -> disjoint_from W (dl_As L + 2904) 72 -> dsBi m' L s.
Proof.
  intros W H MU WM D. apply dsBi_agree; [exact H|]. destruct H as (d1 & d2 & d3 & d4 & d5 & d6 & h1 & h2 & h3 & H). pose proof (rw_cells_bound psegs m _ _ H) as B.
  match type of B with context [Z.of_nat ?n] => let v := eval vm_compute in (Z.of_nat n) in change (Z.of_nat n) with v in B end.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.

Lemma dsC_agree : dsC m L s -> agree_on (dl_As L + 5300) (dl_As L + 5300 + 8) m m' -> dsC m' L s.
Proof. intros H AG. apply (rw_cells_agree m); [exact H| exact AG]. Qed.
Lemma dsC_munch : forall W, dsC m L s -> munch W m m' -> wmono psegs m m' -> disjoint_from W (dl_As L + 5300) 8 -> dsC m' L s.
Proof.
  intros W H MU WM D. apply dsC_agree; [exact H|]. pose proof (rw_cells_bound psegs m _ _ H) as B.
  match type of B with context [Z.of_nat ?n] => let v := eval vm_compute in (Z.of_nat n) in change (Z.of_nat n) with v in B end.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.

Lemma dsD_agree : dsD m L s -> agree_on (dl_As L + 5881) (dl_As L + 5881 + 87) m m' -> dsD m' L s.
Proof. intros (h0 & h1 & h2 & h3 & h4 & H) AG. exists h0, h1, h2, h3, h4. apply (rw_cells_agree m); [exact H| exact AG]. Qed.
Lemma dsD_munch : forall W, dsD m L s -> munch W m m' -> wmono psegs m m' -> disjoint_from W (dl_As L + 5881) 87 -> dsD m' L s.
Proof.
  intros W H MU WM D. apply dsD_agree; [exact H|]. destruct H as (h0 & h1 & h2 & h3 & h4 & H). pose proof (rw_cells_bound psegs m _ _ H) as B.
  match type of B with context [Z.of_nat ?n] => let v := eval vm_compute in (Z.of_nat n) in change (Z.of_nat n) with v in B end.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.

Lemma dlt_agree : dlt m L s -> agree_on (dl_As L + 212) (dl_As L + 212 + 2292) m m' -> dlt m' L s.
Proof. intros H AG. apply (u16arr_agree m); [exact H|]. rewrite avct_length, Z2Nat.id by lia. exact AG. Qed.
Lemma dlt_munch : forall W, dlt m L s -> munch W m m' -> wmono psegs m m' -> disjoint_from W (dl_As L + 212) 2292 -> dlt m' L s.
Proof.
  intros W H MU WM D. apply dlt_agree; [exact H|]. pose proof (u16arr_bound m _ _ H) as B. rewrite avct_length, Z2Nat.id in B by lia.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.

Lemma ddt_agree : ddt m L s -> agree_on (dl_As L + 2504) (dl_As L + 2504 + 244) m m' -> ddt m' L s.
Proof. intros H AG. apply (u16arr_agree m); [exact H|]. rewrite avct_length, Z2Nat.id by lia. exact AG. Qed.
Lemma ddt_munch : forall W, ddt m L s -> munch W m m' -> wmono psegs m m' -> disjoint_from W (dl_As L + 2504) 244 -> ddt m' L s.
Proof.
  intros W H MU WM D. apply ddt_agree; [exact H|]. pose proof (u16arr_bound m _ _ H) as B. rewrite avct_length, Z2Nat.id in B by lia.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.

Lemma dbt_agree : dbt m L s -> agree_on (dl_As L + 2748) (dl_As L + 2748 + 156) m m' -> dbt m' L s.
Proof. intros H AG. apply (u16arr_agree m); [exact H|]. rewrite avct_length, Z2Nat.id by lia. exact AG. Qed.
Lemma dbt_munch : forall W, dbt m L s -> munch W m m' -> wmono psegs m m' -> disjoint_from W (dl_As L + 2748) 156 -> dbt m' L s.
Proof.
  intros W H MU WM D. apply dbt_agree; [exact H|]. pose proof (u16arr_bound m _ _ H) as B. rewrite avct_length, Z2Nat.id in B by lia.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.

Lemma dblc_agree : dblc m L s -> agree_on (dl_As L + 2976) (dl_As L + 2976 + 32) m m' -> dblc m' L s.
Proof. intros H AG. apply (u16arr_agree m); [exact H|]. rewrite av16_length, Z2Nat.id by lia. exact AG. Qed.
Lemma dblc_munch : forall W, dblc m L s -> munch W m m' -> wmono psegs m m' -> disjoint_from W (dl_As L + 2976) 32 -> dblc m' L s.
Proof.
  intros W H MU WM D. apply dblc_agree; [exact H|]. pose proof (u16arr_bound m _ _ H) as B. rewrite av16_length, Z2Nat.id in B by lia.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.

Lemma dheap_agree : dheap m L s -> agree_on (dl_As L + 3008) (dl_As L + 3008 + 2292) m m' -> dheap m' L s.
Proof. intros H AG. apply (u32arr_agree m); [exact H|]. rewrite av32_length, Z2Nat.id by lia. exact AG. Qed.
Lemma dheap_munch : forall W, dheap m L s -> munch W m m' -> wmono psegs m m' -> disjoint_from W (dl_As L + 3008) 2292 -> dheap m' L s.
Proof.
  intros W H MU WM D. apply dheap_agree; [exact H|]. pose proof (u32arr_bound psegs m _ _ H) as B. rewrite av32_length, Z2Nat.id in B by lia.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.

Lemma ddep_agree : ddep m L s -> agree_on (dl_As L + 5308) (dl_As L + 5308 + 573) m m' -> ddep m' L s.
Proof. intros H AG. apply (u8arr_agree m); [exact H|]. rewrite av8_length, Z2Nat.id by lia. exact AG. Qed.
Lemma ddep_munch : forall W, ddep m L s -> munch W m m' -> wmono psegs m m' -> disjoint_from W (dl_As L + 5308) 573 -> ddep m' L s.
Proof.
  intros W H MU WM D. apply ddep_agree; [exact H|]. pose proof (u8arr_bound psegs m _ _ H) as B. rewrite av8_length, Z2Nat.id in B by lia.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.

Lemma dwin_agree : dwin m L s -> agree_on (dl_Aw L) (dl_Aw L + 65536) m m' -> dwin m' L s.
Proof. intros H AG. apply (u8arr_agree m); [exact H|]. rewrite av8_length, Z2Nat.id by lia. exact AG. Qed.
Lemma dwin_munch : forall W, dwin m L s -> munch W m m' -> wmono psegs m m' -> disjoint_from W (dl_Aw L) 65536 -> dwin m' L s.
Proof.
  intros W H MU WM D. apply dwin_agree; [exact H|]. pose proof (u8arr_bound psegs m _ _ H) as B. rewrite av8_length, Z2Nat.id in B by lia.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.

Lemma dprev_agree : dprev m L s -> agree_on (dl_Ap L) (dl_Ap L + 65536) m m' -> dprev m' L s.
Proof. intros H AG. apply (u16arr_agree m); [exact H|]. rewrite av16_length, Z2Nat.id by lia. exact AG. Qed.
Lemma dprev_munch : forall W, dprev m L s -> munch W m m' -> wmono psegs m m' -> disjoint_from W (dl_Ap L) 65536 -> dprev m' L s.
Proof.
  intros W H MU WM D. apply dprev_agree; [exact H|]. pose proof (u16arr_bound m _ _ H) as B. rewrite av16_length, Z2Nat.id in B by lia.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.

Lemma dhead_agree : dhead m L s -> agree_on (dl_Ah L) (dl_Ah L + 65536) m m' -> dhead m' L s.
Proof. intros H AG. apply (u16arr_agree m); [exact H|]. rewrite av16_length, Z2Nat.id by lia. exact AG. Qed.
Lemma dhead_munch : forall W, dhead m L s -> munch W m m' -> wmono psegs m m' -> disjoint_from W (dl_Ah L) 65536 -> dhead m' L s.
Proof.
  intros W H MU WM D. apply dhead_agree; [exact H|]. pose proof (u16arr_bound m _ _ H) as B. rewrite av16_length, Z2Nat.id in B by lia.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.

Lemma dpend_agree : dpend m L s -> agree_on (dl_Ab L) (dl_Ab L + 65536) m m' -> dpend m' L s.
Proof. intros H AG. apply (u8arr_agree m); [exact H|]. rewrite av8_length, Z2Nat.id by lia. exact AG. Qed.
Lemma dpend_munch : forall W, dpend m L s -> munch W m m' -> wmono psegs m m' -> disjoint_from W (dl_Ab L) 65536 -> dpend m' L s.
Proof.
  intros W H MU WM D. apply dpend_agree; [exact H|]. pose proof (u8arr_bound psegs m _ _ H) as B. rewrite av8_length, Z2Nat.id in B by lia.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.

Lemma dzs_agree : forall c, dzs m L c -> agree_on (dl_S L) (dl_S L + 112) m m' -> dzs m' L c.
Proof. intros c (p1 & p2 & p3 & resv & H) AG. exists p1, p2, p3, resv. apply (rw_cells_agree m); [exact H| exact AG]. Qed.
Lemma dzs_munch : forall W c, dzs m L c -> munch W m m' -> wmono psegs m m' -> disjoint_from W (dl_S L) 112 -> dzs m' L c.
Proof.
  intros W c H MU WM D. apply dzs_agree; [exact H|]. destruct H as (p1 & p2 & p3 & resv & H). pose proof (rw_cells_bound psegs m _ _ H) as B.
  match type of B with context [Z.of_nat ?n] => let v := eval vm_compute in (Z.of_nat n) in change (Z.of_nat n) with v in B end.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.
Lemma dzq_agree : forall z, dzq m L z -> agree_on (dl_S L + 48) (dl_S L + 48 + 64) m m' -> dzq m' L z.
Proof. intros z (p3 & resv & H) AG. exists p3, resv. apply (rw_cells_agree m); [exact H| exact AG]. Qed.


Definition ag_blocks : Prop :=
  agree_on (dl_As L) (dl_As L + DS_SIZE) m m' /\ agree_on (dl_Aw L) (dl_Aw L + DS_WIN) m m' /\ agree_on (dl_Ap L) (dl_Ap L + 2 * DS_NPREV) m m'
  /\ agree_on (dl_Ah L) (dl_Ah L + 2 * DS_NHEAD) m m' /\ agree_on (dl_Ab L) (dl_Ab L + DS_PEND) m m'.

Lemma DSTx_agree : forall B, (forall lo hi, B m L s -> dl_As L <= lo -> hi <= dl_As L + DS_SIZE -> (agree_on (dl_As L) (dl_As L + DS_SIZE) m m' -> B m' L s)) ->
  DSTx B m L s -> ag_blocks -> DSTx B m' L s.
Proof.
  intros B HB [] (A0 & A1 & A2 & A3 & A4).   assert (G : forall lo hi, dl_As L <= lo -> hi <= dl_As L + 5968 -> agree_on lo hi m m') by (intros lo hi H1 H2; eapply agree_on_sub; [exact A0| lia| lia]).
  constructor.
  - apply dsA_agree; [assumption| apply G; lia].
  - apply (HB (dl_As L) (dl_As L + 5968)); [assumption| lia| lia| exact A0].
  - apply dsC_agree; [assumption| apply G; lia].
  - apply dsD_agree; [assumption| apply G; lia].
  - apply dlt_agree; [assumption| apply G; lia].
  - apply ddt_agree; [assumption| apply G; lia].
  - apply dbt_agree; [assumption| apply G; lia].
  - apply dblc_agree; [assumption| apply G; lia].
  - apply dheap_agree; [assumption| apply G; lia].
  - apply ddep_agree; [assumption| apply G; lia].
  - apply dwin_agree; assumption.
  - apply dprev_agree; assumption.
  - apply dhead_agree; assumption.
  - apply dpend_agree; assumption.
  - assumption.
  - assumption.
Qed.
Lemma DST_agree : DST m L s -> ag_blocks -> DST m' L s.
Proof.
  apply DSTx_agree. intros lo hi H _ _ AG. apply dsB_agree; [exact H|]. eapply agree_on_sub; [exact AG| lia| lia].
Qed.
Lemma DSTi_agree : DSTi m L s -> ag_blocks -> DSTi m' L s.
Proof.
  apply DSTx_agree. intros lo hi H _ _ AG. apply dsBi_agree; [exact H|]. eapply agree_on_sub; [exact AG| lia| lia].
Qed.

Lemma DREP_agree : DREP m L s -> ag_blocks -> agree_on (dl_S L) (dl_S L + 112) m m' -> DREP m' L s.
Proof. intros [Z D] AB AS. split; [eapply dzs_agree; eauto| apply DST_agree; assumption]. Qed.

Lemma DREPq_agree : forall z, DREPq m L s z -> ag_blocks -> agree_on (dl_S L + 48) (dl_S L + 112) m m' -> DREPq m' L s z.
Proof.
  intros z [Z D] AB AS. split; [eapply dzq_agree; [exact Z|]| apply DST_agree; assumption].
  eapply agree_on_sub; [exact AS| lia| lia].
Qed.
End Frame.


Lemma ag_blocks_munch : forall W m m' L, dlay_ok L -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (dl_As L) DS_SIZE -> disjoint_from W (dl_Aw L) DS_WIN -> disjoint_from W (dl_Ap L) (2 * DS_NPREV) ->
  disjoint_from W (dl_Ah L) (2 * DS_NHEAD) -> disjoint_from W (dl_Ab L) DS_PEND -> ag_blocks m m' L.
Proof.
  intros W m m' L HL MU WM D0 D1 D2 D3 D4.
  destruct (lo_s L HL) as (s1 & _ & s2 & _). destruct (lo_w L HL) as (w1 & _ & w2 & _). destruct (lo_p L HL) as (p1 & _ & p2 & _).
  destruct (lo_h L HL) as (h1 & _ & h2 & _). destruct (lo_b L HL) as (b1 & _ & b2 & _). clear HL.
  unfold ag_blocks in *.
  split; [apply (agree_on_of_munch W); [exact MU|exact WM|lia|lia|exact D0]|].
  split; [apply (agree_on_of_munch W); [exact MU|exact WM|lia|lia|exact D1]|].
  split; [apply (agree_on_of_munch W); [exact MU|exact WM|lia|lia|exact D2]|].
  split; [apply (agree_on_of_munch W); [exact MU|exact WM|lia|lia|exact D3]| apply (agree_on_of_munch W); [exact MU|exact WM|lia|lia|exact D4]].
Qed.


Lemma DST_set_strm : forall B m L s c, (B m L s -> B m L (set_strm s c)) -> DSTx B m L s -> DSTx B m L (set_strm s c).
Proof.
  intros B m L s c HB [HA HB0 HC HD Hlt Hdt Hbt Hblc Hheap Hdep Hwin Hprev Hhead Hpend Hlens Hlay].
  constructor; [exact HA| exact (HB HB0)| exact HC| exact HD| exact Hlt| exact Hdt| exact Hbt| exact Hblc| exact Hheap| exact Hdep
               | exact Hwin| exact Hprev| exact Hhead| exact Hpend| | exact Hlay].
  destruct Hlens as [L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13].
  constructor; [exact L1| exact L2| exact L3| exact L4| exact L5| exact L6| exact L7| exact L8| exact L9| exact L10| exact L11| exact L12| exact L13].
Qed.
