(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_tr_emit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)


From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_dkit Z_tr_kit Z_tr_rod.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface DeflateState Trees FillWinModel SendModel BitsModel BitsModel2 TrSmallModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_Z_tr_emit () := "I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03I47Corelib7Numbers7BinNums1Z00I47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z6moduloC45stdpp9bitvector;definitions;bv_unsignedC56Stdlib6ZArith6BinInt1Z3powK47Corelib7Numbers7BinNums1Z02C47Corelib4Init5Logic8eq_ind_rC45stdpp9bitvector;definitions7bv_wrapC56Stdlib6ZArith6BinInt1Z6shiftrK47Corelib4Init5Logic2eq01C45stdpp9bitvector;definitions7Z_to_bvC45stdpp9bitvector;definitions@Z_to_bv_unsignedC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface5wrap8C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface6wrap16C47Corelib4Init5Logic6eq_indC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3mulC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegI47Corelib4Init9Datatypes:comparison00C56Stdlib6ZArith6BinInt1Z7compareK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula04I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op201K47Corelib4Init9Datatypes4unit01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC56Stdlib6ZArith6BinInt1Z7mod_modK46Stdlib9micromega5Tauto8GFormula07I47Corelib4Init5Logic5False00C56Stdlib6ZArith6BinInt1Z7add_0_rC56Stdlib6ZArith6BinInt1Z9div_smallC56Stdlib6ZArith6BinInt1Z=mod_pos_boundK46Stdlib9micromega=RingMicromega3Op205C56Stdlib6ZArith6BinInt1Z9div_add_lC56Stdlib6ZArith6BinInt1Z9rem_mul_rC56Stdlib6ZArith6BinInt1Z?shiftr_div_pow2K46Stdlib9micromega=RingMicromega3Op203C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface:wrap16_modC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface9wrap8_modC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib6MState<unsigned_litI47Corelib4Init5Logic3and00K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega5Tauto8GFormula05K47Corelib4Init9Datatypes6option02".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition eA_cells (L : dlay) (s : deflate_state) (PD : Z) (h1 h2 h3 h4 h5 : list byte) : list cell :=
  [C8 (wz (dl_S L)); C4 (wz (ds_status s)); CB 4 h1; C8 (wz (dl_Ab L)); C8 (wz (ds_pending_buf_size s));
   C8 (wz (dl_Ab L + ds_pending_out s)); C8 (wz PD);
   C4 (wz (ds_wrap s)); CB 4 h2; C8 (wz (ds_gzhead s)); C8 (wz (ds_gzindex s)); C1 (Z_to_bv 8 (ds_method s)); CB 3 h3;
   C4 (wz (ds_last_flush s)); C4 (wz (ds_w_size s)); C4 (wz (ds_w_bits s)); C4 (wz (ds_w_mask s)); CB 4 h4;
   C8 (wz (dl_Aw L)); C8 (wz (ds_window_size s)); C8 (wz (dl_Ap L)); C8 (wz (dl_Ah L));
   C4 (wz (ds_ins_h s)); C4 (wz (ds_hash_size s)); C4 (wz (ds_hash_bits s)); C4 (wz (ds_hash_mask s)); C4 (wz (ds_hash_shift s)); CB 4 h5;
   C8 (wz (ds_block_start s)); C4 (wz (ds_match_length s)); C4 (wz (ds_prev_match s)); C4 (wz (ds_match_available s));
   C4 (wz (ds_strstart s)); C4 (wz (ds_match_start s)); C4 (wz (ds_lookahead s)); C4 (wz (ds_prev_length s));
   C4 (wz (ds_max_chain_length s)); C4 (wz (ds_max_lazy_match s)); C4 (wz (ds_level s)); C4 (wz (ds_strategy s));
   C4 (wz (ds_good_match s)); C4 (wz (ds_nice_match s))].

Definition eD_cells (L : dlay) (s : deflate_state) (wbb wbv : word) (h0 h1 h2 h3 h4 : list byte) : list cell :=
  [CB 7 h0; C8 (wz (dl_Ab L + ds_lit_bufsize s)); C4 (wz (ds_lit_bufsize s)); C4 (wz (ds_sym_next s)); C4 (wz (ds_sym_end s)); CB 4 h1;
   C8 (wz (ds_opt_len s)); C8 (wz (ds_static_len s)); C4 (wz (ds_matches s)); C4 (wz (ds_insert s));
   C2 wbb; CB 2 h2; C4 wbv; CB 4 h3; C4 (wz 0); C8 (wz (ds_high_water s)); CB 4 h4; C4 (wz 0)].

Definition EM (m : mem) (L : dlay) (s : deflate_state) (PB : arr) (PD : Z) (wbb wbv : word) : Prop :=
  (exists h1 h2 h3 h4 h5, rw_cells psegs m (dl_As L) (eA_cells L s PD h1 h2 h3 h4 h5))
  /\ (exists h0 h1 h2 h3 h4, rw_cells psegs m (dl_As L + 5881) (eD_cells L s wbb wbv h0 h1 h2 h3 h4))
  /\ u8arr psegs m (dl_Ab L) (av8 PB 65536) /\ arr_len PB = 65536.

Lemma EM_of_groups : forall m L s, dsA m L s -> dsD m L s -> dpend m L s -> arr_len (ds_pending_buf s) = 65536 ->
  EM m L s (ds_pending_buf s) (ds_pending s) (wz (ds_bi_buf s)) (wz (ds_bi_valid s)).
Proof.
  intros m L s (h1 & h2 & h3 & h4 & h5 & HA) (h0 & g1 & g2 & g3 & g4 & HD) HP LN. unfold EM.
  split; [exists h1, h2, h3, h4, h5; exact HA|]. split; [exists h0, g1, g2, g3, g4; exact HD|]. split; [exact HP| exact LN].
Qed.

Lemma EM_to_groups : forall m L s PB PD (wbb wbv : word) BB BV,
  EM m L s PB PD wbb wbv -> le2 wbb = le2 (wz BB) -> le4 wbv = le4 (wz BV) ->
  dsA m L (upd4 s PB PD BB BV) /\ dsD m L (upd4 s PB PD BB BV) /\ dpend m L (upd4 s PB PD BB BV).
Proof.
  intros m L s PB PD wbb wbv BB BV ((h1 & h2 & h3 & h4 & h5 & HA) & (h0 & g1 & g2 & g3 & g4 & HD) & HP & LN) E2 E4.
  split; [|split].
  - exists h1, h2, h3, h4, h5. exact HA.
  - exists h0, g1, g2, g3, g4. unfold dsD_cells, upd4. dsred. eapply rw_cells_sim; [exact HD|].
    unfold eD_cells. cbn [cells_sim cell_sim]. repeat split; try reflexivity; assumption.
  - exact HP.
Qed.

Ltac open_EM H :=
  let hA1 := fresh "hA1" in let hA2 := fresh "hA2" in let hA3 := fresh "hA3" in let hA4 := fresh "hA4" in let hA5 := fresh "hA5" in
  let hD0 := fresh "hD0" in let hD1 := fresh "hD1" in let hD2 := fresh "hD2" in let hD3 := fresh "hD3" in let hD4 := fresh "hD4" in
  let GA := fresh "GA" in let GD := fresh "GD" in let Gp := fresh "Gpend" in let LN := fresh "LNP" in
  destruct H as ((hA1 & hA2 & hA3 & hA4 & hA5 & GA) & (hD0 & hD1 & hD2 & hD3 & hD4 & GD) & Gp & LN);
  unfold eA_cells in GA; unfold eD_cells in GD;
  lazymatch type of Gp with u8arr _ _ _ (av8 ?a ?n) => let LW := fresh "LPB" in pose proof (av8_zlength a n ltac:(lia)) as LW end.

Ltac close_EM GA GD Gp :=
  unfold EM; split; [eexists _, _, _, _, _; unfold eA_cells; close_cells GA|];
  split; [eexists _, _, _, _, _; unfold eD_cells; close_cells GD|];
  split; [exact Gp| rewrite ?arr_len_blit, ?arr_len_set, ?arr_len_fill; first [assumption | lia]].

Lemma swrap_mod : forall (n : N) x k, 0 <= k <= Z.of_N n -> (bv_swrap n x) mod 2^k = x mod 2^k.
Proof.
  intros n x k Hk. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  set (M := 2 ^ Z.of_N n). set (h := M / 2).
  assert (HM : M = 2^(Z.of_N n - k) * 2^k) by (unfold M; rewrite <- Z.pow_add_r by lia; f_equal; lia).
  assert (Hk2 : 0 < 2^k) by (apply Z.pow_pos_nonneg; lia).
  assert (Hr : 0 < 2^(Z.of_N n - k)) by (apply Z.pow_pos_nonneg; lia).
  assert (HMp : 0 < M) by (rewrite HM; apply Z.mul_pos_pos; assumption).
  pose proof (Z.div_mod (x + h) M ltac:(lia)) as D.
  replace ((x + h) mod M - h) with (x + (- ((x + h) / M) * 2^(Z.of_N n - k)) * 2^k).
  - apply Z.mod_add. lia.
  - rewrite HM in D at 1. set (q := (x + h) / M) in *. set (r := 2^(Z.of_N n - k)) in *. set (t := 2^k) in *. clearbody q r t. lia.
Qed.

Lemma lo16_unsigned_wz : forall E, bv_unsigned (wz E) mod 2^16 = E mod 2^16.
Proof. intros. rewrite unsigned_lit_wrap. apply mod_pow2_mod_pow2. lia. Qed.
Lemma lo16_sx16 : forall w : word, bv_unsigned (sx16 w) mod 2^16 = bv_unsigned w mod 2^16.
Proof. intros. unfold sx16. rewrite lo16_unsigned_wz. apply (swrap_mod 16). cbn. lia. Qed.
Lemma lo16_zx16 : forall w : word, bv_unsigned (zx16 w) mod 2^16 = bv_unsigned w mod 2^16.
Proof. intros. unfold zx16. rewrite lo16_unsigned_wz. apply Z.mod_mod. lia. Qed.
Lemma lo16_swrap32 : forall x, (bv_swrap 32 x) mod 2^16 = x mod 2^16.
Proof. intros. apply (swrap_mod 32). cbn. lia. Qed.
Lemma lo16_mod64 : forall x, (x mod 18446744073709551616) mod 2^16 = x mod 2^16.
Proof. intros. change 18446744073709551616 with (2^64). apply mod_pow2_mod_pow2. lia. Qed.
Lemma lo16_lor : forall a b, (Z.lor a b) mod 2^16 = Z.lor (a mod 2^16) (b mod 2^16).
Proof. intros. apply lor_mod_pow2. lia. Qed.
Lemma lo16_shl : forall x k, 0 <= k -> (Z.shiftl x k) mod 2^16 = (Z.shiftl (x mod 2^16) k) mod 2^16.
Proof.
  intros x k Hk. rewrite !Z.shiftl_mul_pow2 by lia. rewrite Z.mul_mod_idemp_l by lia. reflexivity.
Qed.
Lemma lo16_idem : forall x, (x mod 2^16) mod 2^16 = x mod 2^16.
Proof. intros. apply Z.mod_mod. lia. Qed.

Lemma sb_nb_canon : forall s v, 0 <= ds_bi_valid s ->
  BitsModel2.sb_nb s v mod 2^16 = Z.lor (ds_bi_buf s mod 2^16) ((Z.shiftl (v mod 2^16) (ds_bi_valid s)) mod 2^16).
Proof.
  intros s v H. unfold BitsModel2.sb_nb. rewrite !wrap16_mod, lo16_idem, lo16_lor. reflexivity.
Qed.

Lemma lo8_of_lo16 : forall x y, x mod 2^16 = y mod 2^16 -> x mod 2^8 = y mod 2^8.
Proof.
  intros x y H. rewrite <- (mod_pow2_mod_pow2 x 16 8), <- (mod_pow2_mod_pow2 y 16 8) by lia. rewrite H. reflexivity.
Qed.

Lemma or_lh_sllw : forall BB V k, 0 <= k < 32 ->
  bv_unsigned (wz (Z.lor (bv_unsigned (sx16 (wz BB))) (bv_swrap 32 (Z.shiftl V (k mod 32)) mod 18446744073709551616))) mod 2^16
  = Z.lor (BB mod 2^16) ((Z.shiftl (V mod 2^16) k) mod 2^16).
Proof.
  intros BB V k Hk. rewrite lo16_unsigned_wz, lo16_lor, lo16_sx16, lo16_unsigned_wz, lo16_mod64, lo16_swrap32.
  rewrite (Z.mod_small k 32) by lia. rewrite lo16_shl by lia. reflexivity.
Qed.

Lemma lo8_wrap8 : forall x y, x mod 2^16 = y mod 2^16 -> x mod 2^8 = wrap8 y mod 2^8.
Proof. intros x y H. rewrite wrap8_mod, Z.mod_mod by lia. apply lo8_of_lo16. exact H. Qed.
Lemma lo8_wrap8_land : forall x y, x mod 2^16 = y mod 2^16 -> x mod 2^8 = wrap8 (Z.land y 255) mod 2^8.
Proof.
  intros x y H. rewrite wrap8_mod. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. rewrite !Z.mod_mod by lia.
  apply lo8_of_lo16. exact H.
Qed.
Lemma hi8_lo16 : forall (w : word) y, bv_unsigned w mod 2^16 = y mod 2^16 ->
  bv_unsigned (wz (bv_unsigned (Z_to_bv 8 (Z.shiftr (bv_unsigned w) 8)))) mod 2^8 = wrap8 (Z.shiftr (wrap16 y) 8) mod 2^8.
Proof.
  ltac2:(KReplay.run1 (kr_t_Z_tr_emit ()) [] "p%1p%2p'2g0000g000SS10g0011S11Q11Q11Q11Q11Q11g001VS12O1O1O1S13O1S14O1O1S15O1S16O1g002;S17g002YS18Q17g0033S19g003SS1:Q16f1O2g004=S1;g004ZS1<Q11Q12O1O1S1=Q1<Q14O1S1>O2S1?O2Q19f0Q1?O2O3g0058S1@Q17g005VQ10Q13O1S1Ag006<S1BQ1:Q16f2O2Q1<Q13O1S1CO2S1DO2Q17Q18Q17f0Q19Q1BQ1:Q16f3O2S1EQ1CO2S1FQ1;Q1=Q1CO2S1GO2S1HO3i201zpB0120g006\S1IQ17Q19Q1DQ1GO2S1JO2Q1:Q1Ag0076S1KQ1AQ1DO2O2S1Lg007\Q1AQ1DO2O6Q18Q17Q1LQ1JO3Q1@Q17Q1HQ17Q18Q17Q19Q1:Q16Q1KQ16f0O2O2Q1GO2Q19g008KS1MQ1Bg009_S1Nf3O1Q1CO2O1Q1GO2S1OO3pB0120Q1@Q17Q1HQ17Q18Q17Q19f0Q1GO2S1PQ1OO3pB0120Q1@Q17Q1HQ17Q18Q17f0Q1OO3pB0120Q1@Q17Q19Q1BQ1Nf2O1Q1CO2S1QQ1GO2Q17Q18Q17Q19Q1BQ1:Q16f4O2S1RQ1CO2Q1GO2S1SQ1PO3pB0120Q1@Q17Q19f2Q1?O2S1TQ17Q18Q17Q1SQ19Q19Q1Bf0Q1CO2Q1GO2S1UQ1GO2O3pB0120Q1@Q17Q19Q1BQ1TQ1CO2S1VQ1GO2S1WQ17Q18Q17Q1Sf0O3pB0120g00;4S1XQ17Q19Q1EQ1?O2S1YQ17Q18Q17Q1SQ1UO3pB0120Q1@Q17g00;PS1ZQ1EQ1GO2Q17Q18Q17Q1PQ19Q1BQ19Q1RQ1?O2Q1CO2Q1GO2O3pB0120Q1@Q17Q1ZQ1YQ1GO2Q17Q18Q17Q19Q1ZQ1RQ1GO2Q1GO2Q1PO3pB0120Q1EQ17Q1@Q17g00;mS1[Q1Pg00<JS1\Q1GQ19Q1Zf0Q1GO2Q1GO2S1]O2O2S1^Q17Q18Q17Q19Q1Zf1Q1GO2S1_Q1GO2S1`Q1]O3pB0120Q1IQ17Q1RO2Q18Q17f0Q1RO3S1aeS1bQ1ag00<gf1Q1GO2g00=XS1cg00>4S1df1O2S1eQ1cQ1dQ1GO2S1fQ1cQ1dQ1Zf3Q1GO2O2pB1000pB1000g00>RS1gQ1=Q1CO2S1hg00?:S1iQ1dQ1=O2S1jQ1cQ1dQ1CO2S1kQ1iQ1dQ1GO2S1lpB1000S1mpB1000S1nQ1cQ1dQ1=O2S1og00?VS1pg00@2S1qQ1=Q1Cf1O3pB0000i212HapB0121S1rQ1oQ1pQ1fpB1000pB1121S1sg00@VS1tQ1:Q16f8O2S1uQ1?O2S1vQ1cQ1dQ1uO2Q1cQ1dQ1?O2S1wQ1cQ1dQ19Q1:Q16f:O2Q1?O2O2pB1000pB1000S1xQ1gQ1=Q1>O2S1yQ1jQ1cQ1dQ1>O2Q1iQ1dQ1?O2pB1000S1zpB1000S1{Q1oQ1pQ1qQ1=Q1>f1O3pB0000pB0121S1|Q1oQ1pQ1wpB1000pB1121S1}Q1tf:Q1?O2S1~Q1cQ1df:O2Q1wQ1cQ1dQ19f<Q1?O2O2pB1000pB1000S20Q1tQ1BQ1:Q16f<O2Q1CO2S21Q1GO2S22Q1cQ1dQ21O2Q1fQ1cQ1dQ19Q1BQ1:Q16f>O2Q1CO2Q1GO2O2pB1000pB1000S23Q1tf9Q1GO2Q1cQ1df9O2S24Q1fQ1cQ1dQ19f;Q1GO2O2pB1000pB1000Q1tQ1Zf:Q1GO2S25Q1GO2Q1cQ1dQ25O2Q1fQ1cQ1dQ19Q1Zf<Q1GO2Q1GO2O2pB1000pB1000f5Q1Ig00AGg00AmQ1dQ1=O2O2Q1jeS26O1Q1zf9Q26O1Q1mQ17Q17g00BNS27g00BnS28O1g00CZS29Q28O1g00D:Q17g00DXS2:Q17f2O2f1g00E6S2;Q17O1O4g00ETS2<Q17O1g00F2S2=g00FVS2>Q17O1g00GAS2?g00G`S2@Q2@g00H@S2Ag00H`S2BQ17g00IKS2CQ17g00InS2DQ17g00JQS2EQ17Q12O2S2Fg00K4S2GQ17g00KWS2HQ17Q1=O2S2IQ1AO3S2JO3Q2EQ17Q11Q12O1O2S2KO3g00L:S2LQ2CQ17Q2KQ2DQ17Q2JQ2FO3O3O4g00LaS2MO7g00MAQ2>Q17O1Q2AO2S2Ng00Mcf0f2Q1Ig00NUS2Og00O5S2PO2Q18Q2Og00OUf0f2O2Q2PO3dg00PAQ17Q1df1O3O4S2Qi224__ffpB2122i238__varmappB2123i245__witpB2124i254__x1pB0125i264__x2pB0126Q17Q17Q18Q17Q1[Q1\f0Q1GO2f1O2Q1[f1Q1\Q1Gf0O2O2O3pB1125pB1126f0Q19f>Q1GO2Q19Q1Zf>Q1GO2Q1GO2O2i277__arithpB2127i286__sat8pB2128i296__sat5pB2129i2:6__sat0pB212:i2;6__sat1pB212;i2<6__sat2pB212<i2=6__sat3pB212=i2>6__sat4pB212>pB2129i2?6__sat6pB212?i2@6__sat7pB212@pB2128i2A6__sat9pB212Ai2B5heq_XpB212BQ18Q17Q1[Q1\Q1]Q1GO2Q1PO2Q1^O3Q1XQ17Q1[Q1\Q1`Q1GO2Q19f1Q1GO2S2RO2S2SQ17Q18Q17Q19Q1Zf2Q1GO2Q1GO2S2TQ1]O3pB0120Q1@Q17Q1[Q1`Q1ZQ2RQ1GO2S2UO2Q17Q18Q17Q2TQ1PO3pB0120S2VQ1@Q17Q1dQ17Q18Q17Q2TQ19Q1[Q2Tf0O2Q1GO2O3pB0120Q1@Q17Q1`Q2VQ1@Q17Q1`Q17Q18Q17Q2Tf0O3pB0120Q1IQ17Q1`O2Q19Q1`Q1GO2g00P`S2WQ1_Q1GQ1IQ17Q1:Q16f5O2S2XO2Q18Q17f1Q2XO3S2YeS2ZQ2YQ1hQ1nQ1rQ1sQ1vQ1xQ1yQ1{Q1|Q1}Q1~Q20Q22Q23f3Q26O1S2[Q1zf7Q26O1S2\Q1mQ27Q28O1Q29Q28O1Q2;Q17O1Q2<Q17O1g00QAQ2>Q17O1Q2?Q2@Q2@Q2AQ2=Q2>Q17O1Q2?Q2@Q2@Q2AQ2BQ17Q2JQ2LQ2HQ17Q1dO2S2]O4Q2MO7O6Q2NQ2QpB2122pB2123pB2124Q18Q17Q1GQ1dO3g00QepB1000f0pB2127pB212?pB212=S2^pB212:pB212;pB212<pB212=pB212>pB2129pB212?pB212BS2_O3O6Q1[Q1`Q1dO2g00RBQ1`O1O6Q2Ug00RcQ2RQ1Gg00SFS2`f1Q1GQ2ZQ2YQ1hQ1nQ1rQ1sQ1vQ1xQ1yQ1{Q1|Q1}Q1~Q20Q22Q23Q2[Q1zQ2\Q1mQ27Q28O1Q29Q28O1Q2;Q17O1Q2<Q17O1Q2=Q2>Q17O1Q2?Q2@Q2@Q2AQ2BQ17Q2]g00SmS2aQ2JO4Q2MO7Q2NQ2QpB2122pB2123pB2124Q1lf0pB2127pB212?pB212=S2bpB212:pB212;pB212<pB212=pB212>pB2129pB212?pB212BO3O3O6Q1ZQ2SQ1GO2g00TTQ1`Q1GQ2RQ2_O4O6Q1[Q2RQ1\Q1GQ1`O2O2f0O6i2C2H0pB212CQ19f0Q1\Q1GQ1GO2O2g00U7f0Q1GQ1GQ1bQ1aQ1hQ1nQ1rQ1sQ1tQ1:Q16f7O2S2cQ1?O2S2dQ1cQ1dQ2cO2Q1wQ1cQ1dQ19Q1:Q16f9O2S2eQ1?O2O2pB1000pB1000S2fQ1yQ1{Q1|Q1}Q1tf9Q1?O2S2gQ24Q1wQ1cQ1dQ19f;Q1?O2O2pB1000pB1000S2hQ1tQ1BQ1:Q16f;O2Q1CO2S2iQ1GO2S2jQ1cQ1dQ2iO2Q1fQ1cQ1dQ19Q1BQ1:Q16f=O2Q1CO2Q1GO2O2pB1000pB1000S2kQ2^pB212:pB212;pB212<pB212=pB212>pB2129pB212?pB212BQ1bQ1aQ1hQ1nQ1rQ1sQ2dQ2fQ1yQ1{Q1|Q1}Q2gQ2hQ2jQ2kQ2bpB212:pB212;pB212<pB212=pB212>pB2129pB212?pB212BO5O6i2D1XpB212DQ1BQ1YQ1CO2g00UZS2lQ1YQ1CQ1hQ1nQ1rQ1sQ1tQ2XQ1?O2S2mQ1cQ1dQ2XO2Q1wQ1cQ1dQ19Q2cQ1?O2O2pB1000pB1000S2nQ1yQ1{Q1|Q1}Q1tf7Q1?O2S2oQ1cQ1df7O2Q1wQ1cQ1dQ19f9Q1?O2O2pB1000pB1000S2pQ1tQ1BQ2eQ1CO2S2qQ1GO2S2rQ1cQ1dQ2qO2Q1fQ1cQ1dQ19Q2iQ1GO2O2pB1000pB1000S2sQ2[Q1zQ2\Q1mQ27Q28O1Q29Q28O1Q2;Q17O1Q2<Q17O1Q2=Q2>Q17O1Q2?Q2@Q2@Q2AQ2BQ17Q2]g00VCS2tQ2HQ17Q1CO2O4Q2MO7Q2NQ2QpB2122pB2123pB2124Q1kf0pB2127pB212?pB212=pB212:pB212;pB212<pB212=pB212>pB2129pB212?S2uO3O6Q1FQ2lQ1EQ1CQ2uO3O6Q1Tf1O6Q19Q1WQ1GO2Q2WQ1VQ1GQ1hQ1nQ1rQ1sQ2mQ2nQ1yQ1{Q1|Q1}Q2oQ2pQ2rQ2sQ2^pB212:pB212;pB212<pB212=pB212>pB2129pB212?S2vO3O6Q1Nf2O1g00Vjf2O1O6Q1MQ1QO1g00XCQ1QO1O6Q19Q1HQ1GO2Q2WQ1FQ1GQ2vO3O6Q1:Q16Q1KQ16Q1HO2O2g00Y[Q1HQ2`Q1FQ1GQ1hQ1nQ1rQ1sQ2mQ2nQ1yQ1{Q1|Q1}Q2oQ2pQ2rQ2sQ2bpB212:pB212;pB212<pB212=pB212>pB2129pB212?O3g00[8S2wQ1cQ1dQ1HO2Q1iQ1HQ1GO2O2Q1hQ1nQ1rQ1sQ1tQ1:Q16f6O2S2xQ1?O2Q1cQ1dQ2xO2Q1wQ1cQ1dQ19Q1uQ1?O2O2pB1000pB1000Q1gQ1=Q1<Q15O1S2yO2Q1jQ1cQ1dQ2yO2Q1iQ1dQ1;Q1=Q2yO2S2zO2pB1000S2{pB1000Q1oQ1pQ1qQ1=Q2yf1O3pB0000pB0121Q1oQ1pQ1cQ1dQ2zO2pB1000pB1121Q1yQ1{Q1|Q1}Q1~Q20Q22Q23Q2[Q1zf6Q26O1Q2{f:Q26O1Q1mQ17Q27Q28O1Q29Q28O1Q2:Q17f1O2Q2<Q17O1g00[SQ2>Q17O1Q2?Q2@Q2@Q2Ag00\7S2|Q2>Q17O1Q2?Q2@Q2@Q2AQ2=Q2>Q17O1Q2?Q2@Q2@Q2AQ2BQ17Q2]Q2tQ2FO4Q2MO7S2}Q2=Q2>Q17O1Q2?Q2@Q2@Q2AQ2BQ17Q2FQ2aQ2JO4Q2MO7O7g00\[Q2@O1Q2|Q2>Q17O1Q2?Q2@Q2@Q2AQ2}Q2=Q2>Q17O1Q2?Q2@Q2@Q2AQ2BQ17Q2FQ2aQ2GQ17Q2IQ16O3O4Q2MO7O7O8Q2NQ2QpB2122pB2123pB2124pB0125Q17Q2wQ1cQ1df0O2Q1if0Q1GO2O2Q2wQ1eQ1if1Q2zO2O2pB1000pB1125f0Q19Q1BQ1:Q16fAO2Q1CO2Q1GO2f=O2pB2127pB212ApB212?pB212>pB212;pB212<pB212=pB212>pB2129pB212?pB212@pB2128pB212ApB212CO2O6Q1:Q1AQ1KQ1AQ1FO2O2f0O6i2E1EpB212Ei2F1HpB012Fi2G1ypB012Gi2H1wpB012Ho").
Qed.

Lemma srlw_val : forall V k, 0 <= k < 32 ->
  bv_swrap 32 (Z.shiftr (bv_wrap 32 (Z.land V 65535)) (k mod 32)) = Z.shiftr (wrap16 V) k.
Proof.
  intros V k Hk. rewrite (Z.mod_small k 32) by lia. unfold wrap16.
  assert (R : 0 <= Z.land V 65535 < 2^16) by (change 65535 with (Z.ones 16); rewrite Z.land_ones by lia; apply Z.mod_pos_bound; lia).
  assert (E : bv_wrap 32 (Z.land V 65535) = Z.land V 65535) by (apply bv_wrap_small; unfold bv_modulus; cbn; lia).
  rewrite E. apply bv_swrap_small. unfold bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  change (4294967296 `div` 2) with 2147483648. rewrite Z.shiftr_div_pow2 by lia.
  pose proof (Z.pow_pos_nonneg 2 k ltac:(lia) ltac:(lia)) as P.
  split; [pose proof (Z.div_pos (Z.land V 65535) (2^k) ltac:(lia) P); lia|].
  apply Z.div_lt_upper_bound; [exact P|]. nia.
Qed.

Lemma lo8_wz_wrap8 : forall X, 0 <= X < 2^64 -> bv_unsigned (wz X) mod 2^8 = wrap8 X mod 2^8.
Proof. intros X HX. rewrite unsigned_lit by lia. rewrite wrap8_mod, Z.mod_mod by lia. reflexivity. Qed.

Ltac bits8 :=
  unfold wrap8, wrap16; change 255 with (Z.ones 8); change 65535 with (Z.ones 16);
  rewrite <- ?Z.land_ones by lia;
  apply Z.bits_inj'; intros n Hn;
  repeat first [ rewrite Z.land_spec | rewrite Z.lxor_spec | rewrite Z.shiftr_spec by lia | rewrite Z.lnot_spec by lia
               | rewrite Z.testbit_ones_nonneg by lia ];
  destruct (Z.ltb_spec n 8); cbn [andb]; rewrite ?andb_false_r; try reflexivity;
  repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b); try lia end;
  cbn [andb xorb negb]; rewrite ?andb_true_r, ?xorb_true_r, ?xorb_false_r; try reflexivity.

Lemma lo8_unsigned_wz : forall E, bv_unsigned (wz E) mod 2^8 = E mod 2^8.
Proof. intros. rewrite unsigned_lit_wrap. apply mod_pow2_mod_pow2. lia. Qed.

Lemma lenb0 : forall len, bv_unsigned (wz len) mod 2^8 = wrap8 (Z.land (wrap16 len) 255) mod 2^8.
Proof. intros len. rewrite lo8_unsigned_wz. bits8. Qed.
Lemma lenb1 : forall len, bv_unsigned (wz (Z.shiftr len 8)) mod 2^8 = wrap8 (Z.shiftr (wrap16 (wrap16 len)) 8) mod 2^8.
Proof. intros len. rewrite lo8_unsigned_wz. bits8. Qed.
Lemma lenb2 : forall len, bv_unsigned (wz (Z.lxor len 65535)) mod 2^8 = wrap8 (Z.land (wrap16 (Z.lnot len)) 255) mod 2^8.
Proof. intros len. rewrite lo8_unsigned_wz. bits8. Qed.
Lemma lenb3 : forall len, bv_unsigned (wz (Z.shiftr (Z.lxor len 65535) 8)) mod 2^8 = wrap8 (Z.shiftr (wrap16 (wrap16 (Z.lnot len))) 8) mod 2^8.
Proof. intros len. rewrite lo8_unsigned_wz. bits8. Qed.

Definition nbv (BB BV V : Z) : Z := wrap16 (Z.lor BB (Z.shiftl (wrap16 V) BV)).

Definition sbF_PB (PB : arr) (PD BB BV V l : Z) : arr :=
  if 16 - l <? BV then arr_set (arr_set PB PD (wrap8 (Z.land (nbv BB BV V) 255))) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV V)) 8)) else PB.
Definition sbF_PD (PD BV l : Z) : Z := if 16 - l <? BV then PD + 1 + 1 else PD.
Definition sbF_BB (BB BV V l : Z) : Z := if 16 - l <? BV then Z.shiftr (wrap16 V) (16 - BV) else nbv BB BV V.
Definition sbF_BV (BV l : Z) : Z := if 16 - l <? BV then BV + l - 16 else BV + l.

Lemma send_bits_sbF : forall s PB PD BB BV V l,
  send_bits (upd4 s PB PD BB BV) V l = upd4 s (sbF_PB PB PD BB BV V l) (sbF_PD PD BV l) (sbF_BB BB BV V l) (sbF_BV BV l).
Proof.
  intros. unfold sbF_PB, sbF_PD, sbF_BB, sbF_BV, nbv.
  destruct (Z.ltb_spec (16 - l) BV) as [C|C].
  - rewrite send_bits_flush_eq by (unfold Buf_size; rewrite TrSmallModel.upd4_bi_valid; exact C).
    unfold sb_nb, Buf_size. rewrite !TrSmallModel.upd4_pending_buf, !TrSmallModel.upd4_pending, !TrSmallModel.upd4_bi_buf, !TrSmallModel.upd4_bi_valid.
    apply TrSmallModel.upd4_upd4.
  - rewrite send_bits_keep_eq by (unfold Buf_size; rewrite TrSmallModel.upd4_bi_valid; lia).
    unfold sb_nb. rewrite !TrSmallModel.upd4_pending_buf, !TrSmallModel.upd4_pending, !TrSmallModel.upd4_bi_buf, !TrSmallModel.upd4_bi_valid.
    apply TrSmallModel.upd4_upd4.
Qed.

Lemma nbv_canon : forall BB BV V, 0 <= BV -> nbv BB BV V mod 2^16 = Z.lor (BB mod 2^16) ((Z.shiftl (V mod 2^16) BV) mod 2^16).
Proof. intros. unfold nbv. rewrite !wrap16_mod, lo16_idem, lo16_lor. reflexivity. Qed.

Lemma or_sllw_lo16 : forall A V k BB, A mod 2^16 = BB mod 2^16 -> 0 <= k < 32 ->
  bv_unsigned (wz (Z.lor A (bv_swrap 32 (Z.shiftl V (k mod 32)) mod 18446744073709551616))) mod 2^16 = nbv BB k V mod 2^16.
Proof.
  intros A V k BB HA Hk. rewrite nbv_canon by lia. rewrite lo16_unsigned_wz, lo16_lor, HA, lo16_mod64, lo16_swrap32.
  rewrite (Z.mod_small k 32) by lia. rewrite lo16_shl by lia. reflexivity.
Qed.

Notation Wem L := [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ab L, dl_Ab L + 65536)] (only parsing).

Definition ct_readable (W : list ivl) (m0 : mem) (T : Z) (fc dl : arr) (n : Z) : Prop :=
  forall m', munch W m0 m' -> wmono psegs m0 m' -> mem_inv psegs m' -> forall i, 0 <= i < n ->
     ov_read_bytes psegs m' (wa (T + 4 * i)) 2 = Some (le2 (wz (arr_get fc i)))
  /\ ov_read_bytes psegs m' (wa (T + 4 * i + 2)) 2 = Some (le2 (wz (arr_get dl i))).

Lemma ct_readable_rebase : forall W W' m0 m T fc dl n,
  ct_readable W m0 T fc dl n -> munch W m0 m -> wmono psegs m0 m -> sub_fp W' W -> ct_readable W' m T fc dl n.
Proof.
  intros W W' m0 m T fc dl n H MU WM SUB m' MU' WM' MI i Hi. apply H; [|eapply wmono_trans; eassumption| exact MI| exact Hi].
  eapply munch_trans; [exact MU|]. eapply munch_weaken; [exact SUB| exact MU'].
Qed.

Lemma ct_readable_ro : forall W m0 T fc dl N n, (forall m, mem_inv psegs m -> bytes_at psegs m T (u16s (avct fc dl N))) -> n <= N ->
  ct_readable W m0 T fc dl n.
Proof.
  intros W m0 T fc dl N n HB HN m' _ _ MI i Hi. specialize (HB m' MI). split.
  - apply (Z_tr_rod.u16ro_read m' T (avct fc dl N) (2 * i)); [exact HB| apply avct_nth_fc; lia| lia| f_equal; lia].
  - apply (Z_tr_rod.u16ro_read m' T (avct fc dl N) (2 * i + 1)); [exact HB| apply avct_nth_dl; lia| lia| f_equal; lia].
Qed.

Lemma ct_readable_rw : forall W m0 T fc dl N n, u16arr psegs m0 T (avct fc dl N) -> 0 <= N -> n <= N ->
  disjoint_from W T (4 * N) -> ct_readable W m0 T fc dl n.
Proof.
  intros W m0 T fc dl N n ARR H0 HN D m' MU WM _ i Hi.
  assert (ARR' : u16arr psegs m' T (avct fc dl N)).
  { eapply u16arr_transport; [exact ARR| exact MU| exact WM|]. rewrite avct_length. replace (2 * Z.of_nat (Z.to_nat (2 * N))) with (4 * N) by lia. exact D. }
  split.
  - apply (u16arr_read psegs m' T (avct fc dl N) (2 * i)); [exact ARR'| apply avct_nth_fc; lia| lia| f_equal; lia].
  - apply (u16arr_read psegs m' T (avct fc dl N) (2 * i + 1)); [exact ARR'| apply avct_nth_dl; lia| lia| f_equal; lia].
Qed.

Tactic Notation "sb_or" ident(w) ident(LO) constr(BB) tactic3(HA) :=
  match goal with
  | |- context [wz (Z.lor ?a (bv_swrap 32 (Z.shiftl ?V (?k mod 32)) mod 18446744073709551616))] =>
      let Ew := fresh "Ew" in
      remember (wz (Z.lor a (bv_swrap 32 (Z.shiftl V (k mod 32)) mod 18446744073709551616))) as w eqn:Ew;
      assert (LO : bv_unsigned w mod 2^16 = nbv BB k V mod 2^16) by (rewrite Ew; apply or_sllw_lo16; [HA | lia]);
      clear Ew
  end.

Ltac sbf_b0 L Gp PB PD nb LO :=
  repeat zs;
  pb_store Gp PB 65536 (dl_Ab L) PD (wrap8 (Z.land nb 255)) ltac:(apply lo8_wrap8_land; exact LO).
Ltac sbf_b1 L Gp GD PB PD nb LO :=
  repeat zs; rd_c2 GD 55%nat 1; zs; repeat zs;
  pb_store Gp (arr_set PB PD (wrap8 (Z.land nb 255))) 65536 (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 nb) 8)) ltac:(apply hi8_lo16; exact LO).

Lemma srlw_val16 : forall V k, 0 <= V < 2^16 -> 0 <= k < 32 ->
  bv_swrap 32 (Z.shiftr (bv_wrap 32 V) (k mod 32)) = Z.shiftr (wrap16 V) k.
Proof.
  intros V k HV Hk. rewrite <- (srlw_val V k Hk). unfold wrap16.
  replace (Z.land V 65535) with V; [reflexivity|].
  change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. symmetry. apply Z.mod_small. exact HV.
Qed.

Lemma srliw7 : forall x, 0 <= x < 2^31 -> bv_swrap 32 (Z.shiftr (bv_wrap 32 x) 7) = Z.shiftr x 7.
Proof.
  intros x Hx. assert (E : bv_wrap 32 x = x) by (apply bv_wrap_small; unfold bv_modulus; cbn; lia). rewrite E.
  apply bv_swrap_small. unfold bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  change (4294967296 `div` 2) with 2147483648. rewrite Z.shiftr_div_pow2 by lia. change (2^7) with 128.
  pose proof (Z.div_pos x 128 ltac:(lia) ltac:(lia)). pose proof (Z.div_le_upper_bound x 128 x ltac:(lia) ltac:(lia)). lia.
Qed.

Ltac state_eq tac := f_equal; unfold mkR; repeat f_equal; tac.
