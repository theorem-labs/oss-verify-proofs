(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Z/TrSmallModel.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 1 of its 214 lines of code is new or changed. *)
(* Modified by Theorem Labs, 2026-12: 3 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)



From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateLz.
Require OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_TrSmallModel () := "I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=deflate_state00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface3arrI47Corelib7Numbers7BinNums1Z00K47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes6option00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_bi_validK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_bi_bufC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3powC47Corelib4Init5Logic8eq_ind_rI47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;set_pendingI47Corelib4Init9Datatypes4bool00C47Corelib4Init9Datatypes4negbC56Stdlib6ZArith6BinInt1Z3eqbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState?set_pending_bufC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z5Trees9put_shortC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z5Trees9bi_windupC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z5Trees9send_bitsK47Corelib7Numbers7BinNums8positive01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface6wrap16C56Stdlib6ZArith6BinInt1Z4lnotC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface8arr_blitC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_pending_bufC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:ds_pendingC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_windowC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<TrSmallModel8tsb_tailC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<TrSmallModel6tsb_hAC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<TrSmallModel6tsb_hPC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9SendModel4upd4C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<set_bi_validC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:set_bi_bufC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_setC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface5wrap8C56Stdlib6ZArith6BinInt1Z4landC56Stdlib6ZArith6BinInt1Z6shiftrC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface4parrC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<TrSmallModel;tsb_head_eqC56Stdlib6ZArith6BinInt1Z7add_0_lC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z5Trees?tr_stored_blockC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z3divC47Corelib4Init5Logic6eq_indC56Stdlib6ZArith6BinInt1Z4onesC56Stdlib6ZArith6BinInt1Z9bits_inj'C47Corelib4Init9Datatypes4andbC56Stdlib6ZArith6BinInt1Z7testbitC56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z8ltb_specI47Corelib4Init9Datatypes8BoolSpec00K47Corelib4Init9Datatypes4bool01C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega5Tauto8GFormula03C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findK47Corelib4Init9Datatypes4bool02K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega5Tauto8GFormula0:K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto4kind02K46Stdlib9micromega5Tauto8GFormula02C46Stdlib4Bool4Bool;andb_true_rC46Stdlib4Bool4Bool<andb_false_rC56Stdlib6ZArith6BinInt1ZCtestbit_ones_nonnegC56Stdlib6ZArith6BinInt1Z9land_specC56Stdlib6ZArith6BinInt1Z;shiftr_specC56Stdlib6ZArith6BinInt1Z9land_onesC56Stdlib6ZArith6BinInt1Z?shiftr_div_pow2C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<TrSmallModel<lnot_mod_modC56Stdlib6ZArith6BinInt1Z7mod_modK46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega7EnvRing5PExpr07K47Corelib7Numbers7BinNums1N02K46Stdlib9micromega=RingMicromega3Op201I47Corelib4Init5Logic5False00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9BitsModel;wrap16_mod'C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9BitsModel:wrap8_mod'C56Stdlib6ZArith6BinInt1Z4lxorC56Stdlib6ZArith6BinInt1Z3oppC56Stdlib6ZArith6BinInt1Z9lxor_m1_r".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.





Lemma upd4_pending_buf : forall s A P B V, ds_pending_buf (upd4 s A P B V) = A.
Proof. intros. reflexivity. Qed.
Lemma upd4_pending : forall s A P B V, ds_pending (upd4 s A P B V) = P.
Proof. ltac2:(KReplay.run1 (kr_t_TrSmallModel ()) [] "p%1p'2g0000g001Tg002fS10Q10Q10g003DQ10f2O2i201VpB0120i211BpB0121i221PpB0122i231ApB0123i241spB0124o").
Qed.
Lemma upd4_bi_buf : forall s A P B V, ds_bi_buf (upd4 s A P B V) = B.
Proof. intros. reflexivity. Qed.
Lemma upd4_bi_valid : forall s A P B V, ds_bi_valid (upd4 s A P B V) = V.
Proof. intros. reflexivity. Qed.
Lemma upd4_upd4 : forall s A P B V A' P' B' V',
  upd4 (upd4 s A P B V) A' P' B' V' = upd4 s A' P' B' V'.
Proof. intros. destruct s; reflexivity. Qed.


Lemma sb_nb_0 : forall s, 0 <= ds_bi_buf s < 2 ^ 16 -> sb_nb s 0 = ds_bi_buf s.
Proof.
  intros s H. unfold sb_nb. change (wrap16 0) with 0. rewrite Z.shiftl_0_l, Z.lor_0_r.
  rewrite wrap16_mod'. apply Z.mod_small. exact H.
Qed.

Lemma shiftr_wrap16_0 : forall k, Z.shiftr (wrap16 0) k = 0.
Proof. intros k. change (wrap16 0) with 0. apply Z.shiftr_0_l. Qed.





Lemma static_ltree_fc_256 : arr_get static_ltree_fc END_BLOCK = 0.
Proof. vm_compute. reflexivity. Qed.
Lemma static_ltree_dl_256 : arr_get static_ltree_dl END_BLOCK = 7.
Proof. vm_compute. reflexivity. Qed.

Lemma tr_align_unfold : forall s, tr_align s = bi_flush (send_bits (send_bits s 2 3) 0 7).
Proof.
  intros s. unfold tr_align, send_code. rewrite static_ltree_fc_256, static_ltree_dl_256. reflexivity.
Qed.

Section Align.
Variable s : deflate_state.
Local Notation A := (ds_pending_buf s).
Local Notation pend := (ds_pending s).
Local Notation bb := (ds_bi_buf s).
Local Notation bv := (ds_bi_valid s).
Local Notation nb := (sb_nb s 2).
Hypothesis Hbb : 0 <= bb < 2 ^ 16.

Let Hnb : 0 <= nb < 2 ^ 16 := sb_nb_range s 2.


Lemma tr_align_eq1 : 0 <= bv < 6 ->
  tr_align s = upd4 s (arr_set A pend (wrap8 nb)) (pend + 1) (Z.shiftr nb 8) (bv + 2).
Proof.
  intros H. rewrite tr_align_unfold.
  rewrite (send_bits_keep_eq s 2 3) by (unfold Buf_size; lia).
  rewrite send_bits_keep_eq by (rewrite upd4_bi_valid; unfold Buf_size; lia).
  rewrite sb_nb_0 by (rewrite upd4_bi_buf; exact Hnb).
  rewrite upd4_pending_buf, upd4_pending, upd4_bi_buf, upd4_bi_valid, upd4_upd4.
  rewrite bi_flush_eq8 by (rewrite upd4_bi_valid; lia).
  rewrite upd4_pending_buf, upd4_pending, upd4_bi_buf, upd4_bi_valid, upd4_upd4.
  f_equal. lia.
Qed.


Lemma tr_align_eq2 : bv = 6 ->
  tr_align s = upd4 s (arr_set (arr_set A pend (wrap8 (Z.land nb 255))) (pend + 1) (wrap8 (Z.shiftr (wrap16 nb) 8)))
                      (pend + 1 + 1) 0 0.
Proof.
  intros H. rewrite tr_align_unfold.
  rewrite (send_bits_keep_eq s 2 3) by (unfold Buf_size; lia).
  rewrite send_bits_keep_eq by (rewrite upd4_bi_valid; unfold Buf_size; lia).
  rewrite sb_nb_0 by (rewrite upd4_bi_buf; exact Hnb).
  rewrite upd4_pending_buf, upd4_pending, upd4_bi_buf, upd4_bi_valid, upd4_upd4.
  rewrite bi_flush_eq16 by (rewrite upd4_bi_valid; lia).
  rewrite upd4_pending_buf, upd4_pending, upd4_bi_buf, upd4_upd4.
  reflexivity.
Qed.


Lemma tr_align_eq3 : 7 <= bv <= 13 ->
  tr_align s = upd4 s (arr_set (arr_set A pend (wrap8 (Z.land nb 255))) (pend + 1) (wrap8 (Z.shiftr (wrap16 nb) 8)))
                      (pend + 1 + 1) 0 (bv - 6).
Proof.
  intros H. rewrite tr_align_unfold.
  rewrite (send_bits_keep_eq s 2 3) by (unfold Buf_size; lia).
  rewrite send_bits_flush_eq by (rewrite upd4_bi_valid; unfold Buf_size; lia).
  rewrite sb_nb_0 by (rewrite upd4_bi_buf; exact Hnb).
  rewrite upd4_pending_buf, upd4_pending, upd4_bi_buf, upd4_bi_valid, upd4_upd4.
  rewrite (wrap16_mod' nb), (Z.mod_small nb) by exact Hnb.
  rewrite shiftr_wrap16_0.
  rewrite bi_flush_eq0 by (rewrite upd4_bi_valid; unfold Buf_size; lia).
  rewrite upd4_pending_buf, upd4_pending, upd4_bi_buf, upd4_bi_valid, upd4_upd4.
  f_equal. unfold Buf_size. lia.
Qed.


Lemma tr_align_eq4 : 14 <= bv <= 16 ->
  let b1 := Z.shiftr (wrap16 2) (Buf_size - bv) in
  tr_align s = upd4 s (arr_set (arr_set (arr_set A pend (wrap8 (Z.land nb 255))) (pend + 1) (wrap8 (Z.shiftr (wrap16 nb) 8)))
                               (pend + 1 + 1) (wrap8 b1))
                      (pend + 1 + 1 + 1) (Z.shiftr b1 8) (bv - 14).
Proof.
  intros H. cbv zeta. rewrite tr_align_unfold.
  pose proof (shiftr_wrap16_range 2 (Buf_size - bv) ltac:(unfold Buf_size; lia)) as Hb1.
  rewrite (send_bits_flush_eq s 2 3) by (unfold Buf_size; lia).
  rewrite send_bits_keep_eq by (rewrite upd4_bi_valid; unfold Buf_size; lia).
  rewrite sb_nb_0 by (rewrite upd4_bi_buf; exact Hb1).
  rewrite upd4_pending_buf, upd4_pending, upd4_bi_buf, upd4_bi_valid, upd4_upd4.
  rewrite bi_flush_eq8; rewrite ?upd4_bi_valid; [| unfold Buf_size; lia | unfold Buf_size; lia].
  rewrite upd4_pending_buf, upd4_pending, upd4_bi_buf, upd4_upd4.
  f_equal. unfold Buf_size. lia.
Qed.

End Align.






Definition tsb_hA (s : deflate_state) (last : Z) : arr :=
  let nb := sb_nb s last in
  if ds_bi_valid s <=? 5 then arr_set (ds_pending_buf s) (ds_pending s) (wrap8 nb)
  else if ds_bi_valid s <=? 13 then
    arr_set (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land nb 255)))
            (ds_pending s + 1) (wrap8 (Z.shiftr (wrap16 nb) 8))
  else
    arr_set (arr_set (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land nb 255)))
                     (ds_pending s + 1) (wrap8 (Z.shiftr (wrap16 nb) 8)))
            (ds_pending s + 1 + 1) (wrap8 (Z.shiftr (wrap16 last) (Buf_size - ds_bi_valid s))).

Definition tsb_hP (s : deflate_state) : Z :=
  if ds_bi_valid s <=? 5 then ds_pending s + 1
  else if ds_bi_valid s <=? 13 then ds_pending s + 1 + 1
  else ds_pending s + 1 + 1 + 1.

Lemma tsb_head_eq : forall s last, 0 <= ds_bi_valid s <= 16 -> 0 <= ds_bi_buf s < 2 ^ 16 ->
  bi_windup (send_bits s last 3) = upd4 s (tsb_hA s last) (tsb_hP s) 0 0.
Proof.
  intros s last Hbv Hbb. unfold tsb_hA, tsb_hP.
  pose proof (sb_nb_range s last) as Hnb.
  destruct (Z.leb_spec (ds_bi_valid s) 5) as [C1|C1].
  - rewrite send_bits_keep_eq by (unfold Buf_size; lia).
    rewrite bi_windup_eq1 by (rewrite upd4_bi_valid; lia).
    rewrite upd4_pending_buf, upd4_pending, upd4_bi_buf, upd4_upd4. reflexivity.
  - destruct (Z.leb_spec (ds_bi_valid s) 13) as [C2|C2].
    + rewrite send_bits_keep_eq by (unfold Buf_size; lia).
      rewrite bi_windup_eq2 by (rewrite upd4_bi_valid; lia).
      rewrite upd4_pending_buf, upd4_pending, upd4_bi_buf, upd4_upd4. reflexivity.
    + rewrite send_bits_flush_eq by (unfold Buf_size; lia).
      rewrite bi_windup_eq1 by (rewrite upd4_bi_valid; unfold Buf_size; lia).
      rewrite upd4_pending_buf, upd4_pending, upd4_bi_buf, upd4_upd4.
      pose proof (shiftr_wrap16_range last (Buf_size - ds_bi_valid s) ltac:(unfold Buf_size; lia)) as Hb1.
      reflexivity.
Qed.

Lemma tsb_hP_range : forall s, ds_pending s + 1 <= tsb_hP s <= ds_pending s + 3.
Proof. intros s. unfold tsb_hP. destruct (_ <=? 5); [lia|]. destruct (_ <=? 13); lia. Qed.

Lemma tsb_hA_len : forall s last, arr_len (tsb_hA s last) = arr_len (ds_pending_buf s).
Proof.
  intros s last. unfold tsb_hA. destruct (_ <=? 5); [|destruct (_ <=? 13)]; rewrite ?arr_len_set; reflexivity.
Qed.


Definition tsb_lenA (A1 : arr) (P1 len : Z) : arr :=
  arr_set (arr_set (arr_set (arr_set A1 P1 (wrap8 (Z.land (wrap16 len) 255)))
                            (P1 + 1) (wrap8 (Z.shiftr (wrap16 (wrap16 len)) 8)))
                   (P1 + 1 + 1) (wrap8 (Z.land (wrap16 (Z.lnot len)) 255)))
          (P1 + 1 + 1 + 1) (wrap8 (Z.shiftr (wrap16 (wrap16 (Z.lnot len))) 8)).

Definition tsb_tail (s : deflate_state) (A1 : arr) (P1 : Z) (buf : option Z) (len : Z) : deflate_state :=
  let A2 := tsb_lenA A1 P1 len in
  let A3 := if negb (len =? 0)
            then match buf with
                 | Some off => arr_blit A2 (P1 + 1 + 1 + 1 + 1) (ds_window s) off len
                 | None => A2
                 end
            else A2 in
  upd4 s A3 (P1 + 1 + 1 + 1 + 1 + len) 0 0.

Lemma tr_stored_block_eq : forall s buf len last, 0 <= ds_bi_valid s <= 16 -> 0 <= ds_bi_buf s < 2 ^ 16 ->
  tr_stored_block s buf len last = tsb_tail s (tsb_hA s last) (tsb_hP s) buf len.
Proof.
  ltac2:(KReplay.run1 (kr_t_TrSmallModel ()) [] "p%1p%2p'2g0000S10g003^S11g002fS12O1Q12Q12g004@S13g004[S14g0057S15g005US16f3O1O2Q14Q16f3O1g0075S17g007SS18Q18Q18Q18g0088S19O1O1O1S1:O1O1S1;O2O2Q13Q14Q15g008]S1<f4O1O2g00:;Q1<f4O1g00:WQ17Q18Q19O1O1Q1;O2O2O2g00;4S1=Q12f2Q12g00;RS1>Q10g00;lS1?g00=LS1@Q10g00=lS1Ag00>JS1Bf4Q15O2O1S1CQ11Q12Q10f5g00>gS1Dg00@KS1EQ1Eg00AbS1Fg00C9S1Gf7f1Q17g00DPS1HQ19O1O1S1IO3O1g00E5S1Jf5O1O2Q1Jg00FJS1Kf5O1O1S1LO2S1Mg00FhS1NQ12g00H?S1OQ1MO1g00IbS1PQ1MO1g00KAS1QQ1MO1f0f5O6O2Q1EQ1EQ1FQ1Gf6f0Q1IO3O1Q1Jf4O1O2Q1JQ1Kf4O1O1S1RO2S1Si203bufi213offn10112000021112100Q1Sn0100000020100S1Tg00L_S1UQ1PQ1TO1f4O2O2g00M<S1Vf6g00NYS1Wf6f3O2S1Xg00P4S1Yf6O1f5f4O5S1ZO3i221zpB0122Q1=Q10g00QOS1[f5Q1Wf5f2O2S1\Q1Yf5O1Q15Q15O5S1]Q10Q1>Q10Q1?Q1@Q10Q1CQ11Q12Q10f5Q1DQ1EQ1Ef1Q1Jf5O1O2Q1LO2S1^Q1NQ12Q1OQ1^O1Q1PQ1^O1Q1QQ1^O1f0f5O6O2Q1EQ1Ef0Q1Jf4O1O2Q1RO2S1_n10112000021112100Q1_n0100000020100S1`Q1UQ1PQ1`O1f4O2O2Q1ZO3i231dpB0123Q1AQ1Bf3Q15O2O1S1aQ1@Q1@Q1>Q10Q1?Q1@Q10f0Q11Q12Q10f6Q1DQ1?Q1DQ1?Q1DQ1?Q1DQ1?Q1Dg00ReS1bg00TFS1cQ1?Q1Df8Q1Wf8f5O2S1dO2Q1Yf8O1O2Q15O2Q15O2g00UeS1eQ12Q1dQ1Yf8O1g00W;S1fg00XOS1gQ1Jf6O1Q17Q1HQ1HQ1HQ1HQ1HQ1HQ1HQ19O1O1O1O1O1O1O1O1S1hO2O1O4S1iO2Q1UQ1Yf8O1Q17Q19O1O2S1jO2Q1eQ12Q1iQ1jQ1fg00XmS1kQ1JQ1Jf6O1O1Q17Q1:O1S1lO2O1O4S1mO2Q1UQ1jQ17Q19O1O2S1nO2Q1eQ12Q1mQ1nQ1fQ1gQ1JQ1Kf6O1O1S1oQ1hO2O1O4S1pO2Q1UQ1nQ17Q19O1O2S1qO2Q1eQ12Q1pQ1qQ1fQ1kQ1JQ1oO1Q1lO2O1O4S1rO2Q1UQ1qQ17Q19O1O2S1sO2Q1NQ12Q1rQ1sQ1Qf8O1f0f6O6S1tO2S1uQ1?Q1DQ1?Q1DQ1?Q1DQ1?Q1DQ1bQ1cQ1?Q1Df7Q1Wf7f4O2S1vO2Q1Yf7O1O2Q15O2Q15O2Q1eQ12Q1vQ1Yf7O1Q1fQ1gQ1Jf5O1Q1hO2O1O4S1wO2Q1UQ1Yf7O1Q17Q19O1O2S1xO2Q1eQ12Q1wQ1xQ1fQ1kQ1JQ1Jf5O1O1Q1lO2O1O4S1yO2Q1UQ1xQ17Q19O1O2S1zO2Q1eQ12Q1yQ1zQ1fQ1gQ1LQ1hO2O1O4S1{O2Q1UQ1zQ17Q19O1O2S1|O2Q1eQ12Q1{Q1|Q1fQ1kQ1JQ1LO1Q1lO2O1O4S1}O2Q1UQ1|Q17Q19O1O2S1~O2S20n10112000021112101Q20n0100000020101S21Q1UQ1PQ21O1f5O2O2Q1bQ1cQ1?Q1Df7Q1@g00YMS22Q12O1f0Q11Q12Q22Q12O1f6Q1tQ1}n10112000021112101Q1}n0100000020101O2Q1UQ1~f5O2S23O2Q15O2Q15O2O3f0Q11Q12Q1>Q10Q1?Q11Q12Q10f0Q1uQ20n10112000021112101S24Q1UQ1PQ24O1f5O2O2Q1bQ1cQ1?Q1Df7Q11Q12Q22Q12O1f0Q1tQ1}n10112000021112101O2Q23O2Q15O2Q15O2O3f5Q12g003DS25Q10Q1bQ1cQ1?Q1Df8Q1tO2Q1UQ1sf6O2O2Q15O2Q15O2O2pB0122f0O1Q25Q10Q1bQ1cQ1?Q1Df6Q1eQ12Q1eQ12Q1eQ12Q1eQ12Q1XQ1Yf6O1Q1fQ1gQ1Jf4O1Q1hO2O1S26O4Q1UQ1Yf6O1Q17Q19O1O2S27Q1fQ1kQ1JQ1Jf4O1O1Q1lO2O1S28O4Q1UQ27Q17Q19O1O2S29Q1fQ1gQ1RQ1hO2O1S2:O4Q1UQ29Q17Q19O1O2S2;Q1fQ1kQ1JQ1RO1Q1lO2O1S2<O4S2=O2Q1UQ1UQ2;Q17Q19O1O2S2>f4O2O2Q15O2Q15O2O2S2?i241on10112401021112201Q2?i251bn0112501020101pB2125Q1>Q10Q1?Q1@Q10Q1aQ11Q12Q10f4Q1DQ1?Q1DQ1?Q1DQ1?Q1DQ1?Q1DQ1bQ1cQ1?Q1Df6Q1XO2Q1Yf6O1O2Q15O2Q15O2S2@Q1eQ12Q1OQ2@O1Q1PQ2@O1Q26O4O2S2AQ1UQ1PQ2AO1Q17Q19O1O2O2S2BQ1eQ12Q1OQ2BO1Q1PQ2BO1Q28O4O2S2CQ1UQ1PQ2CO1Q17Q19O1O2O2S2DQ1eQ12Q1OQ2DO1Q1PQ2DO1Q2:O4O2S2EQ1UQ1PQ2EO1Q17Q19O1O2O2S2FQ1eQ12Q1OQ2FO1Q1PQ2FO1Q2<O4O2S2GQ1UQ1PQ2GO1Q17Q19O1O2O2S2HQ1NQ12Q1OQ2HO1Q1PQ2HO1Q1QQ2HO1f0f4O6O2Q1?Q1DQ1?Q1DQ1?Q1DQ1?Q1DQ1bQ1cQ1?Q1Df5Q1\O2Q1Yf5O1O2Q15O2Q15O2S2IQ1eQ12Q1OQ2IO1Q1PQ2IO1Q1fQ1gQ1Jf3O1Q1hO2O1S2JO4O2S2KQ1UQ1PQ2KO1Q17Q19O1O2O2S2LQ1eQ12Q1OQ2LO1Q1PQ2LO1Q1fQ1kQ1JQ1Jf3O1O1Q1lO2O1S2MO4O2S2NQ1UQ1PQ2NO1Q17Q19O1O2O2S2OQ1eQ12Q1OQ2OO1Q1PQ2OO1Q1fQ1gQ1JQ1Kf3O1O1S2PQ1hO2O1S2QO4O2S2RQ1UQ1PQ2RO1Q17Q19O1O2O2S2SQ1eQ12Q1OQ2SO1Q1PQ2SO1Q1fQ1kQ1JQ2PO1Q1lO2O1S2TO4O2S2UQ1UQ1PQ2UO1Q17Q19O1O2O2S2Vn10112000021112101Q2Vn0100000020101S2WQ1UQ1PQ2WO1f3O2O2Q1bQ1cQ1?Q1Df5Q1@Q22Q12O1Q1aQ11Q12Q22Q12O1f4Q1NQ12Q2=Q2>Q1Qf6O1f0f4O6Q1eQ12Q1eQ12Q1eQ12Q1eQ12Q1\Q1Yf5O1Q2JO4Q1UQ1Yf5O1Q17Q19O1O2S2XQ2MO4Q1UQ2XQ17Q19O1O2S2YQ2QO4Q1UQ2YQ17Q19O1O2S2ZQ2TO4S2[n10112000021112101Q2[n0100000020101O2Q1UQ1UQ2ZQ17Q19O1O2f3O2O2Q15O2Q15O2O3eQ1>Q10Q1?Q1@Q10Q1aQ11Q12Q10f4Q1DQ1EQ1EQ1[f6Q1XQ1Yf6O1Q15Q15O5Q1Jf4O1O2Q1RO2S2\Q1NQ12Q1OQ2\O1Q1PQ2\O1Q1QQ2\O1f0f4O6O2Q1EQ1EQ1]Q1Jf3O1O2Q2PO2S2]n10112000021112100Q2]n0100000020100S2^Q1UQ1PQ2^O1f3O2O2Q1Vf5Q1\Q1Yf5O1f4f3O5S2_O3eQ1FQ1Gf5f2Q1IO3O1g00Z`f5f2f1f0O4O6Q1UQ15f2O2g00\@f2O1O6Q1>Q10g00\af5f4f3f2O4Q2_O3ei263HbbpB0126i273HbvpB0127i284lastpB0128i293lenpB0129pB0120i2:1spB012:o").
Qed.

Lemma tsb_tail_pending : forall s A1 P1 buf len, ds_pending (tsb_tail s A1 P1 buf len) = P1 + 1 + 1 + 1 + 1 + len.
Proof. intros. reflexivity. Qed.


Lemma tsb_b0 : forall len, wrap8 (len mod 2 ^ 8) = wrap8 (Z.land (wrap16 len) 255).
Proof.
  intros len. rewrite wrap8_land255. rewrite !wrap8_mod', wrap16_mod'.
  rewrite Z.mod_mod by lia. symmetry. apply mod_pow2_mod_pow2. lia.
Qed.

Lemma tsb_b1 : forall len, wrap8 (len mod 2 ^ 16 / 2 ^ 8) = wrap8 (Z.shiftr (wrap16 (wrap16 len)) 8).
Proof.
  intros len. rewrite !wrap16_mod'. rewrite Z.mod_mod by lia. rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Lemma lnot_mod_mod : forall a n, 0 <= n -> (Z.lnot (a mod 2 ^ n)) mod 2 ^ n = (Z.lnot a) mod 2 ^ n.
Proof.
  intros a n Hn. rewrite !Z.lnot_eq_pred_opp.
  pose proof (Z.pow_pos_nonneg 2 n ltac:(lia) Hn) as Hp.
  replace (- (a mod 2 ^ n) - 1) with (0 - (a mod 2 ^ n + 1)) by lia.
  replace (- a - 1) with (0 - (a + 1)) by lia.
  rewrite (Zminus_mod 0 (a mod 2 ^ n + 1)), (Zminus_mod 0 (a + 1)). f_equal. f_equal.
  rewrite <- (Z.add_mod_idemp_l a 1 (2 ^ n)) by lia. reflexivity.
Qed.

Lemma tsb_b2 : forall len, wrap8 (Z.lxor (len mod 2 ^ 8) (-1)) = wrap8 (Z.land (wrap16 (Z.lnot len)) 255).
Proof.
  intros len. rewrite Z.lxor_m1_r. rewrite wrap8_land255. rewrite !wrap8_mod', wrap16_mod'.
  rewrite lnot_mod_mod by lia. symmetry. apply mod_pow2_mod_pow2. lia.
Qed.

Lemma tsb_b3 : forall len,
  wrap8 ((Z.lxor (len mod 2 ^ 16) (-1)) mod 2 ^ 32 / 2 ^ 8) = wrap8 (Z.shiftr (wrap16 (wrap16 (Z.lnot len))) 8).
Proof.
  ltac2:(KReplay.run1 (kr_t_TrSmallModel ()) [] "p%1p%2p%3p%4p'2g002fS10g00;4S11Q10g00FJS12g00^>S13f0g00:WS14g0075S15g007SS16g0088S17O1O1S18Q15Q16Q16Q16Q16Q17O1O1O1S19O1S1:O1S1;O2S1<O2S1=O1S1>Q10g00;RS1?Q10g00W;S1@g00^^S1AQ13f0Q14Q18Q15Q16Q1:O1O1S1BO2S1CO2S1DQ14Q18Q15Q19O1S1EO2S1FO2S1GO1Q1@g00XmS1Hg00E5S1IQ1IQ12f1O1O1O1Q1EO2O1S1JO3i201zpB0120Q11Q10Q13Q1AQ13Q1>Q1CO2Q1FO2S1KQ1FO2Q10Q1?Q10f0Q1JO3pB0120Q11Q10Q13Q1HQ1IQ1IQ12f0O1O1S1LO1S1MQ1EO2S1NQ1FO2Q10Q1?Q10Q13Q1AQ13Q12Q13f1Q1<O2S1OO1S1PQ1CO2Q1FO2Q1FO2S1Qf0O3pB0120Q11Q10Q13Q1LQ1<O2Q10Q1?Q10Q1QQ13Q1Hf0Q1EO2S1RQ1FO2O3pB0120S1SQ11Q10Q13Q12f0O1Q1<O2S1TQ10Q1?Q10Q1QQ13Q1HQ1=Q1EO2S1UQ1FO2S1VO3pB0120Q11Q10Q1TQ1SQ11Q10Q1AQ1TQ1FO2Q10Q1?Q10Q1QQ13f0Q1FO2S1WO3pB0120g00_;S1XQ10Q13Q1>Q1<O2Q10Q1?Q10Q1QQ13Q1Af0Q1FO2Q1FO2O3pB0120Q1>Q10Q1XQ10Q1HQ1DQ1EO2S1YQ10Q1?Q10Q1WQ13Q1AQ1OQ1FO2Q1FO2O3pB0120Q1XQ10Q1UQ10Q1?Q10Q13Q1HQ13f1Q1CO2Q1EO2Q1FO2Q1WO3pB0120Q1XQ10g00XOS1ZQ1Yg00_WS1[Q1EO1S1\O2Q10Q1?Q10f0Q13Q1HQ1OQ1EO2Q1FO2S1]O3pB0120Q1XQ10Q1Zf0Q1[Q1BO1S1^O2S1_Q10Q1?Q10Q1ZQ1RQ1\O2S1`Q1]O3pB0120Q1XQ10Q1ZQ1UQ1\O2Q10Q1?Q10Q1ZQ1HQ1Zf1Q1^O2Q1EO2Q1\O2S1af0O3pB0120Q1XQ10Q1Zf0Q1[Q1;O1S1bO2S1cQ10Q1?Q10Q1aQ1`O3pB0120g00`5Q1ZQ1HQ1_Q1EO2Q1\O2Q1ZQ1HQ1cQ1EO2Q1\O2Q10g004[S1dg0057S1ef0O2S1fQ11g00=LS1gg00`XS1hg00a6S1iQ1HQ1Zf2Q1^O2S1jQ1EO2S1kf1O2S1lQ1iQ1\f1O2S1mO2Q1gQ1?Q1gf0Q1iQ1ZQ1HQ1Zf3Q1bO2S1nQ1EO2S1oQ1\O2f2O2O3i211bpB0121Q11Q1gQ1hQ1iQ1HQ1Zf2Q1bO2S1pQ1EO2S1qf1O2S1rQ1mO2Q1gQ1?Q1gQ1hQ1iQ1HQ1Zf3Q1^O2S1sQ1EO2f2O2Q1iQ1\f2O2S1tO2f0O3pB0121Q11Q1gQ1iQ1jg00L_S1uf1Q1EO2S1vO2S1wQ1gQ1?Q1gQ1hf0Q1tO2S1xQ1hQ1iQ1of2O2Q1tO2O3pB0121Q11Q1gQ1iQ1pQ1vO2S1yQ1gQ1?Q1gQ1hQ1iQ1sQ1uf2Q1EO2S1zO2Q1tO2Q1xO3pB0121Q11Q1gQ1hQ1if2Q1vO2S1{Q1iQ1^Q1vO2S1|O2Q1gQ1?Q1gQ1xQ1hQ1iQ1nQ1zO2Q1tO2O3pB0121Q11Q1gQ1hQ1{Q1iQ1bQ1vO2S1}O2Q1gQ1?Q1gQ1hQ1hQ1if3Q1zO2S1~Q1iQ1^Q1zO2O2Q1tO2Q1xO3pB0121Q11Q1gg00aWS20Q1vQ1BO2Q1gQ1?Q1gQ1hQ1hQ1~f0O2S21Q1tO2Q1hQ1hQ1~Q1iQ1bQ1zO2O2S22Q1tO2O3pB0121Q11Q1gQ20f1Q1EO2S23Q1gQ1?Q1gQ1hQ1hQ1~Q20Q1zQ1BO2O2S24f0O2Q1hQ22f0O2O3pB0121Q11Q1gQ20Q1vQ1;O2Q1gQ1?Q1gQ1hQ24Q20f2Q1EO2S25O2Q1hQ21Q25O2O3pB0121g00b4S26f1Q1EO2g00bVS27g00:;S28f1Q1EO2S29Q1dQ1Ef1O2Q23O3Q25Q1gQ27Q28f3Q1EO2Q1dQ1Ef3O2Q1?Q1gQ1hQ1hQ1if6Q1uf5Q1EO2S2:O2S2;Q20Q2:Q1BO2S2<O2S2=f1O2Q1hQ1hQ2;Q20Q2:Q1;O2O2S2>f1O2O3f1Q28f4Q1EO2Q11Q1gQ2=Q1gQ1?Q1gf0Q1hQ1hQ1if7Q1uf6Q1EO2S2?O2S2@Q20Q2?Q1;O2O2S2Ag00c:S2BO2O3pB0121Q11Q1gQ2>Q1gQ1?Q1gQ1hQ2@Q20Q2?Q1BO2S2CO2f0O3pB0121Q26Q2:Q1BO2Q27Q28Q2:Q1BO2Q1dQ1BQ2:O2Q2<O3Q2CQ1gQ27Q28Q1uf7Q1EO2S2DQ1BO2Q1dQ1BQ2DO2Q1?Q1gQ1hQ1if:Q1uf9Q1EO2S2EO2S2Ff1O2Q1hQ2FQ20Q2EQ1;O2S2GO2O3f1Q28Q1uf8Q1EO2S2HQ1BO2Q26Q2EQ1;O2S2IQ27Q28Q2EQ1;O2Q1dQ1;Q2EO2Q2GO3S2JQ20Q1uf:Q1EO2Q1;O2S2KQ1gQ27Q28Q1uf;Q1EO2S2LQ1;O2S2MQ1dQ1;Q2LO2S2NQ1?Q1gQ1hQ1if>Q1uf=Q1EO2O2S2OQ2BO2S2PQ1hQ2Of1O2S2QO3f1Q28Q1uf<Q1EO2S2RQ1;O2S2Sg003DS2TQ1gQ2PO2Q1?Q1gQ2PQ2PO3ei222H1pB0122f0O1Q1dQ1;Q2RO2S2UQ2TQ10Q12Q13f?Q1<O2O1S2VO2Q1?Q10f>Q2VO3S2WeS2XQ2Wg00cZQ18Q1;O2S2YQ28Q1eQ18O2Q1dQ1eQ1;O2S2ZQ28Q1eQ1<O2S2[pB1000pB1000S2\Q1dQ1eQ18O2S2]g00dBS2^g00d^Q18Q1;f1O3pB0000i232HapB0123S2_Q2]Q2^Q1dQ1eQ1<O2S2`pB1000pB1123S2ag00eBS2bfBQ1<O2S2cQ1dQ1efBO2Q2`Q1dQ1eQ13fDQ1<O2S2dO2pB1000pB1000S2eg00f3S2ffCQ1<O2S2gg00fTQ1?Q10Q1<Q1eO3S2hO1S2iQ1?Q10fDQ1ug00fmS2jQ1<Q1AfDQ1<O2O2Q2dO2O3pB1000S2kg00gJS2lfDQ1<O2S2mQ2[g004@S2nQ1dQ1eQ13fEQ1<O2S2oO2Q28Q2oQ1<O2O2pB1000S2pg00h1S2qfEQ1<O2S2rQ28Q1<Q1eO2S2sQ2nQ28Q1<Q13fFQ1<O2S2tO2Q1dQ2tQ1eO2O2pB1000S2ug00hXS2vfFQ1<O2S2wQ2hQ1?Q10Q1AfGQ1<O2Q1eO3pB1000S2xg00i>S2yfGQ1<O2S2zQ2hQ1?Q10Q13fHQ1<O2fHO3pB1000S2{Q1AfHQ1<O2S2|Q10Q13fIQ1<O2S2}Q10p-0Q10g00idS2~g00jDS30O1g00k0S31Q30O1g00kPQ10f1O2S32g00knS33Q10O1g00lLS34g00m0S35Q10O1g00m[S36g00n:S37Q37g00nZS38g00o:S39Q35Q10O1Q36Q37Q37Q38g00o^S3:Q10g010IS3;Q10Q1;O2S3<g010lS3=g011SQ10g0126Q10Q17O2S3>Q3;Q10Q1EO2S3?O3S3@O4g012YS3AO7g0139S3BQ37O1Q34Q35Q10O1Q36Q37Q37Q38Q39Q35Q10O1Q36Q37Q37Q38Q3:Q10Q3>g013[Q3?O4Q3AO7Q3BQ37O1g014BS3CQ35Q10O1Q36Q37Q37Q38f3O6O8S3DO8g014fQ35Q10O1Q38O2S3Eg015Hf0f2Q2TQ1gQ2BO2Q1?Q1gg016:f0f2O2Q2BO3dg016fQ10Q1ef1O3O4S3Fi244__ffpB2124i258__varmappB2125i265__witpB2126i274__x1pB0127i284__p1pB0128p-0Q10Q1dQ1;Q1uf0Q1EO2S3GO2Q29f3pB1000S3HpB1000pB1127pB1128f0Q1?Q1gQ1hQ1ifJQ1ufIQ1EO2O2S3IQ2BO2S3JQ1hQ3Ig017ES3KO2S3LO3fIf<fDO4i297__arithpB2129i2:1rpB212:i2;1qpB212;i2<2H6pB212<i2=2H5pB212=i2>2H4pB212>i2?2H3pB212?i2@2H2pB212@i2A6__sat2pB212Ai2B6__sat3pB212Bi2C6__sat4pB212Ci2D5heq_xpB212DQ1?Q1gQ2PQ1hQ2OQ3KO2S3MO3epB0122f0O1n200212100000021100011000i2E2b0pB212EpB2121i2F2H0pB012Ff0O1Q1dQ1BQ2HO2Q2IQ2JQ2KQ1gQ27Q2MQ2NQ1?Q1gQ3MQ2QO3f1Q2SQ2XQ2WQ2YQ2\Q2_Q2aQ2cQ2eQ2gQ2kQ2mQ2pQ2rQ2uQ2wQ2xQ2zQ2{Q2|Q10Q2}Q10p-0Q10Q2~Q30O1Q31Q30O1Q32Q33Q10O1Q34Q35Q10O1Q36Q37Q37Q38Q39Q35Q10O1Q36Q37Q37Q38Q3:Q10Q3;Q10Q1BO2S3NQ3=Q3@O4Q3AO7Q3BQ37O1Q3DO8Q3EQ3FpB2124pB2125pB2126pB0127pB0128p-0Q10Q1dQ1BQ3GO2Q3HpB1000pB1127pB1128f0Q1?Q1gQ3LQ3JO3fIf@fDO4pB2129pB212:pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212DQ1?Q1gQ3MQ2PO3epB0122f0O1Q2UQ2XQ2WQ2YQ2\Q2_Q2aQ2cQ2eQ2gQ2kQ2mQ2pQ2rQ2uQ2wQ2xQ2zQ2{Q2|Q10Q2}Q10Q1gQ2~Q30O1Q31Q30O1g017eS3OQ10O1Q33Q10O1g018CQ35Q10O1Q36Q37Q37g018gQ35Q10O1Q36Q37Q37g019KS3PQ3CQ35Q10O1Q36Q37Q37Q3Pf2O6g019kQ35Q10O1Q36Q37Q37Q3PO5O7S3QQ3QO6Q3EQ3FpB2124pB2125pB2126pB0128Q1gQ1?Q1gQ1hf0Q3KO2S3RQ3RO3pB1128f0Q3IO1pB2129pB212:pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212DQ1?Q1gQ3MQ3MO3epB0122f0O1n200212100000021100011000pB212EpB2121pB012Ff0O1n200212100000021100011000pB212EpB2121Q1hQ2>Q2BO2S3Sg01:OS3TQ2>O1O6Q1hQ2=Q2BO2S3UQ3TQ2=O1O6Q1?Q1gQ3UQ3SO3ei2G1HpB012Gf0O1Q1dQ1Ef4O2Q11Q1gQ3KQ1gQ1?Q1gf0Q1hQ2AQ3KO2O3pB0121Q11Q1gQ3KQ1gQ1?Q1gQ3Kf0O3pB0121Q2TQ1gQ3KO2Q1hQ2>Q3KO2S3Vg01:nS3WQ2>O1O6Q1hQ2=Q3KO2S3XQ3WQ2=O1O6Q1?Q1gQ3XQ3VO3epB012Gf0O1n200212100001021100011000pB212EpB2121Q1}g01;NS3YQ1;Q1vQ2TQ10Q12Q13f3Q1<O2O1S3ZO2Q1?Q10f2Q3ZO3S3[eS3\Q3[Q2YQ2\Q2_Q2aQ2bf6Q1<O2S3]Q1dQ1ef6O2Q2`Q1dQ1eQ13f8Q1<O2S3^O2pB1000pB1000S3_Q2ff7Q1<O2S3`Q2iQ1?Q10f8Q1uQ2jQ1<Q1Af8Q1<O2O2Q3^O2O3pB1000S3aQ2lf8Q1<O2S3bQ2[Q2nQ1dQ1eQ13f9Q1<O2S3cO2Q28Q3cQ1<O2O2pB1000S3dQ2qf9Q1<O2S3eQ2sQ2nQ28Q1<Q13f:Q1<O2S3fO2Q1dQ3fQ1eO2O2pB1000S3gQ2vf:Q1<O2S3hQ2hQ1?Q10Q1Af;Q1<O2Q1eO3pB1000S3iQ2yf;Q1<O2S3jQ2hQ1?Q10Q13f<Q1<O2f<O3pB1000S3kQ1Af<Q1<O2S3lQ10Q13f=Q1<O2S3mQ10Q2~Q30O1Q31Q30O1Q3OQ10O1Q33Q10O1Q39Q35Q10O1Q36Q37Q37Q38Q3:Q10Q3;Q10Q1eO2S3nQ3=Q3<O4Q3AO7Q3EQ3FpB2124pB2125pB2126Q2Zf0pB2129S3opB212:pB212;pB212?pB212@pB2122pB212FpB212Gi2H6__sat0pB212Hi2I6__sat1pB212IpB212ApB212DQ3\Q3[Q2YQ2\Q2_Q2aQ3]Q3_Q3`Q3aQ3bQ3dQ3eQ3gQ3hQ3iQ3jQ3kQ3lQ10Q3mQ10Q10Q2~Q30O1Q31Q30O1Q32Q33Q10O1Q34Q35Q10O1Q36Q37Q37Q38Q39Q35Q10O1Q36Q37Q37Q38Q3:Q10Q3nQ3=Q3>O4Q3AO7S3pQ3BQ37O1Q39Q35Q10O1Q36Q37Q37Q38Q3:Q10Q3nQ3=Q3@O4Q3AO7O8Q3EQ3FpB2124pB2125pB2126pB0127Q10Q1fQ1dQ1eQ1vO2pB1000pB1127f0f=f<O2S3qpB2129pB212:pB212;pB212?pB212@pB2122pB212FpB212GpB212HpB212IpB212ApB212DS3rO4O6Q1mQ3YQ1Ef1Q3\Q3[Q2YQ2\Q2_Q2aQ3]Q3_Q3`Q3aQ3bQ3dQ3eQ3gQ3hQ3iQ3jQ3kQ3lQ10Q3mQ10Q2~Q30O1Q31Q30O1Q3OQ10O1Q33Q10O1Q39Q35Q10O1Q36Q37Q37Q38Q3:Q10Q3nQ3=Q3?O4Q3AO7Q3EQ3FpB2124pB2125pB2126Q1dQ1eQ1EO2f0pB2129S3spB212:pB212;pB212?pB212@pB2122pB212FpB212GpB212HpB212IpB212ApB212DQ3\Q3[Q2YQ2\Q2_Q2aQ3]Q3_Q3`Q3aQ3bQ3dQ3eQ3gQ3hQ3iQ3jQ3kQ3lQ10Q3mQ10Q10Q2~Q30O1Q31Q30O1Q32Q33Q10O1Q34Q35Q10O1Q36Q37Q37Q38Q3pQ3BQ37O1Q3pO8Q3EQ3FpB2124pB2125pB2126pB0127Q10Q1fQ1dQ1ef1O2pB1000pB1127Q3qpB2129pB212:pB212;pB212?pB212@pB2122pB212FpB212GpB212HpB212IpB212ApB212DS3tO4O6Q1|Q3YQ1BQ1vQ3\Q3[Q2YQ2\Q2_Q2aQ3]Q3_Q3`Q3aQ3bQ3dQ3eQ3gQ3hQ3iQ3jQ3kQ3lQ10Q3mQ10Q2~Q30O1Q31Q30O1Q3OQ10O1Q33Q10O1Q39Q35Q10O1Q36Q37Q37Q38Q3:Q10Q3nQ3=Q3NO4Q3AO7Q3EQ3FpB2124pB2125pB2126Q1dQ1eQ1BO2f0pB2129S3upB212:pB212;pB212?pB212@pB2122pB212FpB212GpB212HpB212IpB212ApB212DQ3rO4O6Q1yg01<;S3vf2Q1bQ1vO3O6Q1wQ3vf2Q1^Q1vO3O6Q1rg01<^S3wQ1pQ1Ef1Q3tO4O6Q1lQ3wQ1jQ1Ef1Q3tO4O6Q1iQ1ZQ1qQ1\O2f1O2Q3vQ1qQ1\f1O3O6Q1iQ1ZQ1kQ1\O2f1O2Q3vQ1kQ1\f1O3O6i2J2HnpB012Ji2K1npB012KO3Q1=g01=CS3xf0Q1;Q2TQ10Q1PO2Q1?Q10f0Q1PO3S3yeS3zQ3yQ2YQ2\Q2_Q2aQ2bf4Q1<O2S3{Q1dQ1ef4O2Q2`Q1dQ1eQ13f6Q1<O2S3|O2pB1000pB1000S3}Q2ff5Q1<O2S3~Q2iQ1?Q10f6Q1uQ2jQ1<Q1Af6Q1<O2O2Q3|O2O3pB1000S40Q2lf6Q1<O2S41Q2[Q2nQ1dQ1eQ13f7Q1<O2S42O2Q28Q42Q1<O2O2pB1000S43Q2qf7Q1<O2S44Q2sQ2nQ28Q1<Q3^O2Q1dQ3^Q1eO2O2pB1000S45Q2vf8Q1<O2S46Q2hQ1?Q10Q1Af9Q1<O2Q1eO3pB1000S47Q2yf9Q1<O2S48Q2hQ1?Q10Q3ff:O3pB1000S49Q1Af:Q1<O2S4:Q10Q13f;Q1<O2S4;Q10Q3opB212:pB212;pB212?pB212@pB2122pB212FpB212GpB212HpB212IpB212ApB212DO3O6Q1VQ3xQ1UQ1EQ3zQ3yQ2YQ2\Q2_Q2aQ3{Q3}Q3~Q40Q41Q43Q44Q45Q46Q47Q48Q49Q4:Q10Q4;Q10Q3spB212:pB212;pB212?pB212@pB2122pB212FpB212GpB212HpB212IpB212ApB212DS4<O3O6Q1DQ3xf0Q1BQ3zQ3yQ2YQ2\Q2_Q2aQ3{Q3}Q3~Q40Q41Q43Q44Q45Q46Q47Q48Q49Q4:Q10Q4;Q10Q3upB212:pB212;pB212?pB212@pB2122pB212FpB212GpB212HpB212IpB212ApB212DO3O6Q13Q1YQ1FO2Q3xQ1YQ1EQ4<O3O6Q1AQ1=Q1FO2g01=fS4=Q1=Q1EQ4<O3O6Q1GQ4=Q1DQ1EQ4<O3O6i2L1xpB212LQ1Tg01>Of0Q1;Q3oO3O6Q1HQ1TQ1EO2Q4=Q1TQ1EQ3sO3O6Q13Q1TQ1<O2g01@0Q12f0O1Q1<Q2YQ2\Q2_Q2aQ2~Q30O1Q31Q30O1Q3OQ10O1Q33Q10O1g01@QQ35Q10O1Q36Q37Q37Q38Q39Q35Q10O1Q36Q37Q37Q38Q3:Q10g01A5Q10Q3;Q10Q18O2g01AXQ1:O1O3g01B6Q3nO4Q3AO7O6Q3EQ3FpB2124pB2125pB2126Q2hg01B]pB1000f0pB2129pB212HpB212IO3O6Q1Lg01C:S4>Q12f0O1O1O6Q1MQ4>Q1LO1O6Q1@Q1NO1g01DWS4?Q1NO1O6Q1@Q1KO1Q4?Q1KO1O6g01F3Q1=g01FQQ15Q17O1O1O2g01FnQ1=O1O6i2M3lenpB012Mo").
Qed.
