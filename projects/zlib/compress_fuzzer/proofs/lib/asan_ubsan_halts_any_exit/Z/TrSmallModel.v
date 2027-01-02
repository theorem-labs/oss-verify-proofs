(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/TrSmallModel.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import FillWinMem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import BitsModel2.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import Trees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_TrSmallModel () := "I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=deflate_state00I47Corelib4Init9Datatypes6option00I47Corelib7Numbers7BinNums1Z00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_bi_validK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_bi_bufC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3powC47Corelib4Init5Logic8eq_ind_rI47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;set_pendingI47Corelib4Init9Datatypes4bool00C47Corelib4Init9Datatypes4negbC56Stdlib6ZArith6BinInt1Z3eqbC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?set_pending_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z5Trees9put_shortC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z5Trees9bi_windupC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z5Trees9send_bitsK47Corelib7Numbers7BinNums8positive01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface6wrap16C56Stdlib6ZArith6BinInt1Z4lnotC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface8arr_blitC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_pending_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:ds_pendingC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_windowC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<TrSmallModel8tsb_tailC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<TrSmallModel6tsb_hAC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<TrSmallModel6tsb_hPC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z9SendModel4upd4C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState<set_bi_validC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:set_bi_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7arr_setC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface5wrap8C56Stdlib6ZArith6BinInt1Z4landC56Stdlib6ZArith6BinInt1Z6shiftrC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface4parrK47Corelib4Init5Logic2eq01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<TrSmallModel;tsb_head_eqC56Stdlib6ZArith6BinInt1Z7add_0_lC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z5Trees?tr_stored_block".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma upd4_pending_buf : forall s A P B V, ds_pending_buf (upd4 s A P B V) = A.
Proof. intros. reflexivity. Qed.
Lemma upd4_pending : forall s A P B V, ds_pending (upd4 s A P B V) = P.
Proof. intros. reflexivity. Qed.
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
  ltac2:(KReplay.run1 (kr_t_TrSmallModel ()) [] "p%1p%2p'2g0000S10g001US11g0027S12O1Q12Q12g002US13g0030S14g003LS15g003jS16f3O1O2Q14Q16f3O1g005KS17g005iS18Q18Q18Q18g006NS19O1O1O1S1:O1O1S1;O2O2Q13Q14Q15g0073S1<f4O1O2g008RQ1<f4O1g008nQ17Q18Q19O1O1Q1;O2O2O2g009KS1=Q12f2Q12g009iS1>Q10g00:CS1?g00;dS1@Q10g00<DS1Ag00<bS1Bf4Q15O2O1S1CQ11Q12Q10f5g00=?S1Dg00>dS1EQ1Eg00@<S1Fg00ATS1Gf7f1Q17g00BlS1HQ19O1O1S1IO3O1g00CQS1Jf5O1O2Q1Jg00DgS1Kf5O1O1S1LO2S1Mg00EES1NQ12g00F]S1OQ1MO1g00HAS1PQ1MO1g00IaS1QQ1MO1f0f5O6O2Q1EQ1EQ1FQ1Gf6f0Q1IO3O1Q1Jf4O1O2Q1JQ1Kf4O1O1S1RO2S1Si203bufi213offn10112000021112100Q1Sn0100000020100S1Tg00K@S1UQ1PQ1TO1f4O2O2g00K]S1Vf6g00M;S1Wf6f3O2S1Xg00NWS1Yf6O1f5f4O5S1ZO3i221zpB0122Q1=Q10g00P3S1[f5Q1Wf5f2O2S1\Q1Yf5O1Q15Q15O5S1]Q10Q1>Q10Q1?Q1@Q10Q1CQ11Q12Q10f5Q1DQ1EQ1Ef1Q1Jf5O1O2Q1LO2S1^Q1NQ12Q1OQ1^O1Q1PQ1^O1Q1QQ1^O1f0f5O6O2Q1EQ1Ef0Q1Jf4O1O2Q1RO2S1_n10112000021112100Q1_n0100000020100S1`Q1UQ1PQ1`O1f4O2O2Q1ZO3i231dpB0123Q1AQ1Bf3Q15O2O1S1aQ1@Q1@Q1>Q10Q1?Q1@Q10f0Q11Q12Q10f6Q1DQ1?Q1DQ1?Q1DQ1?Q1DQ1?Q1Dg00QJS1bg00RlS1cQ1?Q1Df8Q1Wf8f5O2S1dO2Q1Yf8O1O2Q15O2Q15O2g00TLS1eQ12Q1dQ1Yf8O1g00UcS1fg00W8S1gQ1Jf6O1Q17Q1HQ1HQ1HQ1HQ1HQ1HQ1HQ19O1O1O1O1O1O1O1O1S1hO2O1O4S1iO2Q1UQ1Yf8O1Q17Q19O1O2S1jO2Q1eQ12Q1iQ1jQ1fg00WVS1kQ1JQ1Jf6O1O1Q17Q1:O1S1lO2O1O4S1mO2Q1UQ1jQ17Q19O1O2S1nO2Q1eQ12Q1mQ1nQ1fQ1gQ1JQ1Kf6O1O1S1oQ1hO2O1O4S1pO2Q1UQ1nQ17Q19O1O2S1qO2Q1eQ12Q1pQ1qQ1fQ1kQ1JQ1oO1Q1lO2O1O4S1rO2Q1UQ1qQ17Q19O1O2S1sO2Q1NQ12Q1rQ1sQ1Qf8O1f0f6O6S1tO2S1uQ1?Q1DQ1?Q1DQ1?Q1DQ1?Q1DQ1bQ1cQ1?Q1Df7Q1Wf7f4O2S1vO2Q1Yf7O1O2Q15O2Q15O2Q1eQ12Q1vQ1Yf7O1Q1fQ1gQ1Jf5O1Q1hO2O1O4S1wO2Q1UQ1Yf7O1Q17Q19O1O2S1xO2Q1eQ12Q1wQ1xQ1fQ1kQ1JQ1Jf5O1O1Q1lO2O1O4S1yO2Q1UQ1xQ17Q19O1O2S1zO2Q1eQ12Q1yQ1zQ1fQ1gQ1LQ1hO2O1O4S1{O2Q1UQ1zQ17Q19O1O2S1|O2Q1eQ12Q1{Q1|Q1fQ1kQ1JQ1LO1Q1lO2O1O4S1}O2Q1UQ1|Q17Q19O1O2S1~O2S20n10112000021112101Q20n0100000020101S21Q1UQ1PQ21O1f5O2O2Q1bQ1cQ1?Q1Df7Q1@g00X6S22Q12O1f0Q11Q12Q22Q12O1f6Q1tQ1}n10112000021112101Q1}n0100000020101O2Q1UQ1~f5O2S23O2Q15O2Q15O2O3f0Q11Q12Q1>Q10Q1?Q11Q12Q10f0Q1uQ20n10112000021112101S24Q1UQ1PQ24O1f5O2O2Q1bQ1cQ1?Q1Df7Q11Q12Q22Q12O1f0Q1tQ1}n10112000021112101O2Q23O2Q15O2Q15O2O3f5Q12g00YJS25Q10Q1bQ1cQ1?Q1Df8Q1tO2Q1UQ1sf6O2O2Q15O2Q15O2O2pB0122f0O1Q25Q10Q1bQ1cQ1?Q1Df6Q1eQ12Q1eQ12Q1eQ12Q1eQ12Q1XQ1Yf6O1Q1fQ1gQ1Jf4O1Q1hO2O1S26O4Q1UQ1Yf6O1Q17Q19O1O2S27Q1fQ1kQ1JQ1Jf4O1O1Q1lO2O1S28O4Q1UQ27Q17Q19O1O2S29Q1fQ1gQ1RQ1hO2O1S2:O4Q1UQ29Q17Q19O1O2S2;Q1fQ1kQ1JQ1RO1Q1lO2O1S2<O4S2=O2Q1UQ1UQ2;Q17Q19O1O2S2>f4O2O2Q15O2Q15O2O2S2?i241on10112401021112201Q2?i251bn0112501020101pB2125Q1>Q10Q1?Q1@Q10Q1aQ11Q12Q10f4Q1DQ1?Q1DQ1?Q1DQ1?Q1DQ1?Q1DQ1bQ1cQ1?Q1Df6Q1XO2Q1Yf6O1O2Q15O2Q15O2S2@Q1eQ12Q1OQ2@O1Q1PQ2@O1Q26O4O2S2AQ1UQ1PQ2AO1Q17Q19O1O2O2S2BQ1eQ12Q1OQ2BO1Q1PQ2BO1Q28O4O2S2CQ1UQ1PQ2CO1Q17Q19O1O2O2S2DQ1eQ12Q1OQ2DO1Q1PQ2DO1Q2:O4O2S2EQ1UQ1PQ2EO1Q17Q19O1O2O2S2FQ1eQ12Q1OQ2FO1Q1PQ2FO1Q2<O4O2S2GQ1UQ1PQ2GO1Q17Q19O1O2O2S2HQ1NQ12Q1OQ2HO1Q1PQ2HO1Q1QQ2HO1f0f4O6O2Q1?Q1DQ1?Q1DQ1?Q1DQ1?Q1DQ1bQ1cQ1?Q1Df5Q1\O2Q1Yf5O1O2Q15O2Q15O2S2IQ1eQ12Q1OQ2IO1Q1PQ2IO1Q1fQ1gQ1Jf3O1Q1hO2O1S2JO4O2S2KQ1UQ1PQ2KO1Q17Q19O1O2O2S2LQ1eQ12Q1OQ2LO1Q1PQ2LO1Q1fQ1kQ1JQ1Jf3O1O1Q1lO2O1S2MO4O2S2NQ1UQ1PQ2NO1Q17Q19O1O2O2S2OQ1eQ12Q1OQ2OO1Q1PQ2OO1Q1fQ1gQ1JQ1Kf3O1O1S2PQ1hO2O1S2QO4O2S2RQ1UQ1PQ2RO1Q17Q19O1O2O2S2SQ1eQ12Q1OQ2SO1Q1PQ2SO1Q1fQ1kQ1JQ2PO1Q1lO2O1S2TO4O2S2UQ1UQ1PQ2UO1Q17Q19O1O2O2S2Vn10112000021112101Q2Vn0100000020101S2WQ1UQ1PQ2WO1f3O2O2Q1bQ1cQ1?Q1Df5Q1@Q22Q12O1Q1aQ11Q12Q22Q12O1f4Q1NQ12Q2=Q2>Q1Qf6O1f0f4O6Q1eQ12Q1eQ12Q1eQ12Q1eQ12Q1\Q1Yf5O1Q2JO4Q1UQ1Yf5O1Q17Q19O1O2S2XQ2MO4Q1UQ2XQ17Q19O1O2S2YQ2QO4Q1UQ2YQ17Q19O1O2S2ZQ2TO4S2[n10112000021112101Q2[n0100000020101O2Q1UQ1UQ2ZQ17Q19O1O2f3O2O2Q15O2Q15O2O3eQ1>Q10Q1?Q1@Q10Q1aQ11Q12Q10f4Q1DQ1EQ1EQ1[f6Q1XQ1Yf6O1Q15Q15O5Q1Jf4O1O2Q1RO2S2\Q1NQ12Q1OQ2\O1Q1PQ2\O1Q1QQ2\O1f0f4O6O2Q1EQ1EQ1]Q1Jf3O1O2Q2PO2S2]n10112000021112100Q2]n0100000020100S2^Q1UQ1PQ2^O1f3O2O2Q1Vf5Q1\Q1Yf5O1f4f3O5S2_O3eQ1FQ1Gf5f2Q1IO3O1g00Ydf5f2f1f0O4O6Q1UQ15f2O2g00[Ef2O1O6Q1>Q10g00[ff5f4f3f2O4Q2_O3ei263HbbpB0126i273HbvpB0127i284lastpB0128i293lenpB0129pB0120i2:1spB012:o").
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
  intros len. rewrite Z.lxor_m1_r. rewrite !wrap8_mod', !wrap16_mod'. rewrite Z.mod_mod by lia.
  rewrite Z.shiftr_div_pow2 by lia.
  rewrite <- (lnot_mod_mod len 16) by lia.
  set (x := Z.lnot (len mod 2 ^ 16)).

  rewrite <- !Z.shiftr_div_pow2 by lia. rewrite <- !Z.land_ones by lia.
  apply Z.bits_inj'. intros n Hn.
  rewrite !Z.land_spec, !Z.shiftr_spec, !Z.land_spec by lia.
  rewrite !Z.testbit_ones_nonneg by lia.
  destruct (Z.ltb_spec n 8); cbn [andb]; [|rewrite !Bool.andb_false_r; reflexivity].
  rewrite !Bool.andb_true_r.
  destruct (Z.ltb_spec (n + 8) 32), (Z.ltb_spec (n + 8) 16); cbn [andb]; try lia; reflexivity.
Qed.
