(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefDeflSafeW.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import FillWinMem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefDeflSafeW () := "I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=deflate_state00I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z3ltbC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_strstartC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?set_block_startC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState<set_strstartC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?set_match_startC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:set_windowC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface8arr_blitC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_windowK47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface6wrap32C56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_match_startC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_block_startC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_insertI47Corelib4Init9Datatypes4bool00I47Corelib4Init5Logic3and00I47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:ds_pendingC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8set_prevC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8set_headC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:set_insertC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z9DeflateLz?slide_hash_loopC56Stdlib6ZArith6BinInt1Z6to_natC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState<ds_hash_sizeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7ds_headC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_w_sizeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7ds_prevC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_pending_outC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_bi_validC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_bi_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface3arrC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_pending_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_lit_bufsizeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateStateCds_pending_buf_sizeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_sym_nextC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:ds_sym_endC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8ds_levelC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_strategyC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?ds_match_lengthC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_prev_lengthC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateStateBds_match_availableC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?ds_dyn_ltree_fcC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?ds_dyn_dtree_fcC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_statusI47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:cs_out_revC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7ds_strmC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState<cs_avail_outC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState<cs_total_outC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState<ds_lookaheadC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;cs_avail_inK47Corelib4Init5Logic3and01K47Corelib4Init5Logic2eq01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<RefDeflSafeW7fw_keepC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<FillWinModel8fw_slide".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition fw_keep (a b : deflate_state) : Prop :=
  ds_pending b = ds_pending a /\ ds_pending_out b = ds_pending_out a /\ ds_bi_valid b = ds_bi_valid a /\ ds_bi_buf b = ds_bi_buf a
  /\ ds_pending_buf b = ds_pending_buf a /\ ds_lit_bufsize b = ds_lit_bufsize a /\ ds_pending_buf_size b = ds_pending_buf_size a
  /\ ds_sym_next b = ds_sym_next a /\ ds_sym_end b = ds_sym_end a /\ ds_level b = ds_level a /\ ds_strategy b = ds_strategy a
  /\ ds_match_length b = ds_match_length a /\ ds_prev_length b = ds_prev_length a /\ ds_match_available b = ds_match_available a
  /\ ds_dyn_ltree_fc b = ds_dyn_ltree_fc a /\ ds_dyn_dtree_fc b = ds_dyn_dtree_fc a /\ ds_status b = ds_status a
  /\ cs_out_rev (ds_strm b) = cs_out_rev (ds_strm a) /\ cs_avail_out (ds_strm b) = cs_avail_out (ds_strm a)
  /\ cs_total_out (ds_strm b) = cs_total_out (ds_strm a)
  /\ ds_lookahead b + cs_avail_in (ds_strm b) = ds_lookahead a + cs_avail_in (ds_strm a).

Lemma fw_keep_refl : forall a, fw_keep a a.
Proof. intros a. repeat split; reflexivity. Qed.

Lemma fw_keep_trans : forall a b c, fw_keep a b -> fw_keep b c -> fw_keep a c.
Proof.
  intros a b c HA HB. unfold fw_keep in *.
  destruct HA as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16 & A17 & A18 & A19 & A20 & A21).
  destruct HB as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15 & B16 & B17 & B18 & B19 & B20 & B21).
  rewrite B1, B2, B3, B4, B5, B6, B7, B8, B9, B10, B11, B12, B13, B14, B15, B16, B17, B18, B19, B20, B21.
  repeat split; assumption.
Qed.

Lemma fw_slide_keep : forall s ws more, fw_keep s (fw_slide s ws more).
Proof.
  ltac2:(KReplay.run1 (kr_t_RefDeflSafeW ()) [] "p%1p%2p'2g0000S10g001US11Q11g0023g002PS12g0041S13g005VS14g0078S15g008]S16f2g00:=S17Q11g00;US18f2O1g00=4S19Q18f2O1f1g00=RS1:g00>hS1;f1f0O2O1O6O2S1<Q1:Q1;g00?ES1=Q1<O1f1O2O1O2S1>Q1;Q12Q1>O1f1O2O2S1?Q1;g00@iS1@Q1?O1f1O2O2S1AO1g00BMQ1AO1O2g00ClS1BQ1Bg00DLS1Cg00DgS1DQ11g00EAS1Eg00FaS1Fg00H?S1GQ1BQ10f0g00I]S1HQ13Q14Q15Q16f4Q17Q11Q18f4O1Q19Q18f4O1f3Q1:Q1;f3f2O2O1O6O2S1IQ1:Q1;Q1=Q1IO1f3O2O1O2S1JQ1;Q12Q1JO1f3O2O2S1KQ1;Q1@Q1KO1f3O2O2S1LQ12Q1LO1O2Q1Ln0100000020101S1Mg00K=S1Ng00L_S1Og00M?S1PQ1MO1S1QO1g00NaS1RQ1MO1Q1Qg00P>S1SQ1MO1S1TO4O2S1UQ1NQ1OQ1TO1g00Q]S1VQ1UO1Q1TQ1TO4O2S1WO1Q1Ef4O1O3Q1CQ1DQ11g00S:S1XQ1WO1Q1Xf4O1O3Q1CQ1DQ11g00T^S1YQ1WO1Q1Yf4O1O3Q1CQ1DQ11g00V?S1ZQ1WO1Q1Zf4O1O3Q1CQ1Dg00W^S1[g00Y1S1\Q1WO1Q1\f4O1O3Q1CQ1DQ11g00ZUS1]Q1WO1Q1]f4O1O3Q1CQ1DQ11g00\9S1^Q1WO1Q1^f4O1O3Q1CQ1DQ11g00]bS1_Q1WO1Q1_f4O1O3Q1CQ1DQ11g00_CS1`Q1WO1Q1`f4O1O3Q1CQ1DQ11g00`cS1aQ1WO1Q1af4O1O3Q1CQ1DQ11g00bAS1bQ1WO1Q1bf4O1O3Q1CQ1DQ11g00cbS1cQ1WO1Q1cf4O1O3Q1CQ1DQ11g00eGS1dQ1WO1Q1df4O1O3Q1CQ1DQ11g00fkS1eQ1WO1Q1ef4O1O3Q1CQ1DQ1[g00hSS1fQ1WO1Q1ff4O1O3Q1CQ1DQ1[g00j8S1gQ1WO1Q1gf4O1O3Q1CQ1DQ11g00k]S1hQ1WO1Q1hf4O1O3Q1CQ1Dg00m<S1iQ11O1g00m\S1jg00o<S1kQ1WO1S1lO1Q1jQ1kf4O1O1O3Q1CQ1DQ11g010YS1mQ1lO1Q1mQ1kf4O1O1O3Q1CQ1DQ11g012;S1nQ1lO1Q1nQ1kf4O1O1O3Q1DQ11g013]S1og014:S1pQ1WO1g015\S1qQ1lO1O2Q1oQ1pf4O1Q1qQ1kf4O1O1O2O3O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2f0g017=S1rQ1DQ11Q1Ef3O1Q1Ef3O1O3Q1CQ1DQ11Q1Xf3O1Q1Xf3O1O3S1sQ1CQ1DQ11Q1Yf3O1Q1Yf3O1O3S1tQ1CQ1DQ11Q1Zf3O1Q1Zf3O1O3S1uQ1CQ1DQ1[Q1\f3O1Q1\f3O1O3S1vQ1CQ1DQ11Q1]f3O1Q1]f3O1O3S1wQ1CQ1DQ11Q1^f3O1Q1^f3O1O3S1xQ1CQ1DQ11Q1_f3O1Q1_f3O1O3S1yQ1CQ1DQ11Q1`f3O1Q1`f3O1O3S1zQ1CQ1DQ11Q1af3O1Q1af3O1O3S1{Q1CQ1DQ11Q1bf3O1Q1bf3O1O3S1|Q1CQ1DQ11Q1cf3O1Q1cf3O1O3S1}Q1CQ1DQ11Q1df3O1Q1df3O1O3S1~Q1CQ1DQ11Q1ef3O1Q1ef3O1O3S20Q1CQ1DQ1[Q1ff3O1Q1ff3O1O3S21Q1CQ1DQ1[Q1gf3O1Q1gf3O1O3S22Q1CQ1DQ11Q1hf3O1Q1hf3O1O3S23Q1CQ1DQ1iQ11O1Q1jQ1kf3O1O1S24Q24O3S25Q1CQ1DQ11Q1mQ1kf3O1O1S26Q26O3S27Q1CQ1DQ11Q1nQ1kf3O1O1S28Q28O3S29Q1DQ11Q1oQ1pf3O1Q1qQ1kf3O1O1O2S2:Q2:O3S2;O2S2<O2S2=O2S2>O2S2?O2S2@O2S2AO2S2BO2S2CO2S2DO2S2EO2S2FO2S2GO2S2HO2S2IO2S2JO2S2KO2S2LO2S2MO2g017XS2NQ11Q1Ef3O1O2Q1rQ1sQ2MQ2NQ11Q1Xf3O1O2Q1rQ1tQ2LQ2NQ11Q1Yf3O1O2Q1rQ1uQ2KQ2NQ11Q1Zf3O1O2Q1rQ1vQ2JQ2NQ1[Q1\f3O1O2Q1rQ1wQ2IQ2NQ11Q1]f3O1O2Q1rQ1xQ2HQ2NQ11Q1^f3O1O2Q1rQ1yQ2GQ2NQ11Q1_f3O1O2Q1rQ1zQ2FQ2NQ11Q1`f3O1O2Q1rQ1{Q2EQ2NQ11Q1af3O1O2Q1rQ1|Q2DQ2NQ11Q1bf3O1O2Q1rQ1}Q2CQ2NQ11Q1cf3O1O2Q1rQ1~Q2BQ2NQ11Q1df3O1O2Q1rQ20Q2AQ2NQ11Q1ef3O1O2Q1rQ21Q2@Q2NQ1[Q1ff3O1O2Q1rQ22Q2?Q2NQ1[Q1gf3O1O2Q1rQ23Q2>Q2NQ11Q1hf3O1O2Q1rQ25Q2=Q2NQ1iQ11O1Q24O2Q1rQ27Q2<Q2NQ11Q26O2Q1rQ29Q2;Q2NQ11Q28O2Q2NQ11Q2:O2O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4S2OQ1CQ1DQ11Q1EQ1FQ1GQ1HQ13Q14Q15Q16f3Q17Q11Q18f3O1Q19Q18f3O1f2Q1:Q1;f2f1O2O1O6O2S2PQ1:Q1;Q1=Q2PO1f2O2O1O2S2QQ1;Q12Q2QO1f2O2O2S2RQ1;Q1@Q2RO1f2O2O2S2SQ12Q2SO1O2S2TQ1NQ1OQ1PQ2TO1S2UO1Q1RQ2TO1Q2UQ1SQ2TO1S2VO4O2S2WQ1NQ1OQ2VO1Q1VQ2WO1Q2VQ2VO4O2S2XO1Q1Ef3O1O3Q1CQ1DQ11Q1XQ2XO1Q1Xf3O1O3Q1CQ1DQ11Q1YQ2XO1Q1Yf3O1O3Q1CQ1DQ11Q1ZQ2XO1Q1Zf3O1O3Q1CQ1DQ1[Q1\Q2XO1Q1\f3O1O3Q1CQ1DQ11Q1]Q2XO1Q1]f3O1O3Q1CQ1DQ11Q1^Q2XO1Q1^f3O1O3Q1CQ1DQ11Q1_Q2XO1Q1_f3O1O3Q1CQ1DQ11Q1`Q2XO1Q1`f3O1O3Q1CQ1DQ11Q1aQ2XO1Q1af3O1O3Q1CQ1DQ11Q1bQ2XO1Q1bf3O1O3Q1CQ1DQ11Q1cQ2XO1Q1cf3O1O3Q1CQ1DQ11Q1dQ2XO1Q1df3O1O3Q1CQ1DQ11Q1eQ2XO1Q1ef3O1O3Q1CQ1DQ1[Q1fQ2XO1Q1ff3O1O3Q1CQ1DQ1[Q1gQ2XO1Q1gf3O1O3Q1CQ1DQ11Q1hQ2XO1Q1hf3O1O3Q1CQ1DQ1iQ11O1Q1jQ1kQ2XO1S2YO1Q24O3Q1CQ1DQ11Q1mQ2YO1Q26O3Q1CQ1DQ11Q1nQ2YO1Q28O3Q1DQ11Q1oQ1pQ2XO1Q1qQ2YO1O2Q2:O3O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2eQ2OQ1CQ1DQ11Q1EQ1FQ1GQ2SQ1NQ1OQ1PQ2SO1S2ZO1Q1RQ2SO1Q2ZQ1SQ2SO1S2[O4O2S2\Q1NQ1OQ2[O1Q1VQ2\O1Q2[Q2[O4O2S2]O1Q1Ef3O1O3Q1CQ1DQ11Q1XQ2]O1Q1Xf3O1O3Q1CQ1DQ11Q1YQ2]O1Q1Yf3O1O3Q1CQ1DQ11Q1ZQ2]O1Q1Zf3O1O3Q1CQ1DQ1[Q1\Q2]O1Q1\f3O1O3Q1CQ1DQ11Q1]Q2]O1Q1]f3O1O3Q1CQ1DQ11Q1^Q2]O1Q1^f3O1O3Q1CQ1DQ11Q1_Q2]O1Q1_f3O1O3Q1CQ1DQ11Q1`Q2]O1Q1`f3O1O3Q1CQ1DQ11Q1aQ2]O1Q1af3O1O3Q1CQ1DQ11Q1bQ2]O1Q1bf3O1O3Q1CQ1DQ11Q1cQ2]O1Q1cf3O1O3Q1CQ1DQ11Q1dQ2]O1Q1df3O1O3Q1CQ1DQ11Q1eQ2]O1Q1ef3O1O3Q1CQ1DQ1[Q1fQ2]O1Q1ff3O1O3Q1CQ1DQ1[Q1gQ2]O1Q1gf3O1O3Q1CQ1DQ11Q1hQ2]O1Q1hf3O1O3Q1CQ1DQ1iQ11O1Q1jQ1kQ2]O1S2^O1Q24O3Q1CQ1DQ11Q1mQ2^O1Q26O3Q1CQ1DQ11Q1nQ2^O1Q28O3Q1DQ11Q1oQ1pQ2]O1Q1qQ2^O1O2Q2:O3O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2ei201bn0112001020101pB2120g0182f2g019Of2f1f0O3O2ei214morepB0121i222wspB0122i231spB0123o").
Qed.

Lemma read_buf_keep : forall s off more,
  let r := read_buf s (RB_window off) more in fw_keep s (set_lookahead (fst r) (ds_lookahead (fst r) + snd r)).
Proof.
  intros s off more r. subst r. unfold read_buf. cbv zeta.
  destruct (_ =? 0); cbv iota beta; unfold fw_keep; dsred; [repeat split; reflexivity || lia|].
  destruct (ds_wrap s =? 1); [| destruct (ds_wrap s =? 2)]; dsred; repeat split; try reflexivity; lia.
Qed.

Lemma fill_window_insert_keep : forall n s str, fw_keep s (fill_window_insert n s str).
Proof.
  induction n as [|n IH]; intros s str; [apply fw_keep_refl|].
  cbn [fill_window_insert]. destruct (negb (ds_insert s =? 0)); [| apply fw_keep_refl]. cbv zeta.
  match goal with |- fw_keep s (if ?c then ?a else ?b) =>
    assert (K : fw_keep s a) by (unfold fw_keep; dsred; repeat split; reflexivity);
    destruct c; [exact K | exact (fw_keep_trans _ _ _ K (IH _ _))] end.
Qed.

Lemma fw_insert_keep : forall s, fw_keep s (fw_insert s).
Proof.
  intros s. unfold fw_insert. destruct (_ <=? _); [| apply fw_keep_refl]. cbv zeta.
  eapply fw_keep_trans; [| apply fill_window_insert_keep]. unfold fw_keep. dsred. repeat split; reflexivity.
Qed.

Lemma fill_window_body_keep : forall s ws, fw_keep s (fst (fill_window_body s ws)).
Proof.
  intros s ws. rewrite fill_window_body_eq.
  match goal with |- fw_keep s (fst (let '(s1, more1) := ?p in _)) => destruct p as [s1 more1] eqn:Ep end.
  assert (K1 : fw_keep s s1).
  { destruct (_ <=? _); injection Ep as <- <-; [apply fw_slide_keep | apply fw_keep_refl]. }
  destruct (cs_avail_in (ds_strm s1) =? 0); cbn [fst]; [exact K1|].
  pose proof (read_buf_keep s1 (ds_strstart s1 + ds_lookahead s1) more1) as K2. cbv zeta in K2.
  destruct (read_buf s1 _ more1) as [s2 n]. cbn [fst snd] in *.
  exact (fw_keep_trans _ _ _ K1 (fw_keep_trans _ _ _ K2 (fw_insert_keep _))).
Qed.

Lemma fill_window_loop_keep : forall n s ws, fw_keep s (fill_window_loop n s ws).
Proof.
  induction n as [|n IH]; intros s ws; [apply fw_keep_refl|].
  rewrite fill_window_loop_step. pose proof (fill_window_body_keep s ws) as K.
  destruct (fill_window_body s ws) as [s' brk]. cbn [fst] in K.
  destruct brk; [exact K|]. destruct (_ && _); [exact (fw_keep_trans _ _ _ K (IH _ _)) | exact K].
Qed.

Lemma fill_window_high_keep : forall s, fw_keep s (fill_window_high s)
  /\ ds_lookahead (fill_window_high s) = ds_lookahead s /\ ds_strstart (fill_window_high s) = ds_strstart s
  /\ cs_avail_in (ds_strm (fill_window_high s)) = cs_avail_in (ds_strm s) /\ ds_block_start (fill_window_high s) = ds_block_start s.
Proof.
  intros s. unfold fill_window_high, fw_keep.
  destruct (_ <? _); [| repeat split; reflexivity]. cbv zeta.
  destruct (_ <? _); [dsred; repeat split; reflexivity|].
  destruct (_ <? _); dsred; repeat split; reflexivity.
Qed.

Lemma fill_window_keep : forall s, fw_keep s (fill_window s).
Proof.
  intros s. unfold fill_window. eapply fw_keep_trans; [apply fill_window_loop_keep | apply (proj1 (fill_window_high_keep _))].
Qed.

Lemma fill_window_body_break : forall s ws,
  snd (fill_window_body s ws) = true -> ds_lookahead (fst (fill_window_body s ws)) = ds_lookahead s.
Proof.
  intros s ws. rewrite fill_window_body_eq.
  match goal with |- snd (let '(s1, more1) := ?p in _) = true -> _ => destruct p as [s1 more1] eqn:Ep end.
  assert (L1 : ds_lookahead s1 = ds_lookahead s).
  { destruct (_ <=? _); injection Ep as <- <-; [| reflexivity]. unfold fw_slide, slide_hash. destruct (_ <? _); dsred; reflexivity. }
  destruct (cs_avail_in (ds_strm s1) =? 0); cbn [fst snd]; [intros _; exact L1|].
  destruct (read_buf s1 _ more1) as [s2 n]. cbn [snd]. intros H; discriminate H.
Qed.

Lemma fill_window_body_break_avail : forall s ws,
  snd (fill_window_body s ws) = true -> cs_avail_in (ds_strm (fst (fill_window_body s ws))) = 0.
Proof.
  intros s ws. rewrite fill_window_body_eq.
  match goal with |- snd (let '(s1, more1) := ?p in _) = true -> _ => destruct p as [s1 more1] eqn:Ep end.
  destruct (Z.eqb_spec (cs_avail_in (ds_strm s1)) 0) as [A|A]; cbn [fst snd]; [intros _; exact A|].
  destruct (read_buf s1 _ more1) as [s2 n]. cbn [snd]. intros H; discriminate H.
Qed.

Section WF.
  Variables ws hs : Z.

  Lemma fill_window_loop_wf : forall n s,
    fw_wf ws hs s -> ds_lookahead s < MIN_LOOKAHEAD ->
    fw_wf ws hs (fill_window_loop n s ws) /\ fw_const s (fill_window_loop n s ws)
    /\ ds_lookahead s <= ds_lookahead (fill_window_loop n s ws) <= 2 * ws.
  Proof.
    induction n as [|n IH]; intros s HW Hl.
    { cbn [fill_window_loop]. split; [exact HW|]. split; [repeat split; reflexivity|].
      pose proof (wf_sl _ _ _ HW). pose proof (wf_look _ _ _ HW). pose proof (wf_ins _ _ _ HW). lia. }
    rewrite fill_window_loop_step. pose proof (fill_window_body_wf ws hs s HW Hl) as B.
    pose proof (fill_window_body_break s ws) as Bk.
    destruct (fill_window_body s ws) as [s' brk]. destruct B as (HW' & HC' & HL'). cbn [fst snd] in Bk.
    pose proof (wf_sl _ _ _ HW') as Vsl'. pose proof (wf_look _ _ _ HW') as Vl'. pose proof (wf_ins _ _ _ HW') as Vins'.
    pose proof (wf_sl _ _ _ HW) as Vsl. pose proof (wf_look _ _ _ HW) as Vl. pose proof (wf_ins _ _ _ HW) as Vins.
    destruct brk.
    { split; [exact HW'|]. split; [exact HC'|]. rewrite (Bk eq_refl). lia. }
    destruct (HL' eq_refl) as [Hlt Hle].
    destruct (Z.ltb_spec (ds_lookahead s') MIN_LOOKAHEAD) as [Hlo|Hhi]; cbn [andb].
    - destruct (negb (cs_avail_in (ds_strm s') =? 0)).
      + destruct (IH s' HW' Hlo) as (HW2 & HC2 & HL2). split; [exact HW2|].
        split; [| lia]. revert HC' HC2. unfold fw_const. intuition congruence.
      + split; [exact HW'|]. split; [exact HC' | lia].
    - split; [exact HW'|]. split; [exact HC' | lia].
  Qed.

  Lemma fill_window_high_wf' : forall s, fw_wf ws hs s -> fw_wf ws hs (fill_window_high s).
  Proof.
    intros s HW. pose proof (wf_wsr _ _ _ HW) as Lws. pose proof (wf_sl _ _ _ HW) as Vsl. pose proof (wf_look _ _ _ HW) as Vlook.
    pose proof (wf_wsz _ _ _ HW) as Vwsz. pose proof (wf_ins _ _ _ HW) as Vins. pose proof (wf_hw _ _ _ HW) as Vhw.
    unfold fill_window_high, WIN_INIT, MAX_MATCH. rewrite Vwsz. pose proof HW as HW'.
    destruct (Z.ltb_spec (ds_high_water s) (2 * ws)); [|exact HW]. cbv zeta.
    destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s)).
    - destruct HW; constructor; dsred; try assumption.
      + rewrite arr_len_fill. assumption.
      + destruct (Z.ltb_spec 258 (2 * ws - (ds_strstart s + ds_lookahead s))); lia.
      + intros i Hi. rewrite arr_get_fill. destruct (_ && _); [lia | match goal with Hb : forall j, _ -> 0 <= arr_get (ds_window s) j < 256 |- _ => apply Hb; exact Hi end].
    - destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s + 258)); [|exact HW].
      destruct HW; constructor; dsred; try assumption.
      + rewrite arr_len_fill. assumption.
      + destruct (Z.ltb_spec (2 * ws - ds_high_water s) (ds_strstart s + ds_lookahead s + 258 - ds_high_water s)); lia.
      + intros i Hi. rewrite arr_get_fill. destruct (_ && _); [lia | match goal with Hb : forall j, _ -> 0 <= arr_get (ds_window s) j < 256 |- _ => apply Hb; exact Hi end].
  Qed.

  Lemma fill_window_loop_exhausts : forall n s,
    fw_wf ws hs s -> ds_lookahead s < MIN_LOOKAHEAD -> MIN_LOOKAHEAD - ds_lookahead s <= Z.of_nat n ->
    ds_lookahead (fill_window_loop n s ws) < MIN_LOOKAHEAD -> cs_avail_in (ds_strm (fill_window_loop n s ws)) = 0.
  Proof.
    induction n as [|n IH]; intros s HW Hl Hn; [lia|].
    rewrite fill_window_loop_step. pose proof (fill_window_body_wf ws hs s HW Hl) as B.
    pose proof (fill_window_body_break_avail s ws) as Bk.
    destruct (fill_window_body s ws) as [s' brk]. destruct B as (HW' & HC' & HL'). cbn [fst snd] in Bk.
    destruct brk; [intros _; exact (Bk eq_refl)|].
    destruct (HL' eq_refl) as [Hlt Hle].
    destruct (Z.ltb_spec (ds_lookahead s') MIN_LOOKAHEAD) as [Hlo|Hhi]; cbn [andb].
    - destruct (Z.eqb_spec (cs_avail_in (ds_strm s')) 0) as [A|A]; cbn [negb]; [intros _; exact A|].
      apply (IH s' HW' Hlo). lia.
    - intros H. lia.
  Qed.

  Lemma fill_window_facts : forall s,
    fw_wf ws hs s -> ds_lookahead s < MIN_LOOKAHEAD ->
    let s' := fill_window s in
    fw_wf ws hs s' /\ fw_const s s' /\ fw_keep s s'
    /\ ds_lookahead s <= ds_lookahead s' <= 2 * ws
    /\ cs_avail_in (ds_strm s') = cs_avail_in (ds_strm s) - (ds_lookahead s' - ds_lookahead s)
    /\ (ds_lookahead s' < MIN_LOOKAHEAD -> cs_avail_in (ds_strm s') = 0).
  Proof.
    intros s HW Hl s'. subst s'.
    pose proof (fill_window_loop_exhausts 263%nat s HW Hl ltac:(pose proof (wf_look _ _ _ HW); unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *; lia)) as EX.
    pose proof (fill_window_keep s) as K. pose proof (wf_ws _ _ _ HW) as Ews.
    unfold fill_window in K |- *. rewrite Ews in K |- *.
    destruct (fill_window_loop_wf 263%nat s HW Hl) as (HW1 & HC1 & HL1).
    pose proof (fill_window_high_keep (fill_window_loop 263 s ws)) as (K2 & L2 & S2 & A2 & B2).
    split; [apply fill_window_high_wf'; exact HW1|].
    split. { revert HC1 K2. unfold fw_const, fw_keep. generalize (fill_window_loop 263%nat s ws). intros s1 HC1 K2.
             pose proof (wf_ws _ _ _ HW1) as E1. unfold fill_window_high. destruct (_ <? _); [| exact HC1]. cbv zeta.
             destruct (_ <? _); [| destruct (_ <? _)]; dsred; exact HC1. }
    split; [exact K|].
    rewrite L2, A2. split; [exact HL1|].
    split; [destruct K as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & M); rewrite L2, A2 in M; lia|].
    exact EX.
  Qed.
End WF.
