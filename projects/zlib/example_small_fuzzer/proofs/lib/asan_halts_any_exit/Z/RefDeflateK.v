(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefDeflateK.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 5 of its 166 lines of code are new or changed and 4 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)



From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DSLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefTreesApi.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefTreesApi.TreeMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreesTab.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreesRod.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FlushBlockModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateLz.
Require OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefTreesApi.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefTreesApi.RefBitsLib.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefTreesApi.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflBlkApi.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefDeflateK () := "I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=deflate_state00I47Corelib4Init9Datatypes6option00I47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;RefDeflateK6tfb_ioI47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface3arrI47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;RefDeflateK5ds_ioC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z5Trees>tr_flush_blockC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7ds_strmI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState5cstrm00K47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8cs_inputC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:cs_next_inC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;cs_avail_inC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:cs_out_revC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<cs_avail_outC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;cs_total_inC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<cs_total_outC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState6cs_msgC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8cs_adlerC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>cset_data_typeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<cs_data_typeK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState5cstrm01C47Corelib4Init5Logic8eq_transC47Corelib4Init5Logic7f_equalK47Corelib4Init5Logic2eq01".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).





Lemma keeps_prev : keeps ds_prev true true.
Proof. constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end; match goal with ss : deflate_state |- _ => destruct ss; reflexivity end. Qed.
Lemma keeps_head : keeps ds_head true true.
Proof. constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end; match goal with ss : deflate_state |- _ => destruct ss; reflexivity end. Qed.
Lemma keeps_hash_size : keeps ds_hash_size true true.
Proof. constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end; match goal with ss : deflate_state |- _ => destruct ss; reflexivity end. Qed.

Definition cs_io (c : cstrm) := (cs_input c, cs_next_in c, cs_avail_in c, cs_out_rev c, cs_avail_out c, cs_total_in c, cs_total_out c, cs_msg c, cs_adler c).
Definition ds_io (s : deflate_state) := cs_io (ds_strm s).
Lemma keeps_io : keeps ds_io true true.
Proof. constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end; match goal with ss : deflate_state |- _ => destruct ss; reflexivity end. Qed.


Definition ds_sizes (s : deflate_state) := (ds_w_size s, ds_hash_size s, ds_lit_bufsize s).
Lemma keeps_sizes : keeps ds_sizes true true.
Proof. constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end; match goal with ss : deflate_state |- _ => destruct ss; reflexivity end. Qed.

Lemma tfb_sizes : forall s buf len last, ds_sizes (tr_flush_block s buf len last) = ds_sizes s.
Proof. intros. rewrite (k_tr_flush_block ds_sizes keeps_sizes). unfold tfb_X0. destruct (_ && _); [destruct s|]; reflexivity. Qed.
Lemma tfb_window : forall s buf len last, ds_window (tr_flush_block s buf len last) = ds_window s.
Proof. exact tr_flush_block_window. Qed.
Lemma tfb_prev : forall s buf len last, ds_prev (tr_flush_block s buf len last) = ds_prev s.
Proof. intros. rewrite (k_tr_flush_block ds_prev keeps_prev). unfold tfb_X0. destruct (_ && _); [destruct s|]; reflexivity. Qed.
Lemma tfb_head : forall s buf len last, ds_head (tr_flush_block s buf len last) = ds_head s.
Proof. intros. rewrite (k_tr_flush_block ds_head keeps_head). unfold tfb_X0. destruct (_ && _); [destruct s|]; reflexivity. Qed.
Lemma tfb_io : forall s buf len last, ds_io (tr_flush_block s buf len last) = ds_io s.
Proof.
  intros. rewrite (k_tr_flush_block ds_io keeps_io). unfold tfb_X0. destruct (_ && _); [|reflexivity].
  unfold ds_io. rewrite set_strm_strm. destruct (ds_strm s); reflexivity.
Qed.


Lemma tfb_strm_eq : forall s buf len last,
  ds_strm (tr_flush_block s buf len last) = cset_data_type (ds_strm s) (cs_data_type (ds_strm (tr_flush_block s buf len last))).
Proof.
  ltac2:(KReplay.run1 (kr_t_RefDeflateK ()) [] "p%1p%2p'2g0000g001Tg0026S10O1Q10Q10g002Tf3f2f1f0O4g003nS11g004HS12Q12Q12Q12Q12Q12Q12Q12g004hS13Q10O2S14Q10O2S15g006:S16Q10O1O2S17Q10O2S18Q10O2S19Q10O2S1:Q10O2S1;Q10O2S1<g006ZS1=g0083S1>f3f2f1f0O4O1Q1=f3O1O3g009OS1?Q1>f4f3f2f1O4O1g00:kS1@Q1@Q11Q1<g00<GS1AQ1;Q10Q1AQ1:Q10Q1AQ19Q10Q1AQ18Q10Q1AQ17Q10Q1AQ15Q16Q10O1Q1AQ14Q10Q1AQ13Q10g00<gS1Bf0O1g00>DS1Cf0O1O4g00?cS1Df0O1O4g00ACS1Ef0O1O4g00BbS1Ff0O1O4g00DCS1Gf0O1O4g00EcS1Hf0O1O4g00GDS1If0O1O4g00H_S1Jf0O1O4S1KQ1AQ1;Q10Q1AQ1:Q10Q1AQ19Q10Q1AQ18Q10Q1AQ17Q10Q1AQ15Q16Q10O1Q1AQ14Q10Q1AQ13Q10Q1BQ1?f6O1O1Q1CQ1?f6O1O1O4Q1DQ1?f6O1O1O4Q1EQ1?f6O1O1O4Q1FQ1?f6O1O1O4Q1GQ1?f6O1O1O4Q1HQ1?f6O1O1O4Q1IQ1?f6O1O1O4Q1JQ1?f6O1O1O4O3Q11Q1@f1g00J<S1LQ1?f7O1g00K_S1Mf1O1O2O3i201EpB1120f0Q13Q10Q10Q16Q10O1Q10Q10Q10Q10Q10Q10Q11Q1<Q1AQ1;Q10Q1AQ1:Q10Q1AQ19Q10Q1AQ18Q10Q1AQ17Q10Q1AQ15Q16Q10O1Q1AQ14Q10Q1AQ13Q10Q1Bg00M@S1Nf9f8f7f6f5f4f3f2f1f0O:S1OO1Q1CQ1OO1O4Q1DQ1OO1O4Q1EQ1OO1O4Q1FQ1OO1O4Q1GQ1OO1O4Q1HQ1OO1O4Q1IQ1OO1O4Q1JQ1OO1O4S1PQ1AQ1;Q10Q1AQ1:Q10Q1AQ19Q10Q1AQ18Q10Q1AQ17Q10Q1AQ15Q16Q10O1Q1AQ14Q10Q1AQ13Q10Q1BQ1?fIO1O1Q1CQ1?fIO1O1O4Q1DQ1?fIO1O1O4Q1EQ1?fIO1O1O4Q1FQ1?fIO1O1O4Q1GQ1?fIO1O1O4Q1HQ1?fIO1O1O4Q1IQ1?fIO1O1O4Q1JQ1?fIO1O1O4O3Q1?fJO1Q1@Q1@Q11Q1<Q1AQ1;Q10Q1AQ1:Q10Q1AQ19Q10Q1AQ18Q10Q1AQ17Q10Q1AQ15Q16Q10O1Q1AQ14Q10Q1AQ13Q10Q1BQ1Nf<f;f:f9f8f7f6f5f4f3O:S1QO1Q1CQ1QO1O4Q1DQ1QO1O4Q1EQ1QO1O4Q1FQ1QO1O4Q1GQ1QO1O4Q1HQ1QO1O4Q1IQ1QO1O4Q1JQ1QO1O4Q1KO3Q11Q1@Q1Nf=f<f;f:f9f8f7f6f5f4O:S1RQ1Lf1Q1MQ1RO1O2O3pB1120f0Q13Q10Q10Q16Q10O1Q10Q10Q10Q10Q10Q10Q11Q1<Q1AQ1;Q10Q1AQ1:Q10Q1AQ19Q10Q1AQ18Q10Q1AQ17Q10Q1AQ15Q16Q10O1Q1AQ14Q10Q1AQ13Q10Q1BQ1NfOfNfMfLfKfJfIfHfGfFO:S1SO1Q1CQ1SO1O4Q1DQ1SO1O4Q1EQ1SO1O4Q1FQ1SO1O4Q1GQ1SO1O4Q1HQ1SO1O4Q1IQ1SO1O4Q1JQ1SO1O4Q1PO3g00N\S1TQ1@Q1NfPfOfNfMfLfKfJfIfHfGO:S1UQ1Nf:f9f8f7f6f5f4f3fHfGO:Q1Nf:f9f8f7f6f5f4f3fHf1O:g00O:S1VQ10Q1@i218cs_adlerpB1121Q1@Q10Q1@pB1121f0fHO1i221fpB0122Q1NfPfOfNfMfLfKfJfIfHO9S1WQ1Nf:f9f8f7f6f5f4f3fHO9S1XQ1TQ10Q1@pB1121Q1WQ1XQ1XQ1VQ10Q10Q1@pB1121i23<cs_data_typepB1123S1YQ10Q1@pB1121Q1Yf0fIO1pB0122Q1NfPfOfNfMfLfKfJfIO8S1ZQ1Nf:f9f8f7f6f5f4f3O8S1[Q1TQ1YQ1ZQ1Nf:f9f8f7f6f5f4fIO8Q1[Q1VQ10Q1Yi246cs_msgpB1124S1\Q1YQ1\f0fJO1pB0122Q1NfPfOfNfMfLfKfJO7S1]Q1Nf:f9f8f7f6f5f4O7S1^Q1TQ1\Q1]Q1Nf:f9f8f7f6f5fJO7Q1^Q1VQ10Q1\i25<cs_total_outpB1125S1_Q1\Q1_f0fKO1pB0122Q1NfPfOfNfMfLfKO6S1`Q1Nf:f9f8f7f6f5O6S1aQ1TQ1_Q1`Q1Nf:f9f8f7f6fKO6Q1aQ1VQ10Q1_i26;cs_total_inpB1126S1bQ1_Q1bf0fLO1pB0122Q1NfPfOfNfMfLO5S1cQ1Nf:f9f8f7f6O5S1dQ1TQ1bQ1cQ1Nf:f9f8f7fLO5Q1dQ1VQ10Q1bi27<cs_avail_outpB1127S1eQ1bQ1ef0fMO1pB0122Q1NfPfOfNfMO4S1fQ1Nf:f9f8f7O4S1gQ1TQ1eQ1fQ1Nf:f9f8fMO4Q1gQ1VQ16Q10O1Q1ei28:cs_out_revpB1128S1hQ1eQ1hf0fNO1pB0122Q1NfPfOfNO3S1iQ1Nf:f9f8O3S1jQ1TQ1hQ1iQ1Nf:f9fNO3Q1jQ1VQ10Q1hi29;cs_avail_inpB1129S1kQ1hQ1kf0fOO1pB0122Q1NfPfOO2S1lQ1Nf:f9O2S1mQ1TQ1kQ1lQ1Nf:fOO2Q1mQ1VQ10Q1ki2::cs_next_inpB112:S1nQ1kQ1nf0fPO1pB0122Q1NfPO1Q1Nf:O1Q1TQ1nQ1NfPO1Q1NfPO1Q1Nf:O1Q1VQ13Q1ni2;8cs_inputpB112;S1oQ1nQ1of0fQO1pB0122Q1NQ1Ng00OWS1pQ1oQ1NO2O6Q1VQ13Q1nQ1NfPf:Q1VQ14Q13Q14Q12Q13Q10Q13f0f1i2<1pn200112<000120000000i2=1tpB012=Q1AQ13Q10fPfOO4S1qQ1AQ13Q10f:f9O4S1rQ1VQ15Q14Q15Q12Q14Q10Q14f0f1n200112<000120000000pB012=Q1AQ14Q10Q1qfNO4S1sQ1AQ14Q10Q1rf8O4S1tQ1VQ17Q15Q17Q12Q15Q16Q10O1Q15f0f1n200112<000120000000pB012=Q1AQ15Q16Q10O1Q1sfMO4S1uQ1AQ15Q16Q10O1Q1tf7O4S1vQ1VQ18Q17Q18Q12Q17Q10Q17f0f1n200112<000120000000pB012=Q1AQ17Q10Q1ufLO4S1wQ1AQ17Q10Q1vf6O4S1xQ1VQ19Q18Q19Q12Q18Q10Q18f0f1n200112<000120000000pB012=Q1AQ18Q10Q1wfKO4S1yQ1AQ18Q10Q1xf5O4S1zQ1VQ1:Q19Q1:Q12Q19Q10Q19f0f1n200112<000120000000pB012=Q1AQ19Q10Q1yfJO4S1{Q1AQ19Q10Q1zf4O4S1|Q1VQ1;Q1:Q1;Q12Q1:Q10Q1:f0f1n200112<000120000000pB012=Q1AQ1:Q10Q1{fIO4S1}Q1AQ1:Q10Q1|f3O4S1~Q1VQ1<Q1;Q1<Q12Q1;Q10Q1;f0f1n200112<000120000000pB012=Q1AQ1;Q10Q1}fGO4S20Q1AQ1;Q10Q1~f1O4S21f0O6S22O6S23O6S24O6S25O6S26O6S27O6S28O6O6O6O6Q1VQ10Q1kQ1Nf:O1fOf9Q1VQ14Q10Q14Q12Q13Q10Q10f0f0n200112<000120000000pB012=Q1qQ1rQ28O6O6O6O6Q1VQ10Q1hQ1mfNf8Q1VQ15Q10Q15Q12Q14Q10Q10f0f0n200112<000120000000pB012=Q1sQ1tQ27O6O6O6O6Q1VQ16Q10O1Q1eQ1jfMf7Q1VQ17Q16Q10O1Q17Q12Q15Q16Q10O1Q16Q10O1f0f0n200112<000120000000pB012=Q1uQ1vQ26O6O6O6O6Q1VQ10Q1bQ1gfLf6Q1VQ18Q10Q18Q12Q17Q10Q10f0f0n200112<000120000000pB012=Q1wQ1xQ25O6O6O6O6Q1VQ10Q1_Q1dfKf5Q1VQ19Q10Q19Q12Q18Q10Q10f0f0n200112<000120000000pB012=Q1yQ1zQ24O6O6O6O6Q1VQ10Q1\Q1afJf4Q1VQ1:Q10Q1:Q12Q19Q10Q10f0f0n200112<000120000000pB012=Q1{Q1|Q23O6O6O6O6Q1VQ10Q1YQ1^fIf3Q1VQ1;Q10Q1;Q12Q1:Q10Q10f0f0n200112<000120000000pB012=Q1}Q1~Q22O6O6O6O6Q1VQ10Q10Q1@pB1121Q1[fHfHQ1pQ10fHO2O6O6O6Q1VQ10Q1@Q1XfGf1Q1VQ1<Q10Q1<Q12Q1;Q10Q10f0f0n200112<000120000000pB012=Q20Q21f0O6O6O6Q11Q1@Q1UQ1NQ1BQ1Nf:f9f8f7f6f5f4f3f2f1O:S29O1Q1CQ29O1Q1DQ29O1Q1EQ29O1Q1FQ29O1Q1GQ29O1Q1HQ29O1Q1IQ29O1fHQ1JQ29O1O:O3eQ11Q1@Q1UQ1LQ29fHO2O3eQ11Q1@Q1UQ1LQ29Q1MQ1UO1O2O3epB0120i2>9cs_adler0pB012>i2?=cs_data_type0pB012?i2@7cs_msg0pB012@i2A=cs_total_out0pB012Ai2B<cs_total_in0pB012Bi2C=cs_avail_out0pB012Ci2D;cs_out_rev0pB012Di2E<cs_avail_in0pB012Ei2F;cs_next_in0pB012Fi2G9cs_input0pB012Gf9f8f7f6f5f4f3f2f1f0O:i2H1cn0112H0101:112;12:129128127126125124123121f1O1pB212HpB0120pB0121pB0123pB0124pB0125pB0126pB0127pB0128pB0129pB012:pB012;f9f8f7f6f5f4f3f2f1f0O:n0112H0101:112;12:129128127126125124123121f1O1pB212HpB2120i2I4lastpB012Ii2J3lenpB012Ji2K3bufpB012Ki2L1spB012Lo").
Qed.

Lemma zsl_vals_data_type : forall zp S st v, list_upd (zsl_vals zp S st) 11 v = zsl_vals zp S (cset_data_type st v).
Proof. intros zp S st v. destruct st; reflexivity. Qed.


Lemma tr_flush_bits_cases : forall s,
  tr_flush_bits s = s
  \/ tr_flush_bits s = set_bi_valid (set_bi_buf (put_byte s (ds_bi_buf s)) (Z.shiftr (ds_bi_buf s) 8)) (ds_bi_valid s - 8)
  \/ tr_flush_bits s = set_bi_valid (set_bi_buf (put_byte (put_byte s (Z.land (ds_bi_buf s) 255)) (Z.shiftr (wrap16 (ds_bi_buf s)) 8)) 0) 0.
Proof.
  intros s. unfold tr_flush_bits, bi_flush, put_short.
  destruct (ds_bi_valid s =? 16); [right; right; reflexivity|].
  destruct (8 <=? ds_bi_valid s); [right; left; reflexivity | left; reflexivity].
Qed.

Definition ds_nobits (s : deflate_state) :=
  (ds_window s, ds_prev s, ds_head s, ds_strm s, ds_sizes s, ds_pending_out s, arr_len (ds_pending_buf s)).

Lemma tr_flush_bits_nobits : forall s, ds_nobits (tr_flush_bits s) = ds_nobits s.
Proof.
  intros s. destruct (tr_flush_bits_cases s) as [E|[E|E]]; rewrite E; [reflexivity| |];
    unfold ds_nobits, put_byte; dsred; unfold ds_sizes; dsred; rewrite ?arr_len_set; reflexivity.
Qed.







Inductive skind :=
  | KInsH | KBlockStart | KMatchLength | KStrstart | KLookahead | KInsert | KSymNext | KPending
  | KPendingOut (off : Z)            
  | KPb (i c' : Z)                   
  | KFc (t : tree_id) (i v' : Z)     
  | KPrev (i v' : Z) | KHead (i v' : Z)
  | KFrame
  | KStatus | KLastFlush | KWrap
  | KPbM (i : Z)                     
  | KStrm (o : Z)                    .



Definition DEFL_K : Z := 480.






Record DWFX (ds : deflate_state) : Prop := {
  wf_wlen : arr_len (ds_window ds) = 2 * ds_w_size ds;
  wf_plen : arr_len (ds_prev ds) = ds_w_size ds;
  wf_hlen : arr_len (ds_head ds) = ds_hash_size ds;
  wf_blen : arr_len (ds_pending_buf ds) = ds_lit_bufsize ds * 4;
  wf_lbs : 1 <= ds_lit_bufsize ds < 2 ^ 16;
  wf_wsz : 512 <= ds_w_size ds <= 32768;
  wf_hsz : 1 <= ds_hash_size ds <= 65536;
  wf_ao : 0 <= cs_avail_out (ds_strm ds) < 2 ^ 32 }.

Section Walk.
Variable S : Z.
Variable p : ds_ptrs.
Variable zp : zs_ptrs.
Variable ds : deflate_state.
Variable flush : Z.
Variable sp : Z.
Local Notation W := (p_window p).
Local Notation PV := (p_prev p).
Local Notation HD := (p_head p).
Local Notation PB := (p_pending_buf p).
Local Notation strm := (p_strm p).
Local Notation INP := (zp_in zp).
Local Notation OUTB := (zp_out zp).
Local Notation ws := (ds_w_size ds).
Local Notation hs := (ds_hash_size ds).
Local Notation lbs := (ds_lit_bufsize ds).
Local Notation PBL := (ds_lit_bufsize ds * 4).
Local Notation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Notation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Notation AV0 := (cs_avail_out (ds_strm ds)).
Local Notation SP := (sp - 96).


Definition CST (w pv hd : arr) (st : cstrm) : Prop :=
  arr_len w = 2 * ws /\ arr_len pv = ws /\ arr_len hd = hs /\ cs_input st = cs_input (ds_strm ds)
  /\ Z.of_nat (length (cs_out_rev st)) + cs_avail_out st = OLEN0 + AV0
  /\ 0 <= cs_avail_out st /\ OLEN0 <= Z.of_nat (length (cs_out_rev st)).


End Walk.


Lemma szwrap32_u64_le : forall d k, - 2 ^ 31 <= d < 2 ^ 31 -> 0 <= k < 2 ^ 31 ->
  (szwrap 32 d mod 2 ^ 64 <= k <-> wrap32 d <= k).
Proof.
  intros d k Hd Hk. rewrite (szwrap_small 32 d) by lia. rewrite wrap32_mod.
  destruct (Z_lt_le_dec d 0).
  - rewrite <- (Z.mod_add d 1 (2 ^ 64)) by lia. rewrite (Z.mod_small (d + 1 * 2 ^ 64)) by lia.
    rewrite <- (Z.mod_add d 1 (2 ^ 32)) by lia. rewrite (Z.mod_small (d + 1 * 2 ^ 32)) by lia. lia.
  - rewrite !Z.mod_small by lia. lia.
Qed.


Definition dfF (w hd fc fdc : arr) (f : nat) (x : Z) : Z :=
  match f with 0%nat => wb w x | 1%nat => pb hd x | 2%nat => pb fc x | 3%nat => pb fdc x | _ => 0 end.

Lemma dfF_0 : forall w hd fc fdc x, dfF w hd fc fdc 0%nat x = wb w x. Proof. reflexivity. Qed.
Lemma dfF_1 : forall w hd fc fdc x, dfF w hd fc fdc 1%nat x = pb hd x. Proof. reflexivity. Qed.
Lemma dfF_2 : forall w hd fc fdc x, dfF w hd fc fdc 2%nat x = pb fc x. Proof. reflexivity. Qed.
Lemma dfF_3 : forall w hd fc fdc x, dfF w hd fc fdc 3%nat x = pb fdc x. Proof. reflexivity. Qed.

Definition dfFB : list (nat * Z) := [(0%nat, 256); (1%nat, 65536); (2%nat, 65536); (3%nat, 65536)].


Definition dfVB : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 6)].


Lemma mm16_8 : forall x, (x mod 65536) mod 256 = x mod 256.
Proof. intros x. change 65536 with (2 ^ 16). change 256 with (2 ^ 8). apply mod_pow2_mod_pow2. lia. Qed.
Lemma mm32_16 : forall x, (x mod 4294967296) mod 65536 = x mod 65536.
Proof. intros x. change 4294967296 with (2 ^ 32). change 65536 with (2 ^ 16). apply mod_pow2_mod_pow2. lia. Qed.
Lemma mm32_8 : forall x, (x mod 4294967296) mod 256 = x mod 256.
Proof. intros x. change 4294967296 with (2 ^ 32). change 256 with (2 ^ 8). apply mod_pow2_mod_pow2. lia. Qed.
Lemma mm16_16 : forall x, (x mod 65536) mod 65536 = x mod 65536.
Proof. intros x. apply Z.mod_mod. lia. Qed.
Lemma mm8_8 : forall x, (x mod 256) mod 256 = x mod 256.
Proof. intros x. apply Z.mod_mod. lia. Qed.
Lemma addm16 : forall a b, (a mod 65536 + b) mod 65536 = (a + b) mod 65536.
Proof. intros. apply Zplus_mod_idemp_l. Qed.
Lemma addm8 : forall a b, (a mod 256 + b) mod 256 = (a + b) mod 256.
Proof. intros. apply Zplus_mod_idemp_l. Qed.

