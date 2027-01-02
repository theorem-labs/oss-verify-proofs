(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zg_sto_ole.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)


From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P Require Import Z_dkit Zg_sto_model.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel
     RefDeflFastM RefDeflStored2 RefDeflStored4 RefDeflStored5 RefDeflStored6 RefDeflStored7 RefDeflStored8.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_Zg_sto_ole () := "I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=deflate_state00I47Corelib7Numbers7BinNums1Z00C47Corelib4Init9Datatypes4negbC56Stdlib6ZArith6BinInt1Z3eqbK47Corelib7Numbers7BinNums1Z01I47Corelib4Init9Datatypes4bool00I47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes3nat00C47Corelib4Init9Datatypes6lengthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:cs_out_revC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7ds_strmC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState?set_block_startC56Stdlib6ZArith6BinInt1Z3lebC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_w_sizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:set_insertC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<set_strstartC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:set_windowC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;set_matchesK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_updC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_windowC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface9arr_sliceC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8cs_inputC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:cs_next_inC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_strstartC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_window_sizeC56Stdlib6ZArith6BinInt1Z3ltbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:ds_matchesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface8arr_blitC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_insertC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z:DeflateBlk3MINC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface6wrap32K47Corelib4Init5Logic2eq01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z>RefDeflStored67st_wupd".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation OL s := (length (cs_out_rev (ds_strm s))).

Lemma fst_pr : forall {A B} (a : A) (b : B), fst (a, b) = a. Proof. reflexivity. Qed.
Lemma snd_pr : forall {A B} (a : A) (b : B), snd (a, b) = b. Proof. reflexivity. Qed.

Lemma ole_fp_tail : forall s len, (OL s <= OL (fp_tail s len))%nat.
Proof.
  intros s len. unfold fp_tail. cbv zeta.
  destruct (ds_pending s - len =? 0); dsred; rewrite olen_cs_emit; dsred; lia.
Qed.

Lemma ole_fp : forall s, (OL s <= OL (flush_pending s))%nat.
Proof.
  intros s. rewrite flush_pending_eq. cbv zeta. destruct (bits_keep s) as (E & _).
  destruct (fp_len (tr_flush_bits s) =? 0).
  - rewrite E. lia.
  - eapply Nat.le_trans; [| apply ole_fp_tail]. rewrite E. lia.
Qed.

Lemma ole_emit1 : forall s flush, (OL s <= OL (st_emit1 s flush))%nat.
Proof.
  intros s flush. unfold st_emit1.
  eapply Nat.le_trans; [| apply ole_fp].
  destruct (sb_patch_keep (tr_stored_block s None 0 (sb_lastv s flush)) (sb_len s)) as (E2 & _). rewrite E2.
  destruct (sb_keep s None 0 (sb_lastv s flush)) as (E1 & _). rewrite E1. lia.
Qed.

Lemma ole_lcopy : forall s len, (OL s <= OL (st_lcopy s len))%nat.
Proof. intros s len. unfold st_lcopy. dsred. rewrite olen_cs_emit. dsred. lia. Qed.

Lemma ole_copy : forall s left len, (OL s <= OL (fst (st_copy s left len)))%nat.
Proof. intros s left len. unfold st_copy. destruct (negb (left =? 0)); [rewrite ?fst_pr; apply ole_lcopy| rewrite ?fst_pr; lia]. Qed.

Lemma ole_read_buf_out : forall s n, (OL s <= OL (fst (read_buf s RB_next_out n)))%nat.
Proof.
  intros s n. unfold read_buf. cbv beta iota zeta.
  destruct ((if n <? cs_avail_in (ds_strm s) then n else cs_avail_in (ds_strm s)) =? 0); [rewrite ?fst_pr; lia|].
  destruct (ds_wrap s =? 1); [| destruct (ds_wrap s =? 2)]; rewrite ?fst_pr; dsred; rewrite ?olen_cs_emit; dsred; lia.
Qed.

Lemma ole_read_buf_win : forall s off n, OL (fst (read_buf s (RB_window off) n)) = OL s.
Proof.
  intros s off n. unfold read_buf. cbv beta iota zeta.
  destruct ((if n <? cs_avail_in (ds_strm s) then n else cs_avail_in (ds_strm s)) =? 0); [rewrite ?fst_pr; reflexivity|].
  dsred. destruct (ds_wrap s =? 1); [| destruct (ds_wrap s =? 2)]; rewrite ?fst_pr; dsred; reflexivity.
Qed.

Lemma ole_rdo : forall s n, (OL s <= OL (st_rdo s n))%nat.
Proof.
  intros s n. unfold st_rdo. destruct (negb (n =? 0)); [| lia].
  destruct (read_buf s RB_next_out n) as [s1 k] eqn:E.
  pose proof (ole_read_buf_out s n) as H. rewrite E, ?fst_pr in H. dsred. exact H.
Qed.

Lemma ole_trip : forall s flush, (OL s <= OL (st_trip s flush))%nat.
Proof.
  intros s flush. unfold st_trip. cbv zeta.
  eapply Nat.le_trans; [apply (ole_emit1 s flush)|].
  eapply Nat.le_trans; [apply (ole_copy _ (sb_left s) (sb_len s))|]. apply ole_rdo.
Qed.

Lemma ole_loop : forall f s flush mb, (OL s <= OL (fst (deflate_stored_loop f s flush mb)))%nat.
Proof.
  induction f as [|f IH]; intros s flush mb; [cbn [deflate_stored_loop]; rewrite ?fst_pr; lia|].
  rewrite sloop_S'. destruct (sb_broke s flush mb); [rewrite ?fst_pr; lia|].
  destruct (sb_lastv s flush =? 0); [| rewrite ?fst_pr; apply ole_trip].
  eapply Nat.le_trans; [apply (ole_trip s flush)| apply IH].
Qed.

Lemma ole_wupd : forall s used, OL (st_wupd s used) = OL s.
Proof.
  ltac2:(KReplay.run1 (kr_t_Zg_sto_ole ()) [] "p%1p%2p'2g0000S10g001TS11g0022g002Pf0g002mS12O2O1g003KS13Q13g003kS14g004ES15g004dS16Q11g005DS17g006cS18Q13Q10f0g008?S19Q13Q10g009cS1:g00:@S1;f3O1f2O2g00;^S1<g00==S1=g00>^S1>g00@=S1?f3g00A]S1@g00B;g00B`S1AO1O1S1BO2S1Cg00CES1DQ11g00D[S1EQ1CO1Q12g00F9S1FQ11g00GQS1GQ18Q1CO1S1HO1g00HnS1Ig00IKS1JQ1HO1Q1;Q1CO1S1KO2Q1KO4O4O2S1LQ1;Q1LO1O2S1Mg00JjS1NQ1MO1O2S1OQ1<Q1=Q1>Q13Q10Q1:Q1Ig00LJS1Pf3O1Q1Nf3O1O2f2O2S1QQ13Q10g00MmS1RQ1NQ13Q10Q1Rg00NJS1SQ1>Q1=f3Q1IQ1Nf3O1Q1;f3O1O2O2S1Tg00OiS1UQ11Q1EQ1TO1S1VQ12Q1VQ1;Q1TO1Q1NQ1TO1O6O2S1WO1S1XQ1BO2Q1?Q1Wg00Q@S1YQ1XQ1@Q1AO1O2O2Q1Wn0100000020101S1ZO1S1[g00Q]S1\Q1ZO1O2Q1<Q1ZQ1[O2Q1Zn0100000020101f3n0100000020100S1]Q1DQ11Q1EQ1]O1Q1NQ1]O1Q1FQ11Q1GQ18Q1]O1S1^O1Q1IQ1JQ1^O1f2O2f2O4O4O2S1_Q1YQ1NQ1_O1f2O2O2S1`Q1YQ1\Q1`O1S1ag00S;S1bf2g00TQS1cQ1IQ1;Q1`O1Q1aO2O1O2O2O2S1dn0100000020101S1eQ1NQ1eO1O2f3n0100000020100O1O1O2Q16Q11Q17Q18f3O1O1O2S1fO3f0Q1:Q1;f2O1f1O2Q13Q13Q14Q15Q16Q11Q17Q18Q19Q13Q10f0Q1<Q1=Q1>Q1?f4Q1BO2S1gQ1DQ11Q1EQ1gO1Q12Q1FQ11Q1GQ18Q1gO1S1hO1Q1IQ1JQ1hO1Q1;Q1gO1S1iO2Q1iO4O4O2S1jQ1;Q1jO1O2S1kQ1NQ1kO1O2Q1<Q1=Q1>Q13Q10Q1:Q1IQ1Pf4O1Q1Nf4O1O2f3O2Q13Q10Q1RQ1NQ13Q10Q1RQ1SQ1>Q1=f4Q1IQ1Nf4O1Q1;f4O1O2O2S1lQ1UQ11Q1EQ1lO1S1mQ12Q1mQ1;Q1lO1Q1NQ1lO1O6O2S1nO1S1oQ1BO2Q1?Q1nQ1YQ1oQ1@Q1AO1O2O2Q1nn0100000020101S1pO1S1qQ1\Q1pO1O2Q1<Q1pQ1qO2Q1pn0100000020101S1rf4n0100000020100S1sQ1DQ11Q1EQ1sO1Q1NQ1sO1Q1FQ11Q1GQ18Q1sO1S1tO1Q1IQ1JQ1tO1f3O2f3O4O4O2S1uQ1YQ1NQ1uO1f3O2O2S1vQ1YQ1\Q1vO1S1wQ1bf3Q1cQ1IQ1;Q1vO1Q1wO2O1O2O2O2n0100000020101S1xQ1NQ1xO1O2O1O1O2Q16Q11Q17Q18f4O1O1O2S1yO3f0g00UfS1zQ15Q1fO2Q14Q15Q16Q11Q17Q18Q19Q1OQ1NQ1OO1O2O1O1O2Q1fO3eQ1QQ13Q13Q14Q15Q16Q11Q17Q18Q19Q1<Q1=Q1>Q13Q10f0Q13Q10Q1RQ1NQ13Q10Q1RQ1SQ1>Q1=f5Q1IQ1Nf5O1Q1;f5O1O2S1{O2S1|Q1UQ11Q1EQ1|O1S1}Q12Q1}Q1;Q1|O1Q1NQ1|O1O6O2S1~O1S20Q1BO2Q1?Q1~Q1YQ20Q1@Q1AO1O2O2Q1~n0100000020101S21O1S22Q1\Q21O1O2Q1<Q21Q22O2Q21n0100000020101f5n0100000020100S23Q1DQ11Q1EQ23O1Q1NQ23O1Q1FQ11Q1GQ18Q23O1S24O1Q1IQ1JQ24O1f4O2f4O4O4O2S25Q1YQ1NQ25O1f4O2O2S26Q1YQ1\Q26O1S27Q1bf4Q1cQ1IQ1;Q26O1Q27O2O1O2O2O2S28Q1NQ28O1O2O1O1O2Q16Q11Q17Q18f5O1O1O2S29O3f0Q1RQ1Sf4O1Q1BO2Q13Q13Q14Q15Q16Q11Q17Q18Q13Q10Q1RQ1NQ13Q10f0Q1?Q1>Q1=f6Q1IQ1Nf6O1Q1;f6O1O2S2:O2Q1UQ11Q1Ef6O1Q12Q1Ef6O1Q1;f6O1Q2:O6O2S2;Q1YQ1Sf6O1Q1@Q1AO1O2O2S2<Q2;n0100000020000S2=O1S2>Q1\Q2=O1O2Q1<Q2=Q2>O2Q2=n0100000020101O1O1O2Q16Q11Q17Q18f6O1O1O2S2?O3f0Q1RQ1{Q1\f5O1O2S2@Q13Q13Q14Q15Q16Q11Q17Q18Q13Q10f0Q1<Q1?Q1>Q1=f7Q1IQ1Nf7O1Q1;f7O1O2S2AO2Q1UQ11Q1Ef7O1Q12Q1Ef7O1Q1;f7O1Q2AO6O2S2BQ1YQ1Sf7O1Q1@Q1AO1O2O2S2CQ2AO2Q2Cn0100000020000O1O1O2Q16Q11Q17Q18f7O1O1O2S2DO3f0Q1zQ15Q2?O2S2EQ14Q15Q16Q11Q17Q18Q1<Q2<Q2:O2O1O1O2Q2?O3eQ2EQ14Q15Q16Q11Q17Q18Q2<O1O1O2Q2?O3ei201bn0112001020101pB2120Q14Q15Q16Q11Q17Q18Q13Q10Q1RQ1NQ1?Q1>Q1|Q1UQ11Q1Ef5O1Q12Q1Ef5O1Q1;f5O1Q1{O6O2S2FQ1YQ1Sf5O1Q1@Q1AO1O2O2S2GO1S2HQ1\Q2GO1O2Q1<Q2GQ2HO2Q2Gn0100000020100O1O1O2Q29O3eQ2@Q13Q13Q14Q15Q16Q11Q17Q18Q13Q10f0Q1<Q2BQ2AO2Q2Bn0100000020000O1O1O2Q2DO3f0Q2EQ14Q15Q16Q11Q17Q18Q1<Q2;Q2:O2O1O1O2Q2?O3eQ2EQ14Q15Q16Q11Q17Q18Q2;O1O1O2Q2?O3en0112001020101pB2120Q14Q15Q16Q11Q17Q18Q13Q10Q1RQ1NQ2FO1S2IQ1\Q2FO1O2Q1<Q2FQ2IO2Q2Fn0100000020100O1O1O2Q29O3en0112001020101pB2120Q14Q15Q16Q11Q17Q18Q19Q1<Q1=Q1>Q1rQ1DQ11Q1EQ1rO1Q1NQ1rO1Q1FQ11Q1GQ18Q1rO1S2JO1Q1IQ1JQ2JO1f3O2f3O4O4O2S2KQ1YQ1NQ2KO1f3O2O2S2LQ1YQ1\Q2LO1S2MQ1bf3Q1cQ1IQ1;Q2LO1Q2MO2O1O2O2O2S2NQ1NQ2NO1O2O1O1O2Q1yO3eQ1zQ15Q1yO2Q14Q15Q16Q11Q17Q18Q19Q1<Q1=Q1>f4Q1DQ11Q1Ef4O1Q1Nf4O1Q1FQ11Q1GQ18f4O1O1Q1IQ1JQ18f4O1O1f3O2f3O4O4O2S2OQ1YQ1NQ2OO1f3O2O2S2PQ1YQ1\Q2PO1S2QQ1bf3Q1cQ1IQ1;Q2PO1Q2QO2O1O2O2O2S2RQ1NQ2RO1O2O1O1O2Q1yO3en0112001020101pB2120Q14Q15Q16Q11Q17Q18Q19Q1dQ1NQ1dO1O2O1O1O2Q1fO3en0112001020101pB2120Q1zQ15Q16Q11Q17Q18f2O1O1O2O2n0112001020100pB2120Q14Q15Q16Q11Q17Q18g00V@f1f0O2O1O1O2Q16Q11Q17Q18f1O1O1O2O3ei214usedpB0121i221spB0122o").
Qed.

Lemma ole_hw : forall s, OL (hw_st s) = OL s.
Proof. intros s. unfold hw_st. destruct (_ <? _); dsred; reflexivity. Qed.

Lemma ole_slide3 : forall s have, OL (fst (st_slide3 s have)) = OL s.
Proof.
  intros s have. unfold st_slide3. destruct (_ && _); [|rewrite ?fst_pr; reflexivity]. cbv zeta.
  destruct (ds_matches _ <? 2); dsred; destruct (_ <? ds_insert _); rewrite ?fst_pr; dsred; reflexivity.
Qed.

Lemma ole_fillw : forall s have, OL (st_fillw s have) = OL s.
Proof.
  intros s have. unfold st_fillw. destruct (negb (have =? 0)); [|reflexivity].
  destruct (read_buf s (RB_window (ds_strstart s)) have) as [s1 k] eqn:E.
  pose proof (ole_read_buf_win s (ds_strstart s) have) as H. rewrite E, ?fst_pr in H. dsred. exact H.
Qed.

Lemma ole_final : forall s flush, (OL s <= OL (fst (st_final s flush)))%nat.
Proof.
  intros s flush. unfold st_final. cbv zeta. destruct (_ || _); rewrite ?fst_pr; [|lia].
  eapply Nat.le_trans; [| apply ole_fp]. dsred.
  match goal with |- (_ <= length (cs_out_rev (ds_strm (tr_stored_block ?a ?b ?c ?d))))%nat => destruct (sb_keep a b c d) as (E & _); rewrite E end.
  lia.
Qed.
