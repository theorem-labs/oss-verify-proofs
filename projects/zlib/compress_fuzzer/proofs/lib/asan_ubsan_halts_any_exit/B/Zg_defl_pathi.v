(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zg_defl_pathi.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 9 of its 182 lines of code are new or changed and 6 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe DeflateOverlay RefDeflSlow6 RefDeflSafeS.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflateRel RefDeflSafeG RefDeflSafeFB RefDeflSafeLF RefDeflSafeF RefDeflSafeL0 RefDeflSafeL5.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeI1 RefDeflSafeI2 RefDeflSafeI3 RefDeflSafeI4 RefDeflSafeI6.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import FillWinModel FlushBlockModel RefDeflStored2 RefDeflStored4 RefDeflStored5 RefDeflStored6 RefDeflStored7 RefDeflFast6.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import BoundFw BoundSlow BoundPat.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_defl_model.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Zg_defl_pathi.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Z_defl_path Zg_defl_path.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Zg_defl_pathi () := "I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=deflate_state00I47Corelib7Numbers7BinNums1Z00C47Corelib4Init9Datatypes4negbC56Stdlib6ZArith6BinInt1Z3eqbK47Corelib7Numbers7BinNums1Z01I47Corelib4Init9Datatypes4bool00I47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z7BoundFw2CFC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?set_block_startC56Stdlib6ZArith6BinInt1Z3lebC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_w_sizeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:set_insertC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState<set_strstartC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:set_windowC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;set_matchesK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7arr_updC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_windowC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface9arr_sliceC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8cs_inputC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7ds_strmC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:cs_next_inC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_strstartC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_window_sizeC56Stdlib6ZArith6BinInt1Z3ltbC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:ds_matchesC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface8arr_blitC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_insertC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z:DeflateBlk3MINC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface6wrap32K47Corelib4Init5Logic2eq01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z>RefDeflStored67st_wupd".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Notation PATG := P.Zg_defl_pathi.PATG.
Notation Build_PATG := P.Zg_defl_pathi.Build_PATG.
Notation pg_mode := P.Zg_defl_pathi.pg_mode.
Notation pg_strat := P.Zg_defl_pathi.pg_strat.
Notation pg_wrap := P.Zg_defl_pathi.pg_wrap.
Notation pg_st := P.Zg_defl_pathi.pg_st.

Lemma keeps_CF : keeps CF true true.
Proof. constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end; match goal with ss : deflate_state |- _ => destruct ss; reflexivity end. Qed.

Lemma CF_read_buf : forall s dst n, CF (fst (read_buf s dst n)) = CF s.
Proof. intros s dst n. apply CF_split; [apply CF4_read_buf | apply fwT_read_buf]. Qed.

Lemma CF_rdo : forall x len, CF (st_rdo x len) = CF x.
Proof.
  intros x len. unfold st_rdo. destruct (negb (len =? 0)); [|reflexivity].
  pose proof (CF_read_buf x RB_next_out len) as H.
  destruct (read_buf x RB_next_out len) as [x' k]. cbn [fst] in H. etransitivity; [|exact H]. reflexivity.
Qed.

Lemma CF_copy : forall x left len, CF (fst (st_copy x left len)) = CF x.
Proof. intros x left len. unfold st_copy. destruct (negb (left =? 0)); reflexivity. Qed.

Lemma CF_emit1 : forall x fl, CF (st_emit1 x fl) = CF x.
Proof.
  intros x fl. unfold st_emit1. rewrite CF_flush_pending. unfold sb_patch. cbv zeta.
  rewrite (k_pending_buf CF true true keeps_CF eq_refl). apply (k_tr_stored_block CF true true keeps_CF eq_refl).
Qed.

Lemma CF_trip : forall s flush, CF (st_trip s flush) = CF s.
Proof. intros s flush. unfold st_trip. rewrite CF_rdo, CF_copy. apply CF_emit1. Qed.

Lemma CF_sloop : forall fuel s flush mb, CF (fst (deflate_stored_loop fuel s flush mb)) = CF s.
Proof.
  induction fuel as [|f IH]; intros s flush mb; [reflexivity|].
  rewrite sloop_S'. destruct (sb_broke s flush mb); [reflexivity|].
  destruct (sb_lastv s flush =? 0); [rewrite IH|cbn [fst]]; apply CF_trip.
Qed.

Lemma CF_hw : forall s, CF (hw_st s) = CF s.
Proof. intros s. unfold hw_st. destruct (_ <? _); reflexivity. Qed.

Lemma CF_wupd : forall s used, CF (st_wupd s used) = CF s.
Proof.
  ltac2:(KReplay.run1 (kr_t_Zg_defl_pathi ()) [] "p%1p%2p'2g0000S10g001US11g0023g002Qf0g002nS12O2O1g003LS13Q13g003lS14g004FS15Q15Q15Q15Q11Q11O2Q11O2Q11O2Q11O2S16g004fS17Q13Q10f0g0069S18Q13Q10g007^S19g008;S1:f3O1f2O2g009ZS1;g00;:S1<g00<\S1=g00><S1>f3g00?]S1?g00@;g00@`S1@O1O1S1AO2S1Bg00AES1CQ11g00B\S1DQ1BO1Q12g00D;S1EQ11g00ETS1Fg00G2S1GQ1BO1S1HO1g00HOS1Ig00HlS1JQ1HO1Q1:Q1BO1S1KO2Q1KO4O4O2S1LQ1:Q1LO1O2S1Mg00JLS1NQ1MO1O2Q1;Q1<Q1=Q13Q10Q19Q1Ig00KmS1Of3O1Q1Nf3O1O2f2O2S1PQ13Q10g00MQS1QQ1NQ13Q10Q1Qg00MnS1RQ1=Q1<f3Q1IQ1Nf3O1Q1:f3O1O2O2S1Sg00ONS1TQ11Q1DQ1SO1S1UQ12Q1UQ1:Q1SO1Q1NQ1SO1O6O2S1VO1S1WQ1AO2Q1>Q1Vg00PfS1XQ1WQ1?Q1@O1O2O2Q1Vn0100000020101S1YO1S1Zg00QCS1[Q1YO1O2Q1;Q1YQ1ZO2Q1Yn0100000020101f3n0100000020100S1\Q1CQ11Q1DQ1\O1Q1NQ1\O1Q1EQ11Q1FQ1GQ1\O1S1]O1Q1IQ1JQ1]O1f2O2f2O4O4O2S1^Q1XQ1NQ1^O1f2O2O2S1_Q1XQ1[Q1_O1S1`g00RbS1af2g00T9S1bQ1IQ1:Q1_O1Q1`O2O1O2O2O2n0100000020101S1cQ1NQ1cO1O2f3n0100000020100O1Q17f3O1O3f0Q19Q1:f2O1f1O2Q13Q13Q14Q16Q17Q18Q13Q10f0Q1;Q1<Q1=Q1>f4Q1AO2S1dQ1CQ11Q1DQ1dO1Q12Q1EQ11Q1FQ1GQ1dO1S1eO1Q1IQ1JQ1eO1Q1:Q1dO1S1fO2Q1fO4O4O2S1gQ1:Q1gO1O2S1hQ1NQ1hO1O2Q1;Q1<Q1=Q13Q10Q19Q1IQ1Of4O1Q1Nf4O1O2f3O2Q13Q10Q1QQ1NQ13Q10Q1QQ1RQ1=Q1<f4Q1IQ1Nf4O1Q1:f4O1O2O2S1iQ1TQ11Q1DQ1iO1S1jQ12Q1jQ1:Q1iO1Q1NQ1iO1O6O2S1kO1S1lQ1AO2Q1>Q1kQ1XQ1lQ1?Q1@O1O2O2Q1kn0100000020101S1mO1S1nQ1[Q1mO1O2Q1;Q1mQ1nO2Q1mn0100000020101S1of4n0100000020100S1pQ1CQ11Q1DQ1pO1Q1NQ1pO1Q1EQ11Q1FQ1GQ1pO1S1qO1Q1IQ1JQ1qO1f3O2f3O4O4O2S1rQ1XQ1NQ1rO1f3O2O2S1sQ1XQ1[Q1sO1S1tQ1af3Q1bQ1IQ1:Q1sO1Q1tO2O1O2O2O2n0100000020101S1uQ1NQ1uO1O2O1Q17f4O1O3f0g00UOS1vQ16Q17f3O1O2Q1PQ13Q13Q14Q16Q17Q18Q1;Q1<Q1=Q13Q10f0Q13Q10Q1QQ1NQ13Q10Q1QQ1RQ1=Q1<f5Q1IQ1Nf5O1Q1:f5O1O2S1wO2S1xQ1TQ11Q1DQ1xO1S1yQ12Q1yQ1:Q1xO1Q1NQ1xO1O6O2S1zO1S1{Q1AO2Q1>Q1zQ1XQ1{Q1?Q1@O1O2O2Q1zn0100000020101S1|O1S1}Q1[Q1|O1O2Q1;Q1|Q1}O2Q1|n0100000020101f5n0100000020100S1~Q1CQ11Q1DQ1~O1Q1NQ1~O1Q1EQ11Q1FQ1GQ1~O1S20O1Q1IQ1JQ20O1f4O2f4O4O4O2S21Q1XQ1NQ21O1f4O2O2S22Q1XQ1[Q22O1S23Q1af4Q1bQ1IQ1:Q22O1Q23O2O1O2O2O2S24Q1NQ24O1O2O1Q17f5O1O3f0Q1QQ1Rf4O1Q1AO2Q13Q13Q14Q16Q17Q18Q1;Q1<Q1=Q13Q10Q1QQ1NQ13Q10f0Q1>Q1=Q1<f6Q1IQ1Nf6O1Q1:f6O1O2S25O2Q1TQ11Q1Df6O1Q12Q1Df6O1Q1:f6O1Q25O6O2S26Q1XQ1Rf6O1Q1?Q1@O1O2O2S27Q26n0100000020000S28O1S29Q1[Q28O1O2Q1;Q28Q29O2Q28n0100000020101S2:Q1CQ11Q1DQ2:O1Q1NQ2:O1S2;Q1EQ11Q1FQ1GQ2:O1S2<O1Q1IQ1JQ2<O1f5O2f5O4O4O2Q1XQ2;f5O2S2=O2Q1XQ1[Q2:O1S2>Q1af5Q1bQ1IQ1:Q2:O1Q2>O2O1O2O2O2Q2=O2O1Q17f6O1O3f0Q1QQ1wQ1[f5O1O2S2?Q13Q13Q14Q16Q17Q18Q1;Q1<Q1=Q13Q10f0Q1;Q1>Q1=Q1<f7Q1IQ1Nf7O1Q1:f7O1O2S2@O2Q1TQ11Q1Df7O1Q12Q1Df7O1Q1:f7O1Q2@O6O2S2AQ1XQ1Rf7O1Q1?Q1@O1O2O2S2BQ2@O2Q2Bn0100000020000S2CQ1CQ11Q1DQ2CO1Q1NQ2CO1S2DQ1EQ11Q1FQ1GQ2CO1S2EO1Q1IQ1JQ2EO1f6O2f6O4O4O2Q1XQ2Df6O2S2FO2Q1XQ1[Q2CO1S2GQ1af6Q1bQ1IQ1:Q2CO1Q2GO2O1O2O2O2Q2FO2O1Q17f7O1O3f0Q1vQ16Q17f6O1O2S2HQ14Q16Q17Q18Q1;Q1<Q1=Q1;Q27Q25O2S2IQ1CQ11Q1DQ2IO1Q1NQ2IO1S2JQ1EQ11Q1FQ1GQ2IO1S2KO1Q1IQ1JQ2KO1f5O2f5O4O4O2Q1XQ2Jf5O2S2LO2Q1XQ1[Q2IO1S2MQ1af5Q1bQ1IQ1:Q2IO1Q2MO2O1O2O2O2Q2LO2O1Q17f6O1O3eQ2HQ14Q16Q17Q18Q1;Q1<Q1=Q27Q1CQ11Q1DQ27O1Q1NQ27O1S2NQ1EQ11Q1FQ1GQ27O1S2OO1Q1IQ1JQ2OO1f5O2f5O4O4O2Q1XQ2Nf5O2S2PO2Q1XQ1[Q27O1S2QQ1af5Q1bQ1IQ1:Q27O1Q2QO2O1O2O2O2Q2PO2O1Q17f6O1O3ei201bn0112001020101pB2120Q14Q16Q17Q18Q1;Q1<Q1=Q13Q10Q1QQ1NQ1>Q1=Q1xQ1TQ11Q1Df5O1Q12Q1Df5O1Q1:f5O1Q1wO6O2S2RQ1XQ1Rf5O1Q1?Q1@O1O2O2S2SO1S2TQ1[Q2SO1O2Q1;Q2SQ2TO2Q2Sn0100000020100S2UQ1CQ11Q1DQ2UO1Q1NQ2UO1S2VQ1EQ11Q1FQ1GQ2UO1S2WO1Q1IQ1JQ2WO1f4O2f4O4O4O2Q1XQ2Vf4O2S2XO2Q1XQ1[Q2UO1S2YQ1af4Q1bQ1IQ1:Q2UO1Q2YO2O1O2O2O2Q2XO2O1Q17f5O1O3eQ2?Q13Q13Q14Q16Q17Q18Q1;Q1<Q1=Q13Q10f0Q1;Q2AQ2@O2Q2An0100000020000S2ZQ1CQ11Q1DQ2ZO1Q1NQ2ZO1S2[Q1EQ11Q1FQ1GQ2ZO1S2\O1Q1IQ1JQ2\O1f6O2f6O4O4O2Q1XQ2[f6O2S2]O2Q1XQ1[Q2ZO1S2^Q1af6Q1bQ1IQ1:Q2ZO1Q2^O2O1O2O2O2Q2]O2O1Q17f7O1O3f0Q2HQ14Q16Q17Q18Q1;Q1<Q1=Q1;Q26Q25O2S2_Q1CQ11Q1DQ2_O1Q1NQ2_O1S2`Q1EQ11Q1FQ1GQ2_O1S2aO1Q1IQ1JQ2aO1f5O2f5O4O4O2Q1XQ2`f5O2S2bO2Q1XQ1[Q2_O1S2cQ1af5Q1bQ1IQ1:Q2_O1Q2cO2O1O2O2O2Q2bO2O1Q17f6O1O3eQ2HQ14Q16Q17Q18Q1;Q1<Q1=Q26Q1CQ11Q1DQ26O1Q1NQ26O1S2dQ1EQ11Q1FQ1GQ26O1S2eO1Q1IQ1JQ2eO1f5O2f5O4O4O2Q1XQ2df5O2S2fO2Q1XQ1[Q26O1S2gQ1af5Q1bQ1IQ1:Q26O1Q2gO2O1O2O2O2Q2fO2O1Q17f6O1O3en0112001020101pB2120Q14Q16Q17Q18Q1;Q1<Q1=Q13Q10Q1QQ1NQ2RO1S2hQ1[Q2RO1O2Q1;Q2RQ2hO2Q2Rn0100000020100S2iQ1CQ11Q1DQ2iO1Q1NQ2iO1S2jQ1EQ11Q1FQ1GQ2iO1S2kO1Q1IQ1JQ2kO1f4O2f4O4O4O2Q1XQ2jf4O2S2lO2Q1XQ1[Q2iO1S2mQ1af4Q1bQ1IQ1:Q2iO1Q2mO2O1O2O2O2Q2lO2O1Q17f5O1O3en0112001020101pB2120Q14Q16Q17Q18Q1;Q1<Q1=Q1oQ1CQ11Q1DQ1oO1Q1NQ1oO1Q1EQ11Q1FQ1GQ1oO1S2nO1Q1IQ1JQ2nO1f3O2f3O4O4O2S2oQ1XQ1NQ2oO1f3O2O2S2pQ1XQ1[Q2pO1S2qQ1af3Q1bQ1IQ1:Q2pO1Q2qO2O1O2O2O2S2rQ1NQ2rO1O2O1Q17f4O1O3eQ1vQ16Q17f4O1O2n0112001020100pB2120n0112001020001pB2120Q1vQ16Q17f2O1O2n0112001020100pB2120Q14Q16Q17g00Uif1f0O2O1Q17f1O1O3ei214usedpB0121i221spB0122o").
Qed.

Lemma CF_slide3 : forall s have, CF (fst (st_slide3 s have)) = CF s.
Proof.
  intros s have. unfold st_slide3. destruct (_ && _); cbn [fst]; [|reflexivity].
  dsred. destruct (ds_matches s <? 2); dsred; destruct (ds_strstart s - ds_w_size s <? ds_insert s); dsred; reflexivity.
Qed.

Lemma CF_fillw : forall s have, CF (st_fillw s have) = CF s.
Proof.
  intros s have. unfold st_fillw. destruct (negb (have =? 0)); [|reflexivity].
  pose proof (CF_read_buf s (RB_window (ds_strstart s)) have) as ER.
  destruct (read_buf s (RB_window (ds_strstart s)) have) as [x k]. cbn [fst] in ER.
  etransitivity; [|exact ER]. reflexivity.
Qed.

Lemma CF_final : forall s flush, CF (fst (st_final s flush)) = CF s.
Proof.
  intros s flush. unfold st_final. cbv zeta. destruct (_ || _); [|reflexivity]. cbn [fst].
  rewrite CF_flush_pending. etransitivity; [|apply (k_tr_stored_block CF true true keeps_CF eq_refl)]. reflexivity.
Qed.

Lemma st_final_bstate : forall s flush, snd (st_final s flush) = finish_started \/ snd (st_final s flush) = need_more.
Proof.
  intros s flush. unfold st_final. cbv zeta. destruct (_ || _); cbn [snd]; [|right; reflexivity].
  destruct (negb (_ =? 0)); [left | right]; reflexivity.
Qed.

Theorem CF_stored : forall s flush, CF (fst (deflate_stored s flush)) = CF s.
Proof.
  intros s flush. rewrite deflate_stored_eq. cbv zeta.
  generalize (fst (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm s) + 1)) s flush (wrap32 (MIN (ds_pending_buf_size s - 5) (ds_w_size s)))))
    (CF_sloop (Z.to_nat (cs_avail_out (ds_strm s) + 1)) s flush (wrap32 (MIN (ds_pending_buf_size s - 5) (ds_w_size s)))).
  generalize (snd (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm s) + 1)) s flush (wrap32 (MIN (ds_pending_buf_size s - 5) (ds_w_size s))))).
  intros last sL EL.
  destruct (negb (last =? 0)); [cbn [fst]; rewrite CF_hw, CF_wupd; exact EL|].
  destruct (_ && _); [cbn [fst]; rewrite CF_hw, CF_wupd; exact EL|].
  rewrite CF_final, CF_hw, CF_fillw, CF_slide3, CF_hw, CF_wupd. exact EL.
Qed.

Theorem sto_bstate : forall s flush, snd (deflate_stored s flush) = block_done -> flush <> Z_NO_FLUSH /\ flush <> Z_FINISH.
Proof.
  intros s flush. rewrite deflate_stored_eq. cbv zeta.
  generalize (fst (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm s) + 1)) s flush (wrap32 (MIN (ds_pending_buf_size s - 5) (ds_w_size s))))).
  generalize (snd (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm s) + 1)) s flush (wrap32 (MIN (ds_pending_buf_size s - 5) (ds_w_size s))))).
  intros last sL.
  destruct (negb (last =? 0)); [cbn [snd]; intros E; discriminate E|].
  match goal with |- context [st_final ?a flush] => pose proof (st_final_bstate a flush) as SB; revert SB; generalize (st_final a flush) end.
  intros [u b] SB. cbn [snd] in SB.
  match goal with |- context [if ?c then (_, block_done) else _] => destruct c eqn:C end.
  - cbn [snd]. intros _. apply andb_prop in C as [C _]. apply andb_prop in C as [C _]. apply andb_prop in C as [C1 C2].
    split; intros F; rewrite F in C1, C2; cbn in C1, C2; first [discriminate C1 | discriminate C2].
  - cbn [snd]. intros E. exfalso. destruct SB as [SB|SB]; rewrite SB in E; discriminate E.
Qed.

Theorem slow_frames5 : forall c0 s flush, FB_CALL -> BFPRE c0 s flush -> dmode s = 4 -> ds_w_size s = 32768 ->
  flush = Z_NO_FLUSH \/ flush = Z_FINISH \/ flush = Z_BLOCK ->
  let r := deflate_slow s flush in
  CF (fst r) = CF s /\ (snd r = block_done -> flush = Z_BLOCK).
Proof.
  intros c0 s flush HFB (HC0 & HDC & Hp & Hst & Hfl) Hm HW HFL.
  assert (HF : STI c0 s s).
  { split; [exact HDC|]. split; [reflexivity|]. split; [exact Hp|]. split; [exact Hm|]. split; [exact Hst | apply OUTLE_refl]. }
  pose proof HDC as [[D X] V].
  assert (Hmz : 0 <= lz_meas s) by (unfold lz_meas; pose proof (df_look _ D); pose proof (sv_ain _ _ V); lia).
  destruct (sloop c0 s flush HC0 HFB (lz_fuel s) s HF (lz_fuel_meas s Hmz)) as [_ HR].
  pose proof (loop_noflush_some c0 s flush HC0 HFB (lz_fuel s) s) as NS.
  pose proof (cfloop c0 s flush HC0 HFB (lz_fuel s) s HF (lz_fuel_meas s Hmz)) as CL.
  cbv zeta. rewrite deflate_slow_eq.
  set (lp := deflate_slow_loop (lz_fuel s) s flush) in *. clearbody lp. destruct lp as [s1 o]. cbn [fst snd] in *.
  destruct o as [bs|].
  - cbn [fst snd]. destruct HR as (_ & _ & _ & ->). split; [exact CL| intros HH; discriminate HH].
  - destruct HFL as [F0|F45]; [exfalso; exact (NS F0 HF (lz_fuel_meas s Hmz) eq_refl)|].
    assert (CU' : CF (if negb (ds_match_available s1 =? 0) then break1_st s1 else s1) = CF s)
      by (destruct (negb _); [rewrite CF_break1|]; exact CL).
    cbv zeta.
    set (u := if negb (ds_match_available s1 =? 0) then break1_st s1 else s1) in *. clearbody u.
    destruct F45 as [F4|F5]; subst flush.
    + destruct (deflate_tail_finish (tail_st u)) as (E1 & E2 & E3).
      rewrite E1. split; [rewrite CF_flush_block_only, CF_tail_st; exact CU'|].
      intros HH. exfalso. rewrite HH in E3. destruct E3 as [E3|E3]; discriminate E3.
    + unfold deflate_tail. change (Z_BLOCK =? Z_FINISH) with false. cbv iota.
      destruct (negb (ds_sym_next (tail_st u) =? 0)).
      * rewrite flush_block_eq'. destruct (cs_avail_out _ =? 0); cbn [fst snd negb Z.eqb].
        -- split; [rewrite CF_flush_block_only, CF_tail_st; exact CU'| intros HH; discriminate HH].
        -- split; [rewrite CF_flush_block_only, CF_tail_st; exact CU'| intros _; reflexivity].
      * cbn [fst snd]. split; [rewrite CF_tail_st; exact CU'| intros _; reflexivity].
Qed.

Lemma fwT_of_CF : forall a b, CF b = CF a -> fwT b = fwT a.
Proof. intros a b E. exact (proj2 (proj2 (proj2 (proj2 (CF_fields _ _ E))))). Qed.

Lemma fwT_put_byte : forall u c, fwT (put_byte u c) = fwT u. Proof. reflexivity. Qed.
Lemma fwT_putShortMSB : forall u h, fwT (putShortMSB u h) = fwT u.
Proof. intros u h. unfold putShortMSB. rewrite !fwT_put_byte. reflexivity. Qed.

Lemma fwT_zhdr_g : forall s, fwT (zhdr_st s) = fwT s.
Proof.
  intros s. unfold zhdr_st. cbv zeta.
  match goal with |- context [putShortMSB s ?hd] => generalize hd end. intros hdr.
  destruct (negb (ds_strstart (putShortMSB s hdr) =? 0)).
  - etransitivity; [| exact (fwT_putShortMSB s hdr)].
    etransitivity; [| exact (fwT_putShortMSB (putShortMSB s hdr) (wrap32 (Z.shiftr (cs_adler (ds_strm (putShortMSB s hdr))) 16)))].
    etransitivity; [| exact (fwT_putShortMSB _ (Z.land (cs_adler (ds_strm (putShortMSB s hdr))) 65535))].
    reflexivity.
  - etransitivity; [| exact (fwT_putShortMSB s hdr)]. reflexivity.
Qed.

Section PathProofG.
  Variables (inp : list Z) (flush : Z).
  Variable c0 : cstrm.
  Variable s0 : deflate_state.
  Hypothesis HC0 : C0OK' c0.
  Hypothesis Hs0 : ds_strm s0 = c0.
  Hypothesis D0 : dwf s0.
  Hypothesis HFL : flush = Z_NO_FLUSH \/ flush = Z_FINISH \/ flush = Z_BLOCK.
  Hypothesis HAO : cs_avail_out c0 < 2^31.
  Hypothesis HIN : cs_input c0 = arr_of_list inp.
  Hypothesis HIL : zlength inp < 2^31.
  Hypothesis HIB : Forall (fun b => 0 <= b < 256) inp.
  Hypothesis HWS : ds_w_size s0 = 32768.
  Hypothesis HHS : ds_hash_size s0 = 32768.
  Hypothesis HLBS : ds_lit_bufsize s0 = 16384.
  Let HC0w : C0OK c0 := c0'_ok _ HC0.
  Local Abbreviation ST := (RefDeflSafeI4.ST c0 s0).

  Definition P2g (s : deflate_state) : Prop := ST s /\ PATG s.

End PathProofG.

Section Api.
  Variables (ds : deflate_state) (zc : ZCall) (flush : Z).
  Hypothesis HDD : DD ds.
  Hypothesis Hzc : dcall_wf zc.
  Hypothesis P : PATG ds.
  Hypothesis HWS : ds_w_size ds = 32768.
  Hypothesis HHS : ds_hash_size ds = 32768.
  Hypothesis HLBS : ds_lit_bufsize ds = 16384.
  Hypothesis HFL : flush = Z_NO_FLUSH \/ flush = Z_FINISH \/ flush = Z_BLOCK.
  Hypothesis HIL : zlength (zc_input zc) < 2^31.
  Hypothesis HAO : zc_avail_out zc < 2^31.

  Let c0 := cstrm_of_call zc.
  Let d0 := set_strm ds c0.

End Api.

