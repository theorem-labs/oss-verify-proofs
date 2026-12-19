(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Import
  Base Chunk Bits BwStream ZBitsIn Inflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import ZReproQ6A.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Q6AsmSupport () := "I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate6InfCtx00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate5InfSt00I47Corelib4Init5Logic2eq00I47Corelib7Numbers7BinNums1Z00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate7n_flushC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel4Base8Z_FINISHC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate5q_retC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel4Base<Z_STREAM_ENDI:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate6h_modeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate5s_hdrC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4q_stK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0MC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate7w_wsizeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate5s_winK47Corelib7Numbers7BinNums1Z01K47Corelib4Init5Logic2eq01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate9q_restoreC47Corelib4Init5Logic6eq_indI47Corelib4Init5Logic3and00C47Corelib4Init9Datatypes3sndI47Corelib4Init9Datatypes4bool00I47Corelib4Init9Datatypes4prod00C47Corelib4Init9Datatypes3orbC47Corelib4Init9Datatypes4negbC56Stdlib6ZArith6BinInt1Z3eqbC47Corelib4Init9Datatypes4andbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate5q_outC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate6o_leftC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4q_obC56Stdlib6ZArith6BinInt1Z3ltbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate5m_valK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0NK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0KI47Corelib4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate6IState00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate2uwC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate8n_wallocC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate8n_wfreshC56Stdlib6ZArith6BinInt1Z3subC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate>inf_leave_tailC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate7qset_stK47Corelib4Init9Datatypes4prod01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate8qset_retC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate5qmodeK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0OC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate;Z_MEM_ERRORI:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate2OB00C47Corelib4Init9Datatypes3fstC47Corelib4Init5Logic8eq_ind_rK47Corelib4Init9Datatypes4bool01K47Corelib4Init9Datatypes4bool02C56Stdlib6ZArith6BinInt1Z4landC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate6h_wrapK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7ZBitsIn7br_haveI:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7ZBitsIn2BR00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate6qset_zK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate5InfSt01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate9set_checkC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate9set_totalC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate8zset_tinI:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Strm00C56Stdlib6ZArith6BinInt1Z3addC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate5z_tinC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate9zset_toutC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate6z_toutC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate7h_totalC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate9upd_checkC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate7h_flagsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate7h_checkC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate8ob_sliceC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate5o_putC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate:zset_adlerC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate:zset_dtypeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate6s_bitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate6h_lastC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel4Base4Z_OKC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel4Base;Z_BUF_ERRORK47Corelib4Init5Logic3and01C46Stdlib4Bool4Bool<andb_false_rC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4q_brC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4q_inC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate8qset_outC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate7qset_inC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate6qcheckC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate3q_zC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate9inf_leave".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(* ==========================================================================
   1.  Loop plumbing beyond ZReproL0C's: composition and uniqueness.
   ========================================================================== *)

Lemma zr_iterloop_compose : forall k c q q' n s,
  inf_iter k c q = Some q' ->
  inf_loop n c q' = Some s ->
  inf_loop (k + n) c q = Some s.
Proof.
  induction k as [|k IH]; intros c q q' n s HI HL.
  - cbn [inf_iter] in HI. injection HI as <-. exact HL.
  - cbn [inf_iter] in HI. cbn [Nat.add inf_loop].
    destruct (inf_step c q) as [q1| | | |] eqn:E; try discriminate.
    exact (IH c q1 q' n s HI HL).
Qed.

Lemma zr_loop_uniq : forall n m c q s s',
  inf_loop n c q = Some s ->
  inf_loop m c q = Some s' ->
  s = s'.
Proof.
  induction n as [|n IH]; intros m c q s s' H H'; [discriminate|].
  destruct m as [|m]; [discriminate|].
  cbn [inf_loop] in H, H'.
  destruct (inf_step c q) as [q1| | | |] eqn:E;
    try (congruence).
  exact (IH m c q1 s s' H H').
Qed.

(* ==========================================================================
   2.  The initial reader: bytes, stream, well-formedness.
   ========================================================================== *)

Lemma zr_map_nth_seq : forall (l : list Z) (d : Z),
  map (fun k => nth k l d) (seq 0 (length l)) = l.
Proof.
  induction l as [|a l IH]; intros d; [reflexivity|].
  cbn [length seq map nth].
  f_equal.
  rewrite <- seq_shift, map_map.
  exact (IH d).
Qed.

(** [br_bytes] of a reader positioned [zlen pre] into [pre ++ rest] is
    [rest] — covers raw (pre = []) and gzip (pre = the 10-byte header). *)
Lemma zr_br_bytes_at : forall pre rest h b,
  br_bytes {| br_in := zlist (pre ++ rest); br_have := zlen rest;
              br_next := zlen pre; br_hold := h; br_bits := b |} = rest.
Proof.
  intros pre rest h b.
  unfold br_bytes. cbn [br_in br_next br_have].
  unfold zlen. rewrite Nat2Z.id.
  erewrite map_ext_in.
  2:{ intros k Hk. apply in_seq in Hk.
      unfold zlist.
      replace (Z.to_nat (Z.of_nat (length pre) + Z.of_nat k))
        with (length pre + k)%nat by lia.
      rewrite app_nth2 by lia.
      replace (length pre + k - length pre)%nat with k by lia.
      reflexivity. }
  apply zr_map_nth_seq.
Qed.

(** At [bits = 0] the stream view is exactly the remaining bytes' bits,
    whatever junk sits in [hold] ([zwrite 0 _ = []]). *)
Lemma zr_br_stream_at : forall pre rest h,
  br_stream {| br_in := zlist (pre ++ rest); br_have := zlen rest;
               br_next := zlen pre; br_hold := h; br_bits := 0 |}
  = bytes_bits rest.
Proof.
  intros pre rest h.
  unfold br_stream. cbn [br_bits br_hold].
  rewrite zr_br_bytes_at.
  reflexivity.
Qed.

(** Initial-reader well-formedness from the face's byte premise. *)
Lemma zr_init_brwf : forall enc,
  Forall (fun b => 0 <= b < 256) enc ->
  br_wf {| br_in := zlist enc; br_have := zlen enc;
           br_next := 0; br_hold := 0; br_bits := 0 |}.
Proof.
  intros enc HBy.
  unfold br_wf. cbn [br_bits br_hold br_have br_in].
  refine (conj _ (conj _ (conj _ _))).
  - lia.
  - change (Z.shiftl 1 0) with 1. lia.
  - unfold zlen. lia.
  - intros j. unfold zlist.
    destruct (Nat.lt_ge_cases (Z.to_nat j) (length enc)) as [Hlt|Hge].
    + rewrite Forall_forall in HBy. apply HBy, nth_In, Hlt.
    + rewrite nth_overflow by exact Hge. lia.
Qed.

(* ==========================================================================
   3.  The FINISH-flush leave: [zr_leave_done] without [q_out = o_left].
   ========================================================================== *)

Lemma zr_leave_done_fin : forall c q',
  n_flush c = Z_FINISH ->
  q_ret q' = Z_STREAM_END ->
  h_mode (s_hdr (q_st q')) = M_DONE ->
  w_wsize (s_win (q_st q')) = 0 ->
  snd (inf_leave c q') = Z_STREAM_END
  /\ q_ob (fst (inf_leave c q')) = q_ob q'.
Proof.
  ltac2:(KReplay.run1 (kr_t_Q6AsmSupport ()) [] "p%1p%2p%3p%4p'2g0000g001US10g0039S11g003SS12g0041S13f1O1g005US14O3Q11Q12g0077S15f1O1g008YS16O3Q11g00:?S17g00;bS18g00=ES19g00>gS1:f2O1O1O1g00@HS1;O3Q11Q12g00AkS1<g00COS1=Q1:f3O1O1O1g00E1S1>O3g00EOS1?Q12Q1<Q1=Q1:g00EiS1@f4O1O1S1AO1O1S1BO2Q11Q12Q1<Q1=Q1:f4O1O1O1Q1BO3g00GOS1CQ12Q1<Q1=Q1:f5O1O1O1S1DQ12g00GkS1EQ11Q12g00HFS1FQ10Q12g00HcS1Gg00ICQ10Q12O2S1Hg00IcS1Ig00J@S1Jg00J^S1Kf0Q1>O2O1g00K;S1LQ1LQ1JQ1Kg00KYS1MQ1@f6O1O1S1Ng00M;S1Og00N^S1PQ1@f6O1O1S1QO1S1RO2O1g00P?S1Sg00P\S1TQ18Q19Q1:Q1@f6O1O1S1UO1O1S1VO1S1WQ1Tg00R>S1XO1O2O2Q1IQ1SQ1WQ1Tg00SaS1YO1O2Q1JQ1KQ13f7O1Q14O2O1O2O2S1ZO2g00UDS1[g00UfS1\Q1Hg00WKS1]g00XjS1^f7O1g00ZOS1_f7O1Q1UQ1Qg00\4S1`Q1NQ1RO2S1aO5g00\QS1bf8g00^<S1cQ1@f7O1f0O2Q1`Q1MQ1@f7O1O1S1dQ1OQ1PQ1@f7O1O1S1eO1S1fO2S1gO3g00_`S1hQ10Q12g00`@S1ig00aeS1jQ1@f6O1g00cGS1kO2g00djS1lO2Q1lO4i201xi213st'n10112000021012100S1mQ1bf7Q1@f6O1Q1aO3S1nn0100000020100S1oO3Q16O3Q11g00fRS1pQ1Pg00h3S1qQ10Q12Q1oO3O1Q1Pf6O1O3O2i221zpB0122S1rg00hPS1sQ12Q1>Q1rQ1?Q1GQ1KQ1>Q1>O2S1tO2Q11Q1Gg00hnS1uQ1tO3Q1CQ1GQ1uQ1GQ1EQ11Q12Q1FQ10Q12Q1GQ1HQ1IQ1Jf0O1Q1LQ1LQ1JQ1KQ1dQ1fO2O1Q1SQ1TQ18Q19Q1:Q1@f7O1O1S1vO1O1S1wO1S1xQ1TQ1XO1O2O2Q1IQ1SQ1xQ1TQ1YO1O2Q1JQ1KQ13f8O1Q14O2O1O2O2O2Q1[Q1\Q1HQ1]Q1^f8O1Q1_f8O1Q1vQ1eQ1gO5Q1bf9Q1cQ1@f8O1f0O2Q1`Q1MQ1@f8O1O1S1yQ1OQ1PQ1@f8O1O1S1zO1S1{O2S1|O3Q1hQ10Q12Q1iQ1jQ1@f7O1Q1kO2Q1lO2Q1lO4n10112000021012100Q1bf8Q1@f7O1Q1gO3n0100000020100S1}O3Q16O3Q11Q1pQ1PQ1qQ10Q12Q1}O3O1Q1Pf7O1O3O2i231bpB0123Q1?Q17Q1VO2Q11Q17Q18Q19Q1:f6O1O1O1Q1VO3Q1CQ17Q18Q19Q1:f7O1O1O1S1~Q17Q1EQ11Q12Q1FQ10Q12Q1GQ1HQ1Ig00iNS20Q1LQ1LQ1JQ1KQ1yQ1{O2O1Q1SQ1Tf0O1Q1TQ1XO1O2O2Q1IQ1SQ1Tf0O1Q1TQ1YO1O2Q1JQ1KQ13f9O1Q14O2O1O2O2O2Q1[Q1\Q1HQ1]Q1^f9O1Q1_f9O1Q1:Q1@f8O1O1Q1zQ1|O5Q1bf:Q1cQ1@f9O1f0O2Q1`Q1MQ1@f9O1O1S21Q1OQ1PQ1@f9O1O1S22O1S23O2S24O3Q1hQ10Q12Q1iQ1jQ1@f8O1Q1kO2Q1lO2Q1lO4n10112000021012100Q1bf9Q1@f8O1Q1|O3n0100000020100S25O3Q16O3Q11Q1pQ1PQ1qQ10Q12Q25O3O1Q1Pf8O1O3O2i241mpB0124S26Q1sQ17Q1;Q26Q1?Q1GQ1SQ1TQ1;O1Q1TQ1YO1O2S27O2Q11Q1GQ20Q27O3Q1CQ1GQ20Q1GQ1EQ11Q12Q1FQ10Q12Q1GQ1HQ1IQ20Q1LQ1LQ1JQ1KQ21Q23O2O1Q1SQ1TQ1;O1Q1TQ1XO1O2S28O2S29Q1If0Q1JQ1KQ13f:O1Q14O2S2:O1O2O2O2Q1[Q1\Q1HQ1]Q1^f:O1Q1_f:O1Q1:Q1@f9O1O1S2;Q22Q24O5Q1bf;Q1cQ1@f:O1f0O2Q1`Q1MQ1@f:O1O1S2<Q1OQ1PQ1@f:O1O1S2=O1S2>O2S2?O3Q1hQ10Q12Q1iQ1jQ1@f9O1Q1kO2Q1lO2Q1lO4n10112000021012100S2@Q1bf:Q1@f9O1Q24O3S2An0100000020100S2BO3Q16O3Q11Q1pQ1PQ1qQ10Q12Q2BO3O1Q1Pf9O1O3O2pB0123Q1sQ12Q14Q12Q1EQ11Q12Q1FQ10Q12Q1GQ1HQ1IQ20Q1LQ29Q1IQ20Q1JQ1Kf0Q14O2O1O2O2O2Q2@Q2An0100000020100S2CO3Q16O3Q11Q1pQ1PQ1qQ10Q12Q2CO3O1Q1Pf9O1O3O2pB0122Q1?Q1GQ1KQ14Q14O2S2DO2Q11Q1GQ1uQ2DO3Q1CQ1GQ1uQ1GQ1EQ11Q12Q1FQ10Q12Q1GQ1HQ1IQ20Q1LQ1LQ1JQ1KQ2<Q2>O2O1Q28O2Q1IQ20Q1Jf0O1O2O2O2Q1[Q1\Q1HQ1]Q1^f;O1Q1_f;O1Q1:Q1@f:O1O1S2EQ2=Q2?O5Q1bf<Q1cQ1@f;O1f0O2Q1`Q1MQ1@f;O1O1Q1OQ1PQ1@f;O1O1O1O2O3Q1hQ10Q12Q1iQ1jQ1@f:O1Q1kO2Q1lO2Q1lO4n10112000021012100S2FQ1bf;Q1@f:O1Q2?O3S2Gn0100000020100S2HO3Q16O3Q11Q1pQ1PQ1qQ10Q12Q2HO3O1Q1Pf:O1O3O2pB0123Q1sQ1GQ20Q1GQ1EQ11Q12Q1FQ10Q12Q1GQ1Hf0Q2FQ2Gn0100000020100S2IO3Q16O3Q11Q1pQ1PQ1qQ10Q12Q2IO3O1Q1Pf:O1O3O2pB0123Q1LQ1JQ1Kg00inS2Jg00jLS2KQ19Q10Q1\Q1@f9O1f6i251ii264q_sti273q_zi284q_bri294q_obi2:4q_ini2;5q_outi2<5q_retn0112500017012612712812912:12;12<O1O1g00koS2Lg00lMS2MQ2Mg00m2O1O1S2NO1S2OO2Q1>O2O1Q1JQ1KQ1`Q10Q12Q1@f9O1f1n0112500017012612712812912:12;12<Q1OQ10Q1pQ1@f9O1f3n0112500017012612712812912:12;12<O1O2Q1>O2O1O2Q1GQ1GQ1EQ11Q12Q1GQ12Q1LQ1IQ1LQ1KQ1`Q10Q12Q1@f;O1f2n0112500017012612712812912:12;12<g00mWS2PQ10g00o;S2QQ1@f;O1f4n0112500017012612712812912:12;12<O1O2S2RQ1>O2Q1KQ1`Q10Q12Q1@f;O1f1n0112500017012612712812912:12;12<Q1OQ10Q1pQ1@f;O1f3n0112500017012612712812912:12;12<S2SO1O2S2TQ1>O2O2Q1KQ13f<O1Q14O2O2Q1KQ10Q12g010\S2Ug012?S2VQ10Q1\Q1GQ10f0Q2UQ2Vg013cS2Wg015IS2XQ10Q1\Q2UQ2UQ1@f;O1g016oS2YQ10g018TS2ZQ1@f;O1f5n0112500017012612712812912:12;12<S2[g01:7S2\g01:TS2]Q2[O1Q2RO2O2O2S2^g01<6S2_Q10Q2ZQ2^f5n0112500017012612712812912:12;12<S2`Q2\g01=\S2aQ2`O1Q2TO2O2O2S2bf6n0112500017012612712812912:12;12<Q2\g01??S2cQ19Q10Q1\Q1@f;O1f6n0112500017012612712812912:12;12<O1S2dO1Q2TO2O2S2eg01@cS2fg01BIS2gQ2dO1g01CmS2hQ2dO1g01EQS2iQ2SQ1`g01G6S2jQ2SO1Q2TO2Q2TO3O3S2kO2Q10Q2ZQ2bf5n0112500017012612712812912:12;12<S2lQ10Q2QQ2bf4n0112500017012612712812912:12;12<S2mQ10Q1pQ2bf3n0112500017012612712812912:12;12<S2nQ10Q12Q2bf2n0112500017012612712812912:12;12<S2oQ10Q12Q2bf1n0112500017012612712812912:12;12<S2pQ10Q12Q2bf0n0112500017012612712812912:12;12<S2qO7g01HXS2rQ2lQ2kO2O2Q2VQ2eQ2lQ2mQ2nQ2oQ2pQ2qO7n0100000020101S2sf6n0112500017012612712812912:12;12<S2tQ10Q2ZQ2sf5n0112500017012612712812912:12;12<S2uQ10Q2QQ2sf4n0112500017012612712812912:12;12<Q10Q1pQ2sf3n0112500017012612712812912:12;12<Q2RQ2TQ10Q12Q2sf0n0112500017012612712812912:12;12<O7g01J?S2vQ2uQ2\Q2\Q2\g01KfS2wQ2tO1Q1GQ12Q1Kg01MIS2xQ19Q2tO1S2yO1Q1>O2Q1>Q2LQ2MQ2MQ2MQ2MQ2NO1O1O1O1S2zO1S2{n0100000020000O2Q17Q12Q18Q2yO1S2|Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q2LQ2MQ2zO1S2}O1S2~Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>n01124000P0000000000000000000000000000000000000000000000000000000000000000O2Q17Q12Q2|Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q2LQ2MQ2}O1O1S30Q1>Q1>Q1>Q1>Q30Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>n01124000P0000000000000000000000000000000000000000000000000000000000000000O2O2O2S31f0n0112500017012612712812912:12;12<S32g01NlS33O2O2g01PJS34Q32n0100000020001Q16O3Q11Q1pQ10Q1pQ31f3n0112500017012612712812912:12;12<Q10Q1pf;f3n0112500017012612712812912:12;12<O3O2f0Q1?Q12Q15Q1@f:O1O1S35O2Q11Q12Q15f:O1Q35O3Q1CQ12Q15f;O1Q12Q1EQ11Q12Q1GQ12Q1LQ1IQ1LQ1KQ1`Q10Q12Q1@f<O1f2n0112500017012612712812912:12;12<Q2PQ10Q2QQ1@f<O1f4n0112500017012612712812912:12;12<O1O2Q1>O2Q1KQ1`Q10Q12Q1@f<O1f1n0112500017012612712812912:12;12<Q1OQ10Q1pQ1@f<O1f3n0112500017012612712812912:12;12<O1O2Q1>O2O2Q1KQ13f=O1Q14O2O2S36Q1Kf0Q33O2O2Q34f0n0100000020000Q16O3Q11Q1pQ1PQ1@f<O1O1Q10Q1pf<f3n0112500017012612712812912:12;12<S37O3S38O2pB0122S39Q1sQ12Q16Q39Q1?Q1GQ1KQ16Q33O2S3:O2Q11Q1GQ20Q3:O3Q1CQ1GQ20Q1GQ1EQ11Q12Q1GQ12Q1LQ1IQ1LQ1KQ1`Q10Q12Q1@f=O1f2n0112500017012612712812912:12;12<Q2PQ10Q2QQ1@f=O1f4n0112500017012612712812912:12;12<O1O2Q1>O2Q1KQ1`Q10Q12Q1@f=O1f1n0112500017012612712812912:12;12<Q1OQ10Q1pQ1@f=O1f3n0112500017012612712812912:12;12<O1O2Q1>O2O2Q1KQ13f>O1Q14O2O2f0O2Q34Q16n0100000020000Q16O3Q11Q1pQ1PQ1@f=O1O1Q10Q1pf=f3n0112500017012612712812912:12;12<O3S3;O2pB0123Q1sQ1GQ20Q1GQ1EQ11Q12Q1GQ12f0Q34Q16n0100000020000Q16O3Q3;O2pB0123g01QoQ11Q12Q16Q16O3S3<Q38Q1?Q12Q16O2Q1?Q1pQ37O2O4Q1EQ3<Q38O2S3=eQ3=eQ1LQ36Q20O2g01RJS3>Q36O1O6Q3:f0O6i2=1HpB212=Q15f;O1f9O6Q15Q1@f;O1O1f0O6pB212=S3?Q1EQ11Q12Q1GQ12Q1LQ1IQ1LQ1KQ1`Q10Q12Q1@f:O1f2n0112500017012612712812912:12;12<Q2PQ10Q2QQ1@f:O1f4n0112500017012612712812912:12;12<O1O2S3@Q1>O2Q1KQ1`Q10Q12Q1@f:O1f1n0112500017012612712812912:12;12<Q1OQ10Q1pQ1@f:O1f3n0112500017012612712812912:12;12<S3AO1O2S3BQ1>O2O2Q1KQ13f;O1Q14O2O2S3CQ1KQ15Q2VQ1:Q2VQ2WQ2XQ1:Q2VQ2EQ2YQ10Q2ZQ1@f:O1f5n0112500017012612712812912:12;12<S3DQ2\Q2]Q3DO1Q3@O2O2S3Eg01RjS3FQ1@f:O1O1Q2=g01TKS3GQ1@f:O1O1Q2<Q35O7S3HO1Q2\Q2cQ19Q10Q1\Q1@f:O1f6n0112500017012612712812912:12;12<O1S3IO1Q3BO2S3JO2S3KQ2fQ2gQ3IO1Q2hQ3IO1Q2iQ3AQ1`Q2jQ3AO1Q3BO2Q3BO3O3S3LO2Q2_Q3EQ2\Q2aQ3EO1Q3BO2O2S3MQ3FQ3HO1S3NQ1PQ3HO1S3OQ3GQ3HO1Q1MQ3HO1Q15Q3HO1S3PO7S3QO1Q2rQ3MQ3LO2Q3FQ3QO1Q1PQ3QO1Q3@Q3BQ15Q3QO1O7S3RO1S3SQ33O2O2Q34Q3Sn0100000020001Q16O3Q11Q1pQ1PQ3RO1Q10Q1pf:f3n0112500017012612712812912:12;12<S3TO3O2eQ1EQ11Q12Q1GQ12Q1LQ3CQ1KQ10Q12Q2UQ2VQ10Q1\Q2UQ2VQ2WQ2XQ10Q1\Q2UQ2UQ1@f:O1Q3EO2S3UQ2_Q10Q2ZQ3Uf5n0112500017012612712812912:12;12<S3VQ2\Q2aQ3VO1Q3BO2O2O2S3Wf6n0112500017012612712812912:12;12<Q3JO2S3XQ3LO2Q10Q2ZQ3Wf5n0112500017012612712812912:12;12<S3YQ10Q2QQ3Wf4n0112500017012612712812912:12;12<S3ZQ10Q1pQ3Wf3n0112500017012612712812912:12;12<S3[Q10Q12Q3Wf2n0112500017012612712812912:12;12<Q10Q12Q3Wf1n0112500017012612712812912:12;12<Q10Q12Q3Wf0n0112500017012612712812912:12;12<S3\O7Q2rQ3YQ3LO2O2S3]f6n0112500017012612712812912:12;12<S3^Q10Q2ZQ3]f5n0112500017012612712812912:12;12<S3_Q10Q2QQ3]f4n0112500017012612712812912:12;12<Q10Q1pQ3]f3n0112500017012612712812912:12;12<Q3@Q3BQ10Q12Q3]f0n0112500017012612712812912:12;12<O7Q2vQ3_Q2\Q2\Q2\Q2wQ3^O1Q1GQ12Q1KQ2xQ19Q3^O1S3`O1Q1>O2Q1>Q2{n0100000020000O2Q17Q12Q18Q3`O1S3aQ1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q2~Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>n01124000P0000000000000000000000000000000000000000000000000000000000000000O2Q17Q12Q3aQ1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q30Q1>Q1>Q1>Q1>Q30Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>n01124000P0000000000000000000000000000000000000000000000000000000000000000O2O2O2S3bf0n0112500017012612712812912:12;12<S3cQ33O2O2Q34Q3cn0100000020001Q16O3Q11Q1pQ10Q1pQ3bf3n0112500017012612712812912:12;12<Q3TO3O2eQ3?Q1EQ11Q12Q1GQ12Q1LQ3CQ1KQ15Q2VQ3KQ3MQ3NQ3OQ3@Q3BQ3PO7S3dO1S3eQ33O2O2Q34Q3en0100000020001Q16O3Q11Q1pQ1PQ3dO1Q3TO3O2eQ1EQ11Q12Q1GQ12Q1LQ3CQ1KQ10Q12Q2UQ2VQ3XQ3YQ3ZQ3[Q3@Q3BQ3\O7Q2vQ3YQ2\Q2\Q2\Q2wQ3XO1Q1GQ12Q1KQ2xQ19Q3XO1S3fO1Q1>O2Q1>Q2{n0100000020000O2Q17Q12Q18Q3fO1S3gQ1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q2~Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>n01124000P0000000000000000000000000000000000000000000000000000000000000000O2Q17Q12Q3gQ1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q30Q1>Q1>Q1>Q1>Q30Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>n01124000P0000000000000000000000000000000000000000000000000000000000000000O2O2O2S3hf0n0112500017012612712812912:12;12<S3iQ33O2O2Q34Q3in0100000020001Q16O3Q11Q1pQ10Q1pQ3hf3n0112500017012612712812912:12;12<Q3TO3O2en0112301020101pB2123Q1EQ11Q12Q1FQ10Q12Q1hQ10Q12Q1iQ2Ug01Ulg01WQQ1GQ10Q1LQ1JQ1KQ2JQ2KQ19Q2;O1S3jO1Q2OO2Q1>O2O1Q1JQ1KQ24Q1>O2S3kO1O2g01Y5Q1cQ2UQ2UQ1@f9O1Q2Yg01ZXS3lQ1@f9O1O1S3mQ2\Q2]Q3mO1Q1`Q3GQ1@f9O1O1Q2PQ3FQ1@f9O1O1O1O2S3nO2O2O2S3oQ2_Q3lQ3oO1S3pQ2\Q2aQ3pO1Q24O2O2O2S3qQ2XQ1:Q3qO1Q2\Q2cQ3jO1Q24O2O2O2S3rQ2fQ2gQ3jO1Q2hQ3jO1Q2iQ22Q1`Q2jQ22O1Q24O2Q24O3O3O2Q3rn0100000020101Q3nO2Q24O2S3sQ2vQ3lQ3sO1Q2\Q2\Q2\Q2wQ1:Q3sO1S3tO1Q1GQ12Q1KQ2xQ19Q3tO1S3uO1Q1>O2Q1>Q2{n0100000020000O2Q17Q12Q18Q3uO1S3vQ1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q2~Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>n01124000P0000000000000000000000000000000000000000000000000000000000000000O2Q17Q12Q3vQ1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q30Q1>Q1>Q1>Q1>Q30Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>n01124000P0000000000000000000000000000000000000000000000000000000000000000O2O2O2S3wQ1GQ12Q1LQ1IQ1LQ1KQ3nQ1>O2Q3kO2Q2:O2Q1KQ15Q3wO1S3xQ33O2O2Q34Q3xn0100000020001S3yO2Q3yO4S3zO3Q16O3Q11Q1pQ1PQ1qQ10Q12Q3zO3O1Q1Pf9O1O3O2S3{eQ3{eQ1EQ11Q12Q1FQ10Q12Q2AO3Q16O3Q11Q1pQ1PQ1qQ10Q12Q2AO3O1Q1Pf9O1O3O2S3|eQ3|eQ1LQ29Q20O2Q3>Q29O1O6Q1EQ11Q12Q1FQ10Q12Q1GQ1HQ1IQ20Q1LQ29Q1IQ20Q1JQ1uO1O2O2O2Q2@Q2An0100000020100S3}O3Q16O3Q11Q1pQ1PQ1qQ10Q12Q3}O3O1Q1Pf9O1O3O2eQ2Df0O6pB212=Q13f9O1f7O6Q27f0O6pB212=Q1~f4O6Q1wf0O6pB212=Q1EQ11Q12Q1FQ10Q12Q1GQ1HQ1IQ1JQ1uO1Q1ZO2Q1mQ1nn0100000020100S3~O3Q16O3Q11Q1pQ1PQ1qQ10Q12Q3~O3O1Q1Pf6O1O3O2eQ1tf0O6pB212=Q1Df1O6Q1<Q1=Q1:Q1@f5O1O1O1O1f0O6pB212=Q1EQ11Q12Q1FQ10Q12Q1GQ1HQ1IQ1JQ1KQ1BQ1>O2O1Q1LQ1LQ1JQ1KQ1MQ1@f4O1O1S40Q1OQ1PQ1@f4O1O1S41O1S42O2O1Q1SQ1TQ18Q19Q1AO1O1O1S43Q1TQ1XO1O2O2Q1IQ1SQ43Q1TQ1YO1O2Q1JQ1KQ13f5O1Q14O2O1O2O2O2Q1[Q1\Q1HQ1]Q1^f5O1Q1_f5O1Q1AQ41Q1`Q40Q42O2S44O5Q1bf6Q1cQ1@f5O1f0O2Q1`Q1MQ1@f5O1O1Q1OQ1PQ1@f5O1O1O1O2O3Q1hQ10Q12Q1iQ1jQ1@f4O1Q1kO2Q1lO2Q1lO4n10112000021012100Q1bf5Q1@f4O1Q44O3n0100000020100S45O3Q16O3Q11Q1pQ1PQ1qQ10Q12Q45O3O1Q1Pf4O1O3O2eQ1EQ11Q12Q1FQ10Q12g01\8f5f4O2S46O3Q16O3Q11Q1pQ1PQ1qQ10Q12Q46O3O1Q1Pf4O1O3O2ei2>2HwpB012>i2?5HmodepB012?i2@4HretpB012@i2A3HflpB012Ai2B2q'pB012Bi2C1cpB012Co").
Qed.

(** The absorber's half: a non-STREAM_END ret survives the leave — every
    exit path returns MEM/BUF or the state's own ret. *)
Lemma zr_leave_ret_ne : forall c q,
  q_ret q <> Z_STREAM_END ->
  snd (inf_leave c q) <> Z_STREAM_END.
Proof.
  intros c q Hne.
  unfold inf_leave. cbv zeta.
  match goal with |- context [if ?t then _ else _] => destruct t end.
  - destruct (uw (n_walloc c) (n_wfresh c) (q_st (q_restore q))
                 (q_ob (q_restore q))
                 (q_out (q_restore q) - o_left (q_ob (q_restore q))))
      as [st'|].
    + unfold inf_leave_tail. cbv zeta.
      lazy [qset_ret qset_out qset_in qset_z qset_st qcheck
            q_st q_z q_br q_ob q_in q_out q_ret fst snd].
      match goal with |- context [if ?t then Z_BUF_ERROR else _] =>
        destruct t end.
      * unfold Z_BUF_ERROR, Z_STREAM_END. lia.
      * match goal with |- context [if ?t then _ else _] => destruct t end;
          cbn [q_ret];
          replace (q_ret (q_restore q)) with (q_ret q) by reflexivity;
          exact Hne.
    + cbn [snd]. unfold Z_MEM_ERROR, Z_STREAM_END. lia.
  - unfold inf_leave_tail. cbv zeta.
    lazy [qset_ret qset_out qset_in qset_z qset_st qcheck
          q_st q_z q_br q_ob q_in q_out q_ret fst snd].
    match goal with |- context [if ?t then Z_BUF_ERROR else _] =>
      destruct t end.
    + unfold Z_BUF_ERROR, Z_STREAM_END. lia.
    + match goal with |- context [if ?t then _ else _] => destruct t end;
        cbn [q_ret];
        replace (q_ret (q_restore q)) with (q_ret q) by reflexivity;
        exact Hne.
Qed.

Print Assumptions zr_iterloop_compose.
Print Assumptions zr_loop_uniq.
Print Assumptions zr_br_bytes_at.
Print Assumptions zr_br_stream_at.
Print Assumptions zr_init_brwf.
Print Assumptions zr_leave_done_fin.
Print Assumptions zr_leave_ret_ne.

(* ==========================================================================
   4.  Entry discharges: reader alignment + input budget at
       the fresh reader (all three face assemblies enter at bits = 0).
   ========================================================================== *)

From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require W2Stream.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

(** Reader alignment is vacuous at [bits = 0] (empty byte range) — the
    entry discharge for all three face assemblies. *)
Lemma zr_haligned_bits0 : forall b,
  br_bits b = 0 -> W2Stream.br_haligned b.
Proof.
  intros b Hb.
  unfold W2Stream.br_haligned.
  intros j [H1 H2].
  exfalso.
  rewrite Hb in H2.
  change (0 / 8) with 0 in H2.
  lia.
Qed.

(** The compositional input budget at the fresh reader: [bits = 0]
    collapses it to the face's [zlen] premise. *)
Lemma zr_init_budget : forall enc,
  zlen enc <= 4294967290 ->
  br_have {| br_in := zlist enc; br_have := zlen enc; br_next := 0;
             br_hold := 0; br_bits := 0 |}
  + br_bits {| br_in := zlist enc; br_have := zlen enc; br_next := 0;
               br_hold := 0; br_bits := 0 |} / 8 <= 4294967290.
Proof.
  intros enc H.
  cbn [br_have br_bits].
  change (0 / 8) with 0.
  lia.
Qed.

Print Assumptions zr_haligned_bits0.
Print Assumptions zr_init_budget.
