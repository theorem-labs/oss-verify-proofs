(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState Inflate InflateSync ZApiInst ZSyncInst.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_ZSyncStep () := "I47Corelib4Init9Datatypes3nat00C47Corelib4Init9Datatypes7nat_indI99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<InflateState=inflate_state00I47Corelib4Init9Datatypes4list00I47Corelib7Numbers7BinNums1Z00I47Corelib4Init5Logic3and00I47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<InflateState7is_modeC47Corelib4Init9Datatypes3fstC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z;InflateSync:sync_drainC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<InflateState8is_wbitsC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<InflateState:is_reqbitsI47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z5ZProg3blkC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<InflateState=is_window_blkK47Corelib4Init5Logic3and01K47Corelib4Init9Datatypes4prod01K47Corelib4Init5Logic2eq01K47Corelib4Init9Datatypes3nat01C56Stdlib6ZArith6BinInt1Z3lebK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<InflateState7is_bitsI47Corelib4Init9Datatypes4bool00I47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<InflateState9iset_bitsC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<InflateState9iset_holdC56Stdlib6ZArith6BinInt1Z6shiftrC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<InflateState7is_holdC56Stdlib6ZArith6BinInt1Z3subC47Corelib4Init9Datatypes3appK47Corelib4Init9Datatypes4list02C56Stdlib6ZArith6BinInt1Z4landK47Corelib7Numbers7BinNums8positive01K47Corelib4Init9Datatypes4list01C47Corelib4Init5Logic8eq_ind_rK47Corelib4Init9Datatypes3nat02".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** the 1.4 sync with both free arms removed *)
Definition sync_pure (s : inflate_state) (zc : ZCall) : inflate_state * ZRet :=
  let z := zc_strm zc in
  let input := zc_input zc in
  if Z.eqb (zlength input) 0 && Z.ltb (is_bits s) 8 then (s, mkZRet 0 [] z Z_BUF_ERROR)
  else
    let s := sync_enter s in
    let '(got, len) := syncsearch (is_have s) input in
    let s := iset_have s got in
    let z := zs_set_total_in (wrap64 (zs_total_in z + len)) z in
    if negb (Z.eqb (is_have s) 4) then (s, mkZRet len [] z Z_DATA_ERROR)
    else
      let flags := is_flags s in
      let in_ := zs_total_in z in
      let out := zs_total_out z in
      let '(s, z, _) := inflateReset_tail ivar_ref (iset_wrap s (is_reqwrap s)) z in
      let z := zs_set_total_in in_ (zs_set_total_out out z) in
      let s := iset_flags s flags in
      let s := if Z.eqb flags (-1) then iset_wrap s 0 else iset_wrap s (Z.land (is_wrap s) (Z.lnot 4)) in
      (iset_mode s TYPE, mkZRet len [] z Z_OK).

Lemma sync_drain_keep : forall n s acc,
  is_mode (fst (sync_drain n s acc)) = is_mode s /\ is_wbits (fst (sync_drain n s acc)) = is_wbits s
  /\ is_reqbits (fst (sync_drain n s acc)) = is_reqbits s /\ is_window_blk (fst (sync_drain n s acc)) = is_window_blk s.
Proof.
  ltac2:(KReplay.run1 (kr_t_ZSyncStep ()) [] "p%1p%2p'2g0000S10g000OQ10g0010S11g002dS12g003DS13O1g003bS14g004=S15Q13g004WS16g006CS17Q11Q12Q13O1g006`S18f2f1f0O3O3S19O1Q16f1O1O3Q14Q15Q13g008NS1:Q19O1Q1:f1O1O3Q14Q15Q13g00:;S1;Q19O1Q1;f1O1O3Q15g00;jS1<g00<LS1=O1g00=mS1>Q19O1Q1>f1O1O3O2O2O2i203accpB1120i211spB1121S1?i221npB0122Q11Q12Q13O1g00?_S1@Q15Q13Q16Q17Q11Q12Q13O1g00@:S1AQ11Q12Q13O1f1f0O4O3S1BO1Q16f1O1O3Q14Q15Q13Q1:Q1BO1Q1:f1O1O3S1CQ14Q15Q13Q1;Q1BO1Q1;f1O1O3S1DQ15Q1<Q1=O1Q1>Q1BO1Q1>f1O1O3S1EO2S1FO2g00@ZS1GQ13Q16f1O1O2Q1@Q1CQ1FQ1GQ13Q1:f1O1O2Q1@Q1DQ1EQ1GQ13Q1;f1O1O2Q1GQ1<Q1=O1Q1>f1O1O2O4O4O4Q14Q15Q13Q16Q17Q11Q12Q13O1Q18g00A4f1f0O3O3S1HO1Q16f1O1O3Q14Q15Q13Q1:Q1HO1Q1:f1O1O3Q14Q15Q13Q1;Q1HO1Q1;f1O1O3Q15Q1<Q1=O1Q1>Q1HO1Q1>f1O1O3O2O2O2epB0120pB0121Q10Q1?Q11Q12Q13O1g00ASg00B0S1Ig00BNS1JQ1JQ1Jg00C3S1KO1O1O1O1S1Lg00CXS1Mf1O1O2g00EDS1NQ1NQ14Q15Q13Q16Q17Q11Q12Q13O1Q1Ng00EdQ11Q12Q13O1O2f0Q18f5g00FDS1Og00H2S1Pf3g00I`S1Qg00J@S1Rf3O1Q1LO2O2S1Sg00KlS1TQ1MQ1SO1Q1LO2O2S1Ug00LIS1VQ13f2g00LfS1WQ13g00MFS1XQ1Rf3O1Q1Ig00MdS1YQ1YQ1YQ1YQ1YQ1YQ1YQ1KO1O1O1O1O1O1O1O1S1ZO2g00NIS1[Q13O1O3O3O3S1\Q1AQ11Q12Q13O1f3f2O4n0100000020100O3S1]O1Q16f3O1O3Q14Q15Q13Q1:Q1]O1Q1:f3O1O3Q14Q15Q13Q1;Q1]O1Q1;f3O1O3Q15Q1<Q1=O1Q1>Q1]O1Q1>f3O1O3O2O2O2f0f3Q1OQ1Pf2Q1QQ1Rf2O1Q1LO2O2S1^Q1TQ1MQ1^O1Q1LO2O2S1_Q1VQ13f1Q1WQ13Q1XQ1Rf2O1Q1ZO2Q1[Q13O1O3O3S1`O2Q14Q15Q13Q16Q17Q11Q12Q13O1Q18f4Q1_Q1`O3O3S1aO1Q16Q1_O1O3Q14Q15Q13Q1:Q1aO1Q1:Q1_O1O3Q14Q15Q13Q1;Q1aO1Q1;Q1_O1O3Q15Q1<Q1=O1Q1>Q1aO1Q1>Q1_O1O3O2O2O2Q14Q15Q13Q16Q17Q11Q12Q13O1Q1\O3S1bO1Q16Q1UO1O3Q14Q15Q13Q1:Q1bO1Q1:Q1UO1O3Q14Q15Q13Q1;Q1bO1Q1;Q1UO1O3Q15Q1<Q1=O1Q1>Q1bO1Q1>Q1UO1O3O2O2Q14Q15Q13Q16Q17Q11Q12Q13O1Q18f6Q1OQ1Pf4Q1QQ1Rf4O1Q1LO2O2S1cQ1TQ1MQ1cO1Q1LO2O2Q1VQ13f3Q1WQ13Q1XQ1Rf4O1Q1ZO2Q1[Q13O1O3O3O3O3S1dO1Q16f4O1O3Q14Q15Q13Q1:Q1dO1Q1:f4O1O3Q14Q15Q13Q1;Q1dO1Q1;f4O1O3Q15Q1<Q1=O1Q1>Q1dO1Q1>f4O1O3O2O2O2f0Q15Q13Q16Q17Q11Q12Q13O1Q18f7Q1OQ1Pf5Q1QQ1Rf5O1Q1LO2O2S1eQ1TQ1MQ1eO1Q1LO2O2S1fQ1VQ13f4Q1WQ13Q1XQ1Rf5O1Q1ZO2Q1[Q13O1O3O3O3O3O1Q16Q1fO1O3Q14Q15Q13Q1:Q17Q11Q12Q13O1Q18f8Q1OQ1Pf6Q1QQ1Rf6O1Q1LO2O2S1gQ1TQ1MQ1gO1Q1LO2O2S1hQ1VQ13f5Q1WQ13Q1XQ1Rf6O1Q1ZO2Q1[Q13O1O3O3O3O3S1iO1Q1:Q1hO1O3Q14Q15Q13Q1;Q1iO1Q1;Q1hO1O3Q15Q1<Q1=O1Q1>Q1iO1Q1>Q1hO1O3O2O2Q14Q15Q13Q1:Q17Q11Q12Q13O1Q18f9Q1OQ1Pf7Q1QQ1Rf7O1Q1LO2O2S1jQ1TQ1MQ1jO1Q1LO2O2S1kQ1VQ13f6Q1WQ13Q1XQ1Rf7O1Q1ZO2Q1[Q13O1O3O3O3O3S1lO1Q1:Q1kO1O3Q14Q15Q13Q1;Q1lO1Q1;Q1kO1O3Q15Q1<Q1=O1Q1>Q1lO1Q1>Q1kO1O3O2Q14Q15Q13Q16Q17Q11Q12Q13O1Q18f:Q1OQ1Pf8Q1QQ1Rf8O1Q1LO2O2S1mQ1TQ1MQ1mO1Q1LO2O2Q1VQ13f7Q1WQ13Q1XQ1Rf8O1Q1ZO2Q1[Q13O1O3O3O3O3S1nO1Q16f8O1O3Q14Q15Q13Q1:Q1nO1Q1:f8O1O3Q14Q15Q13Q1;Q1nO1Q1;f8O1O3Q15Q1<Q1=O1Q1>Q1nO1Q1>f8O1O3O2O2O2f0Q15Q13Q1:Q17Q11Q12Q13O1Q18f;Q1OQ1Pf9Q1QQ1Rf9O1Q1LO2O2S1oQ1TQ1MQ1oO1Q1LO2O2S1pQ1VQ13f8Q1WQ13Q1XQ1Rf9O1Q1ZO2Q1[Q13O1O3O3O3O3O1Q1:Q1pO1O3Q14Q15Q13Q1;Q17Q11Q12Q13O1Q18f<Q1OQ1Pf:Q1QQ1Rf:O1Q1LO2O2S1qQ1TQ1MQ1qO1Q1LO2O2S1rQ1VQ13f9Q1WQ13Q1XQ1Rf:O1Q1ZO2Q1[Q13O1O3O3O3O3S1sO1Q1;Q1rO1O3Q15Q1<Q1=O1Q1>Q1sO1Q1>Q1rO1O3O2Q14Q15Q13Q1;Q17Q11Q12Q13O1Q18f=Q1OQ1Pf;Q1QQ1Rf;O1Q1LO2O2S1tQ1TQ1MQ1tO1Q1LO2O2S1uQ1VQ13f:Q1WQ13Q1XQ1Rf;O1Q1ZO2Q1[Q13O1O3O3O3O3S1vO1Q1;Q1uO1O3Q15Q1<Q1=O1Q1>Q1vO1Q1>Q1uO1O3Q14Q15Q13Q16Q17Q11Q12Q13O1Q18f>Q1OQ1Pf<Q1QQ1Rf<O1Q1LO2O2S1wQ1TQ1MQ1wO1Q1LO2O2Q1VQ13f;Q1WQ13Q1XQ1Rf<O1Q1ZO2Q1[Q13O1O3O3O3O3S1xO1Q16f<O1O3Q14Q15Q13Q1:Q1xO1Q1:f<O1O3Q14Q15Q13Q1;Q1xO1Q1;f<O1O3Q15Q1<Q1=O1Q1>Q1xO1Q1>f<O1O3O2O2O2f0Q15Q13Q1;Q17Q11Q12Q13O1Q18f?Q1OQ1Pf=Q1QQ1Rf=O1Q1LO2O2S1yQ1TQ1MQ1yO1Q1LO2O2S1zQ1VQ13f<Q1WQ13Q1XQ1Rf=O1Q1ZO2Q1[Q13O1O3O3O3O3O1Q1;Q1zO1O3Q15Q1<Q1=O1Q1>Q17Q11Q12Q13O1Q18f@Q1OQ1Pf>Q1QQ1Rf>O1Q1LO2O2S1{Q1TQ1MQ1{O1Q1LO2O2S1|Q1VQ13f=Q1WQ13Q1XQ1Rf>O1Q1ZO2Q1[Q13O1O3O3O3O3O1Q1>Q1|O1O3g00NiS1}Q13Q16Q1OQ1Pf?Q1QQ1Rf?O1Q1LO2O2S1~Q1TQ1MQ1~O1Q1LO2O2S20O1S21Q13Q14Q15Q13f0Q16f@O1O3Q14Q15Q13Q1:Q17Q11Q12Q13O1Q18fBQ1OQ1Pf@Q1QQ1Rf@O1Q1LO2O2S22Q1TQ1MQ22O1Q1LO2O2S23Q1VQ13f?Q1WQ13Q1XQ1Rf@O1Q1ZO2Q1[Q13O1O3O3O3O3S24O1Q1:f@O1O3Q14Q15Q13Q1;Q24O1Q1;f@O1O3Q15Q1<Q1=O1Q1>Q24O1Q1>f@O1O3S25O2S26O2O2i231zpB0123Q1}Q13Q1:Q20O1S27Q13Q14Q15Q13Q16Q23O1Q16f@O1O3S28Q14Q15Q13f0Q1:f@O1O3Q26O2O2pB0123Q1}Q13Q1;Q20O1S29Q13Q14Q28Q14Q15Q13Q1:Q23O1Q1:f@O1O3S2:Q14Q15Q13f0Q1;f@O1O3Q25O2O2O2pB0123Q1}Q1<Q1=O1Q1>Q20O1S2;Q1<Q1=O1Q14Q28Q14Q2:Q14Q15Q13Q1;Q23O1Q1;f@O1O3Q15Q1<Q1=O1f0Q1>f@O1O3O2O2O2i241opB0124Q1@Q15Q13Q21Q16f?O1O3Q14Q15Q13Q27Q1:f?O1O3S2<Q14Q15Q13Q29Q1;f?O1O3S2=Q15Q1<Q1=O1Q2;Q1>f?O1O3S2>O2S2?O2Q1GQ13Q16f?O1O2Q1@Q2<Q2?Q1GQ13Q1:f?O1O2Q1@Q2=Q2>Q1GQ13Q1;f?O1O2Q1GQ1<Q1=O1Q1>f?O1O2O4O4O4Q1>Q17Q11Q12Q13O1Q18fAQ20Q1VQ13f>Q1WQ13Q1XQ1Rf?O1Q1ZO2Q1[Q13O1O3O3O3O3S2@O1f0O6Q1;Q2@O1f1O6Q1:Q2@O1f5O6Q16Q2@O1f9O6i251DpB0125i261CpB0126f1f0O2n2111000010121000000i271HpB0127i281BpB0128f1f0O2n2111000010121000000pB0127i291ApB0129f1f0O2n2111000010121000000i2:1apB212:Q1@Q15Q13Q16Q17Q11Q12Q13O1Q1AQ11Q12Q13O1f2f1O4O3S2AO1Q16f2O1O3Q14Q15Q13Q1:Q2AO1Q1:f2O1O3S2BQ14Q15Q13Q1;Q2AO1Q1;f2O1O3S2CQ15Q1<Q1=O1Q1>Q2AO1Q1>f2O1O3S2DO2S2EO2Q1GQ13Q16f2O1O2Q1@Q2BQ2EQ1GQ13Q1:f2O1O2Q1@Q2CQ2DQ1GQ13Q1;f2O1O2Q1GQ1<Q1=O1Q1>f2O1O2O4O4O4i2;1bn0112;01020101pB212;Q14Q15Q13Q16Q17Q11Q12Q13O1Q18g00OGf3O1f1f0O3O3S2FO1Q16f1O1O3Q14Q15Q13Q1:Q2FO1Q1:f1O1O3Q14Q15Q13Q1;Q2FO1Q1;f1O1O3Q15Q1<Q1=O1Q1>Q2FO1Q1>f1O1O3O2O2O2epB0120pB0121i2<2IHpB012<pB0122f0O4pB0122o").
Qed.

Lemma sync_enter_keep : forall s,
  (is_mode (sync_enter s) = SYNC \/ is_mode (sync_enter s) = is_mode s)
  /\ is_wbits (sync_enter s) = is_wbits s /\ is_reqbits (sync_enter s) = is_reqbits s
  /\ is_window_blk (sync_enter s) = is_window_blk s.
Proof.
  intros s. unfold sync_enter. destruct (negb (is_mode s =? SYNC)); [|repeat split; [right|..]; reflexivity].
  cbv zeta.
  match goal with |- context [sync_drain ?n ?s1 ?a] =>
    pose proof (sync_drain_keep n s1 a) as K; destruct (sync_drain n s1 a) as [s2 buf] end.
  cbn [fst] in K. destruct K as (KM & KW & KR & KB).
  destruct (syncsearch (is_have (iset_have s2 0)) buf) as [got nx].
  cbn [is_mode is_wbits is_reqbits is_window_blk iset_have iset_bits iset_hold iset_mode] in *.
  rewrite KM, KW, KR, KB. repeat split; [left|..]; reflexivity.
Qed.

Lemma inflateSync_p_pure : forall s zc, inflateStateCheck s = false -> is_wbits s = is_reqbits s -> is_wbits s <> 0 ->
  inflateSync_p s zc = sync_pure s zc.
Proof.
  intros s zc Hc Hw H0. unfold inflateSync_p, inflateSync_m, sync_pure. rewrite Hc.
  destruct (Z.eqb (zlength (zc_input zc)) 0 && Z.ltb (is_bits s) 8); [reflexivity|].
  destruct (sync_enter_keep s) as (KM & KW & KR & KB).
  set (s1 := sync_enter s) in *. clearbody s1.
  destruct (syncsearch (is_have s1) (zc_input zc)) as [got len].
  destruct (negb (is_have (iset_have s1 got) =? 4)); [reflexivity|].
  assert (C1 : inflateStateCheck (iset_have s1 got) = false).
  { unfold inflateStateCheck in *. cbn [is_mode iset_have]. destruct KM as [KM|KM]; rewrite KM; [reflexivity| exact Hc]. }
  unfold inflateReset. rewrite C1.
  assert (EW : (is_wbits (iset_have s1 got) =? is_reqbits (iset_have s1 got)) = true).
  { cbn [is_wbits is_reqbits iset_have]. rewrite KW, KR, Hw. apply Z.eqb_refl. }
  abstract (rewrite EW; cbn [negb]; unfold sbind, sret; cbn [mbind fst snd];
  destruct (inflateReset_tail ivar_ref (iset_wrap (iset_have s1 got) (is_reqwrap (iset_have s1 got)))
              (zs_set_total_in (wrap64 (zs_total_in (zc_strm zc) + len)) (zc_strm zc))) as [[s3 z3] rc3] eqn:ET;
  unfold inflateReset_tail, inflateResetKeep in ET;
  set (sw := iset_wrap (iset_have s1 got) (is_reqwrap (iset_have s1 got))) in ET;
  assert (C2 : inflateStateCheck sw = false) by exact C1; rewrite C2 in ET;
  assert (C3 : inflateStateCheck (iset_wnext (iset_whave (iset_wsize sw 0) 0) 0) = false) by exact C1; rewrite C3 in ET;
  injection ET; intros E3 E2 E1; subst s3 z3 rc3; unfold sw in *; clear sw C2 C3;
  unfold auxp in *; destruct (iv_aux ivar_ref); destruct (is_flags (iset_have s1 got) =? -1);
    cbn [is_wbits iset_wrap iset_flags iset_mode iset_have iset_last iset_havedict iset_head iset_hold iset_bits
         iset_next iset_distcode iset_lencode iset_total iset_wnext iset_whave iset_wsize iset_dmax iset_sane iset_back];
    rewrite KW; (destruct (is_wbits s =? 0) eqn:E0; [apply Z.eqb_eq in E0; contradiction|]);
    unfold sret; cbn [mbind fst snd]; reflexivity).
Qed.

