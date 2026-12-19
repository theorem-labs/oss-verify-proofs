(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefDeflFast6.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 3 of its 347 lines of code are new or changed and 202 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)




From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FlushBlockModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreesTab.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateLz.
Require OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefFlushBlk13.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflFastM.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflFast1.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflFast2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefDeflFast6 () := "I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=deflate_state00I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z3ltbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<ds_lookaheadC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=MIN_LOOKAHEADI47Corelib4Init9Datatypes4bool00I47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes4prod00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z:DeflateBlk8loop_out00I47Corelib4Init9Datatypes6option00C47Corelib4Init9Datatypes4andbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9DeflateLz;fill_windowC56Stdlib6ZArith6BinInt1Z3eqbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface:Z_NO_FLUSHK47Corelib4Init9Datatypes4prod01K47Corelib4Init9Datatypes6option01K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z:DeflateBlk8loop_out03K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9DeflateLz;block_state01K47Corelib7Numbers7BinNums1Z01K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z:DeflateBlk8loop_out02K47Corelib4Init9Datatypes6option02C56Stdlib6ZArith6BinInt1Z3lebC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9MIN_MATCHC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9DeflateLz=insert_stringC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_strstartC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState3NILC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState?ds_match_lengthC47Corelib4Init9Datatypes4negbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface6wrap32C56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_w_sizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9DeflateLz=longest_matchC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState@set_match_lengthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z5Trees=tr_tally_distC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_match_startC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=set_lookaheadC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateStateAds_max_lazy_matchC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<set_strstartC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z:DeflateBlkCdeflate_fast_insertC56Stdlib6ZArith6BinInt1Z6to_natK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive03C56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9set_ins_hC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_getC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_windowC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9DeflateLz;update_hashC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8ds_ins_hC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z5Trees<tr_tally_litI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9DeflateLz;block_state00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z:DeflateBlk;flush_blockK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z:DeflateBlk8loop_out01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<RefDeflFast67st_hashC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<RefDeflFast68st_tallyC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<RefDeflFast68st_matchC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<RefDeflFast69st_bflushK47Corelib4Init5Logic2eq01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z:DeflateBlkAdeflate_fast_bodyC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<RefDeflFast67st_body".
Module RefDeflFast2 := OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflFast2.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflFast2.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflFast3.
Module RefDeflFast3 := OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflFast3.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflFast3.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.





Definition st_fill (s : deflate_state) (flush : Z) : deflate_state * option loop_out :=
  if Z.ltb (ds_lookahead s) MIN_LOOKAHEAD then
    let s := fill_window s in
    if Z.ltb (ds_lookahead s) MIN_LOOKAHEAD && Z.eqb flush Z_NO_FLUSH then (s, Some (LRet need_more))
    else if Z.eqb (ds_lookahead s) 0 then (s, Some LBreak)
    else (s, None)
  else (s, None).

Definition st_hash (s : deflate_state) : deflate_state * Z :=
  if Z.leb MIN_MATCH (ds_lookahead s) then insert_string s (ds_strstart s) else (s, NIL).

Definition lm_cond (s : deflate_state) (hash_head : Z) : bool :=
  negb (Z.eqb hash_head NIL) && Z.leb (wrap32 (ds_strstart s - hash_head)) (ds_w_size s - MIN_LOOKAHEAD).

Definition st_match (s : deflate_state) (hash_head : Z) : deflate_state :=
  if lm_cond s hash_head then let '(s, ml) := longest_match s hash_head in set_match_length s ml else s.

Definition ins_cond (s : deflate_state) : bool :=
  Z.leb (ds_match_length s) (ds_max_lazy_match s) && Z.leb MIN_MATCH (ds_lookahead s).


Definition st_noins (s : deflate_state) : deflate_state :=
  let s := set_strstart s (ds_strstart s + ds_match_length s) in
  let s := set_match_length s 0 in
  let s := set_ins_h s (arr_get (ds_window s) (ds_strstart s)) in
  set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (ds_strstart s + 1))).


Definition st_ins (s : deflate_state) : deflate_state :=
  let s := set_match_length s (ds_match_length s - 1) in
  let s := deflate_fast_insert (Z.to_nat (ds_match_length s)) s in
  set_strstart s (ds_strstart s + 1).

Definition st_dist (s : deflate_state) : deflate_state * bool :=
  let '(s, bflush) := tr_tally_dist s (wrap32 (ds_strstart s - ds_match_start s)) (ds_match_length s - MIN_MATCH) in
  let s := set_lookahead s (ds_lookahead s - ds_match_length s) in
  let s := if ins_cond s then st_ins s else st_noins s in
  (s, bflush).

Definition st_lit (s : deflate_state) : deflate_state * bool :=
  let '(s, bflush) := tr_tally_lit s (arr_get (ds_window s) (ds_strstart s)) in
  let s := set_lookahead s (ds_lookahead s - 1) in
  let s := set_strstart s (ds_strstart s + 1) in
  (s, bflush).

Definition st_tally (s : deflate_state) : deflate_state * bool :=
  if Z.leb MIN_MATCH (ds_match_length s) then st_dist s else st_lit s.

Definition st_bflush (s : deflate_state) (bflush : bool) : deflate_state * loop_out :=
  if bflush then
    let '(s, r) := flush_block s 0 in
    match r with Some bs => (s, LRet bs) | None => (s, LCont) end
  else (s, LCont).

Definition st_body (s : deflate_state) (flush : Z) : deflate_state * loop_out :=
  let '(s1, early) := st_fill s flush in
  match early with
  | Some o => (s1, o)
  | None =>
      let '(s2, hh) := st_hash s1 in
      let s3 := st_match s2 hh in
      let '(s7, bflush) := st_tally s3 in
      st_bflush s7 bflush
  end.

Lemma deflate_fast_body_eq : forall s flush, deflate_fast_body s flush = st_body s flush.
Proof.
  ltac2:(KReplay.run1 (kr_t_RefDeflFast6 ()) [] "p%1p%2p'2g0000S10g001TS11g0022S12g002OS13f1O1g0040S14O2g005RS15Q15g0062S16g006LS17Q10g006lS18O2S19Q17Q10g008IS1:Q18O1Q19Q15Q17Q10Q1:Q18O1O2S1;f0Q15Q1;g008kS1<Q12Q13g009IS1=f3O1O1S1>Q14O2g00:fS1?f2g00;CS1@O2O2g00<\S1AQ10Q1:Q18O1Q1=f3O1g00=<S1BQ18g00=^S1Cg00?;S1DO1O2S1EO4Q15Q1;Q1?Q1>g00@ZS1FO2S1GQ1AQ10Q1:Q18O1Q1=f3O1Q1BQ18g00A8S1HO2S1IO4Q1AQ10Q1:Q18O1Q1=f3O1g00BUS1JQ18O1O4n0100000020000n0100000020000Q1AQ10Q1:Q18O1f3Q1JQ18O1O4n0100000020100S1KQ1:Q18Q19f0Q1AQ10Q18f2f0O4S1LQ17Q10Q11Q19Q15Q17Q10Q11O2S1Mg00C7S1Ng00CTS1OQ13f1O1O2g00E2S1Pf1g00FQS1Qf1O1O2Q1AQ10Q11f1g00H1S1RO4n0100000020000Q17Q10Q15Q19Q15Q17Q10Q15O2S1SQ1NQ1Og00IIS1TQ15Q10Q1<g00JmS1UQ1?f0Q1RO2O1Q1Ng00KKS1Vg00L`S1WQ1Qf1O1f0O2O1Q1Wg00M=S1Xf1O1Q14O2O2O2S1YQ17Q10Q11Q10g00N[S1Zf1f0O2g00P:S1[f1f0O2S1\i201xi211si222mln2001120000120121122f1n0100000020000S1]O1S1^O2Q17Q10Q15Q1Sg00Q_S1_Q1]Q1VQ1WQ1QQ1]O1S1`g00S:S1aQ1]O1O2O1Q1WQ1^Q1OO2O3Q1AQ10Q15Q15Q10Q1<Q1NQ1Tg00T]S1bf1Q1WQ13f1O1Q1Tf1O1O2O2S1cO1S1dg00V?Q1cO1O2Q1NQ1OQ13Q1cO1O2O2g00WeS1eg00YFg00ZlQ1TQ1[Q1cQ1WQ1dg00[LS1fg00[jS1gO1O2O2S1hO1O1Q1hO2S1ig00\OS1jQ1QQ1iO1Q1fQ1gO1O2O2g00\lS1kQ1kQ1[Q1eQ1cQ1jQ1QQ1cO1Q1dO2O2Q1FO2S1lg00^JS1mQ11g00_`S1nQ1lO1Q1QQ1lO1O3O2S1og00a>Q1og00b[Q1oO1Q1mQ11Q1nQ1oO1Q1jQ1QQ1oO1Q1fQ1gO1O2O3O3O2n0100000020101S1pf0O4S1qi236bflushn2001120000121121123Q17Q10Q15Q1Sg00d8S1rQ1]Q1mQ11Q1nQ1]O1Q1`O3O2Q1AQ10Q15Q1eQ1bf1Q1WQ13f1O1Q1fQ1gO1O2O2S1sQ1jQ1QQ1sO1Q1fQ1gO1O2O2S1tf0O4S1un2001120000120121123n0100000020101Q15Q19f0Q17Q10Q1:g00eRS1vO1Q19g00g1S1wf1Q1FO2Q1:Q1vQ19f0Q1AQ10Q18f2Q1Cf0O1O4Q1AQ10Q18f1g00hOS1xO4S1yi241ri252bsn10112400021012500S1zn2001120000120121124Q1yn0112300020000S1{n2001120000120121123S1|i269hash_headn2001120000121121126i275earlyi281on10112700021012801S1}n2001120000121121127Q17Q10Q1:Q18O1Q19Q1KQ1:Q18Q19f0Q1LQ17Q10Q11Q19g00ilS1~f1O1Q17Q10Q15Q19g00kHS20g00leS21f1f0O2O1g00nBf1f0O2S22i292s7n2001120000120129123S23i2:2s2i2;2hhn200112000012012:12;n10112700021012800S24i2<2s1n200112000012012<127O3f0Q1<Q12Q13Q1=f2O1O1Q14O2Q1?f1Q1@O2O2Q15Q15Q16Q19Q17Q10Q1:Q18O1Q19Q15Q1;f0Q1AQ10Q1:Q18O1Q1=f4O1Q1EO4Q15Q1;Q1?Q13Q1=f4O1O1S25Q1FO2Q1AQ10Q1:Q18O1Q1=f4O1Q1IO4Q1AQ10Q1:Q18O1Q1=f4O1Q1JQ18O1O4n0100000020000n0100000020000S26Q1}n2001120000121121127Q17Q10Q1:Q18O1Q19Q26Q24n200112000012012<127O3f0g00o`S27Q19Q1AQ10Q18Q1=f3O1Q1CQ1DO1O4O2Q1GQ15Q15Q16Q19Q17Q10Q1:Q18O1Q19Q15Q1;f0Q1AQ10Q1:Q18O1Q1=f5O1Q1IO4Q1AQ10Q1:Q18O1Q1=f5O1Q1JQ18O1O4n0100000020000S28Q1}n2001120000121121127Q17Q10Q1:Q18O1Q19Q28Q24n200112000012012<127O3f0Q27Q19Q1AQ10Q18Q1=f4O1Q1HO4O2Q1NQ1OQ25O2S29Q15Q15Q16Q19Q17Q10Q11Q19Q15Q1Mf0Q1PQ1=f6O1Q1QQ1=f6O1O1S2:O2Q1AQ10Q11Q1=f6O1Q1RO4n0100000020000S2;Q1|n2001120000121121126Q17Q10Q11Q19Q2;Q23n200112000012012:12;O3f0Q1PQ1=f5O1Q1QQ1=f5O1O1S2<O2Q1MQ17Q10Q11Q16Q19Q17Q10Q11Q19f0Q1|n2001120000121121126Q17Q10Q11Q19f0Q23n200112000012012:12;O3f0Q10Q11Q1YQ15Q15Q16Q19Q17Q10Q15Q19Q15Q1SQ1NQ1OQ1TQ15Q10f0Q17Q10Q11Q10Q1Zf3f2O2Q1\n2001120000120121122f3n0100000020000S2=O1S2>O2Q17Q10Q15Q1SQ1_Q2=Q1VQ1WQ1QQ2=O1S2?Q1aQ2=O1O2O1Q1WQ2>Q1OO2O3Q1qn2001120000121121123Q17Q10Q15Q1SQ1rQ2=Q1mQ11Q1nQ2=O1Q2?O3O2Q1un2001120000120121123n0100000020101Q1{n2001120000120121123Q17Q10Q15Q19Q20Q2=O1Q22n2001120000120129123O3f0Q1Zf2f1O2Q1MQ17Q10Q11Q16Q19Q17Q10Q15Q19Q15Q1SQ1NQ1OQ1TQ17Q10Q11Q10f0Q1\n2001120000120121122S2@O1S2AO2Q17Q10Q15Q1SQ1_Q2@Q1VQ1WQ1QQ2@O1S2BQ1aQ2@O1O2O1Q1WQ2AQ1OO2O3Q1qn2001120000121121123Q17Q10Q15Q1SQ1rQ2@Q1mQ11Q1nQ2@O1Q2BO3O2Q1un2001120000120121123n0100000020101Q1{n2001120000120121123Q17Q10Q15Q19Q20Q2@O1Q22n2001120000120129123O3f0Q10Q11Q1NQ1OQ1TQ1\O1S2CO2S2DQ15Q15Q16Q19Q17Q10Q15Q19Q15Q1Sf0Q17Q10Q15Q1SQ1_Q1[f3f2O2S2EQ1VQ1WQ1QQ2EO1S2FQ1aQ2EO1O2O1Q1WQ1TQ2EO1Q1OO2O3Q1qn2001120000121121123Q17Q10Q15Q1SQ1rQ2EQ1mQ11Q1nQ2EO1Q2FO3O2Q1un2001120000120121123n0100000020101S2GQ1{n2001120000120121123Q17Q10Q15Q19Q2GQ1{n2001120000120129123O3f0Q1_Q1[f2f1O2S2HQ1VQ1WQ1QQ2HO1S2IQ1aQ2HO1O2O1Q1WQ1TQ2HO1Q1OO2O3Q1SQ17Q10Q15Q16Q19Q17Q10Q15Q19Q17Q10Q15Q1Sf0Q1qn2001120000121121123S2JQ1{n2001120000120121123Q17Q10Q15Q19Q2JQ1{n2001120000120129123O3f0Q10Q15Q27Q19Q15Q19f0Q17Q10Q1:Q1vO1Q19Q1wQ1pQ1FO2Q1zn2001120000120121124Q1AQ10Q18Q1pQ1xO4n0112300020101O2i2=1bpB012=i2>2s4pB012>f1f0O2i2?1pi2@1dn200112?01012112@12=S2KpB212?Q1rQ2HQ1mQ11Q1nQ2HO1Q2IO3O2Q1SQ17Q10Q15Q16Q19Q17Q10Q15Q19Q17Q10Q15Q1Sf0Q1un2001120000120121123S2LQ1{n2001120000120121123Q17Q10Q15Q19Q2LQ1{n2001120000120129123O3f0Q10Q15Q27Q19Q15Q19f0Q17Q10Q1:Q1vO1Q19Q1wQ1tQ1FO2Q1zn2001120000120121124Q1AQ10Q18Q1tQ1xO4n0112300020100O2pB012=pB012>f1f0O2n200112?01012112@12=S2MpB212?n0112=01020101pB212=Q16Q19Q17Q10Q15Q19Q15Q1SQ2DQ17Q10Q15Q1SQ1_Q1\Q1VQ1WQ1QQ1\O1S2NQ1aQ1\O1O2O1Q1WQ2CQ1OO2O3Q1qn2001120000121121123Q17Q10Q15Q1SQ1rQ1\Q1mQ11Q1nQ1\O1Q2NO3O2Q1un2001120000120121123n0100000020101Q1{n2001120000120121123Q17Q10Q15Q19Q20Q1\O1Q22n2001120000120129123O3epB0122i2A2s3pB012Af1f0O2i2B1zn200112?01012112@12BpB212?Q1NQ1OQ1Tf2O1O2S2OQ15Q15Q16Q19Q17Q10Q15Q19Q15Q1Sf0Q17Q10Q15Q1SQ1_f4Q1VQ1WQ1Qf4O1Q1af4O1O2O1Q1WQ1Tf4O1Q1OO2O3S2PQ1qn2001120000121121123Q17Q10Q15Q1SQ1rf4Q1mQ11Q1nf4O1Q1Qf4O1O3O2S2QQ1un2001120000120121123n0100000020100S2RQ1{n2001120000120121123Q17Q10Q15Q19Q2RQ1{n2001120000120129123O3f0Q1_f3Q1VQ1WQ1Qf3O1Q1af3O1O2O1Q1WQ1Tf3O1Q1OO2O3S2SQ1SQ2KpB212?Q1rf3Q1mQ11Q1nf3O1Q1Qf3O1O3O2S2TQ1SQ2MpB212?n0112=01020101pB212=Q16Q19Q17Q10Q15Q19Q15Q1SQ2OQ17Q10Q15Q1SQ1_f2Q1VQ1WQ1Qf2O1Q1af2O1O2O1Q1WQ1Tf2O1Q1OO2O3Q1qn2001120000121121123Q17Q10Q15Q1SQ1rf2Q1mQ11Q1nf2O1Q1Qf2O1O3O2Q1un2001120000120121123n0100000020100Q1{n2001120000120121123Q17Q10Q15Q19Q20f2O1Q22n2001120000120129123O3en0112=01020101pB212=Q16Q19Q1|Q23O3epB012;pB012:f1f0O2n200112?01012112@12BS2UpB212?Q1NQ1OQ1TQ1=f5O1O1S2VO2S2WQ15Q15Q16Q19Q17Q10Q15Q19Q15Q1Sf0Q17Q10Q15Q1SQ1_Q1=f7O1Q1VQ1WQ1QQ1=f7O1O1S2XQ1aQ1=f7O1O1O2O1Q1WQ1TQ1=f7O1O1Q1OO2O3Q1qn2001120000121121123Q17Q10Q15Q1SQ1rQ1=f7O1Q1mQ11Q1nQ1=f7O1O1Q2XO3O2Q1un2001120000120121123n0100000020100S2YQ1{n2001120000120121123Q17Q10Q15Q19Q2YQ1{n2001120000120129123O3f0Q1_Q1=f6O1Q1VQ1WQ2:Q1aQ1=f6O1O1O2O1Q1WQ1TQ1=f6O1O1Q1OO2O3Q1SQ2KpB212?Q1rQ1=f6O1Q1mQ11Q1nQ1=f6O1O1Q2:O3O2Q1SQ2MpB212?n0112=01020101pB212=Q16Q19Q17Q10Q15Q19Q15Q1SQ2WQ17Q10Q15Q1SQ1_Q1=f5O1Q1VQ1WQ2<Q1aQ1=f5O1O1O2O1Q1WQ2VQ1OO2O3Q1qn2001120000121121123Q17Q10Q15Q1SQ1rQ1=f5O1Q1mQ11Q1nQ1=f5O1O1Q2<O3O2Q1un2001120000120121123n0100000020100Q1{n2001120000120121123Q17Q10Q15Q19Q20Q1=f5O1O1Q22n2001120000120129123O3eQ16Q19Q17Q10Q15Q19Q15Q1SQ1NQ1OQ1TQ15Q10Q1<Q1UQ1?Q1RQ1RO2O1S2ZQ1NQ1VQ1WQ2<Q1RO2O1Q1WQ1XQ1=f5O1O1Q14O2O2O2Q17Q10Q11Q10Q1ZQ1=f5O1Q1RO2Q1\n2001120000120121122Q1=f5O1n0100000020000S2[O1S2\O2Q17Q10Q15Q1SQ1_Q2[Q1VQ1WQ1QQ2[O1S2]Q1aQ2[O1O2O1Q1WQ2\Q1OO2O3Q1qn2001120000121121123Q17Q10Q15Q1SQ1rQ2[Q1mQ11Q1nQ2[O1Q2]O3O2Q1un2001120000120121123n0100000020101Q1{n2001120000120121123S2^Q17Q10Q15Q19Q20Q2[O1Q22n2001120000120129123O3eQ16Q19Q2^Q17Q10Q15Q19Q20Q21Q1=f5O1Q1RO2O1Q22n2001120000120129123O3en0112=01020101pB212=Q16Q19Q17Q10Q11Q19Q15Q1MQ29Q1PQ1=f4O1Q1QQ1=f4O1O1O2Q1AQ10Q11Q1=f4O1Q1RO4n0100000020000Q1|n2001120000121121126Q17Q10Q11Q19Q1~Q1=f4O1O1Q23n200112000012012:12;O3en0112=01020001pB212=n0112=01020001pB212=Q1NQ1OQ13f2O1O2S2_Q15Q15Q16Q19Q17Q10Q11Q19Q15Q1Mf0Q1Pf4Q1Qf4O1O2Q1AQ10Q11f4Q1RO4n0100000020000S2`Q1|n2001120000121121126Q17Q10Q11Q19Q2`Q23n200112000012012:12;O3f0Q1Pf3Q1Qf3O1O2Q1MQ2UpB212?Q1NQ1OQ1Tf3O1O2S2aQ15Q15Q16Q19Q17Q10Q15Q19Q15Q1Sf0Q17Q10Q15Q1SQ1_f5Q1VQ1WQ1Qf5O1Q1af5O1O2O1Q1WQ1Tf5O1Q1OO2O3Q1qn2001120000121121123Q17Q10Q15Q1SQ1rf5Q1mQ11Q1nf5O1Q1Qf5O1O3O2Q1un2001120000120121123n0100000020100S2bQ1{n2001120000120121123Q17Q10Q15Q19Q2bQ1{n2001120000120129123O3f0Q2PQ1SQ2KpB212?Q2QQ1SQ2MpB212?n0112=01020101pB212=Q16Q19Q17Q10Q15Q19Q15Q1SQ2aQ17Q10Q15Q1SQ2SQ1qn2001120000121121123Q17Q10Q15Q1SQ2TQ1un2001120000120121123n0100000020100Q1{n2001120000120121123Q17Q10Q15Q19Q20f3O1Q22n2001120000120129123O3eQ16Q19Q17Q10Q15Q19Q15Q1SQ1NQ1OQ1TQ15Q10Q1<Q2ZQ1NQ1VQ1WQ1Qf3O1Q1RO2O1Q1WQ1Xf3O1Q14O2O2O2Q17Q10Q11Q10Q1Zf3Q1RO2Q1\n2001120000120121122f3n0100000020000S2cO1S2dO2Q17Q10Q15Q1SQ1_Q2cQ1VQ1WQ1QQ2cO1S2eQ1aQ2cO1O2O1Q1WQ2dQ1OO2O3Q1qn2001120000121121123Q17Q10Q15Q1SQ1rQ2cQ1mQ11Q1nQ2cO1Q2eO3O2Q1un2001120000120121123n0100000020101Q1{n2001120000120121123S2fQ17Q10Q15Q19Q20Q2cO1Q22n2001120000120129123O3eQ16Q19Q2fQ17Q10Q15Q19Q20Q21f3Q1RO2O1Q22n2001120000120129123O3en0112=01020101pB212=Q16Q19Q17Q10Q11Q19Q15Q1MQ2_Q1Pf2Q1Qf2O1O2Q1AQ10Q11f2Q1RO4n0100000020000Q1|n2001120000121121126Q17Q10Q11Q19Q1~f2O1Q23n200112000012012:12;O3en0112=01020101pB212=Q16Q19g010:f1f0O2g011^f1f0O2O3ei2C5flushpB012CpB0121o").
Qed.






Lemma swap_pb_sn : forall s v a, set_pending_buf (set_sym_next s v) a = set_sym_next (set_pending_buf s a) v.
Proof. intros s v a. destruct s; reflexivity. Qed.


Ltac mleaf := first [ reflexivity | lia | rewrite distm1_eq; mleaf | progress f_equal; mleaf ].
Ltac mpeel :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [mpeel | mleaf]
  | |- @eq deflate_state (set_pending_buf (set_sym_next _ _) _) (set_sym_next _ _) =>
      etransitivity; [apply swap_pb_sn|]; mpeel
  | |- @eq deflate_state (set_sym_next (set_pending_buf _ _) _) (set_pending_buf _ _) =>
      etransitivity; [symmetry; apply swap_pb_sn|]; mpeel
  end.

Lemma tally_dist_eq : forall X,
  fst (st_dist X) = (let X5 := tdist2 (tdist1 X) (d_code (tdist_D X)) in if ins_cond X5 then st_ins X5 else st_noins X5)
  /\ snd (st_dist X) = Z.eqb (ds_sym_next X + 3) (ds_sym_end X).
Proof.
  intros X. unfold st_dist, tr_tally_dist, MIN_MATCH, LITERALS. cbv zeta.
  unfold set_Freq, Freq, sym_buf_set. cbn [tree_fc set_tree_fc fst snd].
  set (X5 := tdist2 (tdist1 X) (d_code (tdist_D X))).
  match goal with |- context [ins_cond ?t] => lazymatch t with X5 => fail | _ => set (X5' := t) end end.
  assert (E : X5' = X5).
  { subst X5 X5'. unfold tdist2, tdist1, tdist_D. cbv zeta. dsred. symmetry. mpeel. }
  rewrite E. split; [reflexivity|]. subst X5'. dsred. f_equal. lia.
Qed.

Lemma tally_lit_eq : forall X, st_lit X = (tlit1 X, Z.eqb (ds_sym_next X + 3) (ds_sym_end X)).
Proof.
  intros X. unfold st_lit, tr_tally_lit. cbv zeta. unfold set_Freq, Freq, sym_buf_set. cbn [tree_fc set_tree_fc].
  unfold tlit1. cbv zeta. dsred.
  match goal with |- (?a, ?b) = (?c, ?d) => assert (E1 : a = c); [symmetry; mpeel | rewrite E1; f_equal; f_equal; lia] end.
Qed.

Lemma noins_eq : forall X, st_noins X = noins_st X.
Proof. intros X. unfold st_noins, noins_st. dsred. reflexivity. Qed.

Lemma insl_eq : forall X, insl_st X =
  set_match_length (fst (insert_string (set_strstart X (ds_strstart X + 1)) (ds_strstart X + 1))) (ds_match_length X - 1).
Proof. intros X. unfold insl_st. rewrite ins_str_eq. cbn [fst]. dsred. reflexivity. Qed.

Lemma deflate_fast_insert_step : forall n s,
  deflate_fast_insert (S n) s = (let s' := insl_st s in if negb (ds_match_length s' =? 0) then deflate_fast_insert n s' else s').
Proof.
  intros n s. cbn [deflate_fast_insert]. rewrite insl_eq. rewrite ins_str_eq. cbn [fst]. unfold ins_str. dsred. reflexivity.
Qed.


Definition lz_view (s : deflate_state) :=
  (ds_strstart s, ds_lookahead s, ds_block_start s, ds_match_length s, ds_window s, ds_w_size s).
Lemma keeps_lz_view : keeps lz_view true true.
Proof. constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end; match goal with ss : deflate_state |- _ => destruct ss; reflexivity end. Qed.
Lemma tfb_lz_view : forall s buf len last, lz_view (tr_flush_block s buf len last) = lz_view s.
Proof. intros. rewrite (k_tr_flush_block lz_view keeps_lz_view). unfold tfb_X0. destruct (_ && _); [destruct s|]; reflexivity. Qed.
Lemma bits_lz_view : forall s, lz_view (tr_flush_bits s) = lz_view s.
Proof. intros s. destruct (tr_flush_bits_cases s) as [E|[E|E]]; rewrite E; [reflexivity| |]; unfold lz_view, put_byte; dsred; reflexivity. Qed.
Lemma fp_tail_view : forall s len,
  (ds_strstart (fp_tail s len), ds_lookahead (fp_tail s len), ds_window (fp_tail s len), ds_w_size (fp_tail s len))
  = (ds_strstart s, ds_lookahead s, ds_window s, ds_w_size s).
Proof. intros s len. unfold fp_tail. destruct (_ =? 0); dsred; reflexivity. Qed.








Record trip_inv (s : deflate_state) : Prop := {
  ti_str : 0 <= ds_strstart s;
  ti_sl : ds_strstart s + ds_lookahead s <= 2 * ds_w_size s;
  ti_look : 0 <= ds_lookahead s;
  ti_ih : 0 <= ds_ins_h s < 2 ^ 31;
  ti_hm : ds_hash_mask s = ds_hash_size s - 1;
  ti_wm : ds_w_mask s = ds_w_size s - 1;
  ti_hs : 0 <= ds_hash_shift s < 32;
  ti_ml : 0 <= ds_match_length s <= 258;
  ti_ms : 0 <= ds_match_start s < 2 ^ 32;
  ti_lazy : 0 <= ds_max_lazy_match s < 2 ^ 31;
  ti_sn : 0 <= ds_sym_next s /\ ds_sym_next s + 3 <= 3 * ds_lit_bufsize s;
  ti_se : 0 <= ds_sym_end s < 2 ^ 18;
  ti_wb : forall j, 0 <= j < 2 * ds_w_size s -> 0 <= arr_get (ds_window s) j < 256;
  ti_hb : forall j, 0 <= j < ds_hash_size s -> 0 <= arr_get (ds_head s) j < 65536;
  ti_pb : forall j, 0 <= j < ds_w_size s -> 0 <= arr_get (ds_prev s) j < 65536;
  ti_lfc : forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc s) i < 65536;
  ti_dfc : forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_fc s) i < 65536 }.


Definition lm_ok (s : deflate_state) (cur : Z) : Prop :=
  (forall i, 0 <= i < 2 * ds_w_size s -> 0 <= arr_get (ds_window s) i < 256)
  /\ (forall i, 0 <= i < ds_w_size s -> 0 <= arr_get (ds_prev s) i < 65536)
  /\ 0 <= ds_strstart s /\ ds_strstart s + 258 < 2 * ds_w_size s /\ ds_w_mask s = ds_w_size s - 1
  /\ 1 <= ds_prev_length s <= 258 /\ 0 <= ds_nice_match s <= 258 /\ 0 <= ds_lookahead s < 2 ^ 31
  /\ 0 <= ds_good_match s < 2 ^ 31 /\ 0 <= ds_max_chain_length s < 2 ^ 31
  /\ 1 <= (if ds_good_match s <=? ds_prev_length s then Z.shiftr (ds_max_chain_length s) 2 else ds_max_chain_length s)
  /\ 0 <= cur < 2 ^ 32 /\ Forall (fun c => 0 <= c < ds_strstart s) (lm_visited s cur)
  /\ 0 <= snd (longest_match s cur) <= 258.


Definition dist_ok (s : deflate_state) : Prop :=
  ds_match_length s <= ds_lookahead s /\ tdist_D s < 32768
  /\ ds_strstart s + ds_match_length s + 2 <= 2 * ds_w_size s.


Definition flush_ok (s : deflate_state) (last : Z) : Prop :=
  let PBL := ds_lit_bufsize s * 4 in
  let buf := if Z.leb 0 (ds_block_start s) then Some (wrap32 (ds_block_start s)) else None in
  let len := wrap64 (ds_strstart s - ds_block_start s) in
  fb_safe s buf len last /\ BINV PBL s /\ 0 <= ds_strstart s - ds_block_start s < 2 ^ 32
  /\ - 2 ^ 63 <= ds_block_start s /\ 0 <= ds_strstart s <= 2 * ds_w_size s /\ 0 <= ds_lookahead s <= 2 * ds_w_size s
  /\ (forall j, 0 <= j < 2 * ds_w_size s -> 0 <= arr_get (ds_window s) j < 256)
  /\ let s8 := tr_flush_block s buf len last in
     let s9 := set_block_start s8 (ds_strstart s8) in
     BINV PBL s9 /\ ds_pending (tr_flush_bits s9) <= PBL
     /\ let s10 := tr_flush_bits s9 in
        0 <= ds_pending s10 < 2 ^ 31 /\ 0 <= ds_pending_out s10 /\ ds_pending_out s10 + fp_len s10 <= PBL
        /\ 0 <= cs_total_out (ds_strm s10) < 2 ^ 64.


Definition tally_ok (ws : Z) (s3 : deflate_state) : Prop :=
  trip_inv s3 /\ 1 <= ds_lookahead s3 <= 2 * ws /\ (MIN_MATCH <= ds_match_length s3 -> dist_ok s3)
  /\ 0 <= ds_lookahead (fst (st_tally s3)) <= 2 * ws
  /\ (snd (st_tally s3) = true -> flush_ok (fst (st_tally s3)) 0).


Definition hash_ok (ws : Z) (s1 : deflate_state) : Prop :=
  trip_inv s1 /\ 1 <= ds_lookahead s1 <= 2 * ws
  /\ (lm_cond (fst (st_hash s1)) (snd (st_hash s1)) = true -> lm_ok (fst (st_hash s1)) (snd (st_hash s1)))
  /\ tally_ok ws (st_match (fst (st_hash s1)) (snd (st_hash s1))).


Definition trip_ok (ws hs : Z) (s : deflate_state) (flush : Z) : Prop :=
  0 <= ds_lookahead s <= 2 * ws /\ (ds_lookahead s < MIN_LOOKAHEAD -> fw_wf ws hs s)
  /\ 0 <= ds_lookahead (fst (st_fill s flush)) <= 2 * ws
  /\ (snd (st_fill s flush) = None -> hash_ok ws (fst (st_fill s flush))).

Fixpoint loop_ok (ws hs : Z) (fuel : nat) (s : deflate_state) (flush : Z) : Prop :=
  match fuel with
  | O => False
  | S f => trip_ok ws hs s flush
           /\ match snd (st_body s flush) with
              | LCont => loop_ok ws hs f (fst (st_body s flush)) flush
              | _ => True
              end
  end.

Lemma loop_ok_S : forall ws hs f s flush,
  loop_ok ws hs (S f) s flush
  = (trip_ok ws hs s flush /\ match snd (st_body s flush) with LCont => loop_ok ws hs f (fst (st_body s flush)) flush | _ => True end).
Proof. reflexivity. Qed.


Definition tail_st (s : deflate_state) : deflate_state :=
  set_insert s (if Z.ltb (ds_strstart s) (MIN_MATCH - 1) then ds_strstart s else MIN_MATCH - 1).

Definition tail_ok (ws : Z) (s : deflate_state) (flush : Z) : Prop :=
  0 <= ds_strstart s <= 2 * ws /\ 0 <= ds_sym_next s < 2 ^ 31
  /\ (flush = Z_FINISH -> flush_ok (tail_st s) 1)
  /\ (flush <> Z_FINISH -> ds_sym_next s <> 0 -> flush_ok (tail_st s) 0).


Definition fast_safe (ds : deflate_state) (flush : Z) : Prop :=
  DWF ds /\ loop_ok (ds_w_size ds) (ds_hash_size ds) (lz_fuel ds) ds flush
  /\ match snd (deflate_fast_loop (lz_fuel ds) ds flush) with
     | Some _ => True
     | None => tail_ok (ds_w_size ds) (fst (deflate_fast_loop (lz_fuel ds) ds flush)) flush
     end.





Definition st_rest (s1 : deflate_state) : deflate_state * loop_out :=
  st_bflush (fst (st_tally (st_match (fst (st_hash s1)) (snd (st_hash s1)))))
            (snd (st_tally (st_match (fst (st_hash s1)) (snd (st_hash s1))))).

Lemma st_body_eq2 : forall s flush,
  st_body s flush = match snd (st_fill s flush) with
                    | Some o => (fst (st_fill s flush), o)
                    | None => st_rest (fst (st_fill s flush))
                    end.
Proof.
  intros s flush. unfold st_body, st_rest. destruct (st_fill s flush) as [s1 e]. cbn [fst snd].
  destruct e as [o|]; [reflexivity|]. destruct (st_hash s1) as [s2 hh]. cbn [fst snd].
  destruct (st_tally (st_match s2 hh)) as [s7 b]. reflexivity.
Qed.

Lemma MIN_LOOKAHEAD_eq : MIN_LOOKAHEAD = 262.
Proof. reflexivity. Qed.

Lemma st_fill_hi : forall s flush, 262 <= ds_lookahead s -> st_fill s flush = (s, None).
Proof.
  intros s flush H. unfold st_fill. rewrite MIN_LOOKAHEAD_eq.
  destruct (Z.ltb_spec (ds_lookahead s) 262); [lia | reflexivity].
Qed.

Definition fill_out (s1 : deflate_state) (flush : Z) : option loop_out :=
  if Z.ltb (ds_lookahead s1) 262 && Z.eqb flush 0 then Some (LRet need_more)
  else if Z.eqb (ds_lookahead s1) 0 then Some LBreak else None.

Lemma st_fill_lo : forall s flush, ds_lookahead s < 262 ->
  st_fill s flush = (fill_window s, fill_out (fill_window s) flush).
Proof.
  intros s flush H. unfold st_fill, fill_out, Z_NO_FLUSH. rewrite MIN_LOOKAHEAD_eq.
  destruct (Z.ltb_spec (ds_lookahead s) 262); [| lia].
  destruct (_ && _); [reflexivity|]. destruct (_ =? 0); reflexivity.
Qed.


Definition hash_hh (s1 : deflate_state) : Z :=
  arr_get (ds_head s1) (update_hash s1 (ds_ins_h s1) (arr_get (ds_window s1) (ds_strstart s1 + 2))).

Lemma st_hash_hi : forall s1, 3 <= ds_lookahead s1 -> st_hash s1 = (ins_str s1 (ds_strstart s1), hash_hh s1).
Proof.
  intros s1 H. unfold st_hash, MIN_MATCH, hash_hh. destruct (Z.leb_spec 3 (ds_lookahead s1)); [| lia].
  rewrite ins_str_eq. reflexivity.
Qed.

Lemma st_hash_lo : forall s1, ds_lookahead s1 < 3 -> st_hash s1 = (s1, NIL).
Proof. intros s1 H. unfold st_hash, MIN_MATCH. destruct (Z.leb_spec 3 (ds_lookahead s1)); [lia | reflexivity]. Qed.

Lemma st_match_nil : forall s, st_match s NIL = s.
Proof. intros s. unfold st_match, lm_cond. cbn [NIL Z.eqb negb andb]. reflexivity. Qed.

Lemma st_match_false : forall s hh, lm_cond s hh = false -> st_match s hh = s.
Proof. intros s hh H. unfold st_match. rewrite H. reflexivity. Qed.

Lemma st_match_true : forall s hh, lm_cond s hh = true ->
  st_match s hh = set_match_length (fst (longest_match s hh)) (snd (longest_match s hh)).
Proof. intros s hh H. unfold st_match. rewrite H. destruct (longest_match s hh); reflexivity. Qed.

Lemma lm_cond_eq : forall s hh,
  lm_cond s hh = (negb (hh =? 0) && (wrap32 (ds_strstart s - hh) <=? ds_w_size s - 262))%bool.
Proof. intros s hh. unfold lm_cond, NIL. rewrite MIN_LOOKAHEAD_eq. reflexivity. Qed.

Lemma st_rest_hi : forall s1, 3 <= ds_lookahead s1 ->
  st_rest s1 = st_bflush (fst (st_tally (st_match (ins_str s1 (ds_strstart s1)) (hash_hh s1))))
                         (snd (st_tally (st_match (ins_str s1 (ds_strstart s1)) (hash_hh s1)))).
Proof. intros s1 H. unfold st_rest. rewrite (st_hash_hi s1 H). reflexivity. Qed.

Lemma st_rest_lo : forall s1, ds_lookahead s1 < 3 ->
  st_rest s1 = st_bflush (fst (st_tally s1)) (snd (st_tally s1)).
Proof. intros s1 H. unfold st_rest. rewrite (st_hash_lo s1 H). cbn [fst snd]. rewrite st_match_nil. reflexivity. Qed.

Lemma hash_ok_hi : forall ws s1, hash_ok ws s1 -> 3 <= ds_lookahead s1 ->
  trip_inv s1 /\ 1 <= ds_lookahead s1 <= 2 * ws
  /\ (lm_cond (ins_str s1 (ds_strstart s1)) (hash_hh s1) = true -> lm_ok (ins_str s1 (ds_strstart s1)) (hash_hh s1))
  /\ tally_ok ws (st_match (ins_str s1 (ds_strstart s1)) (hash_hh s1)).
Proof. intros ws s1 H Hl. unfold hash_ok in H. rewrite (st_hash_hi s1 Hl) in H. exact H. Qed.

Lemma hash_ok_lo : forall ws s1, hash_ok ws s1 -> ds_lookahead s1 < 3 ->
  trip_inv s1 /\ 1 <= ds_lookahead s1 <= 2 * ws /\ tally_ok ws s1.
Proof.
  intros ws s1 (A & B & _ & D) Hl. rewrite (st_hash_lo s1 Hl) in D. cbn [fst snd] in D. rewrite st_match_nil in D.
  exact (conj A (conj B D)).
Qed.

Lemma st_bflush_false : forall s, st_bflush s false = (s, LCont).
Proof. reflexivity. Qed.

Lemma st_bflush_true : forall s,
  st_bflush s true = (fst (flush_block s 0), match snd (flush_block s 0) with Some bs => LRet bs | None => LCont end).
Proof. intros s. unfold st_bflush. destruct (flush_block s 0) as [s' [bs|]]; reflexivity. Qed.


Lemma loop_step : forall f s flush,
  deflate_fast_loop (S f) s flush
  = match snd (st_body s flush) with
    | LCont => deflate_fast_loop f (fst (st_body s flush)) flush
    | LBreak => (fst (st_body s flush), None)
    | LRet bs => (fst (st_body s flush), Some bs)
    end.
Proof.
  intros f s flush. cbn [deflate_fast_loop]. rewrite deflate_fast_body_eq.
  destruct (st_body s flush) as [s' o]. reflexivity.
Qed.


Lemma deflate_fast_eq : forall s flush,
  deflate_fast s flush
  = match snd (deflate_fast_loop (lz_fuel s) s flush) with
    | Some bs => (fst (deflate_fast_loop (lz_fuel s) s flush), bs)
    | None => deflate_tail (tail_st (fst (deflate_fast_loop (lz_fuel s) s flush))) flush
    end.
Proof.
  intros s flush. unfold deflate_fast, tail_st. destruct (deflate_fast_loop _ _ _) as [s' [bs|]]; reflexivity.
Qed.

Lemma deflate_tail_fin : forall s flush, flush = Z_FINISH ->
  deflate_tail s flush = (fst (flush_block s 1), match snd (flush_block s 1) with Some bs => bs | None => finish_done end).
Proof.
  intros s flush ->. unfold deflate_tail. cbn [Z.eqb Z_FINISH Pos.eqb].
  destruct (flush_block s 1) as [s' [bs|]]; reflexivity.
Qed.

Lemma deflate_tail_none : forall s flush, flush <> Z_FINISH -> ds_sym_next s = 0 ->
  deflate_tail s flush = (s, block_done).
Proof.
  intros s flush Hf Hs. unfold deflate_tail. destruct (Z.eqb_spec flush Z_FINISH); [lia|].
  rewrite Hs. reflexivity.
Qed.

Lemma deflate_tail_fbt : forall s flush, flush <> Z_FINISH -> ds_sym_next s <> 0 ->
  deflate_tail s flush = (fst (flush_block s 0), match snd (flush_block s 0) with Some bs => bs | None => block_done end).
Proof.
  intros s flush Hf Hs. unfold deflate_tail. destruct (Z.eqb_spec flush Z_FINISH); [lia|].
  destruct (Z.eqb_spec (ds_sym_next s) 0); [lia|]. cbn [negb].
  destruct (flush_block s 0) as [s' [bs|]]; reflexivity.
Qed.
