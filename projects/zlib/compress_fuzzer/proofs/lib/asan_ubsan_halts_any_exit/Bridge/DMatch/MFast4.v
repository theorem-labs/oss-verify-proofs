(* SPDX-License-Identifier: MIT *)
(** * Bridge.DMatch.MFast4 — the symbol a [deflate_fast] trip emits.

    [s5_fast_emit] / [rt_fast_emit]: after the insert and the search, a
    trip tallies a match (then inserts the strings it covers, or skips
    them and re-seeds the hash) or a literal; the flush that a full symbol
    buffer triggers is [s5_flush_step] / [rt_flush_step].  The shape lemmas
    cut each model's trip there.  [m_fast_emit] relates the two emits under
    Bridge/DEmit's tally statements ([DEmitIface]) and the match-start live range
    (Bridge/Risk's [ms_fast_emit]), and returns the RT facts the flush and the
    loop need. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require DeflateState DeflateLz DeflateBlk Trees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Base Chunk ZBitsOut Trees Deflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Bridge Require Import IRelArr IRelDefl S5Fields.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Bridge.DEmit Require Import DEmitIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Bridge.DMatch Require Import DMatchDefs MBasic MLz MFill1 MFast1 MFast2 MFast3.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Bridge.DMatch Require MFill3.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_MFast4 () := "I47Corelib7Numbers7BinNums1Z00I;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD3DSt00C56Stdlib6ZArith6BinInt1Z3lebC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RC9MIN_MATCHC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD;ls_matchlenI47Corelib4Init9Datatypes4bool00I;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD3LSt00C47Corelib4Init9Datatypes4andbC47Corelib4Init9Datatypes4negbC56Stdlib6ZArith6BinInt1Z3eqbC47Corelib4Init9Datatypes3fstI47Corelib4Init9Datatypes4prod00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Chunk9MIN_MATCHC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD<ls_lookaheadC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD4d_lsC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD=insert_stringC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD5d_cfgC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD;ls_strstartK47Corelib4Init9Datatypes4prod01C;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD3NILC56Stdlib6ZArith6BinInt1Z3subC47Corelib4Init9Datatypes3sndC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Chunk;dg_max_distC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD?setL_matchstartC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD=longest_matchC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD=setL_matchlenI47Corelib4Init5Logic2eq00I;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD6DsStep00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Trees3TSt00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Trees=tr_tally_distC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD=ls_matchstartC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Chunk:dg_sym_endC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD4d_tsC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD7setD_lsI47Corelib4Init9Datatypes6option00I;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD:BlockState00C;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD;flush_blockK47Corelib7Numbers7BinNums1Z01C;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD>setL_lookaheadC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5ChunkAdg_max_lazy_matchC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD=setL_strstartC56Stdlib6ZArith6BinInt1Z3addC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD9df_insertC47Corelib4Init3Nat3addC56Stdlib6ZArith6BinInt1Z6to_natK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive03K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01C;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD9setL_inshC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD;update_hashC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD9ls_windowC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD7setD_tsK;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD6DsStep02K;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD6DsStep01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Trees<tr_tally_litI:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RT3TSt00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RT=tr_tally_distI;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge4Risk6MsDefs2RD3LSt00C;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge4Risk6MsDefs2RC9MIN_MATCHC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge4Risk6MsDefs2RD<ls_lookaheadC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge4Risk6MsDefs2RD4d_lsC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge4Risk6MsDefs2RD=insert_stringC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge4Risk6MsDefs2RD5d_cfgC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge4Risk6MsDefs2RD;ls_strstartC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge4Risk6MsDefs2RD3NILC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge4Risk6MsDefs2RC;dg_max_distC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge4Risk6MsDefs2RD?setL_matchstartC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge4Risk6MsDefs2RD=longest_matchC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge4Risk6MsDefs2RD=setL_matchlenC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RC:dg_sym_endC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RCAdg_max_lazy_matchC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RT<tr_tally_litK47Corelib4Init5Logic2eq01C;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD7df_bodyC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MFast4=rt_flush_stepC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MFast4<rt_fast_emit".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Module SLz := OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z.DeflateLz.
Module SBlk := OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z.DeflateBlk.
Module STr := OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z.Trees.

(* ------------------------------------------------------------------------- *)
(* 1.  Both trips, cut after the search                                      *)
(* ------------------------------------------------------------------------- *)

Definition s5_fast_emit (s : DS.deflate_state) : DS.deflate_state * bool :=
  if Z.leb DS.MIN_MATCH (DS.ds_match_length s) then
    let '(s, bflush) := STr.tr_tally_dist s (wrap32 (DS.ds_strstart s - DS.ds_match_start s))
                                          (DS.ds_match_length s - DS.MIN_MATCH) in
    let s := DS.set_lookahead s (DS.ds_lookahead s - DS.ds_match_length s) in
    let s :=
      if Z.leb (DS.ds_match_length s) (DS.ds_max_lazy_match s) && Z.leb DS.MIN_MATCH (DS.ds_lookahead s)
      then
        let s := DS.set_match_length s (DS.ds_match_length s - 1) in
        let s := SBlk.deflate_fast_insert (Z.to_nat (DS.ds_match_length s)) s in
        DS.set_strstart s (DS.ds_strstart s + 1)
      else
        let s := DS.set_strstart s (DS.ds_strstart s + DS.ds_match_length s) in
        let s := DS.set_match_length s 0 in
        let s := DS.set_ins_h s (arr_get (DS.ds_window s) (DS.ds_strstart s)) in
        DS.set_ins_h s (SLz.update_hash s (DS.ds_ins_h s) (arr_get (DS.ds_window s) (DS.ds_strstart s + 1)))
    in (s, bflush)
  else
    let '(s, bflush) := STr.tr_tally_lit s (arr_get (DS.ds_window s) (DS.ds_strstart s)) in
    let s := DS.set_lookahead s (DS.ds_lookahead s - 1) in
    let s := DS.set_strstart s (DS.ds_strstart s + 1) in
    (s, bflush).

Definition s5_flush_step (s : DS.deflate_state) (bflush : bool) : DS.deflate_state * SBlk.loop_out :=
  if bflush then
    let '(s, r) := SBlk.flush_block s 0 in
    match r with Some bs => (s, SBlk.LRet bs) | None => (s, SBlk.LCont) end
  else (s, SBlk.LCont).

Lemma m_s5_fast_body_shape : forall s flush,
  SBlk.deflate_fast_body s flush
  = match s5_early s flush with
    | (s', Some o) => (s', o)
    | (s', None) => let (s3, bf) := s5_fast_emit (s5_fast_l1 s') in s5_flush_step s3 bf
    end.
Proof.
  intros s flush. unfold SBlk.deflate_fast_body. fold (s5_early s flush).
  destruct (s5_early s flush) as [s' [o|]]; [reflexivity|].
  unfold s5_fast_l1.
  destruct (if Z.leb DS.MIN_MATCH (DS.ds_lookahead s') then SLz.insert_string s' (DS.ds_strstart s')
            else (s', DS.NIL)) as [s0 hh].
  reflexivity.
Qed.

Definition rt_fast_emit (p0 : RD.DSt) : bool * RD.DSt :=
  let g := RD.d_cfg p0 in
  let l1 := RK.df_l1 p0 in
  let s2 := RD.setD_ls l1 p0 in
  if Z.leb RC.MIN_MATCH (RD.ls_matchlen l1) then
    let tt := RT.tr_tally_dist (RD.ls_strstart l1 - RD.ls_matchstart l1)
                               (RD.ls_matchlen l1 - RC.MIN_MATCH) (RC.dg_sym_end g) (RD.d_ts s2) in
    let l2 := RD.setL_lookahead (RD.ls_lookahead l1 - RD.ls_matchlen l1) l1 in
    let l4 :=
      if (Z.leb (RD.ls_matchlen l2) (RC.dg_max_lazy_match g)) && (Z.leb RC.MIN_MATCH (RD.ls_lookahead l2)) then
        let l3 := RD.setL_matchlen (RD.ls_matchlen l2 - 1) l2 in
        let l3b := RD.df_insert (Z.to_nat (RD.ls_matchlen l3) + 1) g (RD.ls_matchlen l3) l3 in
        RD.setL_strstart (RD.ls_strstart l3b + 1) (RD.setL_matchlen 0 l3b)
      else
        let l3 := RD.setL_matchlen 0 (RD.setL_strstart (RD.ls_strstart l2 + RD.ls_matchlen l2) l2) in
        let h0 := RD.ls_window l3 (RD.ls_strstart l3) in
        RD.setL_insh (RD.update_hash g h0 (RD.ls_window l3 (RD.ls_strstart l3 + 1))) l3 in
    (fst tt, RD.setD_ls l4 (RD.setD_ts (snd tt) s2))
  else
    let tt := RT.tr_tally_lit (RD.ls_window l1 (RD.ls_strstart l1)) (RC.dg_sym_end g) (RD.d_ts s2) in
    (fst tt, RD.setD_ls (RD.setL_strstart (RD.ls_strstart l1 + 1)
                          (RD.setL_lookahead (RD.ls_lookahead l1 - 1) l1))
                        (RD.setD_ts (snd tt) s2)).

Definition rt_flush_step (bflush : bool) (s3 : RD.DSt) : RD.DsStep :=
  if bflush then
    match RD.flush_block 0 s3 with
    | (Some bs, s4) => RD.DsRet bs s4
    | (None, s4) => RD.DsCont s4
    end
  else RD.DsCont s3.

Lemma m_rt_df_body_shape : forall flush p0,
  RD.df_body flush p0 = rt_flush_step (fst (rt_fast_emit p0)) (snd (rt_fast_emit p0)).
Proof.
  ltac2:(KReplay.run1 (kr_t_MFast4 ()) [] "p%1p%2p%3p'2g0000S10g000NS11g0022S12g002OS13g0047S14g005aS15g006AS16g007eS17g008CS18g008aS19g009>S1:Q10Q16Q15g009[S1;Q10Q16O2S1<Q12g00:;S1=g00;_S1>g00=JS1?f0O1O1O2g00>mS1@g00@YS1Af0O1g00B=S1BQ1?f0O1O1Q1?f0O1O3g00CgS1CQ10Q16g00DGS1DQ1?f0O1O4n0100000020000S1EO3S1FQ1DO2O1Q12g00EiS1GQ1Bg00FFS1HQ10Q16Q1EO3S1IO1Q1FO2g00FcS1JQ1Af0O1O1O2O2g00HIS1KQ1HQ10Q10g00J7S1LQ1Af0O1Q1IQ1FO3S1MO3g00KcS1NQ1:Q10Q10Q1MO3Q1IO2O2Q1In0100000020100S1OO1S1PO2Q15Q15g00MOS1Qg00MiS1RQ15Q1Rf0Q15Q1RQ1:Q15g00OPS1Sg00Q0S1TQ1GQ1BQ15Q16Q17Q18Q19Q1:Q10Q16Q15Q1<Q12Q1=Q1>Q1?f2O1O1O2Q1@Q1Af2O1Q1BQ1?f2O1O1Q1?f2O1O3Q1CQ10Q16Q1DQ1?f2O1O4n0100000020000S1UO3S1VQ1DO2O1Q12Q1GQ1BQ1HQ10Q16Q1UO3S1WO1Q1VO2Q1JQ1Af2O1O1O2O2Q1KQ1HQ10Q10Q1LQ1Af2O1Q1WQ1VO3S1XO3Q1NQ1:Q10Q10Q1XO3Q1WO2O2Q1Wn0100000020100S1YO1S1Zg00RXS1[Q1YO1O2Q1GQ14Q1YO1S1\Q1=O2g00TDS1]Q1Af2O1O1S1^g00UiS1_g00WLS1`Q1Yf2O2S1aO1S1bO4S1cO3Q1;g00Y2S1dg00YTS1eO1Q11Q1Rg00[?S1fg00\iS1gQ1`Q15Q16Q17Q12Q14g00]GS1hQ1GQ1>Q1YO1S1iQ1\O2Q1YO2S1jO1S1kg00_4S1lQ1Af2O1O1O2Q12Q1=Q1>Q1jO1O2O2g00``S1mg00bLS1nQ1Bg00biS1og00dQS1pg00dhS1qQ14Q1NQ1GQ1kg00eHS1rg00efS1sO1O2Q1jO2S1tO1S1uO1g00fKS1vg00fjS1wO1O2Q1Af2O1Q1uQ1tO4S1xO1Q1rQ1sO1O2Q1NQ1gQ1xO2O2g00gIS1yg00i1S1zQ1Af2O1g00j[S1{Q1NQ1gQ1mQ1nQ1BQ1jO1Q1kO2Q1jO2O2S1|Q1BQ1|O1S1}O2Q1{Q1|Q1nQ1}Q1rQ1sO1O2O2O3Q1|O2n0100000020101g00lCS1~Q1HQ15Q1SQ1cO3Q1aO2O2S20O2Q1dQ1eQ1Rf1g00mif0f1O2g00oPS21f0O1i201oi212bsn10112000021012100S22i221xi232s4n2001122000120120123Q21Q20O1n0100000020101Q15Q1RQ1:Q15Q1Sg0117S23Q1{Q1YQ1ZO2Q1^Q1bO3S24O3Q1;Q1dQ1eO1Q11Q1RQ1fQ1gQ1`Q1mQ1nQ1ZQ1rQ1sO1O2Q1hQ1GQ1iQ1rQ1sO1O2Q1YO2O2Q1~Q1HQ15Q1SQ24O3Q1aO2O2S25O2Q22n2001122000120120123Q21Q25O1n0100000020101n0100000020101Q15Q1RQ1:Q15Q11Q15Q1;Q15Q11O2S26f0Q1CQ15Q11Q1:Q15g012^S27g014=S28Q1GQ1BQ15g015dS29Q17Q18Q19Q1:Q10Q29Q15Q1;Q10Q29O2S2:Q12g017FS2;g018lS2<g01:US2=f2O1O1O2g01<6S2>g01=`S2?f2O1g01?BS2@Q2=f2O1O1Q2=f2O1O3Q1CQ10Q29g01@jS2AQ2=f2O1O4n0100000020000S2BO3S2CQ2AO2O1Q12Q1GQ2@Q1HQ10Q29Q2BO3S2DO1Q2CO2g01BJS2EQ2?f2O1O1O2O2g01D2S2FQ1HQ10Q10g01E^S2GQ2?f2O1Q2DQ2CO3S2HO3g01GHS2IQ1:Q10Q10Q2HO3Q2DO2O2Q2Dn0100000020100S2JO1S2KQ1[Q2JO1O2Q1GQ14Q2JO1S2LQ13O2g01I2S2MQ1Af2O1O1S2NQ1_Q1`Q2Jf2O2S2OO1S2PO4S2QO3Q1`Q15Q16Q17Q12Q14Q1hQ1GQ1>Q2JO1S2RQ2LO2Q2JO2S2SO1S2Tg01J[S2UQ1Af2O1O1O2Q12Q13Q1>Q2SO1O2O2Q1mQ1nQ1BQ1oQ1pQ1qQ14Q1NQ1GQ2TQ1rQ1sO1O2Q2SO2S2VO1S2WO1Q1vQ1wO1O2Q1Af2O1Q2WQ2VO4S2XO1Q1rQ1sO1O2Q1NQ1gQ2XO2O2Q1yQ1zQ1Af2O1Q1{Q1NQ1gQ1mQ1nQ1BQ2SO1Q2TO2Q2SO2O2S2YQ1BQ2YO1S2ZO2Q1{Q2YQ1nQ2ZQ1rQ1sO1O2O2O3Q2YO2n0100000020101Q1~Q1HQ15Q27Q2QO3Q2OO2O2O4Q1CQ15Q11Q1:Q15Q27g01LKS2[Q1{Q2JQ2KO2Q2NQ2PO3S2\O3Q1`Q1mQ1nQ2KQ1rQ1sO1O2Q1hQ1GQ2RQ1rQ1sO1O2Q2JO2O2Q1~Q1HQ15Q27Q2\O3Q2OO2O2O4n0100000020101S2]O3Q1;Q1dQ1eO1Q11Q1RQ1fQ1gQ1HQ15Q11Q2]O3S2^O2Q22n2001122000120120123Q21Q2^O1i246bflushn0112400020101O3f0g01N1S2_Q1RQ15Q1RQ1:Q15Q11Q1CQ15Q11Q1:Q15Q27Q28Q1GQ1BQ15Q29Q17Q18Q19Q1:Q10Q29Q15Q2:Q12Q2;Q2<Q2=f1O1O1O2Q2>Q2?f1O1Q2@Q2=f1O1O1Q2=f1O1O3Q1CQ10Q29Q2AQ2=f1O1O4n0100000020000S2`O3S2aQ2AO2O1Q12Q1GQ2@Q1HQ10Q29Q2`O3S2bO1Q2aO2Q2EQ2?f1O1O1O2O2Q2FQ1HQ10Q10Q2GQ2?f1O1Q2bQ2aO3S2cO3Q2IQ1:Q10Q10Q2cO3Q2bO2O2Q2bn0100000020100S2dO1S2eQ1[Q2dO1O2Q1GQ14Q2dO1S2fQ13O2Q2MQ1Af1O1O1S2gQ1_Q1`Q2df1O2S2hO1S2iO4S2jO3Q1`Q15Q16Q17Q12Q14Q1hQ1GQ1>Q2dO1S2kQ2fO2Q2dO2S2lO1S2mQ2UQ1Af1O1O1O2Q12Q13Q1>Q2lO1O2O2Q1mQ1nQ1BQ1oQ1pQ1qQ14Q1NQ1GQ2mQ1rQ1sO1O2Q2lO2S2nO1S2oO1Q1vQ1wO1O2Q1Af1O1Q2oQ2nO4S2pO1Q1rQ1sO1O2Q1NQ1gQ2pO2O2Q1yQ1zQ1Af1O1Q1{Q1NQ1gQ1mQ1nQ1BQ2lO1Q2mO2Q2lO2O2S2qQ1BQ2qO1S2rO2Q1{Q2qQ1nQ2rQ1rQ1sO1O2O2O3Q2qO2n0100000020101Q1~Q1HQ15Q27Q2jO3Q2hO2O2O4S2sO3Q1;Q1dQ1eO1Q11Q1RQ1fQ1gQ1HQ15Q11Q2sO3S2tO2Q22n2001122000120120123Q21Q2tO1n0112400020101O2Q2_Q1RQ15Q1RQ1:Q15Q11Q1CQ15Q11Q1:Q15Q27Q2[Q1{Q2dQ2eO2Q2gQ2iO3S2uO3Q1`Q1mQ1nQ2eQ1rQ1sO1O2Q1hQ1GQ2kQ1rQ1sO1O2Q2dO2O2Q1~Q1HQ15Q27Q2uO3Q2hO2O2O4S2vO3Q1;Q1dQ1eO1Q11Q1RQ1fQ1gQ1HQ15Q11Q2vO3S2wO2Q22n2001122000120120123Q21Q2wO1n0112400020101O2i251bn0112501020101pB2125Q1QQ1RQ15Q1RQ12Q1=Q1PO2Q15Q1RQ1:Q15Q1SQ1TQ1GQ1BQ1OO1S2xQ1[Q1OO1O2Q1GQ1PQ1=O2Q1]Q1Af0O1O1S2yQ1_Q1`Q1Of0O2S2zO1S2{O4S2|O3Q1;Q1dQ1eO1Q11Q1RQ1fQ1gQ1`Q15Q16Q17Q12Q14Q1hQ1GQ1>Q1OO1S2}Q1PO2Q1OO2S2~O1S30Q1lQ1Af0O1O1O2Q12Q1=Q1>Q2~O1O2O2Q1mQ1nQ1BQ1oQ1pQ1qQ14Q1NQ1GQ30Q1rQ1sO1O2Q2~O2S31O1S32O1Q1vQ1wO1O2Q1Af0O1Q32Q31O4S33O1Q1rQ1sO1O2Q1NQ1gQ33O2O2Q1yQ1zQ1Af0O1Q1{Q1NQ1gQ1mQ1nQ1BQ2~O1Q30O2Q2~O2O2S34Q1BQ34O1S35O2Q1{Q34Q1nQ35Q1rQ1sO1O2O2O3Q34O2n0100000020101Q1~Q1HQ15Q1SQ2|O3Q2zO2O2S36O2Q22n2001122000120120123Q21Q36O1n0100000020101Q15Q1RQ1:Q15Q1SQ23Q1{Q1OQ2xO2Q2yQ2{O3S37O3Q1;Q1dQ1eO1Q11Q1RQ1fQ1gQ1`Q1mQ1nQ2xQ1rQ1sO1O2Q1hQ1GQ2}Q1rQ1sO1O2Q1OO2O2Q1~Q1HQ15Q1SQ37O3Q2zO2O2S38O2Q22n2001122000120120123Q21Q38O1n0100000020101n0100000020101Q15Q1RQ1:Q15Q11Q15Q26Q12Q13Q14Q15Q29Q17Q18Q19Q1:Q10Q29Q15Q2:Q12Q2;Q2<Q2=f0O1O1O2Q2>Q2?f0O1Q2@Q2=f0O1O1Q2=f0O1O3Q1CQ10Q29Q2AQ2=f0O1O4n0100000020000S39O3S3:Q2AO2O1Q12Q1GQ2@Q1HQ10Q29Q39O3S3;O1Q3:O2Q2EQ2?f0O1O1O2O2Q2FQ1HQ10Q10Q2GQ2?f0O1Q3;Q3:O3S3<O3Q2IQ1:Q10Q10Q3<O3Q3;O2O2Q3;n0100000020100S3=O1S3>O2Q1CQ15Q11Q1:Q15Q27Q28Q1GQ1BQ3=O1S3?Q1[Q3=O1O2Q1GQ3>Q13O2Q2MQ1Af0O1O1S3@Q1_Q1`Q3=f0O2S3AO1S3BO4S3CO3Q1`Q15Q16Q17Q12Q14Q1hQ1GQ1>Q3=O1S3DQ3>O2Q3=O2S3EO1S3FQ2UQ1Af0O1O1O2Q12Q13Q1>Q3EO1O2O2Q1mQ1nQ1BQ1oQ1pQ1qQ14Q1NQ1GQ3FQ1rQ1sO1O2Q3EO2S3GO1S3HO1Q1vQ1wO1O2Q1Af0O1Q3HQ3GO4S3IO1Q1rQ1sO1O2Q1NQ1gQ3IO2O2Q1yQ1zQ1Af0O1Q1{Q1NQ1gQ1mQ1nQ1BQ3EO1Q3FO2Q3EO2O2S3JQ1BQ3JO1S3KO2Q1{Q3JQ1nQ3KQ1rQ1sO1O2O2O3Q3JO2n0100000020101Q1~Q1HQ15Q27Q3CO3Q3AO2O2O4Q1CQ15Q11Q1:Q15Q27Q2[Q1{Q3=Q3?O2Q3@Q3BO3S3LO3Q1`Q1mQ1nQ3?Q1rQ1sO1O2Q1hQ1GQ3DQ1rQ1sO1O2Q3=O2O2Q1~Q1HQ15Q27Q3LO3Q3AO2O2O4n0100000020101S3MO3Q1;Q1dQ1eO1Q11Q1RQ1fQ1gQ1HQ15Q11Q3MO3S3NO2Q22n2001122000120120123Q21Q3NO1n0112400020101O3eQ1QQ1Rg01NKf1f0O2g01P1Q1:Q15Q11g01QZS3Of0O1O3Q1HQ15Q11Q3Of0O1O3O2O3ei262p0pB0126i275flushpB0127o").
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  RT's emit, field by field                                             *)
(* ------------------------------------------------------------------------- *)

Lemma rt_dfi_frame : forall m g n l,
  RC.dg_hash_mask g = 32767 -> RC.dg_w_mask g = 32767 ->
  1 <= n -> n < Z.of_nat m -> dfi_frame l (RD.df_insert m g n l) n.
Proof.
  induction m as [|m IH]; intros g n l Hhm Hwm Hn Hm; [lia|].
  cbn [RD.df_insert]. cbv zeta.
  destruct (rt_ins_facts g (RD.ls_strstart (RD.setL_strstart (RD.ls_strstart l + 1) l))
              (RD.setL_strstart (RD.ls_strstart l + 1) l) Hhm Hwm)
    as (_ & _ & _ & _ & Kw & Kss & Kla & Kml & Kpl & Kms & Kpm & Kma & Kbs & Kins & Khw & Kws).
  rt_ls.
  cbn [RD.setL_strstart RD.ls_window RD.ls_strstart RD.ls_lookahead RD.ls_matchlen RD.ls_prevlen
       RD.ls_matchstart RD.ls_prevmatch RD.ls_matchavail RD.ls_blockstart RD.ls_insert RD.ls_highwater
       RD.ls_windowsize] in Kw, Kss, Kla, Kml, Kpl, Kms, Kpm, Kma, Kbs, Kins, Khw, Kws.
  set (l2 := snd (RD.insert_string g (RD.ls_strstart l + 1) (RD.setL_strstart (RD.ls_strstart l + 1) l))) in *.
  destruct (Z.eqb_spec (n - 1) 0) as [E|E].
  - unfold dfi_frame. rewrite Kw, Kss, Kla, Kml, Kpl, Kms, Kpm, Kma, Kbs, Kins, Khw, Kws.
    repeat (split; [reflexivity || lia|]). reflexivity.
  - destruct (IH g (n - 1) l2 Hhm Hwm ltac:(lia) ltac:(lia))
      as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12).
    unfold dfi_frame. rewrite B1, B2, B3, B4, B5, B6, B7, B8, B9, B10, B11, B12.
    rewrite Kw, Kss, Kla, Kml, Kpl, Kms, Kpm, Kma, Kbs, Kins, Khw, Kws.
    repeat (split; [reflexivity || lia|]). reflexivity.
Qed.

Record emit_facts (p0 t3 : RD.DSt) : Prop := mkEmitFacts {
  ef_frame : rt_frame p0 t3;
  ef_win : RD.ls_window (RD.d_ls t3) = RD.ls_window (RD.d_ls p0);
  ef_hw : RD.ls_highwater (RD.d_ls t3) = RD.ls_highwater (RD.d_ls p0);
  ef_ma : RD.ls_matchavail (RD.d_ls t3) = RD.ls_matchavail (RD.d_ls p0);
  ef_ml : 0 <= RD.ls_matchlen (RD.d_ls t3) < 3;
  ef_pl : RD.ls_prevlen (RD.d_ls t3) = RD.ls_prevlen (RD.d_ls p0);
  ef_sum : RD.ls_strstart (RD.d_ls t3) + RD.ls_lookahead (RD.d_ls t3)
           = RD.ls_strstart (RD.d_ls p0) + RD.ls_lookahead (RD.d_ls p0);
  ef_adv : RD.ls_strstart (RD.d_ls p0) + 1 <= RD.ls_strstart (RD.d_ls t3);
  ef_la : 0 <= RD.ls_lookahead (RD.d_ls t3);
  ef_bs : RD.ls_blockstart (RD.d_ls t3) = RD.ls_blockstart (RD.d_ls p0);
  ef_ms : RD.ls_matchstart (RD.d_ls t3) = RD.ls_matchstart (RD.d_ls p0)
          \/ 1 <= RD.ls_matchstart (RD.d_ls t3) < RD.ls_strstart (RD.d_ls p0);
  ef_ins : RD.ls_insert (RD.d_ls t3) = RD.ls_insert (RD.d_ls p0);
  ef_ws : RD.ls_windowsize (RD.d_ls t3) = RD.ls_windowsize (RD.d_ls p0)
}.

Lemma rt_fast_emit_facts : forall p0,
  mt_inv p0 -> RC.dg_level (RD.d_cfg p0) <= 3 ->
  RD.ls_strstart (RD.d_ls p0) + 262 <= 65536 -> 1 <= RD.ls_lookahead (RD.d_ls p0) ->
  emit_facts p0 (snd (rt_fast_emit p0)).
Proof.
  intros p0 Hm Hlev Hroom Hla1.
  pose proof (m_cfg_facts p0 Hm) as Hc.
  destruct (mt_fast p0 Hm Hlev) as [Hf1 Hf2]. change RC.MIN_MATCH with 3 in Hf1, Hf2.
  pose proof (mt_ml p0 Hm) as Hml.
  destruct (rt_df_l1_facts p0 Hm Hroom) as (Fw & Fss & Fla & Fbs & Fhw & Fma & Fins & Fpl & Fws & Fpm & Fml & Fms).
  unfold rt_fast_emit. cbv zeta. set (l1 := RK.df_l1 p0) in *.
  change RC.MIN_MATCH with 3.
  destruct (Z.leb_spec 3 (RD.ls_matchlen l1)) as [Mt|Lt]; cbn [snd].
  - assert (Hml1 : RD.ls_matchlen l1 <= RD.ls_lookahead (RD.d_ls p0)) by (destruct Fml; lia).
    rt_ls.
    destruct (Z.leb (RD.ls_matchlen l1) (RC.dg_max_lazy_match (RD.d_cfg p0)) && (3 <=? RD.ls_lookahead l1 - RD.ls_matchlen l1)).
    + set (n := RD.ls_matchlen l1 - 1).
      destruct (rt_dfi_frame (Z.to_nat n + 1) (RD.d_cfg p0) n
                  (RD.setL_matchlen n (RD.setL_lookahead (RD.ls_lookahead l1 - RD.ls_matchlen l1) l1))
                  (cf_hash_mask _ Hc) (cf_w_mask _ Hc) ltac:(lia) ltac:(lia))
        as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12).
      rt_ls. constructor; cbn [RD.d_cfg RD.d_wrap RD.d_ls RD.d_strm RD.setD_ls RD.setD_ts]; rt_ls;
        rewrite ?B1, ?B2, ?B3, ?B4, ?B5, ?B6, ?B7, ?B8, ?B9, ?B10, ?B11, ?B12; rt_ls;
        rewrite ?Fw, ?Fss, ?Fla, ?Fbs, ?Fhw, ?Fma, ?Fins, ?Fpl, ?Fws; try reflexivity; try lia.
      all: first [ constructor; reflexivity | exact Fms | destruct Fml; lia ].
    + rt_ls. constructor; cbn [RD.d_cfg RD.d_wrap RD.d_ls RD.d_strm RD.setD_ls RD.setD_ts]; rt_ls;
        rewrite ?Fw, ?Fss, ?Fla, ?Fbs, ?Fhw, ?Fma, ?Fins, ?Fpl, ?Fws; try reflexivity; try lia.
      all: first [ constructor; reflexivity | exact Fms | destruct Fml; lia ].
  - rt_ls. constructor; cbn [RD.d_cfg RD.d_wrap RD.d_ls RD.d_strm RD.setD_ls RD.setD_ts]; rt_ls;
      rewrite ?Fw, ?Fss, ?Fla, ?Fbs, ?Fhw, ?Fma, ?Fins, ?Fpl, ?Fws; try reflexivity; try lia.
    all: first [ constructor; reflexivity | exact Fms | destruct Fml; lia ].
Qed.
