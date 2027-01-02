(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_itab_pure.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 4 of its 154 lines of code are new or changed and 1 line of the source is left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)


From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require ZProg ZIface InflateState Inftrees ItableModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require ItableModel3.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require ItableModel3 RefInflateSafeTY.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ZProg OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ZIface OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.InflateState OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Inftrees OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ItableModel OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ItableModel2 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ItableModel3 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateSafeTY.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_Z_itab_pure () := "I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees5ItCtx00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees4ItSt00C56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_getI47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees6t_workC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees5t_symK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees8it_matchC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees4x_tyI47Corelib4Init9Datatypes4bool00I47Corelib4Init5Logic2eq00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees6ItStep00I47Corelib4Init9Datatypes4prod00K47Corelib4Init9Datatypes4prod01K47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z3lebC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface5wrap8C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees8it_extraC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees7it_baseK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive01C47Corelib4Init9Datatypes4andbC56Stdlib6ZArith6BinInt1Z3eqbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface6wrap16C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees7t_countC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees5t_lenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees5x_maxK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees6ItStep02K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees4ItSt01C47Corelib4Init9Datatypes4negbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees<it_incr_backC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees6t_huffC56Stdlib6ZArith6BinInt1Z4landC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface6wrap32C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees6x_lensC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees:x_lens_ofsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees6t_nextC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees6t_currC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees6t_dropC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees5t_lowC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees6t_usedC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface5shl32C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_setC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees7it_fillC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState9code_packC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees5t_tblC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees6x_rootC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees6x_maskC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees=it_not_enoughC56Stdlib6ZArith6BinInt1Z6shiftlC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees@it_subtable_currK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees6ItStep03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees5t_minK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees6ItStep01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees7x_tableK47Corelib4Init5Logic2eq01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees7it_stepC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P;Z_itab_pure6it_brkC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P;Z_itab_pure6it_st1C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P;Z_itab_pure6it_sub".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.




Definition it_here_op (ty : codetype) (work : arr) (w : Z) : Z :=
  if w + 1 <? it_match ty then 0 else if it_match ty <=? w then wrap8 (it_extra ty work (w - it_match ty)) else 96.
Definition it_here_val (ty : codetype) (work : arr) (w : Z) : Z :=
  if w + 1 <? it_match ty then w else if it_match ty <=? w then it_base ty work (w - it_match ty) else 0.

Definition it_huff_next (huff len : Z) : Z :=
  let incr := it_incr_back huff len in if negb (incr =? 0) then Z.land huff (incr - 1) + incr else 0.


Definition it_st1 (x : ItCtx) (st : ItSt) : ItSt :=
  let w := arr_get (t_work st) (t_sym st) in
  let here := code_pack (it_here_op (x_ty x) (t_work st) w) (wrap8 (t_len st - t_drop st)) (it_here_val (x_ty x) (t_work st) w) in
  let fill := shl32 1 (t_curr st) in
  let tbl := it_fill here (shl32 1 (t_len st - t_drop st)) (t_huff st) (t_drop st) (t_next st) fill (t_tbl st) in
  let sym := wrap32 (t_sym st + 1) in
  let c := wrap16 (arr_get (t_count st) (t_len st) - 1) in
  let len := if (c =? 0) && negb (t_len st =? x_max x)
             then arr_get (x_lens x) (x_lens_ofs x + arr_get (t_work st) sym) else t_len st in
  mkItSt (it_huff_next (t_huff st) (t_len st)) sym len (t_next st) (t_curr st) (t_drop st) (t_low st) (t_used st)
         fill (arr_set (t_count st) (t_len st) c) tbl (t_work st).

Definition it_brk (x : ItCtx) (st : ItSt) : bool :=
  (wrap16 (arr_get (t_count st) (t_len st) - 1) =? 0) && (t_len st =? x_max x).

Definition it_sub (x : ItCtx) (s1 : ItSt) : ItStep :=
  if (x_root x <? t_len s1) && negb (Z.land (t_huff s1) (x_mask x) =? t_low s1) then
    let drop := if t_drop s1 =? 0 then x_root x else t_drop s1 in
    let next := t_next s1 + t_min s1 in
    let curr := it_subtable_curr (t_count s1) (t_len s1) drop (x_max x) in
    let used := wrap32 (t_used s1 + Z.shiftl 1 curr) in
    if it_not_enough (x_ty x) used
    then ItFail (mkItSt (t_huff s1) (t_sym s1) (t_len s1) next curr drop (t_low s1) used (t_min s1) (t_count s1) (t_tbl s1) (t_work s1))
    else
      let low := Z.land (t_huff s1) (x_mask x) in
      ItCont (mkItSt (t_huff s1) (t_sym s1) (t_len s1) next curr drop low used (t_min s1) (t_count s1)
                     (arr_set (t_tbl s1) (x_table x + low) (code_pack curr (x_root x) (next - x_table x))) (t_work s1))
  else ItCont s1.

Lemma it_step_eq : forall x st, it_step x st = if it_brk x st then ItBreak (it_st1 x st) else it_sub x (it_st1 x st).
Proof.
  ltac2:(KReplay.run1 (kr_t_Z_itab_pure ()) [] "p%1p%2p%3p%4p'2g0000g001Hg002_S10g003<S11g003YS12g004oS13g005MS14f0O1g006dS15f0O1O3S16g008:S17g008XS18O1O2g009=S19g00:VS1:f1O1O1S1;O2S1<g00;kS1=Q1=g00<KS1>g00<eS1?g00>>S1@Q13Q13Q1?Q1=Q1@Q13Q13O2S1Af0g00>^S1BQ13Q13g00?>S1CQ12Q13Q14f2O1Q15f2O1O3S1DO4Q1=Q1Ag00?\S1EQ19Q1:f3O1O1S1FQ1DO2S1GQ1BQ13Q13g00@9S1Hg00AMS1IQ1:f3O1Q14f2O1g00BfS1JQ1DQ1FO2S1KO3O1S1Lg00CCS1MQ1:f3O1Q14f2O1Q1KO3S1NO4Q1BQ13Q13Q17g00D[S1OQ1OQ1OQ1OQ1Og00E@Q18O1O1O1O1O1O1O1S1PQ1CO4S1Qn0100000020000n0100000020001Q1=Q1?g00EeS1Rg00FCS1Sg00F`S1TQ1JQ12Q13g00H5S1Uf4O1g00IMS1Vf4O1O3Q17Q18O1O2O1S1WQ1CO2S1XQ1SQ1Vf4O1g00JcS1Yf5O1O2S1ZO2g00L9S1[g00MRS1\Q1=Q13g00NiS1]Q1Sg00OGS1^g00PdS1_f4O1Q1Vf4O1O2S1`Q1CO2O1Q11g00R;S1aQ1_f4O1Q1JQ1`Q17Q18O1O2O2Q1`O2Q1Cn0100000020000S1bg00RYS1cQ11Q15f4O1Q17Q18O1O2O1S1dQ1=Q13Q1RQ1XQ1]Q1ZO1O2Q12Q13g00SnS1ef5O1Q11g00UES1ff5O1Q12Q13Q14f4O1Q1dO3O2O3Q1Vf4O1n0100000020000S1gg00V`S1hf4O1g00X7S1if4O1g00YNS1jf4O1g00ZeS1kf4O1g00\;S1lf4O1g00]RS1mQ17Q18O1Q1if4O1O2S1ng00^fS1oQ13Q1Uf4O1Q1Vf4O1Q1WO4S1pg00`<S1qg00aTS1rf1Q1HQ1JQ1Vf4O1Q1jf4O1O2S1sO1f0O3Q1mQ17Q18O1Q1sO2Q1_f4O1Q1jf4O1Q1hf4O1Q1ng00c2S1tf4O1O7S1uQ14f4O1O<S1vO1Q1=Q1?Q1RQ10g00dHS1wf5O1Q1gO2Q1]Q1SQ1aQ1bg00e_S1xf5O1O2S1yQ1kQ1vO1S1zO2O1O2Q1=Q1?g00g6S1{Q1:f5O1Q1cQ11Q1lQ1vO1g00hTS1|Q17Q18O1g00i4S1}Q1pQ1gQ1=Q13Q1SQ1jQ1vO1S1~Q1CO2Q1wf5O1Q1~n0100000020001S20Q1Yf5O1O4S21O2O2O1S22O2g00jUS23Q1\Q1bQ1dQ1gQ11Q1hQ1vO1g00knS24Q1vO1S25O2S26Q21Q20Q1zQ22Q25Q1pQ1uQ14Q1vO1O<S27O1g00mDS28Q1\Q1bQ1dQ1gQ26Q21Q20Q1yQ22Q24Q27O1Q1pQ1oQ13Q1uQ11g00n]S29f5O1Q1yO2Q1rQ21Q1wf5O1Q1JQ26Q29f5O1O2O3O4Q14Q27O1O<O1n0100000020101Q28Q1vO1n0100000020101i203brkn0112000020101i211xi227here_opi238here_valn2001121000121122123Q1=Q1?Q1RQ1SQ1TQ1JQ12Q13Q1Uf2O1Q1Vf2O1O3Q17Q18O1O2O1S2:Q1CO2S2;Q1SQ1Vf2O1Q1Yf3O1O2S2<O2S2=Q1[Q1\Q1=Q13Q1]Q1SQ1^Q1_f2O1Q1Vf2O1O2S2>Q1CO2O1Q11Q1aQ1_f2O1Q1JQ2>Q17Q18O1O2O2Q2>O2Q1Cn0100000020000S2?Q1cQ11Q15f2O1Q17Q18O1O2O1S2@Q1=Q13Q1RQ2;Q1]Q2<O1O2Q12Q13Q1ef3O1Q11Q1ff3O1Q12Q13Q14f2O1Q2@O3O2O3Q1Vf2O1n0100000020000S2AQ1hf2O1Q1if2O1Q1jf2O1Q1kf2O1Q1lf2O1Q1mQ17Q18O1Q1if2O1O2S2BQ1oQ13Q1Uf2O1Q1Vf2O1Q2:O4S2CQ1qQ1rQ1=Q13f0Q1CQ1=Q13Q1GQ1LQ1Pn0100000020000n0100000020000Q1HQ1JQ1Vf2O1Q1jf2O1O2S2DO1S2EQ1=Q13f0Q1DQ1=Q13Q1GQ1NQ1Cn0100000020000n0100000020000O3Q1mQ17Q18O1Q2DO2S2FQ1_f2O1Q1jf2O1Q1hf2O1Q2BQ1tf2O1O7Q14f2O1O<S2GO1Q1=Q1?Q1RQ10Q1wf3O1Q1VQ2GO1S2HO2Q1]Q1SQ1aQ1_Q2GO1S2IQ1xf3O1O2S2JQ1kQ2GO1S2KO2O1O2Q1=Q1?Q1{Q1:f3O1Q1cQ11Q1lQ2GO1Q1|Q17Q18O1Q1}Q1UQ2GO1S2LQ2HQ1=Q13Q1SQ1jQ2GO1S2MQ1CO2Q1wf3O1Q2Mn0100000020001S2NQ1Yf3O1O4S2OO2O2O1S2PO2Q23Q1\Q2IQ15Q2GO1S2QQ2HQ11Q1hQ2GO1Q24Q2GO1S2RO2S2SQ2OQ2NQ2KQ2PQ2RQ2LQ1tQ2GO1S2TQ14Q2GO1S2UO<O1Q28Q1\Q2IQ2QQ2HQ2SQ2OQ2NQ2JQ2PQ2RQ2LQ1oQ13Q2TQ11Q29f3O1Q2JO2Q1rQ2OQ1wf3O1Q1JQ2SQ29f3O1O2O3O4Q2UO<O1n0100000020101Q28Q2GO1n0100000020101n0100000020101O3f0g0105S2VQ1?Q1=Q1?Q1RQ1SQ1TQ1JQ12Q13Q1Uf1O1Q1Vf1O1O3Q17Q18O1O2O1S2WQ1CO2S2XQ1SQ1Vf1O1Q1Yf2O1O2S2YO2Q1[Q1\Q1=Q13Q1]Q1SQ1^Q1_f1O1Q1Vf1O1O2S2ZQ1CO2O1Q11Q1aQ1_f1O1Q1JQ2ZQ17Q18O1O2O2Q2ZO2Q1Cn0100000020000Q1cQ11Q15f1O1Q17Q18O1O2O1S2[Q1=Q13Q1RQ2XQ1]Q2YO1O2Q12Q13Q1ef2O1Q11Q1ff2O1Q12Q13Q14f1O1Q2[O3O2O3Q1Vf1O1n0100000020000Q1hf1O1Q1if1O1Q1jf1O1Q1kf1O1Q1lf1O1Q1mQ17Q18O1Q1if1O1O2S2\Q1oQ13Q1Uf1O1Q1Vf1O1Q2WO4Q1qQ1rQ1CQ1HQ1JQ1Vf1O1Q1jf1O1O2S2]O1Q12Q13Q14f1O1Q15f1O1O3S2^O3Q1mQ17Q18O1Q2]O2Q1_f1O1Q1jf1O1Q1hf1O1Q2\Q1tf1O1O7Q14f1O1O<S2_O1Q1=Q1?Q1RQ10Q1wf2O1Q1VQ2_O1S2`O2Q1]Q1SQ1aQ1_Q2_O1S2aQ1xf2O1O2S2bQ1kQ2_O1S2cO2O1O2Q1=Q1?Q1{Q1:f2O1Q1cQ11Q1lQ2_O1Q1|Q17Q18O1Q1}Q1UQ2_O1S2dQ2`Q1=Q13Q1SQ1jQ2_O1S2eQ1CO2Q1wf2O1Q2en0100000020001S2fQ1Yf2O1O4S2gO2O2O1S2hO2Q23Q1\Q2aQ15Q2_O1S2iQ2`Q11Q1hQ2_O1Q24Q2_O1S2jO2S2kQ2gQ2fQ2cQ2hQ2jQ2dQ1tQ2_O1S2lQ14Q2_O1S2mO<O1Q28Q1\Q2aQ2iQ2`Q2kQ2gQ2fQ2bQ2hQ2jQ2dQ1oQ13Q2lQ11Q29f2O1Q2bO2Q1rQ2gQ1wf2O1Q1JQ2kQ29f2O1O2O3O4Q2mO<O1n0100000020101Q28Q2_O1n0100000020101n0100000020101O2Q1EQ19Q1:f2O1O1Q2^O2Q1=Q1=Q1>Q1?Q1@Q13Q13Q1?Q1=Q1Af0Q1BQ13Q13Q1HQ1IQ1:f4O1Q14f3O1Q1JQ12Q13Q14f3O1Q15f3O1O3Q19Q1:f4O1O1O2S2nO3O1S2oQ1MQ1:f4O1Q14f3O1Q2nO3S2pO4Q1Qn0100000020000Q1=Q1?Q1RQ1SQ1TQ1JQ12Q13Q1Uf5O1Q1Vf5O1O3Q17Q18O1O2O1S2qQ1CO2S2rQ1SQ1Vf5O1Q1Yf6O1O2S2sO2Q1[Q1\Q1=Q13Q1]Q1SQ1^Q1_f5O1Q1Vf5O1O2S2tQ1CO2O1Q11Q1aQ1_f5O1Q1JQ2tQ17Q18O1O2O2Q2tO2Q1Cn0100000020000S2uQ1cQ11Q15f5O1Q17Q18O1O2O1S2vQ1=Q13Q1RQ2rQ1]Q2sO1O2Q12Q13Q1ef6O1Q11Q1ff6O1Q12Q13Q14f5O1Q2vO3O2O3Q1Vf5O1n0100000020000S2wQ1hf5O1Q1if5O1Q1jf5O1Q1kf5O1Q1lf5O1Q1mQ17Q18O1Q1if5O1O2S2xQ1oQ13Q1Uf5O1Q1Vf5O1Q2qO4S2yQ1qQ1rf1Q1HQ1JQ1Vf5O1Q1jf5O1O2S2zO1f0O3Q1mQ17Q18O1Q2zO2Q1_f5O1Q1jf5O1Q1hf5O1Q2xQ1tf5O1O7S2{Q14f5O1O<S2|O1Q1=Q1?Q1RQ10Q1wf6O1Q2wO2Q1]Q1SQ1aQ2uQ1xf6O1O2S2}Q1kQ2|O1S2~O2O1O2Q1=Q1?Q1{Q1:f6O1Q1cQ11Q1lQ2|O1Q1|Q17Q18O1Q1}Q2yQ2wQ1=Q13Q1SQ1jQ2|O1S30Q1CO2Q1wf6O1Q30n0100000020001S31Q1Yf6O1O4S32O2O2O1S33O2Q23Q1\Q2uQ2vQ2wQ11Q1hQ2|O1Q24Q2|O1S34O2S35Q32Q31Q2~Q33Q34Q2yQ2{Q14Q2|O1O<S36O1Q28Q1\Q2uQ2vQ2wQ35Q32Q31Q2}Q33Q24Q36O1Q2yQ1oQ13Q2{Q11Q29f6O1Q2}O2Q1rQ32Q1wf6O1Q1JQ35Q29f6O1O2O3O4Q14Q36O1O<O1n0100000020101Q28Q2|O1n0100000020101n0112000020101n2001121000121122123Q1=Q1?Q1RQ1SQ1TQ1JQ12Q13Q1Uf3O1Q1Vf3O1O3Q17Q18O1O2O1S37Q1CO2S38Q1SQ1Vf3O1Q1Yf4O1O2S39O2Q1[Q1\Q1=Q13Q1]Q1SQ1^Q1_f3O1Q1Vf3O1O2S3:Q1CO2O1Q11Q1aQ1_f3O1Q1JQ3:Q17Q18O1O2O2Q3:O2Q1Cn0100000020000Q1cQ11Q15f3O1Q17Q18O1O2O1S3;Q1=Q13Q1RQ38Q1]Q39O1O2Q12Q13Q1ef4O1Q11Q1ff4O1Q12Q13Q14f3O1Q3;O3O2O3Q1Vf3O1n0100000020000Q1hf3O1Q1if3O1Q1jf3O1Q1kf3O1Q1lf3O1Q1mQ17Q18O1Q1if3O1O2S3<Q1oQ13Q1Uf3O1Q1Vf3O1Q37O4Q1qQ1rQ1=Q13f0Q2oQ1Pn0100000020000Q1HQ1JQ1Vf3O1Q1jf3O1O2S3=O1Q1=Q13f0Q2pQ1Cn0100000020000O3Q1mQ17Q18O1Q3=O2Q1_f3O1Q1jf3O1Q1hf3O1Q3<Q1tf3O1O7Q14f3O1O<S3>O1Q1=Q1?Q1RQ10Q1wf4O1Q1VQ3>O1S3?O2Q1]Q1SQ1aQ1_Q3>O1S3@Q1xf4O1O2S3AQ1kQ3>O1S3BO2O1O2Q1=Q1?Q1{Q1:f4O1Q1cQ11Q1lQ3>O1Q1|Q17Q18O1Q1}Q1UQ3>O1S3CQ3?Q1=Q13Q1SQ1jQ3>O1S3DQ1CO2Q1wf4O1Q3Dn0100000020001S3EQ1Yf4O1O4S3FO2O2O1S3GO2Q23Q1\Q3@Q15Q3>O1S3HQ3?Q11Q1hQ3>O1Q24Q3>O1S3IO2S3JQ3FQ3EQ3BQ3GQ3IQ3CQ1tQ3>O1S3KQ14Q3>O1S3LO<O1Q28Q1\Q3@Q3HQ3?Q3JQ3FQ3EQ3AQ3GQ3IQ3CQ1oQ13Q3KQ11Q29f4O1Q3AO2Q1rQ3FQ1wf4O1Q1JQ3JQ29f4O1O2O3O4Q3LO<O1n0100000020101Q28Q3>O1n0100000020101n0100000020101O3f0Q2VQ1?Q1=Q1?Q2=Q1[Q1\Q2?Q2@Q2AQ1hf2O1Q1if2O1Q1jf2O1Q1kf2O1Q1lf2O1Q2BQ2CQ1qQ1rQ1LQ2EQ1NO3Q2FQ1_f2O1Q1jf2O1Q1hf2O1Q2BQ1tf2O1O7Q14f2O1O<S3MO1Q1=Q1?Q1RQ10Q1wf3O1Q1VQ3MO1S3NO2Q1]Q1SQ1aQ1_Q3MO1S3OQ1xf3O1O2S3PQ1kQ3MO1S3QO2O1O2Q1=Q1?Q1{Q1:f3O1Q1cQ11Q1lQ3MO1Q1|Q17Q18O1Q1}Q1UQ3MO1S3RQ3NQ1=Q13Q1SQ1jQ3MO1S3SQ1CO2Q1wf3O1Q3Sn0100000020001S3TQ1Yf3O1O4S3UO2O2O1S3VO2Q23Q1\Q3OQ15Q3MO1S3WQ3NQ11Q1hQ3MO1Q24Q3MO1S3XO2S3YQ3UQ3TQ3QQ3VQ3XQ3RQ1tQ3MO1S3ZQ14Q3MO1S3[O<O1Q28Q1\Q3OQ3WQ3NQ3YQ3UQ3TQ3PQ3VQ3XQ3RQ1oQ13Q3ZQ11Q29f3O1Q3PO2Q1rQ3UQ1wf3O1Q1JQ3YQ29f3O1O2O3O4Q3[O<O1n0100000020101Q28Q3MO1n0100000020101n0100000020101O2Q2VQ1?Q1=Q1?Q2=Q1[Q1\Q2?Q2@Q2AQ1hf2O1Q1if2O1Q1jf2O1Q1kf2O1Q1lf2O1Q2BQ2CQ1qQ1rQ1PQ2EQ1CO3Q2FQ1_f2O1Q1jf2O1Q1hf2O1Q2BQ1tf2O1O7Q14f2O1O<S3\O1Q1=Q1?Q1RQ10Q1wf3O1Q1VQ3\O1S3]O2Q1]Q1SQ1aQ1_Q3\O1S3^Q1xf3O1O2S3_Q1kQ3\O1S3`O2O1O2Q1=Q1?Q1{Q1:f3O1Q1cQ11Q1lQ3\O1Q1|Q17Q18O1Q1}Q1UQ3\O1S3aQ3]Q1=Q13Q1SQ1jQ3\O1S3bQ1CO2Q1wf3O1Q3bn0100000020001S3cQ1Yf3O1O4S3dO2O2O1S3eO2Q23Q1\Q3^Q15Q3\O1S3fQ3]Q11Q1hQ3\O1Q24Q3\O1S3gO2S3hQ3dQ3cQ3`Q3eQ3gQ3aQ1tQ3\O1S3iQ14Q3\O1S3jO<O1Q28Q1\Q3^Q3fQ3]Q3hQ3dQ3cQ3_Q3eQ3gQ3aQ1oQ13Q3iQ11Q29f3O1Q3_O2Q1rQ3dQ1wf3O1Q1JQ3hQ29f3O1O2O3O4Q3jO<O1n0100000020101Q28Q3\O1n0100000020101n0100000020101O2i241bn0112401020101pB2124n0112401020101pB2124Q1>Q1?Q1@Q13Q13Q1?Q1=Q1AQ1<Q1BQ13Q13Q1CQ16O4Q1=Q1AQ1EQ1;Q16O2S3kQ1BQ13Q13Q1HQ1IQ1:f1O1Q14f0O1Q1JQ16Q1;O2S3lO3O1S3mQ1MQ1:f1O1Q14f0O1Q3lO3S3nO4Q1Qn0100000020000n0100000020001Q1=Q1?Q2=Q1[Q1\Q2?Q2@Q2AQ1hf2O1Q1if2O1Q1jf2O1Q1kf2O1Q1lf2O1Q2BQ2CQ1qQ1rf1Q2Ef0O3Q2FQ1_f2O1Q1jf2O1Q1hf2O1Q2BQ1tf2O1O7S3oQ14f2O1O<S3pO1Q1=Q1?Q1RQ10Q1wf3O1Q2AO2Q1]Q1SQ1aQ2?Q1xf3O1O2S3qQ1kQ3pO1S3rO2O1O2Q1=Q1?Q1{Q1:f3O1Q1cQ11Q1lQ3pO1Q1|Q17Q18O1Q1}Q2CQ2AQ1=Q13Q1SQ1jQ3pO1S3sQ1CO2Q1wf3O1Q3sn0100000020001S3tQ1Yf3O1O4S3uO2O2O1S3vO2Q23Q1\Q2?Q2@Q2AQ11Q1hQ3pO1Q24Q3pO1S3wO2S3xQ3uQ3tQ3rQ3vQ3wQ2CQ3oQ14Q3pO1O<S3yO1Q28Q1\Q2?Q2@Q2AQ3xQ3uQ3tQ3qQ3vQ24Q3yO1Q2CQ1oQ13Q3oQ11Q29f3O1Q3qO2Q1rQ3uQ1wf3O1Q1JQ3xQ29f3O1O2O3O4Q14Q3yO1O<O1n0100000020101Q28Q3pO1n0100000020101n0112000020101n2001121000121122123Q1=Q1?Q1RQ1SQ1TQ1JQ12Q13Q1Uf0O1Q1Vf0O1O3Q17Q18O1O2O1S3zQ1CO2S3{Q1SQ1Vf0O1Q1Yf1O1O2S3|O2Q1[Q1\Q1=Q13Q1]Q1SQ1^Q1_f0O1Q1Vf0O1O2S3}Q1CO2O1Q11Q1aQ1_f0O1Q1JQ3}Q17Q18O1O2O2Q3}O2Q1Cn0100000020000Q1cQ11Q15f0O1Q17Q18O1O2O1S3~Q1=Q13Q1RQ3{Q1]Q3|O1O2Q12Q13Q1ef1O1Q11Q1ff1O1Q12Q13Q14f0O1Q3~O3O2O3Q1Vf0O1n0100000020000Q1hf0O1Q1if0O1Q1jf0O1Q1kf0O1Q1lf0O1Q1mQ17Q18O1Q1if0O1O2S40Q1oQ13Q1Uf0O1Q1Vf0O1Q3zO4Q1qQ1rQ1=Q13Q1<Q1CQ1=Q13Q3kQ3mQ1Pn0100000020000n0100000020000Q1HQ1JQ1Vf0O1Q1jf0O1O2S41O1Q1=Q13Q1<Q16Q1=Q13Q3kQ3nQ1Cn0100000020000n0100000020000O3Q1mQ17Q18O1Q41O2Q1_f0O1Q1jf0O1Q1hf0O1Q40Q1tf0O1O7Q14f0O1O<S42O1Q1=Q1?Q1RQ10Q1wf1O1Q1VQ42O1S43O2Q1]Q1SQ1aQ1_Q42O1S44Q1xf1O1O2S45Q1kQ42O1S46O2O1O2Q1=Q1?Q1{Q1:f1O1Q1cQ11Q1lQ42O1Q1|Q17Q18O1Q1}Q1UQ42O1S47Q43Q1=Q13Q1SQ1jQ42O1S48Q1CO2Q1wf1O1Q48n0100000020001S49Q1Yf1O1O4S4:O2O2O1S4;O2Q23Q1\Q44Q15Q42O1S4<Q43Q11Q1hQ42O1Q24Q42O1S4=O2S4>Q4:Q49Q46Q4;Q4=Q47Q1tQ42O1S4?Q14Q42O1S4@O<O1Q28Q1\Q44Q4<Q43Q4>Q4:Q49Q45Q4;Q4=Q47Q1oQ13Q4?Q11Q29f1O1Q45O2Q1rQ4:Q1wf1O1Q1JQ4>Q29f1O1O2O3O4Q4@O<O1n0100000020101Q28Q42O1n0100000020101n0100000020101O3eQ1>Q1?g010Of1f0O2Q1=Q1?g011gf1f0O2Q1[g013Af1f0O2S4AO1g014[f1Q4AO2n0100000020000O3ei252stpB0125pB0121o").
Qed.




Definition it_fin (table root bits : Z) (r : ItSt + ItSt) : Z * arr * Z * Z * arr :=
  match r with
  | inr st => (1, t_tbl st, table, bits, t_work st)
  | inl st => (0, (if negb (t_huff st =? 0) then arr_set (t_tbl st) (t_next st + t_huff st) (code_pack 64 (t_len st - t_drop st) 0)
                   else t_tbl st), table + t_used st, root, t_work st)
  end.

Section Exits.
Variables (ty : codetype) (lens : arr) (lens_ofs codes : Z) (tbl : arr) (table bits : Z) (work : arr).
Let count := itm_count lens lens_ofs codes.
Let max := itm_max count.
Let min := itm_min count max.
Let root := itm_root bits max min.
Let work1 := itm_work lens lens_ofs codes (itm_offs count) work.

Lemma inflate_table_eq_max0 : max = 0 ->
  inflate_table ty lens lens_ofs codes tbl table bits work
  = (0, arr_set (arr_set tbl table (code_pack 64 1 0)) (table + 1) (code_pack 64 1 0), table + 2, 1, work).
Proof. intros H. rewrite inflate_table_phases. cbv zeta. fold count max. rewrite H. reflexivity. Qed.

Lemma inflate_table_eq_reject : max <> 0 -> itm_reject ty max (it_left_check count) = true ->
  inflate_table ty lens lens_ofs codes tbl table bits work = (-1, tbl, table, bits, work).
Proof.
  intros H R. rewrite inflate_table_phases. cbv zeta. fold count max.
  replace (max =? 0) with false by (symmetry; apply Z.eqb_neq; exact H). rewrite R. reflexivity.
Qed.

Lemma inflate_table_eq_nospace : max <> 0 -> itm_reject ty max (it_left_check count) = false ->
  it_not_enough ty (itm_used root) = true ->
  inflate_table ty lens lens_ofs codes tbl table bits work = (1, tbl, table, bits, work1).
Proof.
  intros H R N. rewrite inflate_table_phases. cbv zeta. fold count max min root work1.
  replace (max =? 0) with false by (symmetry; apply Z.eqb_neq; exact H). rewrite R, N. reflexivity.
Qed.

Lemma inflate_table_eq_loop : max <> 0 -> itm_reject ty max (it_left_check count) = false ->
  it_not_enough ty (itm_used root) = false ->
  inflate_table ty lens lens_ofs codes tbl table bits work
  = it_fin table root bits (it_loop_n (itm_ctx ty lens lens_ofs table root max) (codes + 1) (itm_st0 min table root count tbl work1)).
Proof.
  intros H R N. rewrite inflate_table_phases. cbv zeta. fold count max min root work1.
  replace (max =? 0) with false by (symmetry; apply Z.eqb_neq; exact H). rewrite R, N.
  rewrite it_loop_is_n. unfold it_fin. destruct (it_loop_n _ _ _); reflexivity.
Qed.
End Exits.




Definition tab16 (a : arr) (n : nat) : bool :=
  forallb (fun i => (0 <=? arr_get a (Z.of_nat i)) && (arr_get a (Z.of_nat i) <? 65536)) (seq 0 n).
Lemma tab16_sound : forall a n i, tab16 a n = true -> 0 <= i < Z.of_nat n -> 0 <= arr_get a i < 65536.
Proof.
  intros a n i H Hi. unfold tab16 in H. rewrite forallb_forall in H.
  specialize (H (Z.to_nat i) ltac:(apply in_seq; lia)). rewrite Z2Nat.id in H by lia.
  apply andb_prop in H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia.
Qed.
Lemma tab16_lbase : tab16 lbase_a 31 = true. Proof. vm_compute. reflexivity. Qed.
Lemma tab16_lext : tab16 lext_a 31 = true. Proof. vm_compute. reflexivity. Qed.
Lemma tab16_dbase : tab16 dbase_a 32 = true. Proof. vm_compute. reflexivity. Qed.
Lemma tab16_dext : tab16 dext_a 32 = true. Proof. vm_compute. reflexivity. Qed.

Lemma it_base_range : forall ty wk i, ty16 wk -> 0 <= i < it_ext_len ty 288 -> 0 <= it_base ty wk i < 65536.
Proof.
  intros ty wk i TY Hi. unfold it_base. unfold it_ext_len in Hi. destruct ty.
  - apply TY.
  - apply (tab16_sound lbase_a 31); [exact tab16_lbase| lia].
  - apply (tab16_sound dbase_a 32); [exact tab16_dbase| lia].
Qed.
Lemma it_extra_range : forall ty wk i, ty16 wk -> 0 <= i < it_ext_len ty 288 -> 0 <= it_extra ty wk i < 65536.
Proof.
  intros ty wk i TY Hi. unfold it_extra. unfold it_ext_len in Hi. destruct ty.
  - apply TY.
  - apply (tab16_sound lext_a 31); [exact tab16_lext| lia].
  - apply (tab16_sound dext_a 32); [exact tab16_dext| lia].
Qed.
Lemma it_here_op_range : forall ty wk w, 0 <= it_here_op ty wk w < 256.
Proof.
  intros. unfold it_here_op. destruct (_ <? _); [lia|]. destruct (_ <=? _); [|lia]. rewrite wrap8_mod. apply Z.mod_pos_bound. lia.
Qed.
Lemma it_here_val_range : forall ty wk w, ty16 wk -> 0 <= w < 65536 ->
  (it_match ty <= w -> w - it_match ty < it_ext_len ty 288) -> 0 <= it_here_val ty wk w < 65536.
Proof.
  intros ty wk w TY Hw Hx. unfold it_here_val. destruct (Z.ltb_spec (w + 1) (it_match ty)); [lia|].
  destruct (Z.leb_spec (it_match ty) w); [|lia]. apply it_base_range; [exact TY| lia].
Qed.

Lemma code_pack_wrap8_bits : forall a b c, code_pack a (wrap8 b) c = code_pack a b c.
Proof. intros. unfold code_pack. rewrite !wrap8_mod, Z.mod_mod by lia. reflexivity. Qed.
Lemma shl32_pow2' : forall k, 0 <= k <= 31 -> shl32 1 k = 2 ^ k.
Proof.
  intros k Hk. unfold shl32. rewrite Z.shiftl_1_l. apply wrap32_id. split; [apply Z.pow_nonneg; lia| apply Z.pow_lt_mono_r; lia].
Qed.
Lemma pow2_le15 : forall k, 0 <= k <= 15 -> 1 <= 2 ^ k <= 32768.
Proof. intros k Hk. change 1 with (2 ^ 0). change 32768 with (2 ^ 15). split; apply Z.pow_le_mono_r; lia. Qed.




Lemma curr_step_small' : forall cnt drop mx curr lft,
  0 <= curr <= 15 -> 0 <= drop <= 15 ->
  curr_step cnt drop mx (curr, lft) =
  (if curr + drop <? mx then
     if lft - arr_get cnt (curr + drop) <=? 0 then (false, (curr, lft - arr_get cnt (curr + drop)))
     else (true, (curr + 1, Z.shiftl (lft - arr_get cnt (curr + drop)) 1))
   else (false, (curr, lft))).
Proof. intros. unfold curr_step. rewrite !wrap32_id by lia. reflexivity. Qed.

Lemma curr_rec_bound : forall cnt dp mx n c lft, 0 <= dp <= 15 -> 0 <= c <= 15 -> mx <= 15 ->
  c <= fst (curr_rec cnt dp mx n c lft) <= Z.max c (mx - dp).
Proof.
  intros cnt dp mx n. induction n as [|n IH]; intros c lft Hdp Hc Hmx; cbn [curr_rec]; [cbn [fst]; lia|].
  rewrite curr_step_small' by lia. destruct (Z.ltb_spec (c + dp) mx).
  - destruct (_ <=? 0); cbn [fst snd]; [lia|]. specialize (IH (c + 1) (Z.shiftl (lft - arr_get cnt (c + dp)) 1) ltac:(lia) ltac:(lia) Hmx). lia.
  - cbn [fst]. lia.
Qed.

Lemma it_subtable_curr_eq : forall cnt len dp mx, 0 <= dp <= len -> len <= 15 ->
  it_subtable_curr cnt len dp mx = fst (curr_rec cnt dp mx 16 (len - dp) (2 ^ (len - dp))).
Proof.
  intros cnt len dp mx H1 H2. rewrite it_subtable_curr_rec. rewrite (wrap32_id (len - dp)) by lia.
  rewrite Z.shiftl_1_l, swrap32_id; [reflexivity|]. split; [pose proof (Z.pow_nonneg 2 (len - dp)); lia|].
  apply (Z.le_lt_trans _ (2 ^ 15)); [apply Z.pow_le_mono_r; lia| apply Z.pow_lt_mono_r; lia].
Qed.
