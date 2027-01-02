(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require DeflateState Trees DeflateLz DeflateBlk
  RefDeflStored5 RefDeflStored6.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Base Chunk ZBitsOut Trees Deflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Bridge Require Import IRelArr IRelDefl S5Fields BrBits BrFlush.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Bridge.DEmit Require Import DEmitDefs BrDFlush DTrStored DZHeader
  DStKit DStTrip DStWin DStTail.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Bridge.DMatch Require Import DMatchDefs MLz.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_DStored () := "I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelDefl2DS=deflate_state00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelDefl2RD3DSt00I47Corelib4Init9Datatypes4list00I47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelDefl7dst_relI:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge6DMatch:DMatchDefs6mt_inv00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge5DEmit7DStored6st_inv00I47Corelib4Init5Logic2eq00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelDefl2DS;ds_sym_nextK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z2leC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelDefl2RD=ls_blockstartC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelDefl2RD4d_lsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelDefl2RD9ls_insertK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge6DMatch3MLz;m_cfg_factsI:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge6DMatch3MLz9cfg_facts00C;9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge6DMatch6MBasic2RD5d_cfgI:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge5DEmit6DStKit3sti00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelDefl2DS:ds_pendingC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelDefl2DS>ds_pending_outC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelDefl2DS;ds_bi_validI47Corelib4Init5Logic3and00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelDefl2DS<cs_avail_outC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelDefl2DS7ds_strmC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3powC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelDefl2DS<cs_total_outC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_lenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelDefl2DS>ds_pending_bufC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelDefl2RC8dg_levelC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelDefl2RD5d_cfgK47Corelib7Numbers7BinNums8positive01I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Chunk8DeflGeom00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge6DMatch:DMatchDefs7cf_geomC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelDefl2RD6d_wrapC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge6DMatch:DMatchDefs5rb_okI:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge4Risk6MsDefs6ms_inv00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge4Risk6MsDefs;ms_fast_invC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge4Risk6MsDefs;ms_slow_invC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelDefl2RD9ls_windowI47Corelib4Init5Logic2or00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelDefl2RD=ls_matchavailC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelDefl2RD;ls_strstartC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelDefl2RD;ls_matchlenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelDefl2RD:ls_prevlenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelDefl2RD<ls_highwaterI47Corelib4Init5Logic2ex00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Chunk4zlenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelDefl2RD7zs_doneC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelDefl2RD6d_strmC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelDefl2RD<ls_lookaheadC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelDefl2RD=ls_matchstartC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelDefl2RD5zs_inC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelDefl2RC9MIN_MATCHC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge4Risk6MsDefs;ms_chain_okC;9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge4Risk6MsDefs2RD5d_cfgC;9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge4Risk6MsDefs2RD4d_lsC;9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge4Risk6MsDefs2RC9dg_w_sizeC;9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge4Risk6MsDefs2RC;dg_max_distC56Stdlib6ZArith6BinInt1Z3subC;9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge4Risk6MsDefs2RC=MIN_LOOKAHEADC;9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge4Risk6MsDefs2RD=ls_windowsizeC56Stdlib6ZArith6BinInt1Z3mulC;9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge4Risk6MsDefs2RD;ls_strstartC;9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge4Risk6MsDefs2RD<ls_lookaheadC;9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge4Risk6MsDefs2RD9ls_insertC;9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge4Risk6MsDefs2RC9dg_w_maskC;9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge4Risk6MsDefs2RC<dg_hash_sizeC;9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge4Risk6MsDefs2RC<dg_hash_maskC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge6DMatch3MLz9cf_w_sizeC;9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge6DMatch6MBasic2RC9dg_w_sizeC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC47Corelib4Init9Datatypes6lengthC56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelDefl2RC4zlenK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge5DEmit6DStKit3sti01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelDefl2RD=ls_windowsizeK47Corelib4Init9Datatypes4list02K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega5Tauto8GFormula03".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Module S5' := OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z.RefDeflStored5.
Module S6' := OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z.RefDeflStored6.

(** S5's side at the entry: the queue empty and starting at 0, no bit
    pending, the output counters in range. *)
Record st_inv (s : DS.deflate_state) : Prop := mkStInv {
  sv_pend : DS.ds_pending s = 0;
  sv_pout : DS.ds_pending_out s = 0;
  sv_biv : DS.ds_bi_valid s = 0;
  sv_aout : 0 <= DS.cs_avail_out (DS.ds_strm s) < 2 ^ 32;
  sv_tout : 0 <= DS.cs_total_out (DS.ds_strm s);
  sv_room : DS.cs_total_out (DS.ds_strm s) + DS.cs_avail_out (DS.ds_strm s)
            + arr_len (DS.ds_pending_buf s) < 2 ^ 64
}.

Lemma sti_entry : forall s t pre_out pre_in, dst_rel s t pre_out pre_in -> mt_inv t -> st_inv s ->
  DS.ds_sym_next s = 0 -> 0 <= RD.ls_blockstart (RD.d_ls t) -> RD.ls_insert (RD.d_ls t) <= 32768 ->
  sti s t pre_out pre_in.
Proof.
  ltac2:(KReplay.run1 (kr_t_DStored ()) [] "p%1p%2p%3p'2p'3g0000g001Sg002lS10g003LS11O1Q10Q11O1g003jf3f2f1f0O4g005BS12f3O1g006dS13f5O1g008BS14Q11g008\f6O1g00:;S15O3g00:YS16Q15g00;5S17g00<VS18f6O1O1O2Q16g00=nS19Q18f7O1O1g00?KS1:g00?iS1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;g00@NS1<O1O1S1=O1S1>O1O1S1?O1S1@O1O1S1AO1S1BO1O1O1O1O1O1S1CO1S1DO2g00A3f8f4O2g00BQg00CoS1Ef8O1O1Q13f:g00EMS1Ff;f:f9f8O4f4Q14Q11g00Fgf@O1Q15O3Q14Q11g00HEfAO1Q15O3Q14Q11g00IgfBO1Q15O3g00KFS1GQ16Q15g00KaS1Hg00MAS1IfCO1O1S1JO2g00N\S1KQ1Jg00O8S1LQ1:Q1;Q1<O1O1S1MQ1:Q1?O1S1NO2S1OO2O2Q16Q15g00OUS1PQ1IfDO1O1O2Q1Kg00Q5S1QQ1QQ1PQ1IfEO1O1Q1HQ1IfEO1O1O2g00QRQ11g00RcfEO1O2O2Q1LQ1MQ1:Q1@O1S1RO2S1SO2Q12fEQ1FfGfFfEfDO4fAQ1GQ16Q15g00TES1Tg00UaS1UfTO1O1S1VO2Q16Q1VQ1:g00W:S1WQ1=O1S1XO1O2O2Q14g00W_Q1UfUO1g00Y>Q1TQ1UfUO1O1O1O3Q14Q11g00Z_fVO1Q1:Q1<O1O3g00\9fWO1g00]XS1YfXO1Q16Q1TQ1UfYO1O1Q1:Q1WQ1<O1O1O2g00_4fZO1pB1000Q16Q1:Q1=O1Q1TQ1UfZO1O1O2g00`Sf[O1pB1000Q11Q1GQ16Q15f0O2S1ZQ1Kf0Q1:Q1;Q1CO1O1S1[O2O2Q1GQ16Q15g00b2Q18f]O1f1O2S1\O2Q1KQ1\Q1:Q1AO1O2O2pB1000i201ipB1120g00cOQ14Q11g00ciQ18f\O1O1S1]Q15O3Q1GQ14Q11Q1]Q1:Q1<O1O3Q16Q1:Q1<O1g00eJS1^Q18f\O1O1O2O2O2Q1GQ1GQ16Q15g00fiS1_Q18f]O1O1S1`O2Q16Q1`Q1:Q1;Q1WQ1@O1O1O1S1aO2O2Q1GQ16Q15g00hHQ18f]O1O1S1bO2Q16Q1bQ1aO2O2O2Q16Q17Q18f^O1O1Q1^Q18f^O1O1O2Q1GQ16Q15g00ifQ18f_O1O1S1cO2Q16Q1cQ1[O2O2g00kFS1dQ11Q11Q1GQ1ZQ1GQ14Q11g00k`S1eg00m9S1fg00nTS1gfaO1O1O1S1hQ1QQ1Qf0Q1^Q18faO1O1S1iO2g00onS1jQ18faO1O1O2O3Q1GQ16Q15Q1Qf0Q17Q18faO1O1O2O2Q1GQ16Q15Q1Qf0g011NS1kQ18faO1O1S1lO2O2Q16Q1lQ1iO2O2O2O2O2i214slidpB0121O2Q1KQ1QQ1hQ1eg012oS1mQ1gfaO1O1O1O2Q1OO2Q16g014HQ1_Q18fbO1O1O2Q16Q1:Q1<O1Q1^Q18fcO1O1O2pB1000Q1YfcQ1FfefdfcfbO4f:g015eg017DS1nfmO1g018`S1ofmO1O2Q1GQ16Q1:Q1BO1g01:;S1pQ1nfnO1O1S1qO2Q16Q1qQ1DO2O2Q14Q11g01;[Q1nfoO1O1g01==S1rQ1pQ1nfoO1O1g01=ZO2O3Q14Q11g01?>S1sQ1ofpO1O1g01@bS1tQ1MQ1pQ1nfpO1O1O2O3Q16Q15g01A?S1uQ1ofqO1O1O2Q16Q15g01BaS1vQ1ofrO1O1O2Q16Q1QQ1uQ1ofsO1O1Q1vQ1ofsO1O1O2Q1sQ1ofsO1O1O2Q1GQ16Q15g01DDS1wQ1oftO1O1S1xO2Q16Q1xQ1uQ1oftO1O1O2O2Q14Q11g01EdQ1nfuO1O1Q1rQ1pQ1nfuO1O1Q1:Q1<O1O2O3Q1GQ16Q1:Q1<O1g01GDQ1nfvO1O1S1yO2Q14Q11g01HgQ1nfvO1O1Q1rQ1yQ1:Q1<O1O2O3O2Q1dQ11Q11Q1GQ1ZQ1GQ14Q11Q1eQ1fQ1gfxO1O1O1Q1QQ1Qf0Q1^Q18fxO1O1S1zO2Q1jQ18fxO1O1O2O3Q1GQ16Q15Q1Qf0Q17Q18fxO1O1O2O2Q1GQ16Q15Q1Qf0Q1kQ18fxO1O1S1{O2O2Q16Q1{Q1zO2O2O2O2O2pB0121Q1FfyfxfwfvO4fFQ11Q1GQ1ZQ1GQ14Q11Q1eQ1fQ1gfzO1O1O1Q1QQ1Qf0Q1^Q18fzO1O1S1|O2Q1jQ18fzO1O1O2O3Q1GQ16Q15Q1Qf0Q17Q18fzO1O1O2O2Q1GQ16Q15Q1Qf0Q1kQ18fzO1O1S1}O2O2Q16Q1}Q1|O2O2O2O2O2Q1GQ16Q15f1O2S1~Q1GQ14Q11Q1eQ1fQ1gf{O1O1O1Q1QQ1Qf1Q1^Q18f{O1O1S20O2Q1jQ18f{O1O1O2O3Q1GQ16Q15Q1Qf1Q17Q18f{O1O1O2O2Q1GQ16Q15Q1Qf1Q1kQ18f{O1O1S21O2O2Q16Q21Q20O2O2O2O2Q1Ff}f|f{fzO4f0Q16Q15f3O2Q1GQ14Q11Q1eQ1fQ1gf~O1O1O1Q1QQ1Qf4Q1^Q18f~O1O1S22O2Q1jQ18f~O1O1O2O3Q1GQ16Q15Q1Qf4Q17Q18f~O1O1O2O2Q1GQ16Q15Q1Qf4Q1kQ18f~O1O1S23O2O2Q16Q23Q22O2O2O2O2Q1GQ14Q11Q1eQ1fQ1gp+01@O1O1O1Q1QQ1Qf5Q1^Q18p+01@O1O1S24O2Q1jQ18p+01@O1O1O2O3Q1GQ16Q15Q1Qf5Q17Q18p+01@O1O1O2O2Q1GQ16Q15Q1Qf5Q1kQ18p+01@O1O1S25O2O2Q16Q25Q24O2O2O2Q1Fp+01Bp+01Ap+01@f~O4f0Q14Q11Q1eQ1fQ1gp+01BO1O1O1Q1QQ1Qf7Q1^Q18p+01BO1O1O2Q1jQ18p+01BO1O1O2O3Q1GQ16Q15Q1Qf8Q17Q18p+01CO1O1O2O2Q1GQ16Q15Q1Qf8Q1kQ18p+01CO1O1S26O2O2Q16Q26Q1^Q18p+01CO1O1O2O2O2Q1GQ16Q15Q1Qf9Q17Q18p+01DO1O1O2O2Q1GQ16Q15Q1Qf9Q1kQ18p+01DO1O1S27O2O2Q16Q27Q1^Q18p+01DO1O1O2O2Q1Fp+01Fp+01Ep+01Dp+01CO4f0Q16Q15Q1Qf;Q17Q18p+01FO1O1O2O2Q1GQ16Q15Q1Qf<Q1kQ18p+01GO1O1S28O2O2Q16Q28Q1^Q18p+01GO1O1O2O2Q1GQ16Q15Q1Qf=Q1kQ18p+01HO1O1S29O2O2Q16Q29Q1^Q18p+01HO1O1O2Q1Fp+01Jp+01Ip+01Hp+01GO4f0Q16Q15Q1Qf?Q1kQ18p+01JO1O1O2O2Q16Q1kQ18p+01KO1O1Q1^Q18p+01KO1O1O2g01JJQ1Ep+01LO1p+01CO2Q14Q11g01KfQ1Ep+01LO1O1Q1DO3g01MHg01MmS2:Q11Q1mQ1gp+01MO1O1S2;O2S2<O1Q16Q15g01NMS2=Q2<O1O2g01NmS2>Q1MQ1NO2S2?Q1KQ15Q1MO2S2@Q16Q15Q1NO2Q1KQ15Q1OO2pB1000pB1000S2AQ16Q15Q1MO2S2Bg01OUS2Cg01P1S2DQ1MQ1Nf1O3pB0000i222HapB0122S2EQ2BQ2CQ16Q15Q1OO2pB1000pB1122S2FQ2>Q1MQ1RO2S2GQ2@Q16Q15Q1RO2Q1KQ15Q1SO2pB1000pB1000S2HQ2BQ2CQ2DQ1MQ1Rf1O3pB0000pB0122S2IQ2BQ2CQ16Q15Q1SO2pB1000pB1122S2JQ1GQ16Q15Q1HQ1Ip+01SO1O1S2KO2S2LQ1KQ2KQ1OO2S2MQ16Q15Q2=Q2:Q11Q1mQ1gp+01SO1O1O2O1O2f~Q16Q15Q1HQ1Ip+01UO1O1O2S2NQ1KQ1HQ1Ip+01VO1O1Q1OO2S2OQ11g01PUS2Pg01Q5S2QO1Q10Q2QO1g01QaS2RQ11f1O2S2Sg01R?S2TQ11O1g01R]S2Ug01SAS2VQ11O1g01SlS2Wg01TKS2XQ2Xg01TkS2Yg01UKS2ZQ2VQ11O1Q2WQ2XQ2XQ2Yg01UoS2[Q11g01VZS2\Q11Q15O2S2]g01W=S2^g01WdS2_Q11Q1<O2S2`O4g01XGS2aO7S2bg01XgS2cQ2XO1Q2bO8g01YIQ2VQ11O1Q2YO2S2dg01Ykf0f2g01Z]g01[7S2eg01[WS2fO2Q14Q2eg01\7f0f2O2Q2fO3dg01\cQ11Q15f1O3O4S2gi234__ffpB2123i248__varmappB2124i255__witpB2125i264__x1pB0126Q11Q1ZQ1~pB1000pB1126f0Q2=Q2:Q11Q1mQ1gp+01WO1O1O2O1f9O2i277__arithpB2127i282H0pB0128i291HpB0129f1f0O2n2001000000121000000i2:6__sat1pB212:i2;6__sat2pB212;i2<6__sat3pB212<i2=6__sat4pB212=i2>4cstrpB212>Q16Q15g01]BS2hQ2;O1O2S2ieQ2ig01^Zp+01Op+01Np+01Mp+01Lp+01Kf}f|f{p+01Hfzfyfxp+01EfeQ2?Q2AQ2EQ2FQ2GQ2HQ2IQ2JQ1GQ2LQ2MQ14Q11g01`4S2jQ18p+01SO1O1Q1[O3f~Q2NQ2OQ11Q11g01aUS2kQ2Qg01b5S2lg01baS2mQ11g01cJS2nQ11g01d3S2oQ11g01dTS2pQ1;Q1<O1O1O2g01e2S2qQ11g01e[S2rQ2rg01f:S2sO1O1S2tO2S2uO3Q2mQ11Q2nQ11Q2oQ11Q2pQ1<O1O2S2vQ2qQ11Q2rQ2sO1O2S2wO3Q2qQ11Q2sO2S2xO3O3g01fYS2yO2Q2kQ2QQ2lQ2mQ11g01gES2zQ11g01gnQ11Q1MO2S2{Q2uO3Q2mQ11Q2wQ2xO3S2|O3Q2yO2Q2PQ2QO1O3O3Q10Q2QO1g01hWS2}Q11Q2}Q11Q2RQ11f2O2S2~f2g01i5S30Q11O1O4f1Q30Q11O1O4Q2TQ11O1Q2UQ2VQ11O1Q2WQ2XQ2XQ2YQ2ZQ2VQ11O1Q2WQ2XQ2XQ2YQ2[Q11Q2_Q11Q1=O2S31g01iSS32Q2\Q11Q1DO2S33O4Q2aO7S34Q2cQ2XO1Q2UQ2VQ11O1Q2WQ2XQ2XQ2YQ2ZQ2VQ11O1Q2WQ2XQ2XQ2YQ2[Q11Q2`Q32g01j:Q11Q2\Q11Q1MO2Q31O3S35O4Q2aO7Q2cQ2XO1Q2ZQ2VQ11O1Q2WQ2XQ2XQ2YQ2[Q11Q2`Q32Q2\Q11Q1[O2S36O4Q2aO7O8O8Q2dQ2gpB2123pB2124pB2125pB0126i2?4__x2pB012?Q11Q11Q14Q11f1Q1DO3S37Q14Q11f1Q1tQ1Mf2O2O3Q14Q11f2Q1[O3pB1000pB1000pB1126pB112?f0Q1pQ1np+01WO1O1S38Q2jQ18p+01WO1O1f:fUO4pB2127i2@2H1pB012@pB0128f1f0O2n2001000000121000000pB212:pB212;pB212<pB212=Q2?Q2AQ2EQ2FQ2GQ2HQ2IQ2JQ1GQ2LQ2MQ1GQ16Q15Q17Q18p+01SO1O1S39O2Q16Q39Q1^Q18p+01SO1O1S3:O2O2f~Q2NQ2OQ11Q11Q2PQ2QO1Q10Q2QO1Q2}Q11Q2~f1Q30Q11O1O4Q2TQ11O1Q2UQ2VQ11O1Q2WQ2XQ2XQ2YQ2bQ2cQ2XO1Q2UQ2VQ11O1Q2WQ2XQ2XQ2YQ2ZQ2VQ11O1Q2WQ2XQ2XQ2YQ2[Q11Q2`Q2^Q2_Q11Q1;Q1<O1O2S3;O4Q2aO7S3<Q2cQ2XO1g01j]S3=Q2VQ11O1Q2WQ2XQ2XQ2YQ2bQ3<O7O8O8Q2dQ2gpB2123pB2124pB2125pB0126pB012?Q11Q11Q1ZQ16f1f2O2Q1GQ16Q15f2O2S3>Q16f2f3O2O2pB1000pB1000pB1126pB112?f0Q1^Q18p+01WO1O1S3?Q17Q18p+01WO1O1p+01PfgO4pB2127pB012@pB0128f1f0O2n2001000000121000000pB212:pB212;pB212<pB212=Q2?Q2AQ2EQ2FQ2GQ2HQ2IQ2JQ1GQ2LQ2MQ16Q3:Q1[O2f~Q2NQ2OQ11Q11Q11Q11Q2kQ2QQ2lQ2mQ11Q2zQ11Q2{Q2qQ11Q2rQ2rQ2tO1S3@O1O2O3Q2mQ11Q2qQ11Q3@O2S3AQ2mQ11Q2uQ2|O3S3BO3O3Q2yO2Q2PQ2QO1O3Q10Q2QO1Q2}Q11Q2}Q11Q2}Q11Q2RQ11f4O2S3Cf2Q30Q11O1O4f4Q30Q11O1O4f1Q2}Q11Q30Q11O1f4Q2RQ11f3O2S3DO4O4Q2TQ11O1Q2UQ2VQ11O1Q2WQ2XQ2XQ2YQ34Q2cQ2XO1Q2UQ2VQ11O1Q2WQ2XQ2XQ2YQ2ZQ2VQ11O1Q2WQ2XQ2XQ2YQ2[Q11g01kAS3EQ11Q2`Q2_Q11Q1>O2S3FO3Q2^Q2_Q11Q1WQ1WQ1<O1O1O2S3GO4Q2aO7Q2cQ2XO1Q2UQ2VQ11O1Q2WQ2XQ2XQ2YQ2ZQ2VQ11O1Q2WQ2XQ2XQ2YQ2[Q11Q2]Q2^Q3FO4Q2aO7Q2cQ2XO1Q2UQ2VQ11O1Q2WQ2XQ2XQ2YQ2ZQ2VQ11O1Q2WQ2XQ2XQ2YQ2[Q11Q3GQ32Q35O4Q2aO7Q2cQ2XO1Q2ZQ2VQ11O1Q2WQ2XQ2XQ2YQ2[Q11Q2`Q2^Q36O4Q2aO7O8O8O8O8Q2dQ2gpB2123pB2124pB2125pB0126pB012?i2A4__x3pB012Ai2B4__x4pB012BQ11Q11Q11Q11Q37Q16Q1Qf1f4O2f3O2Q16Q15f5O2Q14Q11f5Q1tQ1Mf4O2O3Q16f4Q1[O2pB1000pB1000pB1000pB1000pB1126pB112?pB112ApB112Bf0Q1vQ1op+01WO1O1S3HQ1sQ1op+01WO1O1Q38Q3?f:fRfSfUO8pB2127pB012@pB0128f1f0O2n2001000000121000000pB212:pB212;pB212<pB212=Q2?Q2AQ2EQ2FQ2GQ2HQ2IQ2JQ1GQ2LQ2MQ16Q3:Q2hQ1fQ1gp+01SO1O1O1O2f~Q2NQ2OQ11Q11Q11Q11Q2kQ2QQ2lQ2mQ11Q2nQ11Q2vQ3AO3Q3BO3Q2yO2Q2PQ2QO1O3Q10Q2QO1Q2}Q11Q2~f1Q2}Q11Q2}Q11Q3Df4Q30Q11O1O4f4Q2}Q11Q2}Q11Q3Cf4Q30Q11O1O4f4Q30Q11O1O4O4O4Q2TQ11O1Q2UQ2VQ11O1Q2WQ2XQ2XQ2YQ2ZQ2VQ11O1Q2WQ2XQ2XQ2YQ2[Q11Q3;Q32Q3EQ11Q3EQ11Q2_Q11Q1WQ1XO1O2S3IQ2`O3Q2_Q11Q1XO2S3JO3O4Q2aO7Q2cQ2XO1Q2UQ2VQ11O1Q2WQ2XQ2XQ2YQ2ZQ2VQ11O1Q2WQ2XQ2XQ2YQ2[Q11Q2]Q2^Q3IO4Q2aO7Q2cQ2XO1Q2UQ2VQ11O1Q2WQ2XQ2XQ2YQ2ZQ2VQ11O1Q2WQ2XQ2XQ2YQ2[Q11Q2]Q2^Q3JO4Q2aO7Q2cQ2XO1Q3<O8O8O8Q2dQ2gpB2123pB2124pB2125pB0126pB012?pB012ApB012BQ11Q11Q11Q11Q14Q11f1Q1QQ1Qf3f0O2f2O2O3Q16Q15f4O2S3KQ3KQ16f3f4O2pB1000pB1000pB1000pB1126pB112?pB112ApB112Bf0fLQ3HQ2hQ1fQ1gp+01WO1O1O1Q3?fDfHfSO7pB2127pB012@pB0128f1f0O2n2001000000121000000pB212:pB212;pB212<pB212=f[faQ2?Q2AQ2EQ2FQ2GQ2HQ2IQ2JQ1GQ2LQ2MQ1GQ16Q15Q19Q18p+01SO1O1S3LO2Q16Q3LQ1DO2O2f~Q2NQ2Op-0Q11Q2PQ2QO1Q10Q2QO1Q2SQ2TQ11O1Q2UQ2VQ11O1Q2WQ2XQ2XQ2YQ2ZQ2VQ11O1Q2WQ2XQ2XQ2YQ2[Q11Q2`Q2^Q33O4Q2aO7S3MQ2cQ2XO1Q2UQ2VQ11O1Q2WQ2XQ2XQ2YQ3=Q2VQ11O1Q2WQ2XQ2XQ2YQ2bg01kdQ2VQ11O1Q2WQ2XQ2XQ2Yf3O6O7Q2cQ2XO1Q3=Q2VQ11O1Q2WQ2XQ2XQ2YQ2bQ3MO7O8O8Q2dQ2gpB2123pB2124pB2125pB0126i2C4__p1pB012Cp-0Q11Q16f0Q1DO2Q1GQ1~f2O2Q1GQ3>Q16f2Q1DO2O2pB1000pB1000pB1126pB112Cf0Q16Q1wQ1op+01WO1O1Q1uQ1op+01WO1O1O2Q19Q18p+01WO1O1p+01OfQO4pB2127pB012@pB0128f1f0O2n2001000000121000000pB212:pB212;pB212<pB212=OEpB2129i2D3CwspB212Di2E3_H1pB012Ei2F3_H0pB012Ff1f0O2n2001000000121000000pB0129i2G2_HpB012Gf1f0O2n2001000000121000000pB0129i2H5HdonepB012Hf1f0O2n2001000000121000000pB0129i2I3Hs0pB012If1f0O2n2011000000121000000pB0129pB0121f1f0O2i2J1xn201100000012112J000i2K3HhmpB012Ki2L3HwmpB012Li2M5Hins0pB012Mi2N3HrmpB012Ni2O3HlkpB012Oi2P4HstrpB012Pi2Q3HwzpB012Qi2R3HmdpB012Ri2S3HwspB012Si2T3HchpB012Tf9f8f7f6f5f4f3f2f1f0O:i2U8mi_chaini2V8mi_wsizei2W:mi_maxdisti2X:mi_winsizei2Y6mi_stri2Z7mi_looki2[7mi_roomi2\6mi_insi2]8mi_wmaski2^8mi_hmaskn1010000001:112U12V12W12X12Y12Z12[12\12]12^i2_5HpendpB012_i2`4HinlpB012`i2a5HslidpB012ai2b3HhwpB012bi2c3HbspB012ci2d3HmlpB012di2e3HmapB012ei2f4HwinpB012fi2g3HslpB012gi2h3HfapB012hi2i3HmspB012ii2j3HrbpB012ji2k3HwrpB012ki2l4HcfgpB012li2m4HlevpB012mf>f=f<f;f:f9f8f7f6f5f4f3f2f1f0O?i2n8mt_leveli2o6mt_cfgi2p7mt_wrapi2q5mt_rbi2r5mt_msi2s7mt_fasti2t7mt_slowi2u6mt_wini2v5mt_mai2w5mt_mli2x5mt_bsi2y5mt_hwi2z7mt_slidi2{8mt_inleni2|7mt_pendn1010000001?112n12o12p12q12r12s12t12u12v12w12x12y12z12{12|i2}5HroompB012}i2~3HtopB012~i303HaopB0130i313HbvpB0131i323HpopB0132i332HppB0133f5f4f3f2f1f0O6i347sv_pendi357sv_pouti366sv_bivi377sv_aouti387sv_touti397sv_roomn101000000161134135136137138139i3:2HcpB213:i3;4HinspB013;i3<4Hbs0pB013<i3=3HsnpB013=i3>3HsvpB013>i3?3HmtpB013?i3@4HrelpB013@i3A6pre_inpB013Ai3B7pre_outpB013Bi3C1tpB013Ci3D1spB013Do").
Qed.

(** From the invariant. *)
Theorem st_deflate_stored : forall s t pre_out pre_in, sti s t pre_out pre_in ->
  bs_of (snd (DB.deflate_stored s Z_FINISH)) = fst (RD.deflate_stored Z_FINISH t)
  /\ dst_rel (fst (DB.deflate_stored s Z_FINISH)) (snd (RD.deflate_stored Z_FINISH t)) pre_out pre_in
  /\ post_ok (fst (DB.deflate_stored s Z_FINISH)).
Proof.
  intros s t pre_out pre_in Si.
  pose proof Si as [Hrel Hp Hpo Hbv Hsn Hao Hto Hroom Hc Hrb Hwsz Hbs Hss Hdone Hinl Hwin Hins].
  destruct (rel_view _ _ _ _ Hrel Hc) as (Ews & Epbs & _ & _ & _ & _ & _ & _ & Eai & Eao & _).
  pose proof (zlen_done_rel _ _ _ _ Hrel) as D0.
  pose proof Hrel as (_ & _ & _ & _ & _ & Hst). unfold strm_rel in Hst. cbv zeta in Hst.
  destruct Hst as (Hni & Hai & _).
  pose proof (cf_w_size _ Hc) as Cws. pose proof (cf_pbs _ Hc) as Cpbs.
  rewrite S6'.deflate_stored_eq1.
  unfold RD.deflate_stored. cbv zeta.
  replace (wrap32 (DB.MIN (DS.ds_pending_buf_size s - 5) (DS.ds_w_size s))) with 32768
    by (rewrite Epbs, Ews; reflexivity).
  rewrite Cpbs, Cws. change (RD.zmin (65536 - 5) 32768) with 32768.
  pose proof (st_loop (Z.to_nat (DS.cs_avail_out (DS.ds_strm s) + 1))
                (Z.to_nat (RD.zs_availout (RD.d_strm t) / 5) + 3) s t pre_out pre_in 32768 Si
                ltac:(lia) ltac:(rewrite <- Eao; lia)) as L.
  cbv zeta in L. revert L.
  destruct (DB.deflate_stored_loop (Z.to_nat (DS.cs_avail_out (DS.ds_strm s) + 1)) s Z_FINISH 32768)
    as [s1 last].
  destruct (RD.dst_loop (Z.to_nat (RD.zs_availout (RD.d_strm t) / 5) + 3) Z_FINISH 32768 t) as [last0 t1].
  cbn [fst snd]. intros (L1 & L2 & L3 & L4 & L5 & L6). subst last0.
  rewrite S6'.post_loop_eq.
  pose proof (si_rel _ _ _ _ L2) as Hrel1.
  destruct (rel_view _ _ _ _ Hrel1 (si_cfg _ _ _ _ L2)) as (_ & _ & _ & _ & _ & _ & _ & _ & Eai1 & _).
  pose proof (zlen_done_rel _ _ _ _ Hrel1) as D1.
  assert (Z1 : 0 <= RC.zlen (RD.zs_done (RD.d_strm t))) by (unfold RC.zlen; lia).
  assert (Z2 : 0 <= RC.zlen (RD.zs_in (RD.d_strm t1))) by (unfold RC.zlen; lia).
  assert (Z3 : 0 <= RC.zlen pre_in) by (unfold RC.zlen; lia).
  rewrite (wrap32_id (DS.cs_avail_in (DS.ds_strm s) - DS.cs_avail_in (DS.ds_strm s1))) by lia.
  rewrite Eai, Eai1.
  pose proof (pair_wupd s1 t1 pre_out pre_in
                (RC.zlen (RD.zs_in (RD.d_strm t)) - RC.zlen (RD.zs_in (RD.d_strm t1))) (RD.d_cfg t)
                L2 Cws ltac:(lia) ltac:(lia)) as W.
  pose proof (pair_hw _ _ _ _ W) as H.
  destruct (Z.eqb_spec last 0) as [E0|E0].
  - subst last. cbn [negb Z.eqb]. exact (pair_tail _ _ _ _ _ H Hc).
  - rewrite S6'.post_hw_eq.
    replace (negb (last =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact E0).
    cbn [fst snd bs_of].
    split; [reflexivity|]. split; [exact (si_rel _ _ _ _ H) | exact (sti_post_ok _ _ _ _ H)].
Qed.

(** The stored-block pair: compress_fuzzer's level-0 [deflate(Z_FINISH)] call, from the
    state after the zlib header (no symbol, an empty queue at 0, block start
    and [insert] in range). *)
Theorem br_deflate_stored : forall s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> mt_inv t -> st_inv s ->
  RC.dg_level (RD.d_cfg t) = 0 -> DS.ds_lookahead s = 0 -> DS.ds_sym_next s = 0 ->
  0 <= RD.ls_blockstart (RD.d_ls t) -> RD.ls_insert (RD.d_ls t) <= 32768 ->
  bs_of (snd (DB.deflate_stored s Z_FINISH)) = fst (RD.deflate_stored Z_FINISH t)
  /\ dst_rel (fst (DB.deflate_stored s Z_FINISH)) (snd (RD.deflate_stored Z_FINISH t)) pre_out pre_in
  /\ post_ok (fst (DB.deflate_stored s Z_FINISH)).
Proof.
  intros s t pre_out pre_in Hrel Hmt Hsv _ _ Hsn Hbs0 Hins.
  apply st_deflate_stored. exact (sti_entry s t pre_out pre_in Hrel Hmt Hsv Hsn Hbs0 Hins).
Qed.

(** The same in the shape of [DStoredIface.br_deflate_stored] (its [st_inv] is
    the conjunction below, its last three conclusions are [post_ok]), with the
    window still empty: [strstart = block_start = 0], which gives the block
    start and [insert] ranges the pair needs (an [mt_inv] state alone allows
    [32768 < insert], where S5's [wrap32 (w_size - insert)] and RT's
    [w_size - insert] part in the window update). *)
Theorem br_deflate_stored_iface : forall s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> mt_inv t ->
  (DS.ds_pending s = 0 /\ DS.ds_pending_out s = 0 /\ DS.ds_bi_valid s = 0
   /\ 0 <= DS.cs_avail_out (DS.ds_strm s) < 2 ^ 32 /\ 0 <= DS.cs_total_out (DS.ds_strm s)
   /\ DS.cs_total_out (DS.ds_strm s) + DS.cs_avail_out (DS.ds_strm s) + arr_len (DS.ds_pending_buf s) < 2 ^ 64) ->
  RC.dg_level (RD.d_cfg t) = 0 -> DS.ds_lookahead s = 0 -> DS.ds_sym_next s = 0 ->
  DS.ds_strstart s = 0 -> DS.ds_block_start s = 0 ->
  bs_of (snd (DB.deflate_stored s Z_FINISH)) = fst (RD.deflate_stored Z_FINISH t)
  /\ dst_rel (fst (DB.deflate_stored s Z_FINISH)) (snd (RD.deflate_stored Z_FINISH t)) pre_out pre_in
  /\ DS.ds_sym_next (fst (DB.deflate_stored s Z_FINISH)) = 0
  /\ fp_ok (fst (DB.deflate_stored s Z_FINISH))
  /\ (DS.cs_avail_out (DS.ds_strm (fst (DB.deflate_stored s Z_FINISH))) <> 0 ->
      room (fst (DB.deflate_stored s Z_FINISH)) 10).
Proof.
  intros s t pre_out pre_in Hrel Hmt (Hp & Hpo & Hbv & Hao & Hto & Hroom) Hlev Hla Hsn Hss0 Hbs0.
  pose proof Hrel as (_ & Hlz & _).
  pose proof (lzr_ss _ _ Hlz) as Ess. pose proof (lzr_bs _ _ Hlz) as Ebs.
  pose proof (RK.mi_ins _ (mt_ms _ Hmt)) as Hins.
  destruct (br_deflate_stored s t pre_out pre_in Hrel Hmt (mkStInv s Hp Hpo Hbv Hao Hto Hroom)
              Hlev Hla Hsn ltac:(lia) ltac:(lia)) as (A & B & C & D & E).
  split; [exact A|]. split; [exact B|]. split; [exact C|]. split; [exact D | exact E].
Qed.

Print Assumptions br_deflate_stored.
Print Assumptions br_deflate_stored_iface.
