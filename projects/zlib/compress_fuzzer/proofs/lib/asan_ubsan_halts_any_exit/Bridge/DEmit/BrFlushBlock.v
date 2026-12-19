(* SPDX-License-Identifier: MIT *)
(** * Bridge.DEmit.BrFlushBlock — [FLUSH_BLOCK_ONLY] / [FLUSH_BLOCK], S5 vs RT.

    Both macros are [_tr_flush_block] ([BrTrFlush]), then
    [block_start := strstart], then [flush_pending] ([BrDFlush]).  S5's
    flush-entry record comes from [BrFbKit.fb_entry_of], so S5's closed
    [FB_CALL] applies; its [fb_post] supplies every S5 fact about the
    block's result that the rest of the proof uses (empty symbol buffer,
    reset frequencies, queue bounds, byte ranges).  What this file adds:

    - [dst_block_start]: the [block_start] store on both sides;
    - [em_after_flush]: when the flush leaves output room, [em_inv] holds
      again (the queue has drained and the next block starts empty). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require DeflateState Trees DeflateLz DeflateBlk DeflateOverlay TreeModel
  RefDeflSafeFB RefDeflSafeE5 OverlayCoreL RefDeflSafeFBT RefDeflSafeZ.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Base Chunk ZBitsOut Trees Deflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Bridge Require Import IRelArr IRelDefl S5Fields BrFlush.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Bridge.DEmit Require Import DEmitDefs BrDFlush BrTrFlush BrFbKit.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_BrFlushBlock () := "I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS=deflate_state00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS9ds_bi_bufC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3powK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C56Stdlib6ZArith6BinInt1Z3eqbC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_bi_validI47Corelib4Init9Datatypes4bool00I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=deflate_state00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState<set_bi_validC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:set_bi_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;set_pendingC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?set_pending_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7arr_setI47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_pending_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:ds_pendingC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface5wrap8C56Stdlib6ZArith6BinInt1Z4landC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_bi_bufK47Corelib7Numbers7BinNums8positive01C56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z6shiftrC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface6wrap16C56Stdlib6ZArith6BinInt1Z3lebC56Stdlib6ZArith6BinInt1Z3subC47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface3arrC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula05I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega7EnvRing5PExpr07K47Corelib7Numbers7BinNums1N02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01K47Corelib4Init9Datatypes4bool01I47Corelib4Init5Logic2eq00C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsEds_bi_buf__set_bi_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsGds_bi_buf__set_bi_validC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsKds_pending_buf__set_pendingC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsGds_pending__set_pendingC56Stdlib6ZArith6BinInt1Z3divK47Corelib4Init5Logic3and01C56Stdlib6ZArith6BinInt1Z7div_posK46Stdlib9micromega6VarMap1t02K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes6option02C56Stdlib6ZArith6BinInt1ZBdiv_lt_upper_boundC56Stdlib6ZArith6BinInt1Z3mulK46Stdlib9micromega7EnvRing5PExpr05C56Stdlib6ZArith6BinInt1Z?shiftr_div_pow2C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsJds_bi_buf__set_pending_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsFds_bi_buf__set_pendingC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge5DEmit8BrDFlush2DT8bi_flushC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge5DEmit<BrFlushBlock<bi_flush_bibC56Stdlib6ZArith6BinInt1Z3ltbC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState<cs_avail_outC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7ds_strmC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface6wrap32C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8set_strmC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?set_pending_outC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_pending_outC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>cset_avail_outC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>cset_total_outC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7cs_emitC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface9arr_sliceC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface6wrap64C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState<cs_total_outC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsJds_bi_buf__set_pending_outC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsCds_bi_buf__set_strmC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsKds_pending__set_pending_outC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsDds_pending__set_strmC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z5Trees8bi_flushC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DL=flush_pending".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Module FB := OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefDeflSafeFB.
Module FBT := OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefDeflSafeFBT.

Ltac em_names H :=
  destruct H as [Elev Estr Edt Elbs Elbs2 Epbl Esymend Epend Epout Ebiv Ebib Epbb Etout Eaout Eroom
                 Esn Ensym Esyms Ehist Eopt Estat Etl Efc Edl Edep Eblc].

(* ------------------------------------------------------------------------- *)
(* 1.  [block_start := strstart] on both sides                               *)
(* ------------------------------------------------------------------------- *)

Lemma dst_block_start : forall s t pre_out pre_in v,
  dst_rel s t pre_out pre_in ->
  dst_rel (DS.set_block_start s v) (RD.setD_ls (RD.setL_blockstart v (RD.d_ls t)) t) pre_out pre_in.
Proof.
  intros s t pre_out pre_in v (Hg & Hl & Hb & Hs & Ht & Hm).
  unfold dst_rel. split; [exact Hg|]. split; [|split; [exact Hb|split; [exact Hs|split; [exact Ht | exact Hm]]]].
  unfold lz_rel in *. cbv zeta in *.
  destruct Hl as (L1 & L2 & L3 & L4 & L5 & L6 & L7 & L8 & L9 & L10 & L11 & L12 & L13 & L14 & L15 & L16 & L17 & L18).
  repeat split; assumption.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  The macros as compositions                                            *)
(* ------------------------------------------------------------------------- *)

Lemma s5_fbo_eq : forall s last,
  DL.flush_block_only s last
  = DL.flush_pending (DS.set_block_start (DT.tr_flush_block s (DO.fb_buf s) (DO.fb_len s) last)
                                         (DS.ds_strstart (DT.tr_flush_block s (DO.fb_buf s) (DO.fb_len s) last))).
Proof. reflexivity. Qed.

Lemma rt_fbo_eq : forall t last,
  RD.flush_block_only last t
  = RD.flush_pending (RD.setD_ls (RD.setL_blockstart (RD.ls_strstart (RD.d_ls t)) (RD.d_ls t)) (rt_fb_state t last)).
Proof. reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  The invariant after a flush that leaves output room                   *)
(* ------------------------------------------------------------------------- *)

Lemma bi_flush_bib : forall s, 0 <= DS.ds_bi_buf s < 2 ^ 16 -> 0 <= DS.ds_bi_buf (DT.bi_flush s) < 2 ^ 16.
Proof.
  ltac2:(KReplay.run1 (kr_t_BrFlushBlock ()) [] "p%1p%2p'2g0000g001YS10g0024S11g002PS12g002nS13f0O1O2g004QS14Q13f0O1g004mS15g005JS16g005hS17g006MS18O1O1S19Q16Q17Q17Q17Q17Q18O1O1O1S1:O1S1;O1S1<O2S1=O2O2g0072g007OS1>f1O1Q1<O2S1?g0090S1@Q1@Q10Q11Q12Q13Q1@g009PS1Af0g00;5S1Bg00<WS1Cg00>7S1Dg00?XS1EQ1DQ1Ef3g00A=S1Fg00BTS1Gg00C2S1Hf3O1g00DVS1If3O1g00F6S1Jg00GKS1Kg00GiS1Lf3O1Q16g00IHS1MQ1MQ1MQ1MQ1MQ1MQ1MQ18O1O1O1O1O1O1O1O1S1NO2O1O4O2S1Og00ImS1PQ1IQ1OO1Q16Q18O1O2S1QO2S1RQ1FQ1GQ1HQ1RO1S1SQ1IQ1RO1Q1Jg00JJS1Tg00JjS1UQ1Lf3O1O1Q16Q1:O1S1VO2O1S1WO4O2S1XQ1PQ1IQ1XO1Q16Q18O1O2O2Q12O2Q12O2Q1@Q1Ag00L@S1YQ1VQ1>f3O1O2Q1BQ1CQ1DQ1Ef3Q1FQ1GQ1Hf3O1Q1If3O1Q1JQ1Lf3O1O1O4S1ZO2S1[Q1PQ1IQ1[O1Q16Q18O1O2S1\O2S1]Q1TQ1LQ1]O1S1^Q1VO2O2S1_g00L]S1`Q1>Q1_O1Q1VO2O2S1af3n0100000020100n0100000020101O1S1bO2Q14Q1bQ1=O2O2f0g00M:S1cQ1GQ1PQ1IQ1Ef2Q1FQ1GQ1Hf2O1Q1If2O1Q1JQ1KQ1Lf2O1Q1NO2O1O4O2S1dO1Q16Q18O1O2S1eQ1GQ10Q11Q12Q13Q1BQ1CQ1DQ1EQ1RQ1FQ1GQ1Sf0Q1WO4O2S1fQ1PQ1IQ1fO1Q16Q18O1O2O2Q12O2Q12O2O1S1gO2Q14Q1gQ1=O2O2i201zpB0120Q1cg00MXS1hQ1HQ1dO1S1iQ1hQ10Q11Q12Q13Q1BQ1CQ1DQ1EQ1RQ1FQ1Gf0Q1QQ1WO4O2S1jQ1PQ1IQ1jO1Q16Q18O1O2O2Q12O2Q12O2O1S1kO2Q14Q1kQ1=O2O2i211apB0121Q1cQ1GQ1LQ1CQ1DQ1EQ1DQ1dQ1eO2S1lQ1FQ1GQ1iQ1eQ1JQ1TQ1UQ1Lf2O1O1Q1VO2O1S1mO4O2S1nQ1PQ1IQ1nO1Q16Q18O1O2O2S1oQ12O2S1pO1S1qQ1GQ10Q11Q12f0O2S1rQ14f0Q1=O2S1sO2pB0120S1tQ1cQ1GQ12Q1tg00NkS1uQ19Q1<O2S1vQ14Q12Q19O2S1wQ11Q12Q1<O2Q14Q12Q1=O2S1xpB1000pB1000S1yQ11Q12Q19O2S1zg00OSS1{g00OoS1|Q19Q1<f1O3pB0000i222HapB0122S1}Q1zQ1{Q11Q12Q1=O2pB1000pB1122S1~Q10Q11Q12Q13f4O1O2Q14Q13f4O1Q1=O2Q10Q11Q12Q12O2Q1xO2S20f3Q11Q12Q13f6O1O2S21Q14Q13f7O1Q1=O2S22g00PSS23g00Q3S24O1g00Q_S25Q24O1g00R?S26Q1GO1g00R]S27Q1GO1g00S;S28g00S_S29Q1GO1g00TJS2:g00TiS2;Q2;g00UIS2<g00UiS2=Q29Q1GO1Q2:Q2;Q2;Q2<g00VMS2>Q1Gg00W8S2?Q1GQ12O2S2@g00W[S2AQ2@O4g00XBS2BO7Q2=Q29Q1GO1Q2:Q2;Q2;Q2<Q2>Q1GQ2@g00XbS2Cg00YIS2DQ1GQ2?Q1GQ19O2S2Eg00YlS2FQ1;O1O3S2GO4Q2BO7O7g00ZJQ29Q1GO1Q2<O2S2Hg00Zlf0f2g00[^Q1@g00\8S2IO2g00\XQ1@g00]2f0f2O2Q2IO3dg00]^Q1GQ12f1O3O4S2Ji234__ffpB2123i248__varmappB2124i255__witpB2125Q20f0i267__arithpB2126i272H0pB0127i281HpB0128f1f0O2n2001000000121000000i296__sat0pB2129i2:6__sat1pB212:Q1qg00^=S2KQ1oQ12O2O6Q1LQ1BQ1pQ12O2O1g00_iS2LQ1pQ12O2O6Q1HQ1lO1S2Mg00aWQ1dQ1eO2O6Q1IQ1lO1S2Ng00cIQ1dQ1eO2O6Q10Q11Q12Q13Q1BQ1CQ1DQ1EQ1lQ1FQ1GQ2MQ2NQ1mO4O2S2OQ1PQ1IQ2OO1Q16Q18O1O2O2Q12O2Q12O2O1S2PO2Q14Q2PQ1=O2O2eQ1YQ1VQ1>f2O1O2Q1@Q1@Q10Q11Q12Q13Q1@Q1Af0Q1BQ1CQ1DQ1Ef4Q1FQ1GQ1Hf4O1Q1If4O1Q1JQ1Lf4O1O1O4O2S2QQ1PQ1IQ2QO1Q16Q18O1O2O2S2RQ1TQ1LQ2RO1Q1VO2O2S2SQ1`Q1>Q2SO1Q1VO2O2f4n0100000020100O1S2TO2Q14Q2TQ1=O2O2f0Q1cQ1GQ1LQ1[O1S2UQ1GQ10Q11Q12Q13Q1BQ1CQ2RQ1Tf0Q1VO2S2VO2S2WQ1`Q1>Q2WO1Q1VO2O2O1S2XO2Q14Q2XQ1=O2O2pB0120Q1cQ1GQ1LQ1CQ1]Q1TQ2UQ1VO2S2YO2S2ZO1S2[Q1tQ1cQ1GQ2YQ1tQ1cQ1GQ1Lf3O1Q1GQ10Q11Q12Q2VO2Q14Q2VQ1=O2O2pB0120Q1cQ1Gg00e7Q1Lf3O1Q15Q19Q1VO2S2\O2S2]Q1tg00eTQ11Q12Q2]O2Q14Q2]Q1=O2g00eoQ1Lf3O1Q2\Q1vQ1yQ1}Q1~Q10Q11Q12Q13f5O1O2S2^Q14Q13f5O1Q1=O2S2_Q11Q12Q1Lf6O1O2f4Q11Q12Q13f7O1O2S2`Q14Q13f8O1Q1=O2S2aQ1GQ23Q24O1Q25Q24O1g00fPQ1Gf1O2S2bQ27Q1GO1g00fnS2cQ29Q1GO1Q2:Q2;Q2;Q2<Q2=Q29Q1GO1Q2:Q2;Q2;Q2<Q2>Q1GQ2@Q2Ag00gRQ1GQ18O2S2dO4Q2BO7S2eg00h5S2fQ2;O1Q2eO8Q2HQ2JpB2123pB2124pB2125i2;4__x1pB012;Q1GQ1rQ11Q12f1O2S2gpB1000pB112;f0Q1Lf:O1f2O2pB2126pB0127pB0128f1f0O2n2001000000121000000pB2129pB212:Q1uQ19Q1VO2S2hQ1wQ11Q12Q1VO2S2iQ14Q12Q2\O2S2jpB1000pB1000S2kQ1zQ1{Q1|Q19Q1Vf1O3pB0000pB0122S2lQ1zQ1{Q11Q12Q2\O2pB1000pB1122S2mQ1vQ1yQ1}Q1~Q10Q2`Q22Q2jf6Q11Q12Q13f9O1O2S2nQ14Q13f:O1Q1=O2S2oQ23Q24O1Q25Q24O1Q26Q1GO1Q27Q1GO1Q2=Q29Q1GO1Q2:Q2;Q2;Q2<Q2>Q1GQ2@Q2CQ2DQ1GQ2EQ2FQ1:O1O3S2pO4Q2BO7Q2HQ2JpB2123pB2124pB2125Q2jf0pB2126pB0127pB0128f1f0O2n2001000000121000000pB2129pB212:i2<6__sat2pB212<i2=6__sat3pB212=S2qO4g00hWQ1Lf3O1Q2\Q1=Q2qQ2hQ2kQ2lQ2mQ1vQ1yQ1}Q1~Q10Q2`Q22Q14Q1Lf8O1g00iCQ2\Q1=O2S2rO2f6Q2nQ2oQ1GQ23Q24O1Q25Q24O1Q2bQ27Q1GO1Q2cQ29Q1GO1Q2:Q2;Q2;Q2<Q2=Q29Q1GO1Q2:Q2;Q2;Q2<Q2>Q1GQ2dQ2CQ2GO4Q2BO7S2sQ2fQ2;O1Q2=Q29Q1GO1Q2:Q2;Q2;Q2<Q2>Q1GQ2dQ2Cg00i`Q1GQ2pQ2GO3O4Q2BO7O8Q2HQ2JpB2123pB2124pB2125pB012;Q1GQ1sQ14f1Q2rO2pB1000pB112;f0Q1Lf<O1f1O2pB2126pB0127pB0128f1f0O2n2001000000121000000pB2129pB212:pB212<pB212=O5O4Q1TQ1Lf3O1Q1VO2g00jCQ1Lf3O1Q1VQ1vQ1yQ1}Q1~Q10Q2^Q2_Q2if4Q2`Q2aQ23Q24O1Q25Q24O1Q26Q1GO1Q27Q1GO1Q2=Q29Q1GO1Q2:Q2;Q2;Q2<Q2>Q1GQ2@Q2AQ2?Q1GQ1VO2O4Q2BO7Q2HQ2JpB2123pB2124pB2125Q2if0pB2126pB0127pB0128f1f0O2n2001000000121000000pB2129pB212:O3O6Q2Ug00jlf3Q1ZO2O6Q2[Q2KQ1]Q2YO2O6Q1LQ1BQ2ZQ1`Q1>Q2ZO1Q1VO2S2tO2O1Q2LQ2ZQ2tO2O6Q1^g00l]Q1[Q1\O2O6Q10Q11Q12Q13Q1aO1S2uO2Q14Q2uQ1=O2O2eQ1vQ1yQ1}Q1~Q10Q2^Q2_Q10Q21Q14Q13f6O1Q1=O2O2f4Q2`Q2aQ1GQ23Q24O1Q25Q24O1Q2bQ27Q1GO1Q2cQ29Q1GO1Q2:Q2;Q2;Q2<Q2sQ2fQ2;O1Q2cQ29Q1GO1Q2:Q2;Q2;Q2<Q2eQ2fQ2;O1Q28Q29Q1GO1Q2:Q2;Q2;Q2<Q2eQ2sO7O8O8Q2HQ2JpB2123pB2124pB2125pB012;Q1GQ1sQ2gQ10Q11Q12f2O2Q14f2Q1=O2O2pB1000pB1000pB112;f0Q13f:O1f1f2O3pB2126pB0127pB0128f1f0O2n2001000000121000000pB2129pB212:Q10Q11Q12Q13f3O1O2Q14Q13f3O1Q1=O2O2ei2>1bn0112>01020101pB212>n0112>01020101pB212>Q10Q11Q12Q13Q1@Q1AQ1?Q1BQ1CQ1DQ1EQ1DQ1Ef1Q1FQ1GQ1Hf1O1Q1If1O1Q1JQ1KQ1Lf1O1Q1NO2O1O4O2S2vQ1PQ1IQ2vO1Q16Q18O1O2O2S2wQ1FQ1GQ1HQ2wO1Q1IQ2wO1Q1JQ1TQ1UQ1Lf1O1O1Q1VO2O1O4O2S2xQ1PQ1IQ2xO1Q16Q18O1O2O2Q12O2Q12O2Q1@Q1AQ1YQ1VQ1>f1O1O2Q1BQ1CQ1DQ1Ef1Q1FQ1GQ1Hf1O1Q1If1O1Q1JQ1Lf1O1O1O4O2S2yQ1PQ1IQ2yO1Q16Q18O1O2O2S2zQ1TQ1LQ2zO1Q1VO2O2S2{Q1`Q1>Q2{O1Q1VO2O2f1n0100000020100n0100000020101O1S2|O2Q14Q2|Q1=O2O2eQ10Q11Q12Q13g00nJf1O1O1S2}O2Q14Q2}Q1=O2O2epB0128i2?1spB012?o").
Qed.

Lemma flush_pending_bib : forall s, 0 <= DS.ds_bi_buf s < 2 ^ 16 ->
  0 <= DS.ds_bi_buf (DL.flush_pending s) < 2 ^ 16.
Proof.
  ltac2:(KReplay.run1 (kr_t_BrFlushBlock ()) [] "p%1p%2p'2g0000g001YS10g0024S11g002PS12g002nS13f0O1O2g004QS14Q13f0O1g004mg005JS15g005hS16g006MS17O1O1Q15Q16Q16Q16Q16Q17O1O1O1O1O1O2S18O2O2S19g0102f1f0O2Q10Q11Q12Q13g00nJS1:f1O1O1S1;O2Q14Q1;Q18O2O2g009PS1<Q19g0072S1=g0090S1>g00BTS1?g011_S1@g012<S1Ag013^S1Bf1O1O1S1Cg015;S1Dg00DVS1Ef1O1O1S1FO2Q1CQ1Fn0100000020000Q12O2Q1>Q1>Q10Q11Q12Q13Q1>Q1<f0f3Q1>Q1<Q1=Q1Eg00>7S1Gg016QS1Hg017oS1If3g00ImS1Jg019TS1Kf3O1Q1>Q1?Q1@Q1AQ1Bf3O1O1S1LQ1DQ1Ef3O1O1S1MO2S1NQ1LQ1Mn0100000020000S1OO2O2g01;8S1Pg01<\S1Qg01>@S1RQ1Bf3O1g01?]S1SQ1?g00C2S1Tf3O1Q1Kf3O1Q1OO4O2S1Ug01A6S1VQ1Jg01BLS1WQ1UO1Q1OO2O1O2S1Xg00L]S1YQ1AQ1XO1Q1OO2O2O2S1ZQ1YQ1EQ1ZO1Q1OO2O2S1[O1Q12O2Q1IQ1[Q12O2Q1[n0100000020101n0100000020001O1S1\O2Q14Q1\Q18O2O2f0f1Q1=Q1EQ1GQ1HQ1If2Q1JQ1Kf2O1Q1>Q1?Q1@Q1AQ1Bf2O1O1S1]Q1DQ1Ef2O1O1S1^O2Q1]Q1^n0100000020000S1_O2O2Q1PQ1QQ1RQ1Bf2O1Q1SQ1?Q1Tf2O1Q1Kf2O1Q1_O4O2S1`Q1VQ1JQ1WQ1`O1Q1_O2O1O2S1aQ1YQ1AQ1aO1Q1_O2O2O2S1bQ1YQ1EQ1bO1Q1_O2O2O1Q12O2Q1>Q1>Q10Q11Q12Q13Q1>Q1<f0Q1IQ1GQ1HQ1If4Q1JQ1Kf4O1Q1>Q1?Q1@Q1AQ1Bf4O1O1S1cQ1DQ1Ef4O1O1S1dO2Q1cQ1dn0100000020000S1eO2O2Q1PQ1QQ1RQ1Bf4O1Q1SQ1?Q1Tf4O1Q1Kf4O1Q1eO4O2S1fQ1VQ1JQ1WQ1fO1Q1eO2O1O2S1gQ1YQ1AQ1gO1Q1eO2O2O2S1hQ1YQ1EQ1hO1Q1eO2O2S1iQ12O2Q1in0100000020101O1S1jO2Q14Q1jQ18O2O2f0Q1NQ1>Q1>Q10Q11Q12Q13Q1IQ1GQ1HQ1If5Q1JQ1Kf5O1Q1>Q1?f0Q1AQ1Bf5O1O1S1kQ1DQ1Ef5O1O1S1ln0100000020000S1mO2O2Q1PQ1QQ1RQ1Bf5O1Q1SQ1?Q1Tf5O1Q1Kf5O1Q1mO4O2S1nQ1VQ1JQ1WQ1nO1Q1mO2O1O2S1oQ1YQ1AQ1oO1Q1mO2O2O2S1pQ1YQ1EQ1pO1Q1mO2O2S1qQ12O2O1S1rO2Q14Q1rQ18O2O2f0g00M:S1sQ1?Q1EQ1If4Q1JQ1Kf4O1Q1cO2S1tO2S1uO1S1vQ1?Q10Q11Q12Q13Q1IQ1GQ1HQ1If5Q1JQ1Kf5O1Q1kO2O2Q1PQ1QQ1RQ1Bf5O1Q1SQ1?Q1Tf5O1Q1Kf5O1Q1kO4O2S1wQ1VQ1JQ1WQ1wO1Q1kO2O1O2S1xQ1YQ1AQ1xO1Q1kO2O2O2Q1Yf0Q1kO2O2S1yQ12O2O1S1zO2Q14Q1zQ18O2O2i201zpB0120Q1sQ1?g00GiS1{Q1GQ1HQ1uQ1PQ1QQ1RQ1Bf4O1Q1SQ1?Q1Tf4O1Q1Kf4O1Q1cO4O2S1|Q1VQ1JQ1WQ1|O1Q1cO2O1O2S1}Q1YQ1AQ1}O1Q1cO2O2S1~O2S20Q1YQ1vQ1cO2O2S21O1Q1?Q10Q11Q12f0O2Q14f0Q18O2O2pB0120S22Q1sQ1?Q1Ef4O1Q1?Q10Q11Q12Q1{Q1yO1S23O2Q14Q23Q18O2O2pB0120Q1sQ1?Q1{Q20O1S24Q22Q1sQ1?Q1{Q1uO1S25Q22Q1sQ1?Q1{f4O1Q22f3Q25g01CnS26f4Q1tO2O6Q24g01E_S27Q1uQ1~O2O6S28Q1{Q1GQ20Q1YQ1Ef4O1Q1cO2S29O2O1g00l]S2:Q20Q29O2O6Q1vg01GIS2;f4Q1tO2O6Q1{Q1IQ21Q12O2O1Q26Q21Q12O2O6Q1EQ20O1S2<g01I;S2=Q1uQ1~O2O6Q1sQ1?Q1EQ1If4Q1JQ1Kf4O1Q1dO2S2>O2S2?O1S2@Q1?Q10Q11Q12Q13Q1IQ1GQ1HQ1If5Q1JQ1Kf5O1Q1lO2O2Q1PQ1QQ1RQ1Bf5O1Q1SQ1?Q1Tf5O1Q1Kf5O1Q1lO4O2S2AQ1VQ1JQ1WQ2AO1Q1lO2O1O2S2BQ1YQ1AQ2BO1Q1lO2O2O2Q1Yf0Q1lO2O2S2CQ12O2O1S2DO2Q14Q2DQ18O2O2pB0120Q1sQ1?Q1{Q1GQ1HQ2?Q1PQ1QQ1RQ1Bf4O1Q1SQ1?Q1Tf4O1Q1Kf4O1Q1dO4O2S2EQ1VQ1JQ1WQ2EO1Q1dO2O1O2S2FQ1YQ1AQ2FO1Q1dO2O2S2GO2S2HQ1YQ2@Q1dO2O2S2IO1Q22Q1sQ1?Q1Ef4O1Q1?Q10Q11Q12Q1{Q2CO1S2JO2Q14Q2JQ18O2O2pB0120Q1sQ1?Q1{Q2HO1S2KQ22Q1sQ1?Q1{Q2?O1S2LQ22Q1sQ1?Q1{f4O1Q22f3Q2LQ26f4Q2>O2O6Q2KQ27Q2?Q2GO2O6S2MQ1{Q1GQ2HQ1YQ1Ef4O1Q1dO2S2NO2O1Q2:Q2HQ2NO2O6Q2@Q2;f4Q2>O2O6Q1{Q1IQ2IQ12O2O1Q26Q2IQ12O2O6Q1EQ2HO1S2OQ2=Q2?Q2GO2O6i211bn0112101020101pB2121Q1NQ1>Q1>Q10Q11Q12Q13Q1qO1S2PO2Q14Q2PQ18O2O2f0Q1sQ1?Q24Q22Q28Q1{Q1GQ20Q1YQ2<Q1cO2S2QO2O1Q2:Q20Q2QO2O6Q1sQ1?Q2KQ22Q2MQ1{Q1GQ2HQ1YQ2OQ1dO2S2RO2O1Q2:Q2HQ2RO2O6n0112101020101pB2121n0112101020101pB2121n0112101020001pB2121i221QpB0122i232s1pB0123Q1:f2O1f0O2Q10Q11Q12Q13Q1>Q1<Q1=Q1>Q1?Q1@Q1AQ1Bg01JfS2Sf2O1O1S2TO1S2UQ1DQ1EQ2Sf2O1O1O1S2VO2Q2UQ2Vn0100000020000S2WQ12O2Q2Sf2O1Q1>Q1<Q1=Q1EQ1GQ1HQ1IQ2Sf2O1Q1JQ1KQ2Sf2O1O1S2XQ2WO2O2Q1PQ1QQ1RQ2TQ1SQ1?Q1TQ2Sf2O1O1Q2XQ2WO4O2S2YQ1VQ1JQ1WQ2YO1Q2WO2O1O2S2ZQ1YQ1AQ2ZO1Q2WO2O2O2S2[Q1YQ1EQ2[O1Q2WO2O2S2\O1Q12O2Q1IQ2\Q12O2Q2\n0100000020101n0100000020001O1S2]O2Q14Q2]Q18O2O2eQ10Q11Q12Q13g01L=f2O1O1S2^O2Q14Q2^Q18O2O2epB2122i241HpB0124i251spB0125o").
Qed.

(** The fields [em_core] reads that a [block_start] store and a
    [flush_pending] leave alone. *)
Lemma fp_bs_frame : forall x v,
  let y := DL.flush_pending (DS.set_block_start x v) in
  DS.ds_level y = DS.ds_level x /\ DS.ds_strategy y = DS.ds_strategy x
  /\ DS.ds_lit_bufsize y = DS.ds_lit_bufsize x /\ DS.ds_sym_end y = DS.ds_sym_end x
  /\ DS.ds_sym_next y = DS.ds_sym_next x /\ DS.ds_opt_len y = DS.ds_opt_len x
  /\ DS.ds_static_len y = DS.ds_static_len x
  /\ DS.ds_dyn_ltree_fc y = DS.ds_dyn_ltree_fc x /\ DS.ds_dyn_ltree_dl y = DS.ds_dyn_ltree_dl x
  /\ DS.ds_dyn_dtree_fc y = DS.ds_dyn_dtree_fc x /\ DS.ds_dyn_dtree_dl y = DS.ds_dyn_dtree_dl x
  /\ DS.ds_bl_tree_fc y = DS.ds_bl_tree_fc x /\ DS.ds_bl_tree_dl y = DS.ds_bl_tree_dl x
  /\ DS.ds_bl_count y = DS.ds_bl_count x /\ DS.ds_heap y = DS.ds_heap x /\ DS.ds_depth y = DS.ds_depth x.
Proof.
  intros x v. cbv zeta. rewrite flush_pending_shape. bw6_fields. autorewrite with s5f_block_start.
  repeat split; reflexivity.
Qed.

Lemma em_after_flush : forall s s8 t9 v,
  em_core s ->
  FB.fb_post s 0 s8 \/ FB.fb_post s 1 s8 ->
  DS.ds_level s8 = DS.ds_level s -> DS.ds_strategy s8 = DS.ds_strategy s ->
  DS.ds_lit_bufsize s8 = DS.ds_lit_bufsize s -> DS.ds_sym_end s8 = DS.ds_sym_end s ->
  (* the stream's output fields, through RT *)
  DS.cs_avail_out (DS.ds_strm (DL.flush_pending (DS.set_block_start s8 v))) = RD.zs_availout (RD.d_strm (RD.flush_pending t9)) ->
  DS.cs_total_out (DS.ds_strm (DL.flush_pending (DS.set_block_start s8 v))) = RD.zs_totalout (RD.d_strm (RD.flush_pending t9)) ->
  RD.zs_availout (RD.d_strm t9) = DS.cs_avail_out (DS.ds_strm s) ->
  RD.zs_totalout (RD.d_strm t9) = DS.cs_total_out (DS.ds_strm s) ->
  DS.cs_avail_out (DS.ds_strm (DL.flush_pending (DS.set_block_start s8 v))) <> 0 ->
  em_inv (DL.flush_pending (DS.set_block_start s8 v)).
Proof.
  intros s s8 t9 v H FP E1 E2 E3 E4 HA HT RA RT0 Hav.
  assert (FP' : exists last, FB.fb_post s last s8) by (destruct FP as [FP|FP]; eexists; exact FP).
  destruct FP' as [last FP0].
  destruct FP0 as [_ _ Fstrm Fsn _ Fopt Fstat Flt Fdt Fbt Ftl Ffc Fdl Fdep Fblc Fpend Fpout Fbiv _ Fbib Fpbl Fpbb].
  em_names H.
  set (x := DS.set_block_start s8 v) in *.
  set (y := DL.flush_pending x) in *.
  destruct (fp_bs_frame s8 v) as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11 & G12 & G13 & G14 & G15 & G16).
  fold x y in G1, G2, G3, G4, G5, G6, G7, G8, G9, G10, G11, G12, G13, G14, G15, G16.
  destruct Fstrm as (dt & Hst & Hdt).
  assert (Hx_strm : DS.ds_strm x = DS.cset_data_type (DS.ds_strm s) dt) by (subst x; autorewrite with s5f_block_start; exact Hst).
  assert (Hx_pb : arr_len (DS.ds_pending_buf x) = DS.ds_lit_bufsize s * 4) by (subst x; autorewrite with s5f_block_start; exact Fpbl).
  destruct (flush_pending_drained x) as (D1 & D2 & D3).
  { subst x; autorewrite with s5f_block_start. exact Fpout. }
  { subst x; autorewrite with s5f_block_start. lia. }
  { subst x; autorewrite with s5f_block_start. lia. }
  { subst x; autorewrite with s5f_block_start. exact Fbiv. }
  { exact Hav. }
  fold y in D1, D2, D3.
  destruct (rt_flush_pending_out t9) as (O1 & O2 & O3); [lia|].
  assert (Hy_dt : DS.cs_data_type (DS.ds_strm y) = dt).
  { subst y. destruct (flush_pending_strm_in x) as (_ & _ & _ & _ & _ & S6). rewrite S6, Hx_strm. reflexivity. }
  assert (Hy_pb : arr_len (DS.ds_pending_buf y) = DS.ds_lit_bufsize s * 4) by (subst y; rewrite flush_pending_pb_len; exact Hx_pb).
  destruct (FBT.BQ_fresh y) as ((BQ1 & BQ2 & BQ3 & BQ4) & BN).
  { rewrite G5. exact Fsn. }
  { intros c Hc. rewrite G8. exact (Flt c Hc). }
  { intros d Hd. rewrite G10. exact (Fdt d Hd). }
  { intros b Hb. rewrite G12. exact (Fbt b Hb). }
  split; [|rewrite BN, G3, E3; lia].
  constructor.
  - rewrite G1, E1. exact Elev.
  - rewrite G2, E2. exact Estr.
  - rewrite Hy_dt. exact Hdt.
  - rewrite G3, E3. exact Elbs.
  - rewrite G3, E3. exact Elbs2.
  - rewrite Hy_pb, G3, E3. reflexivity.
  - rewrite G4, G3, E4, E3. exact Esymend.
  - exact D1.
  - exact D2.
  - exact D3.
  - subst y. apply flush_pending_bib. subst x. autorewrite with s5f_block_start. exact Fbib.
  - subst y. apply flush_pending_pbb. subst x. autorewrite with s5f_block_start. exact Fpbb.
  - rewrite HT. lia.
  - rewrite HA. lia.
  - rewrite HA, HT, Hy_pb. lia.
  - exact BQ1.
  - rewrite G3, E3. lia.
  - exact BQ3.
  - exact BQ4.
  - rewrite G6. exact Fopt.
  - rewrite G7. exact Fstat.
  - unfold TM.tree_lens in *. rewrite G8, G9, G10, G11, G12, G13, G14, G15, G16. exact Ftl.
  - intros [| |] i; cbn [DS.tree_fc]; [rewrite G8 | rewrite G10 | rewrite G12]; [apply (Ffc DS.TL) | apply (Ffc DS.TD) | apply (Ffc DS.TB)].
  - intros [| |] i; cbn [DS.tree_dl]; [rewrite G9 | rewrite G11 | rewrite G13]; [apply (Fdl DS.TL) | apply (Fdl DS.TD) | apply (Fdl DS.TB)].
  - rewrite G16. exact Fdep.
  - rewrite G14. exact Fblc.
Qed.

(* ------------------------------------------------------------------------- *)
(* 4.  The two pairs                                                         *)
(* ------------------------------------------------------------------------- *)

Theorem br_flush_block_only : forall s t pre_out pre_in last,
  dst_rel s t pre_out pre_in -> em_core s -> fb_lz t -> 0 <= last <= 1 ->
  dst_rel (DL.flush_block_only s last) (RD.flush_block_only last t) pre_out pre_in
  /\ (DS.cs_avail_out (DS.ds_strm (DL.flush_block_only s last)) <> 0 -> em_inv (DL.flush_block_only s last)).
Proof.
  intros s t pre_out pre_in last Hrel Hem Hlz Hlast.
  pose proof (fb_entry_of s t pre_out pre_in last Hrel Hem Hlz Hlast) as FE.
  destruct (RefDeflSafeE5.FB_CALL_intro OverlayCoreL.overlay_core_proof s last FE) as [_ FP].
  pose proof (br_tr_flush_block s t pre_out pre_in last Hrel Hem Hlz Hlast) as R8.
  rewrite s5_fbo_eq, rt_fbo_eq.
  set (s8 := DT.tr_flush_block s (DO.fb_buf s) (DO.fb_len s) last) in *.
  set (t8 := rt_fb_state t last) in *.
  assert (Hss : DS.ds_strstart s8 = RD.ls_strstart (RD.d_ls t)).
  { destruct R8 as (_ & L8 & _). unfold lz_rel in L8. cbv zeta in L8.
    destruct L8 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Lss & _). exact Lss. }
  rewrite Hss.
  pose proof (dst_block_start s8 t8 pre_out pre_in (RD.ls_strstart (RD.d_ls t)) R8) as R9.
  change (RD.d_ls t8) with (RD.d_ls t) in R9.
  set (t9 := RD.setD_ls (RD.setL_blockstart (RD.ls_strstart (RD.d_ls t)) (RD.d_ls t)) t8) in *.
  set (s9 := DS.set_block_start s8 (RD.ls_strstart (RD.d_ls t))) in *.
  pose proof FP as FP'.
  destruct FP' as [_ _ Fstrm Fsn _ _ _ _ _ _ _ _ _ _ _ Fpend Fpout Fbiv _ _ Fpbl _].
  destruct Fstrm as (dt & Hst & _).
  pose proof Hem as Hem'. em_names Hem'.
  assert (Hsn9 : DS.ds_sym_next s9 = 0) by (subst s9; autorewrite with s5f_block_start; exact Fsn).
  assert (Hfr9 : flush_room s9).
  { right. subst s9. unfold room. autorewrite with s5f_block_start. split; [exact Fpout|]. lia. }
  assert (Hok9 : fp_ok s9).
  { unfold fp_ok. subst s9. autorewrite with s5f_block_start. rewrite Hst, Fpbl. cbn [DS.cs_avail_out DS.cs_total_out DS.cset_data_type].
    lia. }
  pose proof (dst_flush_pending s9 t9 pre_out pre_in R9 Hsn9 Hfr9 Hok9) as R10.
  split; [exact R10|].
  intros Hav.
  pose proof Hrel as (Hg & _ & _ & _ & _ & Hm).
  pose proof R8 as (Hg8 & _).
  unfold geom_rel in Hg, Hg8. cbv zeta in Hg, Hg8.
  destruct Hg as (Glev & Gstr & _ & _ & _ & _ & _ & _ & _ & Glbs & _ & Gse & _).
  destruct Hg8 as (Glev8 & Gstr8 & _ & _ & _ & _ & _ & _ & _ & Glbs8 & _ & Gse8 & _).
  unfold strm_rel in Hm. cbv zeta in Hm. destruct Hm as (_ & _ & _ & _ & _ & _ & _ & Mav & _ & Mtot & _).
  pose proof R10 as (_ & _ & _ & _ & _ & M10). unfold strm_rel in M10. cbv zeta in M10.
  destruct M10 as (_ & _ & _ & _ & _ & _ & _ & Mav10 & _ & Mtot10 & _).
  apply (em_after_flush s s8 t9 (RD.ls_strstart (RD.d_ls t)) Hem).
  - destruct (Z.eq_dec last 0) as [->|N]; [left; exact FP | right; replace last with 1 in FP by lia; exact FP].
  - change (RC.dg_level (RD.d_cfg t8)) with (RC.dg_level (RD.d_cfg t)) in Glev8. congruence.
  - change (RC.dg_strategy (RD.d_cfg t8)) with (RC.dg_strategy (RD.d_cfg t)) in Gstr8. congruence.
  - change (RC.dg_lit_bufsize (RD.d_cfg t8)) with (RC.dg_lit_bufsize (RD.d_cfg t)) in Glbs8. congruence.
  - change (RC.dg_sym_end (RD.d_cfg t8)) with (RC.dg_sym_end (RD.d_cfg t)) in Gse8. congruence.
  - symmetry. exact Mav10.
  - symmetry. exact Mtot10.
  - exact Mav.
  - exact Mtot.
  - exact Hav.
Qed.

Theorem br_flush_block : forall s t pre_out pre_in last,
  dst_rel s t pre_out pre_in -> em_core s -> fb_lz t -> 0 <= last <= 1 ->
  dst_rel (fst (DB.flush_block s last)) (snd (RD.flush_block last t)) pre_out pre_in
  /\ option_map bs_of (snd (DB.flush_block s last)) = fst (RD.flush_block last t)
  /\ (DS.cs_avail_out (DS.ds_strm (fst (DB.flush_block s last))) <> 0 -> em_inv (fst (DB.flush_block s last))).
Proof.
  intros s t pre_out pre_in last Hrel Hem Hlz Hlast.
  destruct (br_flush_block_only s t pre_out pre_in last Hrel Hem Hlz Hlast) as [R E].
  unfold DB.flush_block, RD.flush_block. cbv zeta.
  pose proof R as (_ & _ & _ & _ & _ & M). unfold strm_rel in M. cbv zeta in M.
  destruct M as (_ & _ & _ & _ & _ & _ & _ & Mav & _).
  rewrite Mav.
  destruct (Z.eqb_spec (DS.cs_avail_out (DS.ds_strm (DL.flush_block_only s last))) 0) as [Z0|Z0];
    cbn [fst snd option_map].
  - split; [exact R|]. split; [|intros H; exfalso; exact (H Z0)].
    destruct (Z.eqb_spec last 0) as [->|N]; cbn [negb Z.eqb]; [reflexivity|].
    replace (last =? 0) with false by (symmetry; apply Z.eqb_neq; exact N). reflexivity.
  - split; [exact R|]. split; [reflexivity | exact E].
Qed.

Print Assumptions br_flush_block_only.
Print Assumptions br_flush_block.
