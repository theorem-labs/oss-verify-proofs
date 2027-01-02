(* SPDX-License-Identifier: MIT *)
(** * SwTally — the slow-path walk: geometry pack, the rolling
      hash, token/frequency bookkeeping of the tally macros, and the two
      per-state predicates the lazy loop carries ([SyncOK], [MatchCand]).

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    WHAT LIVES HERE.
      * [GeomOk2]: SwWin's [GeomOk] extended with exactly the section
        hypotheses CresChain's discharged lemmas take (powers of two, masks,
        the hash-shift cover).  All four driver configs satisfy it at
        (wbits, hbits) = (15, 15), by computation through [defl_init2].
      * [h3_roll]: the rolling-hash identity, an instance of CresChain's
        [update_hash_forget].  This is what re-establishes [SyncOK] after
        each insert.
      * [count_L]/[count_D] + [FreqInv]: the tally macros bump exactly the
        frequency of the token they append.  [FreqInv] quantifies ONLY over
        the C-cleared ranges [0, L_CODES) / [0, D_CODES): the slots above
        hold [build_tree]'s internal-node leftovers between blocks
        (Trees.v §5's comment), and nothing reads them before writing.
        This is the frequency half of the tally interface.
      * [tr_tally_lit_step]/[tr_tally_dist_step]: the full effect of one
        tally — the [BufToks] snoc, the frequency bump, the flush flag, and
        the frame of everything untouched.
      * [SyncOK]/[MatchCand]: the [ins_h] synchronisation and the deferred
        lazy-match candidate, in INPUT coordinates (slide-stable). *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import
  Base Chunk Huff DeflateSpec ZBitsOut Trees Deflate CbEmit CresChain CbFold.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import SwWin.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_SwTally () := "K47Corelib4Init5Logic3and01I89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit7SwTally7GeomOk200K:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Chunk8DeflGeom01K47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums8positive03K47Corelib7Numbers7BinNums1Z01I47Corelib4Init5Logic3and00K89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit7SwTally7GeomOk201K89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit5SwWin6GeomOk01I47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02K47Corelib4Init9Datatypes:comparison03C47Corelib4Init5Logic6eq_indI47Corelib4Init5Logic5False00I47Corelib4Init5Logic4True00K47Corelib4Init5Logic4True01C47Corelib4Init5Logic9False_indC56Stdlib6ZArith6BinInt1Z2leC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Chunk9dg_w_sizeK47Corelib4Init5Logic2eq01I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z3powC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Chunk<dg_hash_sizeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Chunk=dg_hash_shiftK47Corelib4Init9Datatypes:comparison01C56Stdlib6ZArith6BinInt1Z3mulC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Chunk:dg_sym_endI47Corelib4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Chunk8DeflGeom00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Chunk:defl_init2K47Corelib7Numbers7BinNums1Z03I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees3TSt00I47Corelib4Init9Datatypes4list00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees3Tok00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees:ts_symnextC56Stdlib6ZArith6BinInt1Z6of_natC47Corelib4Init9Datatypes6lengthI:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel6CbFold7BufToks00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees9ts_symbufC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit7SwTally7FreqInvC56Stdlib6ZArith6BinInt1Z2ltC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees7L_CODESC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees6t_freqC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees8ts_treesC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees4TK_LC56Stdlib6ZArith6BinInt1Z3addC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit7SwTally7count_LI47Corelib4Init9Datatypes4bool00C56Stdlib6ZArith6BinInt1Z3eqbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees9END_BLOCKC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees7D_CODESC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees4TK_DC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit7SwTally7count_DC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base3u16C47Corelib4Init9Datatypes3sndC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees=tr_tally_distC47Corelib4Init9Datatypes3appK47Corelib4Init9Datatypes4list02K:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees3Tok02C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base2u8K47Corelib4Init9Datatypes4list01C47Corelib4Init9Datatypes3fstC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit7SwTally:TallyFrameC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegI46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula04I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op205K47Corelib4Init9Datatypes4unit01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base4zsetC56Stdlib6ZArith6BinInt1Z6shiftrC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base4zarrC47Corelib4Init5Logic8eq_ind_rC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z7mod_modC47Corelib4Init5Logic3notK46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega=RingMicromega3Op201C56Stdlib6ZArith6BinInt1Z4landC56Stdlib6ZArith6BinInt1Z4onesC56Stdlib6ZArith6BinInt1Z9land_onesK46Stdlib9micromega=RingMicromega3Op203C56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z9mod_smallC56Stdlib6ZArith6BinInt1Z7div_posC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extK46Stdlib9micromega6VarMap1t02K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes6option02C56Stdlib6ZArith6BinInt1ZBdiv_lt_upper_boundK46Stdlib9micromega7EnvRing5PExpr05C56Stdlib6ZArith6BinInt1Z?shiftr_div_pow2C56Stdlib6ZArith6BinInt1Z6shiftlC46Stdlib6ZArith4ZdivAZ_div_mod_eq_fullC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegK46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega7EnvRing5PExpr03C56Stdlib6ZArith6BinInt1Z?shiftl_mul_pow2C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base:zset_otherK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees3Tok01C47Corelib4Init5Logic6eq_symK47Corelib4Init9Datatypes4bool02C56Stdlib6ZArith6BinInt1Z7eqb_neqC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base9zset_sameC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel6CbFold6tok_atC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees8set_treeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees9t_setfreqC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees6d_codeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees;length_codeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees8LITERALSC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees;set_symnextC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees:set_symbufC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel6CbFold<buftoks_snocC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel6CbFold>buftoks_stableK46Stdlib9micromega5Tauto8GFormula05C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees5tr_fcK46Stdlib9micromega7EnvRing5PExpr04C56Stdlib6ZArith6BinInt1Z6eq_decI47Corelib4Init6Specif7sumbool00C89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit7SwTally>count_L_nonnegC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit7SwTally>count_L_le_lenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base6u16_idC56Stdlib6ZArith6BinInt1Z8eqb_reflC57Corelib7BinNums6IntDef1Z3addC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit7SwTally;count_L_appK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees4Tree01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees5tr_dlI:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees4Tree00C89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit7SwTally>count_D_nonnegC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit7SwTally>count_D_le_lenC57Corelib7BinNums6IntDef1Z3subC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit7SwTally;count_D_appC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees5TK_BLC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees:ts_maxcodeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees:ts_blcountC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees7ts_heapC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees:ts_heaplenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees:ts_heapmaxC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees8ts_depthC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees9ts_optlenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees:ts_statlenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees:ts_matchesI:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8ZBitsOut2BW00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees5ts_bwK47Corelib4Init9Datatypes4prod01".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Local Ltac tsimp :=
  cbn [ts_trees ts_maxcode ts_blcount ts_heap ts_heaplen ts_heapmax ts_depth
       ts_symbuf ts_symnext ts_optlen ts_statlen ts_matches ts_bw
       set_trees set_maxcode set_blcount set_heap set_heaplen set_heapmax
       set_depth set_symbuf set_symnext set_optlen set_statlen set_matches
       set_bw set_tree set_max
       t_freq t_setfreq tr_fc tr_dl fst snd].

(** ** 1. The geometry pack *)

Record GeomOk2 (g : DeflGeom) (wbits hbits : Z) : Prop := mkGeomOk2 {
  g2_geom  : GeomOk g;
  g2_wb0   : 0 <= wbits;
  g2_hb0   : 0 <= hbits;
  g2_hb8   : 8 <= hbits;
  g2_ws    : dg_w_size g = 2 ^ wbits;
  g2_wm    : dg_w_mask g = dg_w_size g - 1;
  g2_hs    : dg_hash_size g = 2 ^ hbits;
  g2_hm    : dg_hash_mask g = dg_hash_size g - 1;
  g2_sh0   : 0 <= dg_hash_shift g;
  g2_cover : hbits <= 3 * dg_hash_shift g;
  g2_u16   : 2 * dg_w_size g <= 65536;
  (* the sym_buf capacity: a 3-multiple (the flush flag tests EQUALITY, so
     a non-multiple would let symnext step past it), small enough that the
     u16-truncated frequencies are exact *)
  g2_se_lo  : 3 <= dg_sym_end g;
  g2_se_hi  : dg_sym_end g <= 196599;
  g2_se_mod : (dg_sym_end g) mod 3 = 0
}.

(** All four driver configs, through [defl_init2], at (15, 15). *)
Example swtally_geom2_zr :
  match defl_init2 (-1) 8 15 8 0, defl_init2 1 8 (-15) 8 0,
        defl_init2 9 8 31 8 0, defl_init2 0 8 15 8 0 with
  | Some g1, Some g2, Some g3, Some g4 =>
      GeomOk2 g1 15 15 /\ GeomOk2 g2 15 15
      /\ GeomOk2 g3 15 15 /\ GeomOk2 g4 15 15
  | _, _, _, _ => False
  end.
Proof.
  ltac2:(KReplay.run1 (kr_t_SwTally ()) [] "p%1p%2p'2g0000S10g000KS11g001]S12g003<S13g003ZS14g004?S15g004dS16O1O1O1g005IS17Q13Q16O1Q13Q15Q15Q15Q16O1O1O1S18O1S19Q13Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q16O1O1S1:O1S1;O1S1<O1S1=O1S1>O1S1?O1O1S1@O1O1O1S1AO1O1S1BO1S1CO1S1DQ13Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q18O1S1EO1S1FO1O1O1O1O1O1O1O1O1O1S1GQ13Q14Q1CO1O1S1HQ19Q1DQ1GQ13Q15Q14Q16O1O1S1IO1S1JQ13Q1BO1S1KQ1HQ1HQ1KQ13Q15Q14Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q1IO1O1O1O1O1O1O1O1O1O1O1O1O1S1LO1S1MQ13Q14Q15Q14Q15Q15Q15Q15Q15Q14Q1FO1O1O1O1O1O1O1O1O1O1S1NQ13Q1;O1S1OQ13Q1<O1Q13Q1?O1S1PQ1POES1QQ19Q19O3g005gS1RQ11Q12Q13Q16O1Q17Q17Q19Q1DQ1GQ1HQ19Q1DQ1GQ1JQ1KQ1HQ1HQ1KQ1MQ1NQ13Q1:O1S1SQ1SQ1OQ1SOES1TQ19Q19O3S1UQ1RQ11Q12Q13Q15Q1:O1O1S1VQ17Q13Q14Q16O1O1S1WQ19Q1DQ1GQ1HQ19Q1DQ1GQ1JQ1KQ1HQ1HQ1KQ1MQ1NQ13Q1=O1Q13Q14Q15Q1>O1O1O1S1XQ1XQ13Q1AO1OES1YQ19Q19O3S1ZQ11Q12Q17Q17Q13Q16O1Q19Q1DQ1GQ1HQ19Q1DQ1GQ1JQ1KQ1HQ1HQ1KQ1MQ1NQ17Q17Q17Q17OES1[Q19Q19O3S1\O2S1]O2g006BS1^Q1QQ19Q19g007TS1_Q1Qg008cS1`g009=S1ag009cS1bg00:IS1cO3g00:oS1dQ1aQ1bQ1aQ1ap-0f0g00;KS1eg00;hS1fQ1ei201cn011200003000000i211epB0121g00<DS1gQ1cf0O6Q1eg00<`Q1ef0O2S1hi222H0pB2122i231HpB0123S1ig00=?S1jQ13Q1@O1S1kg00=[S1lQ1QO1S1mO2dg00?9S1nQ1aQ1bO2S1oQ1ng00?SS1pg00@1S1qQ1mQ13Q14Q15Q15Q1=O1O1O1O1S1rO2O2O4Q1iQ1jQ17Q19O2dS1sQ1sQ1iQ1jQ1OQ19O2dS1tQ1nQ1pg00@NQ1WQ19O2O2S1uQ1nQ1pQ1qQ1mQ13Q16O1O2O2Q1uQ1nQ1pQ1qg00@kS1vQ1QO1Q13Q16O1O2O2Q1iQ1jQ17g00BLS1wQ1QO1S1xO2dQ1`Q1ag00CnS1yQ1cO3Q1dQ1aQ1yQ1aQ1ap-0f0Q1fQ1eQ1en011200003000000pB0121Q1gQ1cf0O6Q1eQ1hpB2122pB0123S1zQ1jQ19g00DTS1{Q13Q15Q16O1O1S1|Q1xO2O2dQ1zQ1jQ1{Q1WQ1mO2Q1HO2dQ1iQ1jQ1|g00E1S1}Q1QO1S1~O2dQ1iQ1jQ1~Q13Q15Q15Q1LO1O1O1S20O2dQ1nQ1pQ17O2S21OAQ10Q1UQ1]Q1^Q1TQ19Q19Q1_Q1TQ1iQ1jQ1kQ1lQ1TO1S22O2dQ1oQ1nQ1pQ1qQ22Q1rO2O2O4Q1sQ1sQ1tQ1uQ1nQ1pQ1qQ22Q13Q16O1O2O2Q1uQ1nQ1pQ1qQ1vQ1TO1Q13Q16O1O2O2Q1iQ1jQ17Q1wQ1TO1S23O2dQ1zQ1jQ19Q1{Q1|Q23O2O2dQ1zQ1jQ1{Q1WQ22O2Q1HO2dQ1iQ1jQ1|Q1}Q1TO1S24O2dQ1iQ1jQ24Q20O2dQ21OAQ10Q1ZQ1\Q1^Q1YQ19Q19Q1_Q1YQ1iQ1jQ1kQ1lQ1YO1S25O2dQ1oQ1nQ1pQ1qQ25Q1rO2O2O4Q1sQ1sQ1tQ1uQ1nQ1pQ1qQ25Q13Q16O1O2O2Q1uQ1nQ1pQ1qQ1vQ1YO1Q13Q16O1O2O2Q1iQ1jQ17Q1wQ1YO1S26O2dQ1zQ1jQ19Q1{Q1|Q26O2O2dQ1zQ1jQ1{Q1WQ25O2Q1HO2dQ1iQ1jQ1|Q1}Q1YO1S27O2dQ1iQ1jQ27Q20O2dQ21OAQ1^Q1[Q19Q19Q1_Q1[Q1iQ1jQ1kQ1lQ1[O1S28O2dQ1oQ1nQ1pQ1qQ28Q1rO2O2O4Q1sQ1sQ1tQ1uQ1nQ1pQ1qQ28Q13Q16O1O2O2Q1uQ1nQ1pQ1qQ1vQ1[O1Q13Q16O1O2O2Q1iQ1jQ17Q1wQ1[O1S29O2dQ1zQ1jQ19Q1{Q1|Q29O2O2dQ1zQ1jQ1{Q1WQ28O2Q1HO2dQ1iQ1jQ1|Q1}Q1[O1S2:O2dQ1iQ1jQ2:Q20O2dQ21OAO4O4O4g00FPS2;g00G2S2<p-0g00HQS2=g00J0S2>Q16O1Q1OQ19Q1OQ17O5Q2;Q2<p-0Q2=Q13Q16O1Q1OQ2>Q18O1Q1OQ17O5Q2;Q2<p-0Q2=Q1VQ1OQ13Q1EO1Q1OQ17O5Q2;Q2<p-0Q2=Q17Q1OQ19Q1OQ17O5Q1RQ11f3Q19Q19O3Q1RQ11f2Q19Q19O3Q1RQ11f1Q19Q19O3Q11f0Q19Q19O3O2O2O2Q1ei241xi252g4n10112400021112500Q1ei262g3n10112400021112600Q1ei272g2n10112400021112700Q1ei282g1n10112400021112800do").
Qed.

(** ** 2. The rolling hash *)

Lemma h3_roll : forall g wbits hbits w p,
  GeomOk2 g wbits hbits ->
  update_hash g (h3 g w p) (w (p + 3)) = h3 g w (p + 1).
Proof.
  intros g wbits hbits w p Hg.
  unfold h3.
  replace (p + 1 + 1) with (p + 2) by lia.
  replace (p + 1 + 2) with (p + 3) by lia.
  apply (update_hash_forget g hbits (g2_hb0 _ _ _ Hg) (g2_sh0 _ _ _ Hg)).
  - rewrite (g2_hm _ _ _ Hg), (g2_hs _ _ _ Hg). reflexivity.
  - exact (g2_cover _ _ _ Hg).
Qed.

(** ** 3. Token counting and the frequency invariant *)

Fixpoint count_L (i : Z) (toks : list Tok) : Z :=
  match toks with
  | [] => 0
  | TLit b :: r =>
      (if Z.eqb b i then 1 else 0) + count_L i r
  | TMatch len dist :: r =>
      (if Z.eqb (length_code (len - 3) + LITERALS + 1) i then 1 else 0)
      + count_L i r
  end.

Fixpoint count_D (i : Z) (toks : list Tok) : Z :=
  match toks with
  | [] => 0
  | TLit _ :: r => count_D i r
  | TMatch len dist :: r =>
      (if Z.eqb (d_code (dist - 1)) i then 1 else 0) + count_D i r
  end.

Lemma count_L_app : forall i t1 t2,
  count_L i (t1 ++ t2) = count_L i t1 + count_L i t2.
Proof.
  intros i t1 t2. induction t1 as [|[b|len dist] r IH]; cbn [count_L app];
    lia.
Qed.

Lemma count_D_app : forall i t1 t2,
  count_D i (t1 ++ t2) = count_D i t1 + count_D i t2.
Proof.
  intros i t1 t2. induction t1 as [|[b|len dist] r IH]; cbn [count_D app];
    lia.
Qed.

Lemma count_L_nonneg : forall i toks, 0 <= count_L i toks.
Proof.
  intros i toks. induction toks as [|[b|len dist] r IH]; cbn [count_L];
    try destruct (Z.eqb _ i); lia.
Qed.

Lemma count_D_nonneg : forall i toks, 0 <= count_D i toks.
Proof.
  intros i toks. induction toks as [|[b|len dist] r IH]; cbn [count_D];
    try destruct (Z.eqb _ i); lia.
Qed.

Lemma count_L_le_len : forall i toks,
  count_L i toks <= Z.of_nat (length toks).
Proof.
  intros i toks. induction toks as [|[b|len dist] r IH];
    cbn [count_L length]; try destruct (Z.eqb _ i); lia.
Qed.

Lemma count_D_le_len : forall i toks,
  count_D i toks <= Z.of_nat (length toks).
Proof.
  intros i toks. induction toks as [|[b|len dist] r IH];
    cbn [count_D length]; try destruct (Z.eqb _ i); lia.
Qed.

(** The tally macros bump only in-range indices; [FreqInv] therefore
    characterises exactly the C-cleared ranges.  Frequencies pass through
    [u16] at every write ([t_setfreq], zlib's [ush] slot), so the invariant
    is honest only while the token count stays far below 65535 — the walk
    carries [symnext <= sym_end = 49149], comfortably inside. *)
Definition FreqInv (toks : list Tok) (ts : TSt) : Prop :=
  (forall i, 0 <= i < L_CODES ->
     t_freq (ts_trees ts TK_L) i
     = count_L i toks + (if Z.eqb i END_BLOCK then 1 else 0))
  /\ (forall i, 0 <= i < D_CODES ->
     t_freq (ts_trees ts TK_D) i = count_D i toks).

Lemma tree_zero_freq_spec : forall n i0 t j,
  t_freq (tree_zero_freq n i0 t) j
  = if (Z.leb i0 j) && (Z.ltb j (i0 + Z.of_nat n))
    then 0 else t_freq t j.
Proof.
  induction n as [|n IH]; intros i0 t j; cbn [tree_zero_freq].
  - destruct (Z.leb_spec i0 j) as [H1|H1];
      destruct (Z.ltb_spec j (i0 + Z.of_nat 0)) as [H2|H2];
      cbn [andb]; try reflexivity; lia.
  - rewrite IH.
    destruct (Z.eq_dec j i0) as [->|Hne].
    + destruct (Z.leb_spec (i0 + 1) i0) as [H1|H1]; [lia|].
      destruct (Z.ltb_spec i0 (i0 + 1 + Z.of_nat n)) as [H2|H2]; [|lia].
      cbn [andb].
      destruct (Z.leb_spec i0 i0) as [H3|H3]; [|lia].
      destruct (Z.ltb_spec i0 (i0 + Z.of_nat (S n))) as [H4|H4]; [|lia].
      cbn [andb].
      unfold t_setfreq, t_freq. cbn [tr_fc].
      now rewrite zset_same.
    + assert (Hz : t_freq (t_setfreq t i0 0) j = t_freq t j).
      { unfold t_setfreq, t_freq. cbn [tr_fc].
        now rewrite zset_other by lia. }
      rewrite Hz.
      destruct (Z.leb_spec (i0 + 1) j) as [H1|H1];
        destruct (Z.ltb_spec j (i0 + 1 + Z.of_nat n)) as [H2|H2];
        destruct (Z.leb_spec i0 j) as [H3|H3];
        destruct (Z.ltb_spec j (i0 + Z.of_nat (S n))) as [H4|H4];
        cbn [andb]; try reflexivity; lia.
Qed.

(** [init_block] establishes the invariant for the empty token list. *)
Lemma freqinv_init_block : forall ts, FreqInv [] (init_block ts).
Proof.
  intros ts. unfold init_block. cbv zeta.
  split; intros i Hi; tsimp.
  - (* TK_L: two set_tree layers above it (TK_D, TK_BL), then the write *)
    unfold TK_BL, TK_D, TK_L in *. cbn [Z.eqb Pos.eqb].
    unfold t_setfreq, t_freq. cbn [tr_fc].
    destruct (Z.eq_dec i END_BLOCK) as [->|Hne].
    + rewrite zset_same.
      unfold END_BLOCK. cbn [Z.eqb Pos.eqb count_L]. reflexivity.
    + rewrite zset_other by congruence.
      change (t_freq (tree_zero_freq (Z.to_nat L_CODES) 0 (ts_trees ts 0)) i)
        with (t_freq (tree_zero_freq (Z.to_nat L_CODES) 0 (ts_trees ts 0)) i).
      rewrite tree_zero_freq_spec.
      replace ((0 <=? i) && (i <? 0 + Z.of_nat (Z.to_nat L_CODES)))
        with true
        by (symmetry; apply andb_true_iff; split;
            [apply Z.leb_le; lia
            | apply Z.ltb_lt; unfold L_CODES in *; lia]).
      cbn [count_L].
      replace (Z.eqb i END_BLOCK) with false
        by (symmetry; apply Z.eqb_neq; exact Hne).
      reflexivity.
  - unfold TK_BL, TK_D, TK_L in *. cbn [Z.eqb Pos.eqb].
    rewrite tree_zero_freq_spec.
    replace ((0 <=? i) && (i <? 0 + Z.of_nat (Z.to_nat D_CODES)))
      with true
      by (symmetry; apply andb_true_iff; split;
          [apply Z.leb_le; lia
          | apply Z.ltb_lt; unfold D_CODES in *; lia]).
    reflexivity.
Qed.

(** ** 4. What everything else in [TSt] does across a tally: nothing *)

Definition TallyFrame (ts ts' : TSt) : Prop :=
  ts_trees ts' TK_BL = ts_trees ts TK_BL
  /\ ts_maxcode ts' = ts_maxcode ts
  /\ ts_blcount ts' = ts_blcount ts
  /\ ts_heap ts' = ts_heap ts
  /\ ts_heaplen ts' = ts_heaplen ts
  /\ ts_heapmax ts' = ts_heapmax ts
  /\ ts_depth ts' = ts_depth ts
  /\ ts_optlen ts' = ts_optlen ts
  /\ ts_statlen ts' = ts_statlen ts
  /\ ts_matches ts' = ts_matches ts
  /\ ts_bw ts' = ts_bw ts.

(** ** 5. The two tally steps *)

Lemma tr_tally_lit_step : forall c sym_end ts toks,
  0 <= ts_symnext ts ->
  Z.of_nat (length toks) <= 65533 ->
  BufToks (ts_symbuf ts) 0 (ts_symnext ts) toks ->
  FreqInv toks ts ->
  BufToks (ts_symbuf (snd (tr_tally_lit c sym_end ts))) 0
          (ts_symnext (snd (tr_tally_lit c sym_end ts)))
          (toks ++ [TLit (u8 c)])
  /\ ts_symnext (snd (tr_tally_lit c sym_end ts)) = ts_symnext ts + 3
  /\ FreqInv (toks ++ [TLit (u8 c)]) (snd (tr_tally_lit c sym_end ts))
  /\ fst (tr_tally_lit c sym_end ts) = Z.eqb (ts_symnext ts + 3) sym_end
  /\ TallyFrame ts (snd (tr_tally_lit c sym_end ts)).
Proof.
  intros c sym_end ts toks Hsn Hlen Hbuf [HfL HfD].
  unfold t_freq, TK_L, TK_D in HfL, HfD.
  assert (Hu8 : 0 <= u8 c < 256)
    by (unfold u8; apply Z.mod_pos_bound; lia).
  unfold tr_tally_lit. cbv zeta. tsimp.
  set (sn := ts_symnext ts) in *.
  set (sb' := zset (zset (zset (ts_symbuf ts) sn 0) (sn + 1) 0)
                (sn + 2) (u8 c)).
  assert (Hagree : forall i, 0 <= i < sn -> sb' i = ts_symbuf ts i).
  { intros i Hi. unfold sb'. rewrite !zset_other by lia. reflexivity. }
  assert (Htok : tok_at sb' sn = TLit (u8 c)).
  { unfold tok_at, cb_dist, cb_lc, sb'.
    rewrite (zset_other _ (sn + 2) _ (sn + 1)) by lia.
    rewrite (zset_same _ (sn + 1)).
    rewrite (zset_other _ (sn + 2) _ sn) by lia.
    rewrite (zset_other _ (sn + 1) _ sn) by lia.
    rewrite (zset_same _ sn).
    cbn [Z.land].
    rewrite zset_same.
    reflexivity. }
  repeat split.
  - (* BufToks *)
    rewrite <- Htok.
    apply buftoks_snoc.
    apply (buftoks_stable (ts_symbuf ts)); [exact Hbuf|].
    intros i Hi. apply Hagree. lia.
  - (* FreqInv, L side *)
    intros i Hi. tsimp.
    unfold TK_L. cbn [Z.eqb Pos.eqb].
    unfold t_setfreq, t_freq. cbn [tr_fc].
    rewrite count_L_app. cbn [count_L].
    destruct (Z.eq_dec (u8 c) i) as [E|Hne].
    + rewrite E, zset_same, (HfL i Hi), Z.eqb_refl.
      pose proof (count_L_nonneg i toks).
      pose proof (count_L_le_len i toks).
      destruct (Z.eqb i END_BLOCK); rewrite u16_id by lia; lia.
    + rewrite zset_other by congruence.
      rewrite (HfL i Hi).
      replace (Z.eqb (u8 c) i) with false
        by (symmetry; apply Z.eqb_neq; exact Hne).
      lia.
  - (* FreqInv, D side: TK_D untouched *)
    intros i Hi. tsimp.
    unfold TK_D, TK_L. cbn [Z.eqb Pos.eqb].
    rewrite count_D_app. cbn [count_D].
    unfold t_freq.
    rewrite (HfD i Hi). lia.
Qed.

Lemma tr_tally_dist_step : forall distance length0 sym_end ts toks,
  0 <= ts_symnext ts ->
  Z.of_nat (length toks) <= 65533 ->
  BufToks (ts_symbuf ts) 0 (ts_symnext ts) toks ->
  FreqInv toks ts ->
  1 <= u16 distance ->
  BufToks (ts_symbuf (snd (tr_tally_dist distance length0 sym_end ts))) 0
          (ts_symnext (snd (tr_tally_dist distance length0 sym_end ts)))
          (toks ++ [TMatch (u8 length0 + 3) (u16 distance)])
  /\ ts_symnext (snd (tr_tally_dist distance length0 sym_end ts))
       = ts_symnext ts + 3
  /\ FreqInv (toks ++ [TMatch (u8 length0 + 3) (u16 distance)])
             (snd (tr_tally_dist distance length0 sym_end ts))
  /\ fst (tr_tally_dist distance length0 sym_end ts)
       = Z.eqb (ts_symnext ts + 3) sym_end
  /\ TallyFrame ts (snd (tr_tally_dist distance length0 sym_end ts)).
Proof.
  ltac2:(KReplay.run1 (kr_t_SwTally ()) [] "p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g00?SS10Q10Q10g00JNS11g00KhS12g00LHS13O1g00=?S14g005IS15g00MbS16f1O1O2Q14g00OAS17g00OaS18Q13f1O2O1g003<S19g004?S1:g003ZS1;Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:g004dS1<O1O1O1O1O1O1O1S1=O1O1O1O1O1O1O1O1O1S1>O2g00PAS1?g00Q`S1@f3O1Q15Q16f3O1f2O4g00S>S1Af3f4O2g005gS1BQ10Q1BQ14Q15f0O2S1Cg00TNS1Df0g00TjS1EO2O2S1Fg008cS1GQ10g00VFS1Hg00WaS1If7g00Y>S1JO2f1O2g00ZWS1Kg00[4S1Lf1f6O2g00\DS1MQ10g00\dS1Nf1g00]AS1OO2Q19Q1<O1Q15n0100000020000S1PO2O3pB1000i201ipB1120Q10Q1BQ1CQ1Df0g00^_S1QO2O2S1RQ1GQ10Q1HQ1If7g00`;S1SO2f1O2g00aTS1Tf1f6O2O3pB1000pB1120Q14Q19Q1<O1g00bdS1Uf9O1O2Q1BQ1?Q1@g00d;S1VQ1MQ11g00dXS1Wf:f9f8f7O4S1XO3S1YO1Q15Q16Q1YO1S1Zg00f:S1[Q13f6g00fWS1\Q13g00g7S1]Q1Kg00hQS1^f9O1Q19Q1:Q1<O1O1S1_O2Q1Uf:O1O2g00igS1`Q13O1O3O3S1aO4Q1BQ1GQ10Q1ZQ1KQ16f7O1Q1_O2S1bO3Q1BQ1AQ1aQ1YO2Q1BQ1GQ1Mg00jGS1cQ1MQ11Q1XO3Q1NQ1bf8O2O3g00jdS1df7Q1YO2O2O2O2O2pB1000f0Q10Q1FQ1GQ10Q1HQ1If9Q1JO2f1O2Q1KQ1Lf1f8O2Q1PO2O3pB1000pB1120Q10Q1RQ1GQ10Q1HQ1If:Q1SO2f1O2Q1Tf1f9O2O3pB1000pB1120Q14Q19Q1<O1Q1Uf<O1O2g00l7S1ef<Q19Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1<O1O1O1S1fO1O1O1O1O1S1gO1S1hg00l^S1iQ18Q13f9O2S1jO1Q14Q15Q17Q1jO1O2Q1`g00mCS1kO1Q12Q1kO1g00moS1lQ10O1g00nMS1mQ10O1g00nkS1ng00oOS1oQ10O1g010:S1pg010YS1qQ1qg0119S1rg011YS1sQ10g012DS1tQ10Q15O2S1ug012gS1vQ1tQ10Q1hO2S1wO4g013NS1xO7g013nQ1oQ10O1Q1rO2S1yg014Pf0f2g00?9S1zQ1Mg015BS1{O2Q1GQ1Mg015bf0f2O2Q1{O3dg016NQ10Q15f1O3O4S1|i214__ffpB2121i228__varmappB2122i235__witpB2123Q1DQ15Q1hO2S1}f0i247__arithpB2124S1~i254cstrpB2125O3Q1BQ14Q15Q1^f<O1O2Q1DQ1^f<O1Q1hO2O2S20eQ20Q1ef>Q19Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1gO1O1O1O1O1O1O1O1O1S21Q1iQ18Q13f:O2S22O1Q14Q15Q17Q22O1O2Q1BQ14Q15Q1^f>O1O2Q1DQ1^f>O1Q1hO2Q1DQ15Q21O2S23f1Q14Q15Q1^f@O1O2Q1DQ1^fAO1Q1hO2Q1`Q1kO1Q12Q1kO1Q1lQ10O1Q1mQ10O1Q1nQ1oQ10O1Q1pQ1qQ1qQ1rQ1sQ10Q1uQ1vQ1tQ10Q21O2S24O4Q1xO7Q1yQ1|pB2121pB2122pB2123Q23f0pB2124i262H0pB0126i271HpB0127f1f0O2n2001000000121000000pB2125O3Q1BQ14Q15Q1Uf>O1O2Q1DQ1Uf>O1Q21O2O2S25eQ25Q16f<O1Q10Q1Uf@O1Q10g016mS26Q26Q26Q1@f>O1f1Q1^f0O1O3Q1Kf1Q19Q1<O1O2Q1^g018ES27f0Q19Q1fO1S28O2O1O3Q1Kf1Q19Q1;Q1<O1O1S29O2Q1^f@O1O3g018eS2:g01:=S2;Q10g01:[S2<Q2<f1Q1hO2S2=g00@NQ29Q28O2S2>O2Q10Q1GQ10f0Q2<f2Q1hO2O3i281zpB0128S2?Q2;Q10Q2=Q2?Q1zQ10Q2=O2Q2<Q2=Q1hO2g01;;S2@f1Q1hQ1zQ10Q1UfBO1O2Q1GQ10f1Q1UfBO1O3S2AeS2BQ2AQ1zQ10Q16f@O1O2Q1GQ10f3Q16f@O1O3S2CeS2DQ2CQ1iQ18Q13f@O2S2EO1S2FQ14Q15Q17Q2EO1O2S2GQ1BQ14Q15f4O2S2HQ1Df4Q21O2S2Ig01;\S2JQ1GQ10Q1hQ15O3S2KO1S2Lf6Q14Q15f6O2S2MQ1Df7Q21O2S2NQ1BQ14Q15Q1^fHO1O2S2OQ1DQ1^fHO1Q1hO2S2PQ2Lf;Q14Q15Q1^fJO1O2S2QQ1DQ1^fKO1Q1hO2S2RQ1`Q1kO1Q12Q1kO1Q1lQ10O1Q1mQ10O1g01<5S2SQ1oQ10O1Q1pQ1qQ1qQ1rQ1nQ1oQ10O1Q1pQ1qQ1qQ1rQ1sQ10Q1wg01<YS2TQ1uO4Q1xO7O6S2UQ1yQ1|pB2121pB2122pB2123Q2Kg00;KS2VpB1000S2Wf0pB2124S2Xi292H2pB0129i2:2H1pB012:f1f0O2n2001000000121000000pB0126pB0127f1f0O2n2001000000121000000pB2125i2;6heq_snpB212;i2<6heq_ddpB212<O3O6g01=@S2YQ2=g01=^Q28O1S2ZO2g01><S2[Q2=Q28Q2BQ2AQ2DQ2CQ2FQ2GQ1BQ2HQ2IQ14Q15Q28O2S2\f6Q2MQ2NQ1BQ2OQ2PQ2\f;Q2QQ2RQ1`Q1kO1Q12Q1kO1Q1lQ10O1Q1mQ10O1Q1nQ1oQ10O1Q1pQ1qQ1qQ1rQ1sQ10Q1ug01>_S2]Q1tQ10Q28O2O4Q1xO7Q1yQ1|pB2121pB2122pB2123Q2\f0pB2124S2^pB0129pB012:f1f0O2n2001000000121000000pB0126pB0127f1f0O2n2001000000121000000pB2125pB212;pB212<O3O6Q1GQ10Q2YQ1^f1O1Q19Q1=O1S2_O2Q2=O3S2`eQ2`Q2;Q10Q2<Q2<Q27f2Q28O2S2aQ1hO2S2bQ2>O2Q10Q1GQ10f0g01?FS2cf3Q1hO2S2dO3pB0128S2eQ2;Q10Q2bQ2eQ2;Q10Q2cf2Q2>O2Q10Q1GQ10Q2<f0Q1hO2Q2dO3pB0128g01?cQ2cf2Q1hO2S2fQ1hg0000S2gQ14Q15Q2fO2Q1DQ2fQ1hO2g01@Ff2Q1hQ1zQ10Q1UfCO1O2Q1GQ10f2Q1UfCO1O3S2heS2iQ2hQ1zQ10Q16fAO1O2Q1GQ10f4Q16fAO1O3S2jeS2kQ2jQ1iQ18Q13fAO2S2lO1S2mQ14Q15Q17Q2lO1O2S2ng01@gS2of5Q1hO2S2pQ14Q15f5O2Q14Q15Q1hO2S2qQ14Q15Q2<f7Q1hO2S2rO2pB1000pB1000S2sg01AXS2tf6Q1hO2S2uQ2LQ1GQ10f7Q1Kg00DTS2vQ1hQ2cf7Q1hO2O2Q2rO2O3pB1000S2wQ1ef7Q1hO2S2xQ1}Q1BQ14Q15Q2<f8Q1hO2S2yO2S2zQ1DQ2yQ1hO2O2pB1000S2{g01B9S2|f8Q1hO2S2}Q1DQ1hQ15O2S2~Q1BQ1DQ1hQ2<f9Q1hO2S30O2Q14Q30Q15O2O2pB1000S31g01B`S32f9Q1hO2S33Q2KQ1GQ10Q2cf:Q1hO2S34Q15O3pB1000S35g01CFS36f:Q1hO2S37Q2KQ1GQ10Q2<f;Q1hO2S38f;O3pB1000S39Q2cf;Q1hO2S3:Q10Q2<f<Q1hO2S3;Q10Q1BQ14Q15f=O2S3<Q1Df=Q21O2S3=Q14Q15f>O2S3>f?Q14Q15f?O2S3?Q1Df@Q21O2S3@Q1BQ14Q15Q1^fQO1O2S3AQ1DQ1^fQO1Q1hO2S3BQ14Q15fBO2S3CfDQ14Q15Q1^fSO1O2S3DQ1DQ1^fTO1Q1hO2S3Ef?f5O1Q2qQ14Q15f9O2S3FpB1000S3GQ10Q1`Q1kO1Q12Q1kO1g01ClS3HQ10f1O2S3IQ1mQ10O1g01DJS3JQ1oQ10O1Q1pQ1qQ1qQ1rQ1nQ1oQ10O1Q1pQ1qQ1qQ1rQ1sQ10Q1tQ10Q19Q1<O1O2S3KQ2]g01DnS3LQ10Q1<O2S3MO4Q1xO7S3Ng01EQS3OQ1qO1Q1nQ1oQ10O1Q1pQ1qQ1qQ1rQ1sQ10Q1uQ2]Q3MO4Q1xO7S3PO8Q1yQ1|pB2121pB2122pB2123i2=4__x1pB012=Q10Q14Q19Q1<O1f0O2S3QQ14Q15f1O2S3RpB1000pB112=f0fGfKO2pB2124i2>7__sat17pB212>i2?2H7pB012?i2@2H6pB012@f1f0O2n2001000000121000000i2A2H5pB012Ai2B2H4pB012Bf1f0O2n2001000000121000000i2C1rpB212Ci2D1qpB212Di2E2H3pB212EpB2129pB212:pB2126pB2127pB212>pB2125pB212;pB212<Q2iQ2hQ2kQ2jQ2mQ2nQ2pQ2sQ2uQ2wQ2xQ2{Q2}Q31Q33Q35Q37Q39Q3:Q10Q3;Q10Q1BQ3<Q3=Q1}f?Q3?Q3@Q1BQ3AQ3BQ1}fDQ3DQ3Ef?f5O1Q3GQ1~pB212>pB012?pB012@f1f0O2n2001000000121000000pB012ApB012Bf1f0O2n2001000000121000000pB212CpB212DpB212EpB2129pB212:pB2126pB2127pB212>pB2125pB212;pB212<S3SO4g01F3f2Q1hQ1hQ3SQ2iQ2hQ2kQ2jQ2mQ2nQ2pQ2sQ2uQ2wQ2xQ2{Q2}Q31Q33Q35Q37Q39Q3:Q10Q3;Q10Q1BQ3<Q3=Q1Df>Q2vQ1hQ1hO2S3TO2f?Q3?Q3@Q1BQ3AQ3BQ1DfBQ3TO2fDQ3DQ3Ef?f5O1Q3GQ10Q1`Q1kO1Q12Q1kO1Q3IQ1mQ10O1Q3JQ1oQ10O1Q1pQ1qQ1qQ1rQ1nQ1oQ10O1Q1pQ1qQ1qQ1rQ1sQ10Q3MQ1vQ24O4Q1xO7Q3OQ1qO1Q1nQ1oQ10O1Q1pQ1qQ1qQ1rQ1sQ10Q3MQ1vg01F_S3UQ10Q1wQ1wO3O4Q1xO7O8Q1yQ1|pB2121pB2122pB2123pB012=Q10Q1Df0Q21O2Q1Df1Q3TO2pB1000pB112=f0fGf6O2pB2124pB212>pB012?pB012@f1f0O2n2001000000121000000pB012ApB012Bf1f0O2n2001000000121000000pB212CpB212DpB212EpB2129pB212:pB2126pB2127pB212>pB2125pB212;pB212<O5O4O3Q2ag01GBf2Q28Q2iQ2hQ2kQ2jQ2mQ2nQ2pQ2sQ2uQ2wQ2xQ2{Q2}Q31Q33Q35Q37Q39Q3:Q10Q3;Q10Q1BQ3<Q3=Q2\f?Q3?Q3@Q1BQ3AQ3BQ2\fDQ3DQ3Ef?f5O1Q3GQ2^pB212>pB012?pB012@f1f0O2n2001000000121000000pB012ApB012Bf1f0O2n2001000000121000000pB212CpB212DpB212EpB2129pB212:pB2126pB2127pB212>pB2125pB212;pB212<S3VO3O6Q2<Q2bQ1hO2Q2@Q2aQ1hQ2iQ2hQ2kQ2jQ2mQ2nQ2pQ2sQ2uQ2wQ2xQ2{Q2}Q31Q33Q35Q37Q39Q3:Q10Q3;Q10Q1BQ3<Q3=Q2Lf?Q3?Q3@Q1BQ3AQ3BQ2LfDQ3DQ3Ef?f5O1Q3GQ2XpB212>pB012?pB012@f1f0O2n2001000000121000000pB012ApB012Bf1f0O2n2001000000121000000pB212CpB212DpB212EpB2129pB212:pB2126pB2127pB212>pB2125pB212;pB212<O3O6Q2YQ2bQ2ZO2Q2[Q2bQ28Q3VO3O6Q1GQ10Q2YQ1^Q2aO1Q2_O2Q2fO3S3WeQ3WQ2;Q10Q2<f3Q1hO2S3XQ10Q1GQ10Q1Kf0g01GkS3YQ2YQ1^Q27f4Q28O2O1Q2_O2Q28O2O2f4O3pB0128Q2;Q10Q2dQ10Q1GQ10Q1KQ2<f4Q1hO2S3ZQ3Yf0Q28O2O2f4O3pB0128Q2;Q10Q2vQ2dQ2>O2Q10Q1GQ10Q1KQ3Zf0O2f4O3pB0128g01HKf3Q1hO2Q1GQ10f3Q1KQ2vQ1hQ2dO2Q3XO2O3Q1zQ10Q1UfEO1O2Q1GQ10f4Q1UfEO1O3S3[eQ3[Q1zQ10Q16fCO1O2Q1GQ10f6Q16fCO1O3S3\eQ3\Q1iQ18Q13fCO2S3]O1Q14Q15Q17Q3]O1O2Q2of7Q1hO2Q14Q15f7O2S3^Q2qQ14Q15Q30O2pB1000pB1000g01I2S3_f8Q1hO2Q14Q15f8O2S3`Q2qQ14Q15Q34O2pB1000pB1000Q2tf9Q1hO2Q2LQ1GQ10f:Q1KQ2vQ1hQ34O2Q2<f:Q1hO2S3aO2O3pB1000Q1ef:Q1hO2Q1}Q1BQ14Q15Q38O2S3bQ1DQ38Q1hO2O2pB1000Q2|f;Q1hO2Q2~Q1BQ1DQ1hQ3;O2Q14Q3;Q15O2O2pB1000Q32f<Q1hO2Q2KQ1GQ10Q2cf=Q1hO2S3cQ15O3pB1000Q36f=Q1hO2Q2KQ1GQ10Q2<f>Q1hO2S3df>O3pB1000Q2cf>Q1hO2S3eQ10Q2<f?Q1hO2S3fQ10Q1BQ14Q15f@O2S3gQ3@Q1GQ10Q1Kf1Q2vf2Q1hO2O2fAO3fBQ3CQ1DfCQ21O2Q1BQ14Q15Q1^fTO1O2Q3EQ1GQ10Q1Kf5Q2vf6Q1hO2O2fEO3fGQ14Q15Q1^fVO1O2S3hQ1DQ1^fWO1Q1hO2f?f5O1Q2qQ14Q15f:O2S3ipB1000S3jfAf6O1Q3jQ10Q10Q10Q1\Q1kg01IcS3kg01JOS3lQ10g01K8S3mQ10g01KaQ10g00J0Q1<O1O2S3ng01LBS3oQ10g01LkS3pg01MJS3qO1O2S3rO3Q3oQ10Q3qO2S3sO3g01MiS3tO2Q1`Q1kO1O3Q12Q1kO1g01NUS3uQ10Q3HQ10f2O2S3vf1Q3HQ10f3O2O4Q1mQ10O1Q3JQ1oQ10O1Q1pQ1qQ1qQ1rQ3JQ1oQ10O1Q1pQ1qQ1qQ1rQ2UQ3OQ1qO1Q1nQ1oQ10O1Q1pQ1qQ1qQ1rQ1sQ10Q3LQ10Q1:Q1<O1O2S3wQ2Tg01O3S3xQ10Q3UQ10Q1wQ3LQ10Q1;Q1<O1O2S3yO3Q3MO3O4Q1xO7S3zO8Q3OQ1qO1Q3JQ1oQ10O1Q1pQ1qQ1qQ1rQ3zQ3OQ1qO1Q1nQ1oQ10O1Q1pQ1qQ1qQ1rQ1sQ10Q3xQ10Q3MQ3UQ10Q3yQ1wO3O3Q2TQ3wO4Q1xO7O8O8Q1yQ1|pB2121pB2122pB2123pB012=i2F4__x2pB012Fi2G4__x3pB012GQ10Q10Q10Q2WQ1GQ10f3Q1KQ2vQ1hf2O2f1O2O3S3{pB1000Q3{Q1GQ10Q1Kf2Q2vf3Q1hO2O2f4O3pB1000pB1000pB112=pB112FpB112Gf0fKf<f;fAfGO5pB2124i2H7__sat18pB212HpB212>i2I2H8pB012IpB012?f1f0O2n2001000000121000000pB012@pB012Af1f0O2n2001000000121000000pB212CpB212DpB212BpB212EpB2129pB212:pB2126pB212>pB212HpB2125pB212;pB212<pB2127Q3YQ2dQ28O2g01OVQ2dQ28Q1zQ10Q1UfDO1O2Q1GQ10f3Q1UfDO1O3S3|eQ3|Q1zQ10Q16fBO1O2Q1GQ10f5Q16fBO1O3S3}eQ3}Q1iQ18Q13fBO2S3~O1Q14Q15Q17Q3~O1O2Q2of6Q1hO2Q2MQ2qQ2zpB1000pB1000Q3_f7Q1hO2Q3^Q2qQ14Q15Q2cf9Q1hO2S40O2pB1000pB1000Q2tf8Q1hO2Q2LQ1GQ10f9Q1KQ2vQ1hQ40O2Q30O2O3pB1000Q1ef9Q1hO2Q1}Q1BQ14Q15Q3aO2S41Q1DQ3aQ1hO2O2pB1000Q2|f:Q1hO2Q2~Q1BQ1DQ1hQ38O2Q14Q38Q15O2O2pB1000Q32f;Q1hO2Q2KQ1GQ10Q2cf<Q1hO2S42Q15O3pB1000Q36f<Q1hO2Q2KQ1GQ10Q2<f=Q1hO2S43f=O3pB1000Q3cQ10Q3dQ10Q1BQ3?Q1Df?Q21O2Q2\fAQ14Q15fAO2S44Q1DfBQ21O2S45Q1BQ3DQ1DQ1^fSO1Q1hO2Q2\fFQ14Q15Q1^fUO1O2S46Q1DQ1^fVO1Q1hO2S47f?f5O1Q3jfAf6O1Q3jQ2^pB212HpB212>pB012?pB012@f1f0O2n2001000000121000000pB012ApB012Bf1f0O2n2001000000121000000pB212CpB212DpB212EpB2129pB212:pB2126pB2127pB212>pB212HpB2125pB212;pB212<O3O6Q2YQ1^Q27f3Q28O2O1Q2_O2S48f0O6Q2YQ1^f3O1Q2_O2S49f1O6Q1GQ10Q1KQ49Q3YQ48Q28O2O2f3O3Q10Q1BQ1CQ1Df0f6O2O2S4:Q2;Q10Q26Q26Q1@fDO1f7Q1^f6O1O3S4;Q1Kf7Q19Q1<O1O2S4<Q1^Q27f6Q28O2O1S4=f1O4S4>Q10Q1GQ10f0Q1@fEf2O2O3pB0128S4?Q2;Q10Q26Q1@fDO1f7Q1^f6O1f1O4S4@Q4?Q2;Q10Q1@fDf1O2S4AQ4?Q1zQ10Q4AO2Q4@g01P?S4BQ1@fDO1f7Q1^f6O1f1Q1zQ10Q1UfGO1O2Q1GQ10f6Q1UfGO1O3S4CeS4DQ4CQ1zQ10Q16fEO1O2Q1GQ10f8Q16fEO1O3S4EeS4FQ4EQ1iQ18Q13fEO2S4GO1S4HQ14Q15Q17Q4GO1O2S4IQ2of9Q1hO2S4JQ3FQ2qQ3bpB1000pB1000S4KQ3_f:Q1hO2S4LQ3iQ2qQ14Q15Q42O2pB1000pB1000S4MQ2tf;Q1hO2S4NQ2LQ1GQ10f<Q1KQ2vQ1hQ42O2Q3;O2O3pB1000S4OQ1ef<Q1hO2S4PQ1}Q1BQ14Q15Q43O2S4QQ1DQ43Q1hO2O2pB1000S4RQ2|f=Q1hO2S4SQ2~Q1BQ1DQ1hQ3dO2Q14Q3dQ15O2O2pB1000S4TQ32f>Q1hO2S4UQ2KQ1GQ10Q2cf?Q1hO2S4VQ15O3pB1000S4WQ36f?Q1hO2S4XQ2KQ1GQ10Q2<f@Q1hO2S4Yf@O3pB1000S4ZQ2cf@Q1hO2S4[Q10Q2<fAQ1hO2S4\Q10Q1BQ3<Q1Df=fCO2S4]Q2JQ1GQ10f>fDO3O1f<Q3?Q1Df@fFO2S4^Q1BQ14Q15fFO2S4_Q1DfFQ21O2S4`Q2JQ1GQ10fBfHO3O1fHQ14Q15fHO2S4aQ1DfIQ21O2S4bQ1BQ14Q15Q1^fZO1O2S4cQ1DQ1^fZO1Q1hO2S4dQ2JQ1GQ10fFfLO3O1fMQ14Q15Q1^f\O1O2S4eQ1DQ1^f]O1Q1hO2S4ffCf5O1Q2qQ3>pB1000S4gfEf6O1Q4gQ10Q10Q1\Q1kQ3kQ3lQ10Q3rQ3mQ10Q3nQ3sO3O3Q3tO2Q1`Q1kO1O3S4hQ12Q1kO1Q3uQ10Q3vf1Q1lQ10O1O4S4iQ1mQ10O1Q3JQ1oQ10O1Q1pQ1qQ1qQ1rQ1nQ1oQ10O1Q1pQ1qQ1qQ1rQ1sQ10Q3MQ1vQ3yO4Q1xO7S4jQ3OQ1qO1Q2SQ1oQ10O1Q1pQ1qQ1qQ1rQ1nQ1oQ10O1Q1pQ1qQ1qQ1rQ1sQ10Q3MQ2TQ3yO4Q1xO7O6O8Q1yQ1|pB2121pB2122pB2123pB012=pB012FQ10Q10Q1Df0f1O2S4kQ1GQ10f1f2O3Q2VpB1000pB1000pB112=pB112Ff0fRfLf;O3S4lpB2124pB212HpB212>i2J2H9pB012JpB012If1f0O2n2001000000121000000pB012?pB012@f1f0O2n2001000000121000000pB012ApB012Bf1f0O2n2001000000121000000pB212CpB212DpB212EpB2129pB212:pB2126pB2127pB212>pB212HpB2125pB212;pB212<O5O6Q4>Q4BQ4;Q4<Q4=f1Q4DQ4CQ4FQ4EQ4HQ4IQ4JQ4KQ4LQ4MQ4NQ4OQ4PQ4RQ4SQ4TQ4UQ4WQ4XQ4ZQ4[Q10Q4\Q10Q1BQ3<Q4]Q2JQ1GQ10f>Q1KfDQ19Q1<O1O2O3O1f<Q3?Q4^Q1BQ4_Q4`Q2JQ1GQ10fBQ1KfHQ19Q1<O1O2O3O1fHQ4aQ4bQ1BQ4cQ4dQ2JQ1GQ10fFQ1KfLQ19Q1<O1O2O3O1fMQ4eQ4ffCf5O1Q4gfEf6O1Q4gQ10Q10Q4hQ12Q1kO1Q4iQ1mQ10O1Q3JQ1oQ10O1Q1pQ1qQ1qQ1rQ4jQ3OQ1qO1Q2SQ1oQ10O1Q1pQ1qQ1qQ1rQ1nQ1oQ10O1Q1pQ1qQ1qQ1rQ1sQ10Q3MQ2TQ3xQ10Q3yQ3KO3O4Q1xO7O6O8Q1yQ1|pB2121pB2122pB2123pB012=pB012FQ10Q10Q4kQ1GQ10f1Q1Kf2Q19Q1<O1O2O3Q2VpB1000pB1000pB112=pB112FQ4lpB2124pB212HpB212>pB012JpB012If1f0O2n2001000000121000000pB012?pB012@f1f0O2n2001000000121000000pB012ApB012Bf1f0O2n2001000000121000000pB212CpB212DpB212EpB2129pB212:pB2126pB2127pB212>pB212HpB2125pB212;pB212<O5O6Q26Q26Q4;Q4<Q4=O3S4mQ1Kf7Q29O2S4nQ1^fFO1f1O4Q4BQ4mQ4nQ1^fFO1f1Q4DQ4CQ4FQ4EQ4HQ4IQ4JQ4KQ4LQ4MQ4NQ4OQ4PQ4RQ4SQ4TQ4UQ4WQ4XQ4ZQ4[Q10Q4\Q10Q1BQ3<Q4]Q2JQ1GQ10f>Q1KfDQ29O2O3O1f<Q3?Q4^Q1BQ4_Q4`Q2JQ1GQ10fBQ1KfHQ29O2O3O1fHQ4aQ4bQ1BQ4cQ4dQ2JQ1GQ10fFQ1KfLQ29O2O3O1fMQ4eQ4ffCf5O1Q4gfEf6O1Q4gQ10Q10Q4hQ12Q1kO1Q4iQ1mQ10O1Q3JQ1oQ10O1Q1pQ1qQ1qQ1rQ4jQ3OQ1qO1Q2SQ1oQ10O1Q1pQ1qQ1qQ1rQ1nQ1oQ10O1Q1pQ1qQ1qQ1rQ1sQ10Q3MQ2TQ3xQ10Q3yQ1tQ10Q29O2S4oO3O4Q1xO7O6O8Q1yQ1|pB2121pB2122pB2123pB012=pB012FQ10Q10Q4kQ1GQ10f1Q1Kf2Q29O2O3Q2VpB1000pB1000pB112=pB112FQ4lpB2124pB212HpB212>pB012JpB012If1f0O2n2001000000121000000pB012?pB012@f1f0O2n2001000000121000000pB012ApB012Bf1f0O2n2001000000121000000pB212CpB212DpB212EpB2129pB212:pB2126pB2127pB212>pB212HpB2125pB212;pB212<O5O6Q1GQ10f5f1O1Q4AO3S4pei2K2HipB012KpB0120Q10Q4:Q4ppB1000pB1120Q2;Q10Q26Q26Q1@fCO1f6Q1^f5O1O3S4qQ1Kf6Q19Q1<O1O2S4rQ1^Q27f5Q28O2O1S4sQ4rO4S4tQ10Q1GQ13Q1MQ13Q1NQ1KQ2YQ26Q4mQ4nQ1^fFO1f7O4Q2_O2Q3YQ2Yf0Q2_O2S4uQ28O2O2S4vQ15O2g01Q]S4wQ26Q4mQ4nQ1^fFO1Q4nO4S4xO1S4yQ1]Q1KQ4xQ1_O2S4zQ4vO2n0100000020001Q1]Q1KQ1^fFO1Q1_O2S4{f6O2S4|O3pB0128S4}Q2;Q10Q4sQ4}Q2;Q10Q26Q4qQ4rQ4sf6O4S4~Q10Q1GQ13Q1MQ13Q1NQ1KQ4uQ3YQ2YQ4=Q2_O2Q28O2S50O2S51Q15O2Q4yQ1]Q4zQ51O2n0100000020001Q4|O3pB0128S52Q2;Q10Q26Q1@fCO1f6Q1^f5O1f6O4S53Q52Q2;Q10Q1^f5O1Q52Q2;Q10Q1^fEO1Q10Q1GQ13Q1MQ13Q1NQ1KQ2YQ1^f6O1Q2_O2Q50O2S54Q15O2Q4wf0O1Q1]Q1Kf0Q1_O2S55Q54O2n0100000020001Q4|O3pB0128Q2;Q10f5Q10Q1GQ13Q1MQ13Q1Nf0Q15O2Q4wQ1^fFO1O1Q1]Q4{f0O2n0100000020000Q4|O3pB0128g01S7S56Q1MQ1Nf5Q15O2S57g01SSS58Q10Q10Q1BQ1GQ1MQ1Nf1f0O2Q58O3Q2JQ1GQ10f2f1O3O1S59pB1000Q2JQ1GQ10f1f0O3O1Q1GQ1MQ1Nf2f1O2Q58O3pB1000S5:Q59Q1GQ1MQ1Nf3f2O2Q58O3pB1000g01T3f1f0O2f0n2001000000120000000i2L1ypB012Li2M1xpB012MS5;Q10Q10Q5:pB112LpB112MS5<f0f6Q15Q4DQ4CQ4FQ4EQ4HQ4IQ4JQ4KQ4LQ4MQ4NQ4OQ4PQ4RQ4SQ4TQ4UQ4WQ4XQ4ZQ4[Q10Q4\Q10Q1BQ3CQ45Q2JQ1GQ10fCQ15O3O1fDQ14Q15fDO2S5=Q1DfEQ21O2Q1BQ3hQ47Q2JQ1GQ10fGQ15O3O1fIQ14Q15Q1^fXO1O2Q1DQ1^fYO1Q1hO2f?f5O1Q3jfAf6O1Q3jQ10Q1`Q1kO1Q12Q1kO1Q3IQ1mQ10O1Q3JQ1oQ10O1Q1pQ1qQ1qQ1rQ3NQ3OQ1qO1Q2SQ1oQ10O1Q1pQ1qQ1qQ1rQ1nQ1oQ10O1Q1pQ1qQ1qQ1rQ1sQ10Q3MQ2TQ1uO4Q1xO7O6O8Q1yQ1|pB2121pB2122pB2123pB012=Q10Q3QQ1GQ10f1Q15O3Q2VpB1000pB1000pB112=f0fMfQO2pB2124pB212HpB212>pB012?pB012@f1f0O2n2001000000121000000pB012ApB012Bf1f0O2n2001000000121000000pB212CpB212DpB212EpB2129pB212:pB2126pB2127pB212>pB212HpB2125pB212;pB212<O3pB2127O4Q1GQ1MQ58Q57O3g00:oS5>Q1MQ58Q1MQ1GQ13Q1MQ13f0Q4wQ1^fGO1O1Q1]Q1KQ1^fGO1Q1_O2f7O2S5?n0100000020000Q5?O3i2N1bpB012NQ1zQ13Q4|O2Q1Nf6Q15O2f0O6pB2127Q1KQ2YQ1^f5O1Q2_O2Q3YQ2YQ4sQ2_O2Q28O2O2f1O6Q26Q26Q4qQ4rQ4sO3S5@Q1Kf6Q29O2S5AQ1^fEO1Q5AO4g01TTS5BQ5@Q5AQ1^fEO1O3O6Q53Q5BQ1@fCO1f6Q1^f5O1O3O6Q4~Q4BQ4qQ4rQ4sf6Q1zQ10Q1UfFO1O2Q1GQ10f5Q1UfFO1O3S5CeS5DQ5CQ1zQ10Q16fDO1O2Q1GQ10f7Q16fDO1O3S5EeS5FQ5EQ1iQ18Q13fDO2S5GO1S5HQ14Q15Q17Q5GO1O2S5IQ2of8Q1hO2S5JQ3`Q2qQ41pB1000pB1000S5KQ3_f9Q1hO2S5LQ3FQ2qQ14Q15Q3:O2pB1000pB1000S5MQ2tf:Q1hO2S5NQ2LQ1GQ10f;Q1KQ2vQ1hQ3:O2Q38O2O3pB1000S5OQ1ef;Q1hO2S5PQ1}Q1BQ14Q15Q3;O2Q1DQ3;Q1hO2O2pB1000S5QQ2|f<Q1hO2S5RQ2~Q1BQ1DQ1hQ43O2Q14Q43Q15O2O2pB1000S5SQ32f=Q1hO2S5TQ2KQ1GQ10Q3eQ15O3pB1000S5UQ36f>Q1hO2S5VQ2KQ1GQ10Q3ff?O3pB1000S5WQ4VQ10Q4YQ10Q1BQ44Q1DfAQ21O2S5XQ2JQ1GQ10fCQ1KfCQ19Q1<O1O2S5YO3O1fCQ14Q15fCO2S5ZQ1DfDQ21O2S5[Q1BQ46Q1DQ1^fUO1Q1hO2S5\Q2JQ1GQ10fGQ1KfGQ19Q1<O1O2S5]O3O1fHQ14Q15Q1^fWO1O2S5^Q1DQ1^fXO1Q1hO2S5_f?f5O1Q3jfAf6O1Q3jQ10Q1`Q1kO1Q12Q1kO1Q3IQ1mQ10O1Q2SQ1oQ10O1Q1pQ1qQ1qQ1rQ1nQ1oQ10O1Q1pQ1qQ1qQ1rQ1sQ10Q3MQ2TQ3xQ10Q3MQ3KO3S5`O4Q1xO7O6Q1yQ1|pB2121pB2122pB2123pB012=Q10Q1GQ10f0Q1Kf0Q19Q1<O1O2S5aO3Q2VpB1000pB112=f0fMO1pB2124pB212HpB212>pB012?pB012@f1f0O2n2001000000121000000pB012ApB012Bf1f0O2n2001000000121000000pB212CpB212DpB212EpB2129pB212:pB2126pB2127pB212>pB212HpB2125pB212;pB212<O5O6Q26Q5@Q5AQ1^fEO1f6O4Q4BQ5@Q5AQ1^fEO1f6Q5DQ5CQ5FQ5EQ5HQ5IQ5JQ5KQ5LQ5MQ5NQ5OQ5PQ5QQ5RQ5SQ5TQ5UQ5VQ5WQ4VQ10Q4YQ10Q1BQ44Q5XQ2JQ1GQ10fCQ1KfCQ29O2S5bO3O1fCQ5ZQ5[Q1BQ46Q5\Q2JQ1GQ10fGQ1KfGQ29O2S5cO3O1fHQ5^Q5_f?f5O1Q3jfAf6O1Q3jQ10Q1`Q1kO1Q12Q1kO1Q3IQ1mQ10O1Q2SQ1oQ10O1Q1pQ1qQ1qQ1rQ1nQ1oQ10O1Q1pQ1qQ1qQ1rQ1sQ10Q3MQ2TQ3xQ10Q3MQ4oO3S5dO4Q1xO7O6Q1yQ1|pB2121pB2122pB2123pB012=Q10Q1GQ10f0Q1Kf0Q29O2S5eO3Q2VpB1000pB112=f0fMO1pB2124pB212HpB212>pB012?pB012@f1f0O2n2001000000121000000pB012ApB012Bf1f0O2n2001000000121000000pB212CpB212DpB212EpB2129pB212:pB2126pB2127pB212>pB212HpB2125pB212;pB212<O5O6Q4tQ5BQ4qQ4rQ4sO3O6Q26Q5@Q5AQ1^fEO1Q4rO4Q4BQ5@Q5AQ1^fEO1Q4rQ5DQ5CQ5FQ5EQ5HQ5IQ5JQ5KQ5LQ5MQ5NQ5OQ5PQ5QQ5RQ5SQ5TQ5UQ5VQ5WQ4VQ10Q4YQ10Q1BQ44Q5XQ2JQ1GQ10Q5YQ5bO3O1fCQ5ZQ5[Q1BQ46Q5\Q2JQ1GQ10Q5]Q5cO3O1fHQ5^Q5_f?f5O1Q3jfAf6O1Q3jQ10Q1`Q1kO1Q12Q1kO1Q3IQ1mQ10O1Q2SQ1oQ10O1Q1pQ1qQ1qQ1rQ1nQ1oQ10O1Q1pQ1qQ1qQ1rQ1sQ10Q5`Q2TQ5dO4Q1xO7O6Q1yQ1|pB2121pB2122pB2123pB012=Q10Q1GQ10Q5aQ5eO3Q2VpB1000pB112=f0fMO1pB2124pB212HpB212>pB012?pB012@f1f0O2n2001000000121000000pB012ApB012Bf1f0O2n2001000000121000000pB212CpB212DpB212EpB2129pB212:pB2126pB2127pB212>pB212HpB2125pB212;pB212<O5O6Q1GQ13g01V1S5ff4f6O2Q1]Q1KQ1^fEO1Q1_O2f5O2O3S5geQ5gQ2gQ1?f5Q15Q1Kf7Q1_O2S5hQ1[Q13fCQ1\Q13Q4|Q1`Q13O1O3O3S5iO4Q1BQ1GQ10Q5hQ5hO3S5jQ1BQ1AQ5ig01WMS5kQ1Sg01XjS5lQ1IfDQ1SO2S5mg01ZHS5ng00@1S5of6Q19Q1<O1O2O1S5pQ1KQ1HQ5mQ5pO2Q19Q1<O1O2O3Q5kQ1JQ5lQ1IfDQ1JO2S5qQ1KQ1Kg01[cS5rQ1^fFO1O1g01]CS5sO2Q19Q1<O1O2S5tQ1KQ1HQ5qQ5tO2Q19Q1<O1O2O3g01^`S5uQ5hg01`@S5vf5fDO2O2O3O3S5wO2S5xQ1BQ1GQ1MQ1NQ5hfEO2S5yQ5yO3S5zQ1dfDQ5wO2S5{O2S5|O2S5}O2Q5>Q13Q5ff5f7O2Q13Q1?f6Q15Q1Kf8Q1_O2Q1[Q13fDQ1\Q13f0Q1`Q13O1O3O3O4i2O1tpB012Og01a_f5Q15f7fCg01cAQ1@fDO1f5Q15f7fCf@Q10Q1BQ1CQ1Df0f8O2O2f3f1Q1zQ10Q1UfIO1O2Q1GQ10f8Q1UfIO1O3S5~eS60Q5~Q1zQ10Q16fGO1O2Q1GQ10f:Q16fGO1O3S61eS62Q61Q1iQ18Q13fGO2S63O1S64Q14Q15Q17Q63O1O2S65Q2of;Q1hO2S66Q14Q15f;O2Q2qQ4QpB1000pB1000S67Q3_f<Q1hO2S68Q14Q15f<O2Q2qQ14Q15Q3eO2pB1000pB1000S69Q2tf=Q1hO2S6:Q2LQ1GQ10f>Q1KQ2vQ1hQ3eO2Q3dO2O3pB1000S6;Q1ef>Q1hO2S6<Q1}Q1BQ14Q15Q3fO2Q1DQ3fQ1hO2O2pB1000S6=Q2|f?Q1hO2S6>Q2~Q1BQ1DQ1hQ4YO2Q14Q4YQ15O2O2pB1000S6?Q32f@Q1hO2S6@Q2KQ1GQ10Q2cfAQ1hO2Q15O3pB1000S6AQ36fAQ1hO2S6BQ2KQ1GQ10Q2<fBQ1hO2S6CfBO3pB1000S6DQ2cfBQ1hO2S6EQ10Q2<fCQ1hO2S6FQ10Q1BQ3<Q1Df=fEO2Q1BQ3>Q1Df>fFO2O2f<Q3?Q1Df@fHO2Q1BQ4aQ1DfHQ21O2S6GQ1BQ3CQ1DfBfJO2O2fJQ14Q15fJO2S6HQ1DfKQ21O2S6IQ1BQ4eQ1DQ1^f\O1Q1hO2S6JQ1BQ4_Q1DfFfNO2O2fOQ14Q15Q1^f^O1O2S6KQ1DQ1^f_O1Q1hO2S6LfCf5O1Q4gfEf6O1Q4gQ10Q10Q1`Q1kO1Q12Q1kO1Q4iQ1mQ10O1Q3JQ1oQ10O1Q1pQ1qQ1qQ1rQ4jQ3OQ1qO1Q3JQ1oQ10O1Q1pQ1qQ1qQ1rQ3PQ3OQ1qO1g01deS6MQ1oQ10O1Q1pQ1qQ1qQ1rQ3PQ4jO7O8O8Q1yQ1|pB2121pB2122pB2123pB012=pB012FQ10Q10Q4kQ3RQ1BQ14Q15f2O2Q1Df2f3O2O2pB1000pB1000pB112=pB112Ff0fTfLf;f<O4pB2124pB212HpB212>pB012JpB012If1f0O2n2001000000121000000pB012?pB012@f1f0O2n2001000000121000000pB012ApB012Bf1f0O2n2001000000121000000pB212CpB212DpB212EpB2129pB212:pB2126pB2127pB212>pB212HpB2125pB212;pB212<O2pB012KpB0120O7O5Q4|f0O6Q2gQ5jQ5}Q1zQ10Q5hO2Q2gQ5xQ5|Q2gQ10Q1FQ1GQ10Q1HQ1IQ5kQ1SQ5lQ1IfFQ1SO2S6NQ5nQ5of8Q19Q1<O1O2O1S6OQ1KQ1HQ6NQ6OO2Q19Q1<O1O2O3S6PQ5kQ1JQ5lQ1IfFQ1JO2S6QQ1KQ1KQ5rQ1^fHO1O1Q5sO2Q19Q1<O1O2S6RQ1KQ1HQ6QQ6RO2Q19Q1<O1O2O3S6SQ5uQ1Kf9Q1_O2Q5vf7fFO2O2O3O3S6TQ1JO2f1O2Q1KQ1Lf1Q1[Q13fEQ1\Q13Q1]Q1KQ1^fHO1Q1_O2S6Uf8O2Q1`Q13O1O3S6VO3S6WO2S6XQ1PO2S6YO3S6ZpB1000pB1120Q10Q1RQ1GQ10Q1HQ1IQ6TQ1SO2f1O2Q1Tf1Q6WO2S6[O3S6\pB1000pB1120Q10Q1FQ2;Q10Q1KQ1Lf1fEO2Q1Lf1Q6VO2O2S6]Q10Q1GQ10Q26g01eIS6^Q1IfGQ15O2S6_O1Q1KQ1KQ5rQ1^fIO1O1Q5sO2Q19Q1<O1O2S6`Q1UQ1KQ6^Q6_Q6`O2Q19Q1<O1O2O1f2O4Q1Kf0Q1MQ10Q1Nf2Q1OO2Q19Q1<O1Q15n0100000020000O2O3pB0128Q60Q5~Q62Q61Q64Q65Q66Q67Q68Q69Q6:Q6;Q6<Q6=Q6>Q6?Q6@Q6AQ6BQ6DQ6EQ10Q6FQ10Q1BQ3<Q1Df=Q1EO2Q1GQ10Q1^fUO1Q5oQ1KQ1^fUO1Q1_O2Q1_O2O3f<Q3?Q1Df@Q1EO2Q1BQ4aQ6GQ1GQ10Q1^fYO1Q5oQ1KQ1^fYO1Q1_O2Q1_O2O3fJQ6HQ6IQ1BQ4eQ6JQ1GQ10Q1^f]O1Q5oQ1KQ1^f]O1Q1_O2Q1_O2O3fOQ6KQ6LfCf5O1Q4gfEf6O1Q4gQ10Q1`Q1kO1Q12Q1kO1Q3IQ1mQ10O1Q1nQ1oQ10O1Q1pQ1qQ1qQ1rQ1sQ10Q3MQ2Tg01fcQ10Q3xQ10Q3MQ1tQ10Q1_O2S6aO3Q6aO3O4Q1xO7Q1yQ1|pB2121pB2122pB2123pB012=Q10Q1GQ10f0Q5oQ55Q1_O2O3pB112=f0Q1^fcO1O1pB2124pB212HpB212>pB012JpB012If1f0O2n2001000000121000000pB012?pB012@f1f0O2n2001000000121000000pB012ApB012Bf1f0O2n2001000000121000000pB212CpB212DpB212EpB2129pB212:pB2126pB2127pB212>pB212HpB2125pB212;pB212<Q1GQ10Q1^fHO1Q5oQ6UQ1_O2O3Q5>Q10Q1^fIO1Q10Q1GQ10Q26Q6^Q1IfHQ15O2S6bO1Q1KQ1KQ5rQ1^fJO1O1Q5sO2Q19Q1<O1O2S6cQ1UQ1KQ6^Q6bQ6cO2Q19Q1<O1O2O1f3O4Q1KQ1KQ1Lf3fGO2Q1KQ1MQ10Q1NQ1KQ1KQ5rf0O1Q5sO2Q19Q1<O1O2f3O2Q19Q1<O1Q15n0100000020000Q15O2O2Q1MQ10Q1Nf3Q1OO2Q19Q1<O1Q15n0100000020000O2O3pB0128g01gFS6dQ6`f2O2g01gfS6eQ1GQ10Q6`f2O3S6fQ2JQ6fO1O2Q6eQ1GQ10Q6cf3O3S6gQ2JQ6gO1Q1GQ10Q26Q6^Q1IfIQ15O2S6hO1Q1KQ1KQ5rQ1^fKO1O1Q5sO2Q19Q1<O1O2S6iQ1UQ1KQ6^Q6hQ6iO2Q19Q1<O1O2O1f4O4Q1KQ1KQ1Lf4fHO2Q1KQ1MQ10Q1NQ6if4O2Q19Q1<O1Q15n0100000020000Q15O2O2Q1MQ10Q1Nf4Q1OO2Q19Q1<O1Q15n0100000020000O2O3f0Q1GQ10Q6if4O3S6jQ2;Q10f5Q10Q1GQ10Q26Q6^Q1IfKQ15O2S6kO1f0Q1UQ1KQ6^Q6kf0O2Q19Q1<O1O2O1f6O4Q1KQ1KQ1Lf6fJO2S6lQ1KQ1MQ10Q1Nf0f6O2Q19Q1<O1Q15n0100000020000Q15O2O2Q1MQ10Q1Nf6Q1OO2Q19Q1<O1Q15n0100000020000S6mO2O3pB0128Q2;Q10Q1UQ1KQ6^Q1IfJQ15O2S6nf5O2S6oQ19Q1<O1O2O1S6pQ10Q1GQ10f0Q1KQ1KQ6lQ1KQ1MQ10Q1Nf6f6O2Q19Q1<O1Q15n0100000020000Q15O2O2Q6mO2S6qO3pB0128Q2;Q10Q1KQ1Lf5fIO2S6rQ1MQ10Q1Nf5Q1OO2Q19Q1<O1Q15n0100000020000O2S6sQ10Q1GQ10Q1UQ5aO1S6tQ6qO3pB0128Q2;Q1MQ1{Q1MQ1GQ10Q1UQ1KQ1KQ6lQ6mO2Q19Q1<O1O2O1Q1KQ1KQ6lQ1KQ1MQ10f0Q19Q1<O1Q15n0100000020000S6uQ15O2S6vO2Q6mO2O3pB012Ng01hFf5fIO2Q14Q15Q6rO2g01i]f6fJO2Q14Q6lQ17Q18Q13fJO2O1O2Q1Nf7Q1OO2S6wQ1MQ1MQ1GQ10Q1UQ1KQ1KQ1Lf9fMO2S6xQ6uO2Q19Q1<O1O2O1Q1KQ1KQ6xQ1KQ19Q1<O1Q15O2S6yO2S6zQ6uO2O3f0Q2;Q10Q1KQ1KQ1Lf8fLO2S6{Q19Q1<O1O2Q19Q1<O1O2S6|Q10Q1GQ10f0Q1KQ6zQ19Q1<O1O2O3pB0128Q1zQ10Q1UfPO1O2Q1GQ10f?Q1UfPO1O3S6}eS6~Q6}Q1zQ10Q16fNO1O2Q1GQ10fAQ16fNO1O3S70eS71Q70Q1iQ18Q13fNO2S72O1S73Q14Q15Q17Q72O1O2S74Q2ofBQ1hO2S75Q3CQ2qQ14Q15Q2<fDQ1hO2S76O2S77pB1000pB1000S78Q3_fCQ1hO2S79Q5ZQ2qQ14Q15Q2cfEQ1hO2S7:O2pB1000pB1000S7;Q2tfDQ1hO2S7<Q2LQ1GQ10fEQ1KQ2vQ1hQ7:O2Q2<fEQ1hO2S7=O2O3pB1000S7>Q1efEQ1hO2S7?Q1}Q1BQ14Q15Q2<fFQ1hO2S7@O2Q1DQ7@Q1hO2O2pB1000S7AQ2|fFQ1hO2S7BQ2~Q1BQ1DQ1hQ2<fGQ1hO2S7CO2Q14Q7CQ15O2O2pB1000S7DQ32fGQ1hO2S7EQ2KQ1GQ10Q2cfHQ1hO2Q15O3pB1000S7FQ36fHQ1hO2S7GQ2KQ1GQ10Q2<fIQ1hO2fIO3pB1000S7HQ2cfIQ1hO2S7IQ10Q2<fJQ1hO2S7JQ10Q1BQ5=Q1DfDQ1EO2S7KQ1GQ10Q1KQ1KQ1LfEfYO2S7LQ19Q1<O1O2Q19Q1<O1O2S7MQ1KQ1KQ7LQ6yO2S7NQ19Q1<O1O2O3fCQ4_Q1DfGQ1EO2S7OQ1BQ14Q15fOO2S7PQ1DfOQ21O2S7QQ1GQ10Q1KQ1KQ1LfIf]O2S7RQ19Q1<O1O2Q19Q1<O1O2S7SQ1KQ1KQ7RQ6yO2S7TQ19Q1<O1O2O3fQQ14Q15fQO2S7UQ1DfRQ21O2S7VQ1BQ14Q15Q1^fcO1O2S7WQ1DQ1^fcO1Q1hO2S7XQ1GQ10Q1KQ1KQ1LfMfaO2S7YQ19Q1<O1O2Q19Q1<O1O2S7ZQ1KQ1KQ7YQ6yO2S7[Q19Q1<O1O2O3fVQ14Q15Q1^feO1O2S7\Q1DQ1^ffO1Q1hO2S7]fCf5O1Q4gfEf6O1Q4gQ10Q1`Q1kO1Q12Q1kO1Q3IQ1mQ10O1Q1nQ1oQ10O1Q1pQ1qQ1qQ1rQ1sQ10Q3xQ10Q5`Q3KO3S7^Q2TQ3xQ10Q3xQ10Q3MQ3xQ10Q3KQ1uO3O3S7_Q3KO3O4Q1xO7Q1yQ1|pB2121pB2122pB2123pB012=Q10Q1GQ10Q1KQ5aQ19Q1<O1O2Q1KQ1Kf0Q6yO2S7`Q19Q1<O1O2O3pB112=f0Q1LfSfgO2S7aO1S7bpB2124pB212HpB212>i2P3H11pB012Pi2Q3H10pB012Qf1f0O2n2001000000121000000pB012JpB012If1f0O2n2001000000121000000pB012?pB012@f1f0O2n2001000000121000000pB212CpB212DpB212ApB212BpB212EpB2129pB212:pB212>pB212HpB2125pB212;pB212<Q1UQ6|O1g01k4S7cQ6|Q6~Q6}Q71Q70Q73Q74Q75Q78Q79Q7;Q7<Q7>Q7?Q7AQ7BQ7DQ7EQ7FQ7GQ7HQ7IQ10Q7JQ10Q1BQ5=Q7KQ1BQ14Q15Q7MO2Q1DQ7MQ21O2O2fCQ4_Q7OQ1BQ7PQ7QQ1BQ14Q15Q7SO2Q1DQ7SQ21O2O2fQQ7UQ7VQ1BQ7WQ7XQ1BQ14Q15Q7ZO2Q1DQ7ZQ21O2O2fVQ7\Q7]fCf5O1Q4gfEf6O1Q4gQ10Q10Q1\Q1kQ3kQ3lQ10Q3oQ10Q3pQ3pQ3pQ3qO1O1O1O2Q3lQ10Q3rQ3sO3O3Q3tO2Q1`Q1kO1O3S7dQ12Q1kO1Q3uQ10Q1lQ10O1f1Q3vO4S7eQ1mQ10O1Q3JQ1oQ10O1Q1pQ1qQ1qQ1rQ1nQ1oQ10O1Q1pQ1qQ1qQ1rQ1sQ10Q3MQ2]Q3wO4Q1xO7S7fQ3OQ1qO1Q3JQ1oQ10O1Q1pQ1qQ1qQ1rQ3PQ3OQ1qO1Q3JQ1oQ10O1Q1pQ1qQ1qQ1rQ1nQ1oQ10O1Q1pQ1qQ1qQ1rQ1sQ10Q3wQ2]Q1tQ10Q1>O2O4Q1xO7S7gQ3OQ1qO1Q6MQ1oQ10O1Q1pQ1qQ1qQ1rQ1nQ1oQ10O1Q1pQ1qQ1qQ1rQ1sQ10Q1uQ2]Q7^O4Q1xO7Q1nQ1oQ10O1Q1pQ1qQ1qQ1rQ1sQ10Q7^Q1vQ24O4Q1xO7O7O8O8O8Q1yQ1|pB2121pB2122pB2123pB012=pB012FQ10Q10Q14f0f1O2S7hQ3RQ14f3Q1>O2S7iQ1BQ14Q15Q1KQ1Kf3Q19Q1<O1O2S7jQ19Q1<O1O2S7kO2Q1DQ7kQ21O2O2pB1000pB1000pB1000pB112=pB112Ff0Q17Q18Q13fgO2O1Q7afLfMfeO5S7lpB2124pB212HpB212>pB012PpB012Qf1f0O2n2001000010121000000pB012JpB012If1f0O2n2001000010121000000pB012?pB012@f1f0O2n2001000010121000000pB212CpB212DpB212ApB212BpB212EpB2129pB212:pB212>pB212HpB2125pB212;pB212<O2O6Q2;Q10Q1KQ1KQ6{Q15O2Q19Q1<O1O2S7mQ10Q1GQ10f0Q1KQ6zQ15O2O3pB0128Q6~Q6}Q71Q70Q73Q74Q75Q78Q79Q7;Q7<Q7>Q7?Q7AQ7BQ7DQ7EQ7FQ7GQ7HQ7IQ10Q7JQ10Q1BQ5=Q7KQ1GQ10Q1KQ1KQ7LQ15O2Q19Q1<O1O2S7nQ1KQ7NQ15O2O3fCQ4_Q7OQ1BQ7PQ7QQ1GQ10Q1KQ1KQ7RQ15O2Q19Q1<O1O2S7oQ1KQ7TQ15O2O3fQQ7UQ7VQ1BQ7WQ7XQ1GQ10Q1KQ1KQ7YQ15O2Q19Q1<O1O2S7pQ1KQ7[Q15O2O3fVQ7\Q7]fCf5O1Q4gfEf6O1Q4gQ10Q1`Q1kO1Q12Q1kO1Q3IQ1mQ10O1Q1nQ1oQ10O1Q1pQ1qQ1qQ1rQ1sQ10Q3xQ10Q3xQ10Q3MQ1uO3Q3KO3S7qQ2TQ3xQ10Q7_Q1uO3O4Q1xO7Q1yQ1|pB2121pB2122pB2123pB012=Q10Q1GQ10Q1KQ1Kf0Q15O2Q19Q1<O1O2Q1KQ7`Q15O2O3pB112=Q7bpB2124pB212HpB212>pB012PpB012Qf1f0O2n2001000000121000000pB012JpB012If1f0O2n2001000000121000000pB012?pB012@f1f0O2n2001000000121000000pB212CpB212DpB212ApB212BpB212EpB2129pB212:pB212>pB212HpB2125pB212;pB212<Q1UQ7mO1Q7cQ7mQ6~Q6}Q71Q70Q73Q74Q75Q78Q79Q7;Q7<Q7>Q7?Q7AQ7BQ7DQ7EQ7FQ7GQ7HQ7IQ10Q7JQ10Q1BQ5=Q7KQ1BQ14Q15Q7nO2Q1DQ7nQ21O2O2fCQ4_Q7OQ1BQ7PQ7QQ1BQ14Q15Q7oO2Q1DQ7oQ21O2O2fQQ7UQ7VQ1BQ7WQ7XQ1BQ14Q15Q7pO2Q1DQ7pQ21O2O2fVQ7\Q7]fCf5O1Q4gfEf6O1Q4gQ10Q10Q7dQ12Q1kO1Q7eQ1mQ10O1Q3JQ1oQ10O1Q1pQ1qQ1qQ1rQ7fQ3OQ1qO1Q3JQ1oQ10O1Q1pQ1qQ1qQ1rQ3PQ3OQ1qO1Q3JQ1oQ10O1Q1pQ1qQ1qQ1rQ7gQ3OQ1qO1Q6MQ1oQ10O1Q1pQ1qQ1qQ1rQ1nQ1oQ10O1Q1pQ1qQ1qQ1rQ1sQ10Q1uQ2]Q7qO4Q1xO7Q1nQ1oQ10O1Q1pQ1qQ1qQ1rQ1sQ10Q7qQ1vQ24O4Q1xO7O7O8O8O8Q1yQ1|pB2121pB2122pB2123pB012=pB012FQ10Q10Q7hQ3RQ7iQ1BQ14Q15Q1KQ1Kf3Q15O2Q19Q1<O1O2S7rO2Q1DQ7rQ21O2O2pB1000pB1000pB1000pB112=pB112FQ7lpB2124pB212HpB212>pB012PpB012Qf1f0O2n2001000010121000000pB012JpB012If1f0O2n2001000010121000000pB012?pB012@f1f0O2n2001000010121000000pB212CpB212DpB212ApB212BpB212EpB2129pB212:pB212>pB212HpB2125pB212;pB212<O2O6n0112N00020101pB212NpB2126pB2127Q1Nf5f5O2S7sg01lNS7tf5O1O6Q6ofBf5f4O2S7uO6Q26Q6^Q6nO1S7vf5Q6pf5O4Q5BQ7vf5Q6pO3O6Q1KQ1KQ5rQ1^fLO1O1Q5sO2Q19Q1<O1O2S7wf0O6i2R1EpB012Rf0O1Q2JQ6jO1Q2;Q10Q6oQ10Q1GQ10f0Q1KQ1KQ6lQ1KQ1MQ10Q1NQ1KQ1KQ5rQ1^fMO1O1S7xQ5sO2Q19Q1<O1O2S7yf6O2S7zQ19Q1<O1Q15n0100000020000Q15O2O2Q6mO2O3pB0128S7{Q2;Q10Q6sQ7{Q56Q1MQ1NQ7wf5O2S7|Q58Q5;Q5<f0Q7yf6f1O3pB2127O4Q1GQ1MQ58Q7|O3Q5>Q1MQ58Q1MQ1GQ10Q1KQ1Lf7fKO2S7}Q1MQ10Q6wQ19Q1<O1Q15n0100000020000S7~O2Q1KQ1KQ7}Q6vO2Q7~O2O3pB012NQ1zQ10Q1UfNO1O2Q1GQ10f=Q1UfNO1O3S80eS81Q80Q1zQ10Q16fLO1O2Q1GQ10f?Q16fLO1O3S82eS83Q82Q1iQ18Q13fLO2S84O1S85Q14Q15Q17Q84O1O2S86Q2of@Q1hO2S87Q3gQ2qQ14Q15Q6CO2pB1000pB1000S88Q3_fAQ1hO2S89Q44Q2qQ14Q15Q2cfCQ1hO2S8:O2pB1000pB1000S8;Q2tfBQ1hO2S8<Q2LQ1GQ10fCQ1KQ2vQ1hQ8:O2Q6FO2O3pB1000S8=Q1efCQ1hO2S8>Q1}Q1BQ77Q1DQ76Q1hO2O2pB1000S8?Q2|fDQ1hO2S8@Q2~Q1BQ1DQ1hQ7=O2Q14Q7=Q15O2O2pB1000S8AQ32fEQ1hO2S8BQ2KQ1GQ10Q2cfFQ1hO2S8CQ15O3pB1000S8DQ36fFQ1hO2S8EQ2KQ1GQ10Q7CfGO3pB1000S8FQ2cfGQ1hO2S8GQ10Q2<fHQ1hO2S8HQ10Q1BQ3CQ1DfBQ1EO2Q1GQ10Q1KQ1LfCfWO2S8IQ1MQ10Q1NfCQ1OO2Q19Q1<O1Q15n0100000020000S8JO2Q1KQ1KQ8IQ1KQ15Q15O2S8KO2Q8JO2O3fAQ5=Q1DfEQ1EO2Q1BQ14Q15fMO2S8LQ1DfMQ21O2S8MQ1GQ10Q1KQ1LfGf[O2S8NQ1MQ10Q1NfGQ1OO2Q19Q1<O1Q15n0100000020000S8OO2Q1KQ1KQ8NQ8KO2Q8OO2O3fOQ7PQ1DfPQ21O2S8PQ1BQ14Q15Q1^faO1O2S8QQ1DQ1^faO1Q1hO2S8RQ1GQ10Q1KQ1LfKf_O2S8SQ1MQ10Q1NfKQ1OO2Q19Q1<O1Q15n0100000020000S8TO2Q1KQ1KQ8SQ8KO2Q8TO2O3fTQ7WQ1DQ1^fdO1Q1hO2S8UfCf5O1Q4gfEf6O1Q4gQ10Q10Q1`Q1kO1Q12Q1kO1Q4iQ1mQ10O1Q1nQ1oQ10O1Q1pQ1qQ1qQ1rQ1sQ10Q3xQ10Q3MQ3yO3Q2TQ3xQ10Q3xQ10Q3MQ3xQ10Q1uQ1uO3O3S8VQ3yO3O4Q1xO7Q1yQ1|pB2121pB2122pB2123pB012=pB012FQ10Q10Q1GQ10Q1Kf0f1O2Q1KQ1Kf0Q8KO2S8Wf1O2O3pB112=pB112Ff0Q1MQ10Q1NfQQ1OO2Q19Q1<O1Q15n0100000020000Q1LfQfeO2O2pB2124pB212HpB212>pB012JpB012If1f0O2n2001000000121000000pB012?pB012@f1f0O2n2001000000121000000pB012ApB012Bf1f0O2n2001000000121000000pB212CpB212DpB212EpB2129pB212:pB2126pB2127pB212>pB212HpB2125pB212;pB212<Q7zf0O6pB2127Q6oQ7uO6Q26Q7vQ7wQ1UQ1KQ6^Q6nQ7wO2Q19Q1<O1O2O1S8Xf5O4Q4BQ7vQ7wQ8Xf5Q1GQ10f5Q7wO3S8YQ56Q10f6g01m0S8ZQ8ZQ7xQ5sO2Q19Q1<O1O2S8[f0O4Q1GQ10Q8[f6O3g00<`Q2Vf2f0O1O2S8\i2S3HeqpB212SpB0127Q2JQ8YO1eO5O6i2T3HnepB012Tf0O1i2U1si2V1ei2W1nn200112U01021112V1112WpB212UQ5oQ1KQ1^fIO1Q1_O2Q1_O2f0O6pB2127Q1GQ10Q26Q6^Q1IfFQ15O2S8]O1S8^Q6RQ1UQ1KQ6^Q8]Q6RO2Q19Q1<O1O2O1S8_f1O4Q1KQ6]Q1PO2O3eQ6Xg01mOf1fEQ6VO3O6Q1GQ10Q6^g01ncS8`Q26Q8^Q6RQ8_O3g020>S8aQ8]O1O2f1O2Q6YO3eQ1GQ10Q1HQ5lQ8]Q6RQ1KQ1HQ8]Q6RO2Q19Q1<O1O2O3S8bf1O2Q6YO3eQ1GQ10Q1HQ1Mg021XS8cQ1NQ15Q19Q1<O1O2Q5lQ1IfFQ19Q1<O1O2S8dQ6OQ1KQ1HQ8dQ6OO2Q19Q1<O1O2O3S8eQ1MQ8cQ1NQ15Q15O2Q8bQ8]n0100000020000n0100000020000f1O2Q6YO3eQ1GQ10Q1HQ1MQ8cQ1NQ1JQ1SO2Q6PQ1MQ8cQ1NQ1JQ1JO2Q6SQ6Qn0100000020000n0100000020000f1O2Q6YO3eQ6ZepB012KpB0120Q10Q1RQ2;Q10Q1KQ1Tf1fEO2Q1Tf1Q6VO2O2S8fQ10Q1GQ10Q26Q6^Q1IfGQ19Q1<O1O2S8gO1Q5nQ5of9Q19Q1<O1O2O1S8hQ1UQ1KQ6^Q8gQ8hO2Q19Q1<O1O2O1f2O4f0O3pB0128Q6dQ6Of1O2Q6eQ1GQ10Q6Of1O3S8iQ2JQ8iO1O2Q6eQ1GQ10Q8hf2O3S8jQ2JQ8jO1Q1GQ10Q26Q6^Q1IfHQ19Q1<O1O2S8kO1Q5nQ5of:Q19Q1<O1O2O1S8lQ1UQ1KQ6^Q8kQ8lO2Q19Q1<O1O2O1f3O4Q1KQ1Tf3fGO2Q1KQ1MQ10Q1NQ8lf3O2Q19Q1<O1Q15n0100000020000Q15O2O2O3f0Q1GQ10Q8lf3O3S8mQ2;Q10f4Q10Q1GQ10Q26Q6^Q1IfJQ19Q1<O1O2S8nO1f0Q1UQ1KQ6^Q8nf0O2Q19Q1<O1O2O1f5O4Q1KQ1Tf5fIO2S8oQ1KQ1MQ10Q1Nf0f5O2Q19Q1<O1Q15n0100000020000Q15O2O2O3pB0128Q2;Q10Q1UQ1KQ6^Q1IfIQ19Q1<O1O2S8pf4O2S8qQ19Q1<O1O2O1S8rQ10Q1GQ10f0Q1KQ8oQ1KQ1MQ10Q7sQ19Q1<O1Q15n0100000020000Q15O2O2S8sO3pB0128Q2;Q10Q1Tf4fHO2S8tQ10Q1GQ10Q6tQ8sO3pB0128Q2;Q1MQ1{Q1MQ1GQ10Q1UQ1KQ8oQ19Q1<O1O2O1Q1KQ8oQ6vO2O3pB012Ng0233f4fHO2Q14Q15Q8tO2g024Jf5fIO2Q14Q8oQ17Q18Q13fIO2O1O2Q2;Q10Q1KQ1Tf6fJO2S8uQ19Q1<O1O2S8vQ10Q1GQ10f0Q1KQ1Tf7fKO2Q6yO2O3pB0128Q81Q80Q83Q82Q85Q86Q87Q88Q89Q8;Q8<Q8=Q8>Q8?Q8@Q8AQ8BQ8DQ8EQ8FQ8GQ10Q8HQ10Q1BQ3CQ1DfBQ1QO2S8wQ1GQ10Q1KQ1TfCfWO2S8xQ19Q1<O1O2S8yQ1KQ8xQ6yO2O3fAQ5=Q1DfEQ1QO2S8zQ1BQ8LQ8MQ1GQ10Q1KQ1TfGf[O2S8{Q19Q1<O1O2S8|Q1KQ8{Q6yO2O3fOQ7PQ8PQ1BQ8QQ8RQ1GQ10Q1KQ1TfKf_O2S8}Q19Q1<O1O2S8~Q1KQ8}Q6yO2O3fTQ7WQ8UfCf5O1Q4gfEf6O1Q4gQ10Q1`Q1kO1Q12Q1kO1Q3IQ1mQ10O1Q1nQ1oQ10O1Q1pQ1qQ1qQ1rQ1sQ10Q5`Q2TQ7_O4Q1xO7Q1yQ1|pB2121pB2122pB2123pB012=Q10Q1GQ10Q5aQ7`O3pB112=f0Q1TfQfeO2S90O1pB2124pB212HpB212>pB012PpB012Qf1f0O2n2001000000121000000pB012JpB012If1f0O2n2001000000121000000pB012?pB012@f1f0O2n2001000000121000000pB212CpB212DpB212ApB212BpB212EpB2129pB212:pB212>pB212HpB2125pB212;pB212<Q1UQ8vO1Q7cQ8vQ81Q80Q83Q82Q85Q86Q87Q88Q89Q8;Q8<Q8=Q8>Q8?Q8@Q8AQ8BQ8DQ8EQ8FQ8GQ10Q8HQ10Q1BQ3CQ8wQ1BQ14Q15Q8yO2Q1DQ8yQ21O2O2fAQ5=Q8zQ1BQ8LQ8MQ1BQ14Q15Q8|O2Q1DQ8|Q21O2O2fOQ7PQ8PQ1BQ8QQ8RQ1BQ14Q15Q8~O2Q1DQ8~Q21O2O2fTQ7WQ8UfCf5O1Q4gfEf6O1Q4gQ10Q10Q7dQ12Q1kO1Q7eQ1mQ10O1Q3JQ1oQ10O1Q1pQ1qQ1qQ1rQ7fQ3OQ1qO1Q3JQ1oQ10O1Q1pQ1qQ1qQ1rQ3PQ3OQ1qO1Q3JQ1oQ10O1Q1pQ1qQ1qQ1rQ7gQ3OQ1qO1Q6MQ1oQ10O1Q1pQ1qQ1qQ1rQ1nQ1oQ10O1Q1pQ1qQ1qQ1rQ1sQ10Q1uQ2]Q5`O4Q1xO7Q1nQ1oQ10O1Q1pQ1qQ1qQ1rQ1sQ10Q5`Q1vQ24O4Q1xO7O7O8O8O8Q1yQ1|pB2121pB2122pB2123pB012=pB012FQ10Q10Q7hQ3RQ7iQ1BQ14Q15Q7jO2Q1DQ7jQ21O2O2pB1000pB1000pB1000pB112=pB112Ff0Q17Q18Q13feO2O1Q90fKfLfcO5pB2124pB212HpB212>pB012PpB012Qf1f0O2n2001000000121000000pB012JpB012If1f0O2n2001000000121000000pB012?pB012@f1f0O2n2001000000121000000pB212CpB212DpB212ApB212BpB212EpB2129pB212:pB212>pB212HpB2125pB212;pB212<O2O6pB2126pB2127Q1Nf4f4O2Q7tf4O1O6Q8qf@f4f3O2S91O6Q26Q6^Q8pO1S92f4Q8rf4O4Q5BQ92f4Q8rO3O6Q5nQ5of;Q19Q1<O1O2O1S93f0O6pB012Rf0O1Q2JQ8mO1Q2;Q10Q8qQ10Q1GQ10f0Q1KQ8oQ1KQ1MQ10Q1NQ5nQ5of<Q19Q1<O1O2O1S94f5O2S95Q19Q1<O1Q15n0100000020000Q15O2O2O3pB0128S96Q2;Q10Q8tQ96Q56Q1MQ1NQ93f4O2S97Q58Q5;Q5<f0Q94f5f1O3pB2127O4Q1GQ1MQ58Q97O3Q5>Q1MQ58Q1MQ1GQ10Q8uQ1KQ8uQ6vO2O3pB012NQ1zQ10Q1UfMO1O2Q1GQ10f<Q1UfMO1O3S98eQ98Q1zQ10Q16fKO1O2Q1GQ10f>Q16fKO1O3S99eQ99Q1iQ18Q13fKO2S9:O1Q14Q15Q17Q9:O1O2Q2of?Q1hO2Q3?Q2qQ14Q15Q4\O2pB1000pB1000Q3_f@Q1hO2Q3gQ2qQ14Q15Q6EO2pB1000pB1000Q2tfAQ1hO2Q2LQ1GQ10fBQ1KQ2vQ1hQ6EO2Q6CO2O3pB1000Q1efBQ1hO2Q1}Q1BQ14Q15Q6FO2Q1DQ6FQ1hO2O2pB1000Q2|fCQ1hO2Q2~Q1BQ1DQ1hQ76O2Q14Q76Q15O2O2pB1000Q32fDQ1hO2Q2KQ1GQ10Q7:Q15O3pB1000Q36fEQ1hO2Q2KQ1GQ10Q7@fFO3pB1000Q8CQ10Q7CQ10Q1BQ44Q1DfAQ1QO2Q1GQ10Q1TfBfVO2S9;Q1KQ9;Q8KO2O3f@Q5ZQ1DfDQ1QO2Q1BQ14Q15fLO2Q1DfLQ21O2Q1GQ10Q1TfFfZO2S9<Q1KQ9<Q8KO2O3fNQ14Q15fNO2Q7QQ1BQ14Q15Q1^f`O1O2Q1DQ1^f`O1Q1hO2Q1GQ10Q1TfJf^O2S9=Q1KQ9=Q8KO2O3fSQ14Q15Q1^fbO1O2Q7XfCf5O1Q4gfEf6O1Q4gQ10Q1`Q1kO1Q12Q1kO1Q3IQ1mQ10O1Q1nQ1oQ10O1Q1pQ1qQ1qQ1rQ1sQ10Q3MQ2TQ8VO4Q1xO7Q1yQ1|pB2121pB2122pB2123pB012=Q10Q1GQ10f0Q8WO3pB112=f0Q1TfPfdO2O1pB2124pB212HpB212>pB012JpB012If1f0O2n2001000000121000000pB012?pB012@f1f0O2n2001000000121000000pB012ApB012Bf1f0O2n2001000000121000000pB212CpB212DpB212EpB2129pB212:pB2126pB2127pB212>pB212HpB2125pB212;pB212<Q95f0O6pB2127Q8qQ91O6Q26Q92Q93Q1UQ1KQ6^Q8pQ93O2Q19Q1<O1O2O1S9>f4O4Q4BQ92Q93Q9>f4Q1GQ10f4Q93O3S9?Q56Q10f5Q5ng025af<Q19Q1<O1O2O1S9@f0O4Q1GQ10Q9@f5O3Q8\pB212SpB0127Q2JQ9?O1eO5O6pB012Tf0O1n200112U01021112V1112WpB212UQ1GQ10Q26Q6^Q8dO1S9AQ6OQ1UQ1KQ6^Q8dQ6OO2Q19Q1<O1O2O1S9Bf1O4Q8fO3eQ6[g026@f1fEQ6VO3O6Q1GQ10Q6^Q8`Q26Q9AQ6OQ9BO3Q8aQ8dO1O2f1O2Q6[O3eQ1GQ10Q1HQ8ef1O2Q6[O3eQ1GQ10Q1HQ1MQ8cQ1NQ19Q1<O1Q19Q1<O1O2Q8eQ1MQ8cQ1NQ19Q1<O1Q15O2Q8bQ8dn0100000020000n0100000020000f1O2Q6[O3eQ1GQ10Q1HQ1MQ8cQ1NQ1SQ1SO2Q6PQ1MQ8cQ1NQ1SQ1JO2Q6SQ6Nn0100000020000n0100000020000f1O2Q6[O3eQ6\epB012KpB0120O4Q2gQ5zQ5{Q1zQ1MQ5yO2Q2gQ1GQ8cQ1IQ5wg027TS9CO2Q1IfDQ9CO2S9DO3Q1BQ1GQ10Q10pB1000g028nS9EQ5wO1Q9EfDO1O3S9FQ1BQ1GQ2:g02:MS9GQ5wO1Q9GfDO1O3S9HQ1BQ1GQ2:g02;lS9IQ5wO1Q9IfDO1O3S9JQ1BQ1GQ10g02=HS9KQ5wO1Q9KfDO1O3S9LQ1BQ1GQ10g02>gS9MQ5wO1Q9MfDO1O3S9NQ1BQ1GQ2:g02@FS9OQ5wO1Q9OfDO1O3S9PQ1BQ1GQ10g02AcS9QQ5wO1Q9QfDO1O3S9RQ1BQ1GQ10g02CAS9SQ5wO1Q9SfDO1O3S9TQ1BQ1GQ10g02D`S9UQ5wO1Q9UfDO1O3S9VQ1Gg02F?S9Wg02G[S9XQ5wO1Q9XfDO1O3S9YO2S9ZO2S9[O2S9\O2S9]O2S9^O2S9_O2S9`O2S9aO2Q1zQ8cQ9DO2Q2gQ9FQ9aQ1zQ10Q10pB1000Q9EfDO1O2Q2gQ9HQ9`Q1zQ2:Q9GfDO1O2Q2gQ9JQ9_Q1zQ2:Q9IfDO1O2Q2gQ9LQ9^Q1zQ10Q9KfDO1O2Q2gQ9NQ9]Q1zQ10Q9MfDO1O2Q2gQ9PQ9\Q1zQ2:Q9OfDO1O2Q2gQ9RQ9[Q1zQ10Q9QfDO1O2Q2gQ9TQ9ZQ1zQ10Q9SfDO1O2Q2gQ9VQ9YQ1zQ10Q9UfDO1O2Q1zQ9WQ9XfDO1O2O4O4O4O4O4O4O4O4O4O4O4O4O4O4i2X4HtokpB212Xi2Y6HagreepB212Yi2Z3HrepB212Zi2[5HhighpB212[i2\4HlowpB212\i2]3sb'pB212]i2^2ddpB212^i2_2snpB212_Q1BQ1?Q1@Q1VQ1MQ11g02I5Q1MQ11Q1NQ1KQ16f<O1Q1_O2S9bf=O2S9cQ5kQ1SQ5lQ1If<Q1SO2S9dQ5nQ5oQ1Uf?O1Q19Q1<O1O2O1S9eQ1KQ1HQ9dQ9eO2Q19Q1<O1O2O3Q5kQ1JQ5lQ1If<Q1JO2S9fQ1KQ1KQ5rQ1^f>O1O1Q5sO2Q19Q1<O1O2S9gQ1KQ1HQ9fQ9gO2Q19Q1<O1O2O3Q5uQ9bQ5vQ26Q26Q26Q1@f<O1Q16f<O1Q1^Q1Uf?O1O1O3Q1KQ16f<O1Q19Q1<O1O2Q1^Q27Q1Uf?O1Q28O2O1O3Q1KQ16f<O1Q29O2Q1^f>O1O3f<O2O2O3O3O4S9hO3S9iO1Q15Q16Q9iO1S9jQ1[Q13f;Q1\Q13Q1]Q1KQ1^f>O1Q1_O2Q1Uf?O1O2Q1`Q13O1O3O3S9kO4Q1BQ1GQ10Q9jQ9bO3Q1BQ1AQ9kQ9iO2Q1BQ1GQ1MQ1cQ1MQ11Q9hO3Q9cO3Q1df<Q9iO2O2O2O2O2S9leQ9leQ1BQ1?Q1@Q1VQ1MQ11Q1Wf?f>f=f<O4S9mO3S9nO1Q15Q16Q9nO1S9oQ9kO4Q1BQ1GQ10Q9oQ9bO3Q1BQ1AQ9kQ9nO2Q1BQ1GQ1MQ1cQ1MQ11Q9mO3Q9cO3Q1df<Q9nO2O2O2O2O2ei2`4Hu16pB212`i2a3Hu8pB212ai2b3Hd1pB012bi2c3HfDpB012ci2d3HfLpB012df1f0O2n2001000010121000000pB0127i2e4HbufpB012ei2f4HlenpB012fi2g3HsnpB012gi2h4tokspB012hi2i2tspB012ii2j7sym_endpB012ji2k7length0pB012ki2l8distancepB012lo").
Qed.

(** ** 6. The two lazy-loop predicates *)

(** [ins_h] is synchronised with [strstart] whenever the loop is entitled to
    use it: the pending-insert counter is drained and three bytes of
    lookahead exist.  Everywhere else the loop never reads it. *)
Definition SyncOK (g : DeflGeom) (l : LSt) : Prop :=
  ls_insert l = 0 -> MIN_MATCH <= ls_lookahead l ->
  update_hash g (ls_insh l) (ls_window l (ls_strstart l + 2))
  = h3 g (ls_window l) (ls_strstart l).

(** The deferred lazy candidate, in INPUT coordinates so that a window slide
    (which moves [matchstart] and [strstart] together, SwWin's [StepPres])
    preserves it verbatim.  [done] is [zs_done] — the consumed input. *)
Definition MatchCand (g : DeflGeom) (slid : Z) (l : LSt) (done : list Z)
  : Prop :=
  MIN_MATCH <= ls_matchlen l ->
  ls_matchavail l = 1
  /\ 0 <= slid + ls_matchstart l
  /\ 1 <= ls_strstart l - 1 - ls_matchstart l <= dg_max_dist g
  /\ ls_matchlen l <= MAX_MATCH
  /\ ls_matchlen l <= ls_lookahead l + 1
  /\ (forall k, 0 <= k < ls_matchlen l ->
        nth (Z.to_nat (slid + ls_matchstart l + k)) done 0
        = nth (Z.to_nat (slid + (ls_strstart l - 1) + k)) done 0).

Print Assumptions tr_tally_lit_step.
Print Assumptions tr_tally_dist_step.
Print Assumptions h3_roll.
