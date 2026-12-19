(* SPDX-License-Identifier: MIT *)
(** * SwChain — the slow-path walk, part W2: the hash-chain invariant and
      [ins_h] synchronisation through [fill_window].

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    WHAT THIS FILE GLUES.  CresChain.v owns ALL the chain algebra
    ([insert_inv], [slide_inv]/[slide_hash_inv], [window_ext_inv],
    [flr_advance]); this file instantiates it along [fill_window]'s actual
    control flow, using SwFill.v's named pieces ([fwp_slide]/[fwp_pre]/
    [fwp_blit]/[fw_step_shape]).

    THE ONE-CALL SIMPLIFICATION: in the driver's call
    shape ([zr_deflate]: a single [deflate(Z_FINISH)]), [ls_insert] starts 0
    ([deflate_reset]) and NOTHING ever raises it — [fw_insert] decrements,
    the slide clamps DOWN, and [ds_tail]'s [setL_insert] runs only at the
    very end of the stream.  So the walk carries [ls_insert = 0]
    ([cc_ins0]): the [fw_insert] drain never runs, and [fw_seed] reduces to
    the [ins_h] re-seed — which establishes [SyncOK] BY CONSTRUCTION
    (definitionally: [update_hash (update_hash (w ss) (w (ss+1))) (w (ss+2))]
    IS [h3 ss]). *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import
  Base Chunk Deflate Trees CresChain CbFold.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import SwWin SwFill SwTally.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_SwChain () := "I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Chunk8DeflGeom00I47Corelib7Numbers7BinNums1Z00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate3LSt00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate5ZStrm00I89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit7SwTally7GeomOk200I89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit5SwWin6WinInv00I89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit7SwChain7ChainCl00C56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z3addC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Chunk9dg_w_sizeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Chunk;dg_max_distC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate;ls_strstartC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit5SwWin8go_ws_loC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit7SwTally7g2_geomK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit5SwWin8go_ws_hiC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3mulC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit5SwWin7go_maxdI47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z3subK47Corelib7Numbers7BinNums8positive01C89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit7SwTally6g2_u16C89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit5SwWin5wi_ssK47Corelib7Numbers7BinNums1Z01C89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit5SwWin5wi_laC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate<ls_lookaheadC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit5SwWin7wi_roomC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate=ls_windowsizeC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit5SwWin8wi_wsizeI47Corelib4Init5Logic3and00C89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6SwFill9fwp_slideI:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9CresChain8ChainInv00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate9ls_windowC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate7ls_prevC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate7ls_headC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate9ls_insertC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit7SwTally6SyncOKC56Stdlib6ZArith6BinInt1Z9mod_smallK47Corelib4Init9Datatypes4list02I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega:ZMicromega;ZArithProof01K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega7EnvRing5PExpr01K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega=RingMicromega3Op205C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base3u32C47Corelib4Init5Logic8eq_ind_rC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate:slide_hashC56Stdlib6ZArith6BinInt1Z3ltbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate?setL_blockstartC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate=ls_blockstartC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate=setL_strstartC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate?setL_matchstartC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate=ls_matchstartC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate;setL_windowC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate8win_moveC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate;setL_insertC47Corelib4Init5Logic6eq_symK47Corelib4Init9Datatypes4bool02C56Stdlib6ZArith6BinInt1Z6ltb_geC47Corelib4Init5Logic6eq_indK89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit7SwChain7ChainCl01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9CresChain>slide_hash_invC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit7SwTally6g2_wb0C89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit7SwTally6g2_hb0C89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit7SwTally5g2_wsC56Stdlib6ZArith6BinInt1Z3powC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit7SwTally5g2_wmC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Chunk9dg_w_maskK46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega:ZMicromega;ZArithProof03C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base4zarrC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate9setL_prevC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate;slide_rangeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate9setL_headC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Chunk<dg_hash_sizeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Chunk9MIN_MATCHC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate;update_hashC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate7ls_inshC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9CresChain2h3C56Stdlib6ZArith6BinInt1Z8leb_specI47Corelib4Init9Datatypes8BoolSpec00C56Stdlib6ZArith6BinInt1Z3lebC47Corelib4Init9Datatypes4andbC56Stdlib6ZArith6BinInt1Z8ltb_specC47Corelib4Init5Logic8eq_transC57Corelib7BinNums6IntDef1Z3addC57Corelib7BinNums6IntDef1Z3subC47Corelib4Init5Logic7f_equalK46Stdlib9micromega5Tauto8GFormula03".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Local Ltac lsimp :=
  cbn [ls_window ls_prev ls_head ls_insh ls_blockstart ls_matchlen
       ls_prevmatch ls_matchavail ls_strstart ls_matchstart ls_lookahead
       ls_prevlen ls_insert ls_highwater ls_windowsize
       setL_window setL_prev setL_head setL_insh setL_blockstart
       setL_matchlen setL_prevmatch setL_matchavail setL_strstart
       setL_matchstart setL_lookahead setL_prevlen setL_insert
       setL_highwater setL_windowsize
       fst snd].

(** ** 1. The chain clause the walk carries *)

Record ChainCl (g : DeflGeom) (Ins : Z -> Prop) (l : LSt) : Prop
  := mkChainCl {
  cc_inv  : ChainInv g (ls_window l) (ls_prev l) (ls_head l)
                     (ls_strstart l) (ls_lookahead l) Ins;
  cc_hi   : forall p, Ins p -> p < ls_strstart l;
  cc_ins0 : ls_insert l = 0;
  cc_sync : SyncOK g l
}.

(** The empty chain at the reset state: [lm_init] clears [head], and the
    empty [Ins] satisfies every clause vacuously. *)
Lemma chaincl_reset : forall g wbits hbits wrap,
  GeomOk2 g wbits hbits ->
  ChainCl g (fun _ => False) (d_ls (deflate_reset g wrap)).
Proof.
  intros g wbits hbits wrap Hg.
  unfold deflate_reset. cbn [d_ls].
  unfold lm_init, clear_hash. lsimp.
  constructor.
  - constructor; try (intros p Hp; exact (False_ind _ Hp)).
    + (* head entries: cleared range reads NIL, outside is zzero = NIL *)
      intros h Hh. lsimp. left.
      destruct ((0 <=? h) && (h <? dg_hash_size g)); reflexivity.
    + (* head_h3: heads are NIL, and NIL is never above the floor *)
      intros h Hh Hgt. exfalso.
      revert Hgt. lsimp.
      destruct ((0 <=? h) && (h <? dg_hash_size g));
        unfold NIL, flr, zzero, zconst;
        (* this lia does not see through [Z.max]; hand it the bound *)
        (intros Hx; pose proof (Z.le_max_l 0 (0 - dg_w_size g)); lia).
  - intros p Hp. destruct Hp.
  - lsimp. reflexivity.
  - unfold SyncOK. lsimp. intros _ Hla.
    unfold MIN_MATCH in Hla. lia.
Qed.

(** ** 2. Through the slide *)

Lemma chaincl_slide : forall g wbits hbits l st slid Ins,
  GeomOk2 g wbits hbits ->
  WinInv g slid l st ->
  ChainCl g Ins l ->
  dg_w_size g + dg_max_dist g <= ls_strstart l ->
  ChainCl g (fun p => 0 <= p /\ Ins (p + dg_w_size g)) (fwp_slide g l).
Proof.
  ltac2:(KReplay.run1 (kr_t_SwChain ()) [] "p%1p%2p%3p%4p%5p'2g0000g001OS10Q10g001mS11g003IQ10Q10p-0pB1000g004gf6f5f4O3g0069f7f2f4f3O4g007HS12f8f2f5O3g008ZS13g0096S14g009SS15f9O1g00;1S16f9O1O2g00<QS17f6O1O2g00>3f:g00?BS18f:f9f8f3O4O2Q13g00@RS19g00A0S1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:g00AUS1;O1O1S1<O1S1=O1O1S1>O1O1O1O1S1?O1S1@Q15f:O1O2g00B:f;Q18f;f:f9f4O4O2g00CIS1Ag00CeS1BQ19Q1:Q1;O1O1S1CQ15f;O1O2Q19Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1?O1O1O1O1O1O1O1S1DO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1EO2g00DBf<Q18f<f;f:f5O4O2g00EPS1FQ10Q16f<O1g00EjS1GQ15f<O1Q19Q1:g00FGS1HQ1HQ1>O1O1O1O1S1IO2O3g00Flf=f<f;f6O4Q13Q1BQ1CQ15f=O1O2Q19Q1DO1S1JO2g00H;f>f9f;f:f6O5Q13g00IGS1KQ17f;O1O2g00Ief?f:f<f;f7O5Q13Q1Kg00K1S1Lf<O1O2g00LTf@f;f=f<f8O5Q13Q14Q17f=O1Q1Lf=O1O2g00MbS1Mf=O1O2g00OFfAf<f>f=f9O5Q1FQ10Q1Mf>O1Q1BQ1CQ15fAO1O2O3Q12fBf<f?Q12fCQ10g00PUS1NQ13Q1Kf0O2S1Of>Q14f0Q15fDO1O2O1O2i201ppB0120g00Q0S1PfCf@O2O3f9g00RAS1QfFg00SdS1RfCO1g00UDS1SfCO1g00VbS1TfCO1Q17fCO1Q1LfCO1f@O7Q10fBf0O1Q1Af1Q17fFO1O2pB1000pB1120Q1FQ10g00X@S1UfEO1Q1KO3g00Y`S1VfIfFO2g00ZoQ1GQ1GQ1MfGO1Q1LfGO1O2Q17fGO1O2S1WQ1EQ10Q10Q10Q10Q10g00[RS1Xg00\2S1Yg00\^S1Zg00]JS1[Q10g00^3S1\Q10g00^\S1]Q1]Q1]Q1]Q1]g00_;S1^O1O1S1_O1S1`O1S1aO1O2Q1[Q10Q1\Q10Q1`O2S1bQ1[Q10g00_ZS1cQ10g00`CS1dQ10g00`dS1eQ1;O1O2S1fQ1\Q10Q1_O2S1gO3Q1[Q10Q1\Q10Q1]Q1^O1O2S1hQ1\Q10Q1^O2S1iO3S1jO3S1kO3S1lO3g00aBS1mO2g00anS1nQ1YO1O3g00bNS1oQ1YO1g00bnS1pQ10Q1pQ10g00cLS1qQ10O1f2g00cjS1rQ10f5O2S1sO4f1Q1pQ10Q1rQ10f4O2S1tf3Q1qQ10O1O4O4g00dHS1uQ10O1g00dfS1vg00eJS1wQ10O1g00f5S1xg00fTS1yQ1yg00g4S1zg00gTS1{Q1wQ10O1Q1xQ1yQ1yQ1zg00h8S1|Q10g00hcS1}Q10Q1;O2S1~g00iFS20g00imS21Q10g00jPS22Q10Q1CO2S23Q1}Q10Q1HQ1:Q1;O1O1O2S24O3O4g00k3S25O7g00kSS26Q1yO1Q1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q1wQ10O1Q1xQ1yQ1yQ1zQ1|Q10g00l5S27Q10Q1}Q10Q1HQ1;O1O2S28Q1}Q10Q1:Q1;O1O2S29O3g00lXS2:Q1~O4Q25O7Q26Q1yO1Q1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q1wQ10O1Q1xQ1yQ1yQ1zQ1|Q10Q22Q10Q1KO2S2;Q2:Q29O4Q25O7Q26Q1yO1Q1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q1wQ10O1Q1xQ1yQ1yQ1zQ1|Q10Q1}Q10Q1:Q1HQ1;O1O1S2<O2S2=Q20g00m?S2>Q10Q24Q22Q10Q1IO2S2?O3O4Q25O7Q26Q1yO1Q1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q1wQ10O1Q1xQ1yQ1yQ1zQ1|Q10Q27Q10Q24Q2=O3Q2:Q28O4Q25O7Q26Q1yO1g00mbS2@Q1wQ10O1Q1xQ1yQ1yQ1zQ1{Q1wQ10O1Q1xQ1yQ1yQ1zQ1|Q10Q2;Q2:Q2>Q10Q2>Q10Q1~Q29O3S2AQ28O3S2BO4Q25O7Q1{Q1wQ10O1Q1xQ1yQ1yQ1zQ1|Q10Q2Bg00nFS2CQ22Q10Q1EO2O4Q25O7O7O8O8O8O8O8g00nmQ1wQ10O1Q1zO2S2Dg00oOS2Ef0f2g010AS2Fg010[S2Gg011;S2HO2S2IQ1FQ2Gg011[f0f2O2Q2HO3dg012GQ10Q1Kf1O3S2JO4S2Ki214__ffpB2121i228__varmappB2122i235__witpB2123i244__x1pB0124i254__x2pB0125i264__x3pB0126i274__x4pB0127i284__x5pB0128Q10Q10Q10Q10Q10Q1FQ10f0Q1BQ1Cf3O2O3Q13Q14f3f2O2f1O2Q13Q1Kf3O2S2LQ1FQ10f7Q1Gf6Q1IO2O3Q13Q14f7f8O2f6O2Q1NQ13Q1KQ1GQ1Gf5f6O2f7O2S2MO2Q1AQ2MQ1EO2O2pB1000pB1000pB1000pB1000pB1000pB1124pB1125pB1126pB1127pB1128f0Q16fKO1Q15fKO1Q17fHO1Q1LfHO1Q1MfHO1f9f:f;f>fAO:i297__arithpB2129O3Q1FQ10g012fS2NQ1WO1Q1WO3S2OeQ2Og014=S2PQ10Q1GQ1GQ1MfHO1Q1LfHO1O2Q17fHO1O2S2QQ10Q12fLQ10Q1NQ1OfGQ14f0Q15fMO1O2O1O2pB0120g014[S2RfLQ2GQ11g016<S2SQ17g016YS2TQ1Gg018?S2Ug019cS2VQ1GQ17g01;GS2WQ1Gg01<mS2Xg01>QS2Yg01@3S2ZQ1KQ15fLO1Q1GQ15fLO1f0O2Q1RfIO1O4fIO2S2[O1Q15fLO1O2Q2[O2S2\O1Q15fLO1O2Q2\O2S2]O1Q15fLO1O2Q2]O2S2^O1S2_Q1UQ2^O1O2g01ARS2`Q2_Q2^O2Q2^n0100000020101O2O3i2:1zpB012:Q15fKO1Q10Q2FQ10Q15fLO1O2Q1FQ10f0Q15fLO1O3S2aeQ2aQ10Q10Q10Q10Q1XQ1YQ1ZQ1[Q10Q1cQ10Q1fQ1hO3Q1iO3Q1mO2Q1nQ1YO1O3Q1oQ1YO1Q1pQ10Q1pQ10Q1tf2Q1qQ10O1O4f1Q1rQ10f3O2S2bO4Q1uQ10O1Q1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q1wQ10O1Q1xQ1yQ1yQ1zQ1|Q10Q29Q20Q21Q10Q23Q1~O3S2cO4Q25O7Q26Q1yO1Q1{Q1wQ10O1Q1xQ1yQ1yQ1zQ1|Q10Q2>Q10Q1~Q2>Q10Q2>Q10Q29Q28O3S2dQ1}Q10Q1<O2S2eO3O3Q20Q2>Q10Q27Q10Q2eQ28O3Q1~O3O4Q25O7O8Q2DQ2KpB2121pB2122pB2123pB0124pB0125pB0126pB0127Q10Q10Q10Q10Q1FQ10f1Q1BQ1Cf0O2O3Q1FQ10Q1Gf1Q1GQ1Gf2f3O2S2ff4O2O2Q1GQ14f4f3O2f1O2O3pB1000pB1124pB1125pB1126pB1127f0Q17fKO1Q1LfKO1Q1MfKO1f2f<O5pB2129i2;7heq_wszpB212;Q1FQ10Q1Gf0Q1GQ1GQ1MfIO1Q1LfIO1O2Q17fIO1O2O2Q1GQ14Q17fIO1Q1LfIO1O2f0O2O3Q2PQ10Q1GQ14Q17fJO1Q1LfJO1O2f1O2S2gQ10Q12fNQ10Q1NQ1OfIQ14f0f3O2O1O2S2hpB0120S2iQ2RfNQ2GQ11Q2SQ17Q2TQ1GQ2UQ2VQ1GQ17Q2WQ1GQ2XQ2YQ2ZQ1Kf2f0Q1RfKO1O4fKO2S2jO1f2O2Q2jO2S2kO1f2O2Q2kO2S2lO1f2O2Q2lO2S2mO1S2nQ1UQ2mO1O2Q2`Q2nQ2mO2Q2mn0100000020101O2O3pB012:Q2PQ10Q1KQ10Q12fNQ2iQ2RfNQ2GQ11Q2SQ1GQ17fKO1f2O2S2of0O2Q2`Q2oQ2TQ1GQ2UfKO1f2O2Q2VQ2oQ2WQ1GQ2XfKO1f2O2Q2YQ2ZQ1Kf2Q1GQ14Q17fKO1Q1LfKO1O2S2pf2O2Q1RfKO1O4fKO2O2O2O2S2qO2Q2qn0100000020000O2O3pB012:g01C4Q2GQ2SQ1GQ17fJO1f1O2Q1KO2S2rg01CPS2sQ10Q10Q1NQ1FQ2GQ2Sf1f0O2Q2sO3Q13f1f2O2S2tpB1000Q13f0f1O2Q1FQ2GQ2Sf2f1O2Q2sO3pB1000S2uQ2tQ1FQ2GQ2Sf3f2O2Q2sO3pB1000g01D0f1f0O2f0n2001000000120000000i2<1ypB012<i2=1xpB012=Q10Q10Q2upB112<pB112=f0Q2oQ1KQ2FQ10Q15fNO1O2Q1FQ10f2Q15fNO1O3S2veS2wQ2vQ10Q10Q10Q1XQ1YQ1ZQ1[Q10Q1cQ10Q1fQ1bO3Q1[Q10Q1gQ1jO3S2xO3S2yQ1mO2Q1nQ1YO1O3Q1oQ1YO1Q1pQ10Q1pQ10Q2bf2Q1qQ10O1O4S2zf1Q1qQ10O1O4Q1uQ10O1Q1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q1wQ10O1Q1xQ1yQ1yQ1zQ1|Q10Q2eQ20Q2>Q10Q29Q2?O3O4Q25O7Q26Q1yO1Q1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q1wQ10O1Q1xQ1yQ1yQ1zQ1|Q10Q22Q10Q1@O2S2{Q2:Q29O4Q25O7Q26Q1yO1Q1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q1wQ10O1Q1xQ1yQ1yQ1zQ1|Q10Q27Q10Q29Q2eO3Q2:Q1~O4Q25O7Q26Q1yO1Q1{Q1wQ10O1Q1xQ1yQ1yQ1zQ1|Q10Q2;Q2:Q2AO4Q25O7O8O8O8Q2DQ2KpB2121pB2122pB2123pB0124pB0125pB0126Q10Q10Q10Q1FQ10f2Q1Gf1Q1IO2O3Q13Q1@f2O2Q13Q14f3f4O2S2|f2O2Q13Q1KQ1Gf3f4O2O2pB1000pB1000pB1000pB1124pB1125pB1126f0Q16fPO1f4Q17fMO1fCfEfFO6pB2129pB212;O3i2>1HpB212>O4Q1FQ2GQ2sQ2rO3g01DPS2}Q2GQ2sQ2GQ12fOQ10Q1NQ1OfJQ14f0f4O2O1O2pB0120Q2RfOQ2GQ11f0Q2`Q1GQ17fLO1f3O2S2~Q2TQ1GQ2UfLO1f3O2Q2VQ2~Q2WQ1GQ2XfLO1f3O2Q2YQ2ZQ1Kf3Q1GQ14Q17fLO1Q1LfLO1O2f3O2Q1RfLO1O4fLO2O2O2O2S30O2Q30n0100000020000O2O3i2?1bpB012?g01DlfNQ2iQ2RfNQ2qO2S31g01F>fNfMfLg01GefNfMfLfGO4Q13Q1KfMO2eg01I4fNfMfLfGO4Q13Q1KfLO2eg01JCfNfMfLfGO4Q1FQ10Q15fNO1g01KQQ1CfMO2O3eg01KnfNfMfLfGO4Q1FQ10g01M<fNO1Q1GQ15fNO1Q19Q1;O1O2O3eQ1RfKO1Q1SfKO1Q1TfKO1Q17fKO1Q1LfKO1fHQ2qf7Q1QfNQ1RfKO1Q1SfKO1Q1TfKO1Q17fKO1Q1LfKO1fHO7eQ2wQ2vQ10Q10Q10Q10Q1XQ1YQ1ZQ1[Q10Q1cQ10Q1fQ1\Q10Q1aO2S32O3Q2yO3Q1mO2Q1nQ1YO1O3Q1oQ1YO1Q1pQ10Q2zf1Q1pQ10Q1tf4Q1qQ10O1O4O4Q1uQ10O1Q1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q1wQ10O1Q1xQ1yQ1yQ1zQ1|Q10Q2eQ20Q1~O4Q25O7Q26Q1yO1Q1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q1wQ10O1Q1xQ1yQ1yQ1zQ1|Q10Q24Q20Q2>Q10Q2eQ2?O3O4Q25O7Q26Q1yO1Q1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q1wQ10O1Q1xQ1yQ1yQ1zQ1|Q10Q2{Q2:Q2eO4Q25O7Q26Q1yO1Q1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q1wQ10O1Q1xQ1yQ1yQ1zQ1|Q10Q27Q10Q2eQ24O3Q2:Q29O4Q25O7Q26Q1yO1Q1{Q1wQ10O1Q1xQ1yQ1yQ1zQ1|Q10Q1~Q2:Q29O4Q25O7O8O8O8O8Q2DQ2KpB2121pB2122pB2123pB0124pB0125pB0126pB0127Q10Q10Q10Q10Q1FQ10f2f0O3Q1FQ10f4Q1Gf3Q1IO2O3Q13Q1@f4O2Q13Q14f5f6O2f4O2Q13f4f5O2pB1000pB1000pB1000pB1000pB1124pB1125pB1126pB1127f0Q16fPO1f4Q17fMO1Q15fPO1f1fCfEfFO8pB2129pB212;Q13Q15fNO1Q17fKO1O2eQ2wQ2vQ10Q10Q10Q10Q10Q1XQ1YQ1ZQ1[Q10g01NZS33Q10g01OCQ10Q1CO2S34Q1bO3Q1kO3Q1mO2Q1nQ1YO1O3Q1oQ1YO1Q1pQ10Q1rQ10f2O2S35f1Q1pQ10Q1tf3Q1sO4O4Q1uQ10O1Q1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q1wQ10O1Q1xQ1yQ1yQ1zQ1|Q10Q24Q20Q28O4Q25O7Q26Q1yO1Q1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q1wQ10O1Q1xQ1yQ1yQ1zQ1|Q10Q2>Q10Q24Q2>Q10Q2>Q10Q1}Q10Q1HQ1HQ1;O1O1O2S36Q29O3Q1~O3O3Q20Q2>Q10Q27Q10Q1~Q29O3S37Q24O3O4Q25O7Q26Q1yO1Q1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q1wQ10O1Q1xQ1yQ1yQ1zQ1|Q10Q37Q2:Q36O4Q25O7Q26Q1yO1Q1{Q1wQ10O1Q1xQ1yQ1yQ1zQ1|Q10Q37Q2:Q21Q10Q23Q28O3S38O4Q25O7O8O8O8Q2DQ2KpB2121pB2122pB2123pB0124pB0125pB0126pB0127pB0128Q10Q10Q10Q10Q10Q1FQ10f3f2O3Q1FQ10Q1Gf4Q1GQ1Gf5f2O2f1O2O2Q1GQ14f1f2O2S39f4O2O3Q13Q14f2f3O2f6O2Q13Q2|Q1BQ1Cf5O2O2pB1000pB1000pB1000pB1124pB1125pB1126pB1127pB1128f0Q1MfMO1f4Q15fPO1Q1LfMO1Q17fMO1f1f3f?O8pB2129pB212;Q13Q2pQ1BQ1CQ15fNO1O2S3:O2eQ2wQ2vQ10Q1nQ1YO1Q1oQ1YO1Q1rQ10f1O2S3;Q1uQ10O1Q1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q1wQ10O1Q1xQ1yQ1yQ1zQ1|Q10Q2;Q2:Q1~O4Q25O7S3<Q26Q1yO1Q3<O8Q2DQ2KpB2121pB2122pB2123pB0124Q10Q1OQ13Q1Kf1O2S3=pB1000pB1124f0Q1LfMO1f@O2pB2129pB212;Q13Q1KQ1LfKO1O2eQ2wQ2vQ10Q10Q1XQ1Yg01OlQ1iQ1ZQ1[Q10Q33Q10Q34Q1iO3Q1[Q10Q1cQ10Q1dQ10Q1eQ1:Q1;O1O1O2Q1bO3Q1gO3O3Q1mO2O2Q1nQ1YO1O3Q1oQ1YO1Q1pQ10Q1qQ10O1f1Q35O4Q1uQ10O1Q1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q1wQ10O1Q1xQ1yQ1yQ1zQ1|Q10Q28Q20Q1~O4Q25O7Q26Q1yO1Q1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q1wQ10O1Q1xQ1yQ1yQ1zQ1|Q10Q38Q2:Q22Q10Q1JO2S3>O4Q25O7Q26Q1yO1Q1{Q1wQ10O1Q1xQ1yQ1yQ1zQ1|Q10Q2cQ2:Q3>O4Q25O7O8O8Q2DQ2KpB2121pB2122pB2123pB0124pB0125Q10Q10Q1FQ10f1f0O3Q13Q1BQ1Cf2O2Q1JO2S3?Q3?pB1000pB1000pB1124pB1125f0f4Q15fPO1f1fBO4pB2129pB212;Q13Q3:Q1JO2eQ2Fg01PXS3@Q2ZQ1KQ15fNO1Q1GQ2pQ15fNO1O2Q1RfKO1O4S3AO2Q1FQ3@Q1RQ2qO1Q3AO3eQ2FQ3@Q1SfKO1O2Q1FQ3@Q1SQ2qO1S3BQ1SfKO1O3eQ2FQ3@Q1TfKO1O2Q1FQ3@Q1TQ2qO1S3CQ1TfKO1O3eQ2FQ10Q1GQ17fKO1Q15fNO1O2S3DO2Q1FQ10Q17Q2qO1Q3DO3eQ2FQ10Q1LfKO1O2Q1FQ10Q1LQ2qO1Q1LfKO1O3eOHQ10Q2hQ1NQ3=fJQ14f1f4O2O1Q1Af2Q17Q2RfQQ2TQ1GQ2UfNO1f5O2Q2VQ1GQ17fNO1f5O2S3EQ2WQ1GQ2XfNO1f5O2Q2YQ2ZQ1Kf5Q1GQ14Q17fNO1Q1LfNO1O2f5O2S3FQ1RfNO1O4S3GfNO2O2O2O2O2O1O2f0Q2LfMQ14f4f7O2O1f<Q14f5f8O2S3Hf0O2Q1AQ3HQ17fQO1O2Q2FQ10Q15fUO1O2Q1FQ10f9Q15fUO1O3S3IeQ3IQ10Q10Q10Q1nQ1YO1Q1oQ1YO1Q1pQ10Q35f1Q2bO4Q1uQ10O1Q1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q1wQ10O1Q1xQ1yQ1yQ1zQ1|Q10Q27Q10Q1~Q28O3Q2CQ29O4Q25O7Q26Q1yO1Q1{Q1wQ10O1Q1xQ1yQ1yQ1zQ1|Q10Q1~Q2CQ2dO4Q25O7O8Q2DQ2KpB2121pB2122pB2123pB0124pB0125pB0126Q10Q10Q10Q1AQ14f0f2O2S3Jf1O2Q1Af1Q2fO2pB1000pB1124pB1125pB1126f0f;Q17fTO1f8f2O4pB2129pB212;Q1Af6Q17g01R0S3Kg01SPS3LQ15fUO1Q15fUO1Q1SQ2TQ1GQ2UfRO1f9O2Q2VQ1GQ17fRO1f9O2S3MQ2WQ1GQ2XfRO1f9O2Q2YQ2ZQ1Kf9Q1GQ14Q17fRO1Q1LfRO1O2f9O2S3NQ1RfRO1O4fRO2O2O2O2S3OO1O3g01U2S3PQ3Lg01VRS3QfUO1Q15fUO1Q1TQ3OO1O3Q3OO2O2O1O2eQ1Af6Q17Q2RfUQ3OO2O1O2ei2@3HhipB212@i2A2HppB012Ai2B3Hp0pB012Bf1f0O2n2001000000121000000pB012>pB0120f5Q1FQ10Q1UQ3KQ3LQ15fNO1Q15fNO1Q3BO3Q3PQ3LQ3QfNO1Q15fNO1Q3CO3Q2qO2O2O1Q1KO3S3ReQ1FQ10Q1UQ31O1Q1KO3eQ1FQ10Q1UfKO1Q1KO3Q13g01X3S3SQ1LfLO1O2f6f7Q2FQ10Q15fPO1O2Q1FQ10f4Q15fPO1O3S3TeQ3Tf7f8O1Q13Q3SQ1LfNO1O2Q1FQ10g01YQS3UfRg01[3S3VfOO1Q1RfOQ14Q17fOO1Q1CO2O2O3g01\QS3WfRQ1RfOO1Q17fOO1O3O3S3XpB1000f0f2O1Q3XQ10Q1nQ1YO1Q1oQ1YO1Q3;Q1uQ10O1Q1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q1wQ10O1Q1xQ1yQ1yQ1zQ1|Q10Q22Q10Q19Q1HQ1;O1O1S3YO2S3ZQ2:Q1~O4Q25O7S3[Q26Q1yO1Q3[O8Q2DQ2KpB2121pB2122pB2123pB0124Q10Q13Q3Yf0O2Q13Q3Yf1O2pB1000pB1124f0Q1LfQO1f4O2pB2129i2C5HsyncpB212CpB212CpB212;Q13Q3SQ1LfMO1O2eO2Q1FQ10Q3UfPQ3VfMO1Q1RfMQ14Q17fMO1Q1CO2O2O3Q3WfPQ1RfMO1Q17fMO1O3O3Q3EQ10Q1GQ14Q17fOO1Q1LfOO1O2f6O2Q10Q10Q1NQ13f2f0O2Q13f0Q14f2Q1CO2S3\O2O2S3]g01]lQ1Kf1O2g01^NS3^Q3=Q1Af1Q1KO2g01_2S3_Q1Kf1O2S3`O3Q3_Q1Kf2O2S3aQ2GQ3^Q2LQ1Af3Q1KO2S3bQ1FQ10Q2GQ10g01_OS3cf1Q2Sf5Q14Q1Kf6O2S3dO2S3eO2Q1RfVQ14Q1Gf5Q1KO2f=O2O2S3fQ1RfVf5O2S3gn0100000020000Q1RfVQ14f5f=O2O2S3hO3f1Q13Q1Kf4O2g01_mf5Q3dO2Q3^Q1Af5Q3dO2Q13Q3df5O2Q3eO3Q2Sf6Q14Q1Kf7O2O2Q2GQ3^Q1Af7Q14Q1Kf8O2S3iO2Q13Q3if7O2Q1FQ10Q2GQ10Q3cQ2Hf1O2Q1RfZQ14Q1Gf9Q1KO2fAO2S3jO2S3kQ1RfZf9O2S3ln0100000020000Q1RfZQ14f9fAO2S3mO2S3nO3f1Q1Af8Q14Q1Kf9O2S3oO2Q2FQ10Q1GQ14Q17fZO1Q1LfZO1O2fAO2S3pO2Q1FQ10f:Q3pO3S3qeS3rQ3qQ2FQ10Q1GQ17f[O1fBO2S3sO2Q1FQ10f<Q3sO3S3teS3uQ3tQ2FQ10Q15f_O1O2Q1FQ10fCQ15f_O1O3S3veS3wQ3vfFfGO1Q13Q3SQ1Lf]O1O2Q1FQ10Q3UfaQ3Vf^O1Q1Rf^Q14Q17f^O1Q1CO2O2O3Q3WfaQ1Rf^O1Q17f^O1O3O3S3xpB1000S3yf0fAO1Q3xQ10Q10Q1nQ1YO1Q1oQ1YO1Q1pQ10Q35f1Q1qQ10O1O4S3zQ1uQ10O1Q1{Q1wQ10O1Q1xQ1yQ1yQ1zQ1|Q10Q27Q10Q2>Q10Q1~Q2;O3Q29O3Q20Q37O4Q25O7Q2DQ2KpB2121pB2122pB2123pB0124pB0125Q10Q10Q1FQ10Q14Q1Gf0Q1KO2S3{f1O2Q14f0f1O2O3pB1124pB1125f0fGf?O2pB2129pB212CpB212CpB212;i2D7heq_ss2pB212Di2E7heq_cntpB212EQ1FQ10Q3jQ3mO3Q2FQ11f[O2Q1FQ11f[f[O3Q1FQ11f\f\O3Q1FQ10Q14Q1Gf<Q1KO2fDO2Q14f<fDO2O3g01`OQ10Q1Rf^g01`mS3|g01aLS3}f=Q1KO2fEO2S3~O2S40Q40Q1Rf^Q3|f=fEO2S41O2g01akS42Q3@Q10Q3@f0Q3|Q3}f>Q1KO2fFO2O1i2F1fpB012FQ1Rf^O1Q1Rf^O1Q2FQ3@Q1Rf^O1O2O6Q42Q10Q10Q1Rf^O1Q3~Q41f0O6O6i2G2H0pB012GpB012>f0O1pB212>f0O1pB212>Q1FQ10Q2GQ10Q3cQ2HQ2HO2Q3kQ3ln0100000020000Q3nO3ei2H2H2pB012Hf0O1Q13Q3of8O2Q3rQ3qQ3uQ3tQ3wQ3vfFfGO1Q3yf0fAO1Q3xp-0p-0Q10Q10Q10Q10Q1XQ1YQ1ZQ2xQ1mO2Q1nQ1YO1O3Q1oQ1YO1Q1pQ10Q1pQ10Q1pQ10Q35f4Q1tO4f4Q3;O4f4Q1pQ10Q1pQ10Q2bf4Q1qQ10O1O4f4Q1qQ10O1O4O4Q1uQ10O1Q1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q1wQ10O1Q1xQ1yQ1yQ1zQ1|Q10Q27Q10Q2;Q2>Q10Q27Q10Q1}Q10Q1=O2S43Q1}Q10Q1HQ1<O1O2S44O3Q2=O3O3Q2:Q1}Q10Q1:Q2<O1O2S45O4Q25O7Q26Q1yO1Q1vQ1wQ10O1Q1xQ1yQ1yQ1zQ2@Q1wQ10O1Q1xQ1yQ1yQ1zg01bHS46Q1wQ10O1Q1xQ1yQ1yQ1zf6O6S47Q1{Q1wQ10O1Q1xQ1yQ1yQ1zQ1|Q10Q45Q2:Q27Q10Q2>Q10Q43Q2=O3S48Q23O3O4Q25O7O7Q26Q1yO1Q1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q1wQ10O1Q1xQ1yQ1yQ1zQ1|Q10Q3ZQ2:Q44O4Q25O7Q26Q1yO1Q46Q1wQ10O1Q1xQ1yQ1yQ1zf7O6S49O8O8O8Q2DQ2KpB2121pB2122pB2123pB0124pB0125pB0126pB0127i2I4__p1pB012Ii2J4__p2pB012Jp-0p-0Q10Q10Q10Q10Q13Q14Q1KQ1GQ39f0O2O2f3O2Q1Nf5Q13f4Q14Q1Gf2f1O2Q1CO2O2O2Q13Q3Yf4O2f8pB1000pB1000pB1000pB1124pB1125pB1126pB1127pB112IpB112Jf0Q1FQ10Q2GQ10Q3cQ2HQ2sO2S4:Q1Rf`Q14Q1Gf?Q1KO2fGO2O2Q1Rf`f?O2n0100000020000Q1Rf`Q14f?fGO2O2O3Q13Q1GQ17f`O1fGO2f?O2f?Q1Lf`O1Q17f`O1fGf6f>fCO9pB2129pB212CpB212CpB212;pB212DpB212EQ1FQ10Q2GQ10Q4:Q3kQ3ln0100000020000Q3nO3epB012Hf0O1n200212?00000021100011000i2K2b0pB212KpB212?i2L2H1pB012Lf0O1Q1Af4Q1KO2Q2FQ10Q1GQ14Q17fVO1Q1LfVO1O2f=O2S4;O2Q1FQ10f6Q4;O3S4<eQ4<Q2FQ10Q1GQ17fWO1f>O2S4=O2Q1FQ10f8Q4=O3S4>eQ4>Q2FQ10Q15f[O1O2Q1FQ10f?Q15f[O1O3S4?eQ4?fBfCO1Q13Q3SQ1LfYO1O2Q1FQ10Q3Uf]Q3VfZO1Q1RfZQ14Q17fZO1Q1CO2O2O3Q3Wf]Q1RfZO1Q17fZO1O3O3S4@pB1000f0f=O1Q4@p-0p-0Q10Q10Q10Q10Q1XQ1YQ1ZQ1[Q10Q32Q1lO3Q1mO2Q1nQ1YO1O3Q1oQ1YO1Q1pQ10Q1pQ10Q1pQ10Q2bf4Q1tO4f4Q3;O4f4Q1pQ10Q1qQ10O1f4Q35O4O4Q1uQ10O1Q1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q1wQ10O1Q1xQ1yQ1yQ1zQ1|Q10Q45Q2CQ2;O4Q25O7Q26Q1yO1Q1vQ1wQ10O1Q1xQ1yQ1yQ1zQ2@Q1wQ10O1Q1xQ1yQ1yQ1zQ1{Q1wQ10O1Q1xQ1yQ1yQ1zQ1|Q10Q48Q2:Q45O4Q25O7Q47O7Q26Q1yO1Q1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q1wQ10O1Q1xQ1yQ1yQ1zQ1|Q10Q36Q20Q2>Q10Q2=Q2?O3O4Q25O7Q26Q1yO1Q1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q1wQ10O1Q1xQ1yQ1yQ1zQ1|Q10Q2{Q2:Q2=O4Q25O7Q26Q1yO1Q1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q1wQ10O1Q1xQ1yQ1yQ1zQ1|Q10Q27Q10Q2=Q36O3Q2:Q43O4Q25O7Q26Q1yO1Q49O8O8O8O8O8Q2DQ2KpB2121pB2122pB2123pB0124pB0125pB0126pB0127pB012IpB012Jp-0p-0Q10Q10Q10Q10Q3bQ1NQ13Q1Gf3f1O2f4O2f5O2Q1FQ10f3Q1Gf2Q1IO2O3Q13Q1@f3O2Q13Q14f4f5O2f6O2f:pB1000pB1000pB1000pB1000pB1000pB1124pB1125pB1126pB1127pB112IpB112Jf0Q1FQ10Q2GQ10Q3cQ2sQ2Sf;Q14Q1Kf<O2O2O2Q1Rf\Q14Q1Gf;Q1KO2fCO2O2Q1Rf\f;O2n0100000020000Q1Rf\Q14f;fCO2O2O3Q13f;Q14Q1GQ17f\O1fCO2Q1CO2O2f;Q17f\O1Q16f_O1fCf6f:fRfTfUO;pB2129pB212CpB212CpB212;pB212DpB212EQ1FQ10Q2GQ10Q3cQ2sQ3eO2Q3fQ3gn0100000020000Q3hO3epB012Lf0O1n200212?00000021100011000pB212KpB212?i2M2HqpB012Mi2N1qpB012NQ10Q3]Q1FQ10Q2GQ10Q3cQ3`Q2Sf1Q14Q1Kf2O2S4AO2O2Q1RfRQ14Q1Gf1Q1KO2f9O2O2Q1RfRf1O2n0100000020000Q1RfRQ14f1f9O2O2O3pB1000pB112NQ2PQ10Q1RfQQ14f2f8O2S4BO2Q10Q1FQ10Q3UfUQ3VfRO1Q2GQ10Q3cQ3_Q1KQ14f3Q1CO2S4CO2Q2SQ4CQ4AO2O2Q1RfRQ14Q1GQ4CQ1KO2f9O2O2Q1RfRQ4CO2n0100000020000S4DO3S4EQ3UfUQ3UfUf0Q2GQ10Q3cQ3_Q1KQ14f3Q19Q1;O1O2S4FO2Q2SQ4FQ4AO2O2Q1RfRQ14Q1GQ4FQ1KO2f9O2O2Q1RfRQ4FO2n0100000020000O3Q4DO3O3pB012:Q2PQ10Q1RfQQ14Q14f2Q19Q1;O1O2S4Gf8O2O2Q10Q1FQ10Q4EQ3UfUQ3UfUQ1RfRQ14f3f9O2S4HO2S4If0O3Q4DO3O3pB012:Q2PQ10Q1RfQQ14Q3\f8O2O2Q10Q1FQ10Q3UfUQ3VfRO1f0O3Q3UfUQ3UfUQ4IQ1RfRQ14Q4Ff9O2S4JO2O3f0O3O3pB012:Q2FQ10Q1GQ14Q17fQO1Q1LfQO1O2f8O2S4KO2S4LQ1FQ10f1Q4KO3S4MeQ4MQ2FQ10Q3MO2S4NQ1FQ10f3Q3MO3S4OeQ4OQ2FQ10Q15fVO1O2S4PQ1FQ10f:Q15fVO1O3S4QeQ4Qf=f>O1Q13Q3SQ1LfTO1O2Q1FQ10Q3UfXQ3VfUO1Q1RfUQ14Q17fUO1Q1CO2O2O3Q3WfXQ1RfUO1Q17fUO1O3O3S4RpB1000S4Sf0f8O1Q4RQ10Q10Q1nQ1YO1Q1oQ1YO1Q3zQ1uQ10O1Q1{Q1wQ10O1Q1xQ1yQ1yQ1zQ1|Q10Q1~Q20Q27Q10Q2AQ29O3O4Q25O7Q2DQ2KpB2121pB2122pB2123pB0124pB0125Q10Q10Q1FQ10f0Q14Q1Gf0f1O2S4Tf1O2O3pB1124pB1125f0f>Q17fWO1O2pB2129pB212CpB212CpB212;pB212DpB212EQ1FQ10Q17fQO1Q4BO3S4UeQ4UQ2}Q10Q17fRO1Q10Q1FQ10Q3UfVQ3VfSO1Q1RfSQ14Q14f4Q1CO2f:O2S4VO2S4WO3Q3UfVQ3UfVQ1RfSf0O2Q1RfSQ14Q14f4Q19Q1;O1O2f:O2S4XO2O3Q4WO3O3pB012:Q2FQ10Q3NO2Q1FQ10f2Q3NO3S4YeQ4YQ2FQ10Q1GQ17fSO1f:O2S4ZO2Q1FQ10f4Q4ZO3S4[eQ4[Q2FQ10Q15fWO1O2Q1FQ10f;Q15fWO1O3S4\eQ4\f>f?O1Q13Q3SQ1LfUO1O2Q1FQ10Q3UfYQ3VfVO1Q1RfVQ14Q17fVO1Q1CO2O2O3Q3WfYQ1RfVO1Q17fVO1O3O3S4]pB1000f0f9O1Q4]Q10Q10Q1nQ1YO1Q1oQ1YO1Q3zQ1uQ10O1Q1{Q1wQ10O1Q1xQ1yQ1yQ1zQ1|Q10Q27Q10Q1~Q22Q10Q19Q1;O1O2S4^O3S4_Q20Q27Q10Q27Q10Q2AQ4^O3Q29O3O4Q25O7Q2DQ2KpB2121pB2122pB2123pB0124pB0125Q10Q10Q1FQ10Q14f0Q19Q1;O1O2S4`Q14Q14Q4TQ19Q1;O1O2f1O2O3pB1124pB1125f0f?Q17fXO1O2pB2129pB212CpB212CpB212;pB212DpB212EQ1FQ10Q14Q17fRO1Q19Q1;O1O2Q4JO3S4aeQ4aQ2}Q10Q14Q17fSO1Q19Q1;O1O2Q10Q1FQ10Q3UfWQ3VfTO1Q1RfTQ14Q14f5Q1CO2f;O2S4bO2S4cO3Q3UfWQ3UfWQ1RfTQ17fTO1O2Q1RfTf0O2O3Q4cO3O3pB012:Q2FQ10Q1GQ14Q17fSO1Q1LfSO1O2f:O2S4dO2Q1FQ10f3Q4dO3S4eeQ4eQ2FQ10Q1GQ17fTO1f;O2S4fO2Q1FQ10f5Q4fO3S4geQ4gQ2FQ10Q15fXO1O2Q1FQ10f<Q15fXO1O3S4heQ4hf?f@O1Q13Q3SQ1LfVO1O2Q1FQ10Q3UfZQ3VfWO1Q1RfWQ14Q17fWO1Q1CO2O2O3Q3WfZQ1RfWO1Q17fWO1O3O3S4ipB1000f0f:O1Q4iQ10Q10Q1nQ1YO1Q1oQ1YO1Q3zQ1uQ10O1Q1{Q1wQ10O1Q1xQ1yQ1yQ1zQ1|Q10Q27Q10Q1~Q23O3S4jQ20Q27Q10Q27Q10Q2AQ23O3Q29O3O4Q25O7Q2DQ2KpB2121pB2122pB2123pB0124pB0125Q10Q10Q1FQ10Q14f0Q1CO2S4kQ14Q14Q4TQ1CO2f1O2O3pB1124pB1125f0f@Q17fYO1O2pB2129pB212CpB212CpB212;pB212DpB212EQ1FQ10Q14Q17fSO1Q1CO2Q4VO3S4leQ4lQ2}Q10Q14Q17fTO1Q1CO2Q10Q1FQ10Q3UfXQ3VfUO1Q1RfUf0O2S4mO3Q3UfXQ3UfXQ1RfUQ17fUO1O2Q1RfUQ14Q17fUO1Q19Q1;O1O2O2O3Q4mO3O3pB012:f6Q4bf0O6pB212>Q4Xf0O6pB212>Q4Hf0O6pB212>Q2GQ10Q3cQ3_Q1KQ3\O2Q2SQ3\Q14Q1Kf1O2S4nO2O2Q1RfQQ14Q1GQ3\Q1KO2f8O2O2Q1RfQQ3\O2n0100000020000S4of0Q3\Q4LQ4MQ4NQ4OQ4PQ4Qf=f>O1Q4Sf0f8O1Q4RQ10Q1nQ1YO1Q1oQ1YO1Q3;Q1uQ10O1Q2@Q1wQ10O1Q1xQ1yQ1yQ1zQ1{Q1wQ10O1Q1xQ1yQ1yQ1zQ1|Q10Q1~Q2:Q4jO4Q25O7S4pQ1{Q1wQ10O1Q1xQ1yQ1yQ1zQ1|Q10Q4jQ2:Q4jO4Q25O7O7Q2DQ2Ef0f2Q2IQ2JO4S4qpB2121pB2122pB2123pB0124Q10Q1NQ13f0Q4kO2S4rQ13Q4kQ4kO2O2pB1124f0f8O1pB2129pB212CpB212CpB212;pB212DpB212EO2O6Q2GQ10Q3cQ3_Q1KQ4GO2Q2SQ4GQ4nO2O2Q1RfQQ14Q1GQ4GQ1KO2f8O2O2Q1RfQQ4GO2n0100000020000f0Q4GQ4LQ4MQ4NQ4OQ4PQ4Qf=f>O1Q4Sf0f8O1Q4RQ10Q1nQ1YO1Q1oQ1YO1Q3;Q1uQ10O1Q2@Q1wQ10O1Q1xQ1yQ1yQ1zQ1{Q1wQ10O1Q1xQ1yQ1yQ1zQ1|Q10Q1~Q2:Q4_O4Q25O7Q1{Q1wQ10O1Q1xQ1yQ1yQ1zQ1|Q10Q4_Q2:Q4jO4Q25O7O7Q2DQ4qpB2121pB2122pB2123pB0124Q10Q1NQ13f0Q4`O2Q13Q4`Q4kO2O2pB1124f0f8O1pB2129pB212CpB212CpB212;pB212DpB212EO2O6Q2GQ10Q3cQ3aQ2Sf2Q4nO2O2Q1RfQQ14Q1Gf2Q1KO2f8O2O2Q1RfQf2O2n0100000020000f0f2Q4LQ4MQ4NQ4OQ4PQ4Qf=f>O1Q4Sf0f8O1Q4RQ10Q1nQ1YO1Q1oQ1YO1Q3;Q1uQ10O1Q2@Q1wQ10O1Q1xQ1yQ1yQ1zQ1{Q1wQ10O1Q1xQ1yQ1yQ1zQ1|Q10Q1~Q2:Q1~O4Q25O7Q4pO7Q2DQ4qpB2121pB2122pB2123pB0124Q10Q1NQ13f0f0O2Q4rO2pB1124f0f8O1pB2129pB212CpB212CpB212;pB212DpB212EO2O6Q1FQ10Q3UfTQ3VfQO1Q4oO3Q3WfTQ10Q2GQ10Q3cQ3_Q1Kf0O2Q2Sf0Q4AO2O2Q1RfRQ14Q3{f9O2O2Q1RfRf0O2n0100000020000i2O1ipB012Of2O3O3ei2P1RpB212Pi2Q3cntpB212Qi2R3ss2pB212RQ1FQ10Q3UfQQ3VfNO1Q2ZQ1Kf5Q3FQ1RfNO1Q14Q3EQ1CO2O5O3Q3WfQQ3GQ3EO3O3ei2S6Hsync2pB212Si2T4Hla3pB012Ti2U2_HpB012UQ3RQ13Q3SQ1LQ3KQ3LQ15fOO1Q15fOO1Q1SQ30O1O3Q3PQ3LQ3QfOO1Q15fOO1Q1TQ30O1O3Q30O2O2O1O2Q1FQ10Q3UfPQ3VQ3KQ3LQ15fPO1Q15fPO1Q1SQ2TQ1GQ2UfMO1f4O2Q2VQ1GQ17fMO1f4O2Q2WQ1GQ2XfMO1f4O2Q2YQ2ZQ1Kf4Q1GQ14Q17fMO1Q1LfMO1O2f4O2Q1RfMO1O4fMO2O2O2O2S4sO1O3Q3PQ3LQ3QfPO1Q15fPO1Q1TQ4sO1O3Q4sO2O2S4tO1Q1RQ4tQ14Q17Q4tO1S4uQ1CO2O2O3Q3WfPQ1RQ4tO1Q4uO3O3pB1000pB1000eQ1VfNQ31O2eO7Q2SQ2oQ1KO2f0O6pB212>Q1UfJO1f4O6Q12fMQ10Q1NQ1OfHQ3JO1O2pB0120Q2RfMQ2GQ11Q2SQ17Q2TQ1GQ2UQ2VQ1GQ17Q2WQ1GQ2XQ2YQ2ZQ1Kf1Q2gQ1RfJO1O4fJO2S4vO1f1O2Q4vO2S4wO1f1O2Q4wO2S4xO1f1O2Q4xO2S4yO1S4zQ1UQ4yO1O2Q2`Q4zQ4yO2Q4yn0100000020101O2O3eQ1Gf1Q1GQ1GQ1MfJO1Q1LfJO1O2Q17fJO1O2O2f0O6i2V4HcntpB212Vi2W3wszpB212WQ2NQ2QO1S4{f0O6Q12fKQ10Q1NQ1OfFQ14f0Q15fLO1O2O1O2pB0120S4|Q2RfKQ2GQ11Q2SQ17Q2TQ1GQ2UQ2VQ1GQ17Q2WQ1GQ2XQ2YQ2ZQ1KQ15fKO1Q1GQ15fKO1Q4{O2Q1RfHO1O4fHO2S4}O1Q15fKO1O2Q4}O2S4~O1Q15fKO1O2Q4~O2S50O1Q15fKO1O2Q50O2S51O1S52Q1UQ51O1O2Q2`Q52Q51O2Q51n0100000020101O2O3eQ12fKQ4|Q1PfKfHO2O3ei2X3Hm0pB212XpB012Ci2Y5Hins0pB012YpB012@i2Z4HinvpB012Zf3f2f1f0O4i2[6cc_invi2\5cc_hii2]7cc_ins0i2^7cc_syncn3000100000014112[12\12]12^i2_4HwszpB212_i2`5HroompB212`i2a3HlapB212ai2b3HsspB212bi2c4Hu16pB212ci2d3HmdpB212di2e5Hws32pB212ei2f6Hws262pB212fi2g3HslpB012gi2h2HcpB012hi2i2HwpB012ii2j2HgpB012ji2k3InspB012ki2l4slidpB012li2m2stpB012mi2n1lpB012ni2o5hbitspB012oi2p5wbitspB012pi2q1gpB012qo").
Qed.

(** ** 3. Through the read + blit + re-seed

    The blit can cover the very bytes the sync reads (when the OLD lookahead
    was short), so sync is NOT preserved through the blit — it is
    RE-ESTABLISHED by [fw_seed], which always follows it inside [fw_step].
    The two are therefore proved as one composite step. *)

(** [fw_seed] at [insert = 0] is an [ins_h] re-seed, nothing else. *)
Lemma fw_seed_insert0 : forall g l,
  ls_insert l = 0 ->
  fw_seed g l
  = if Z.leb MIN_MATCH (ls_lookahead l)
    then setL_insh
           (update_hash g (ls_window l (ls_strstart l))
              (ls_window l (ls_strstart l + 1))) l
    else l.
Proof.
  intros g l Hi0. unfold fw_seed. cbv zeta.
  rewrite Hi0. rewrite Z.add_0_r, Z.sub_0_r.
  destruct (Z.leb MIN_MATCH (ls_lookahead l)); [|reflexivity].
  replace (Z.to_nat 0 + 1)%nat with 1%nat by reflexivity.
  cbn [fw_insert].
  lsimp. rewrite Hi0. cbn [Z.eqb]. reflexivity.
Qed.

Lemma chaincl_blit_seed : forall g wbits hbits Ins l dat,
  GeomOk2 g wbits hbits ->
  ChainCl g Ins l ->
  0 <= zlen dat ->
  ChainCl g Ins (fw_seed g (fwp_blit dat l)).
Proof.
  intros g wbits hbits Ins l dat Hg Hc Hd.
  destruct Hc as [Hinv Hhi Hins0 Hsync].
  assert (Hext : arr_eq_on (ls_window l)
            (win_blit dat (ls_strstart l + ls_lookahead l) (ls_window l))
            0 (ls_strstart l + ls_lookahead l)).
  { intros i Hi. unfold win_blit. cbv zeta.
    replace ((ls_strstart l + ls_lookahead l <=? i) && _) with false
      by (symmetry; apply andb_false_iff; left; apply Z.leb_gt; lia).
    reflexivity. }
  assert (Hinv1 : ChainInv g
            (win_blit dat (ls_strstart l + ls_lookahead l) (ls_window l))
            (ls_prev l) (ls_head l)
            (ls_strstart l) (ls_lookahead l) Ins).
  { eapply (window_ext_inv g wbits hbits);
      first [ exact Hinv | exact Hext
            | exact (g2_wb0 _ _ _ Hg) | exact (g2_hb0 _ _ _ Hg)
            | exact (g2_ws _ _ _ Hg) | exact (g2_wm _ _ _ Hg)
            | exact (g2_hs _ _ _ Hg) | exact (g2_hm _ _ _ Hg)
            | exact (go_maxd _ (g2_geom _ _ _ Hg)) | lia ]. }
  assert (Hinv2 : ChainInv g
            (win_blit dat (ls_strstart l + ls_lookahead l) (ls_window l))
            (ls_prev l) (ls_head l)
            (ls_strstart l) (ls_lookahead l + zlen dat) Ins).
  { eapply (flr_advance g wbits hbits);
      first [ exact Hinv1
            | exact (g2_wb0 _ _ _ Hg) | exact (g2_hb0 _ _ _ Hg)
            | exact (g2_ws _ _ _ Hg) | exact (g2_wm _ _ _ Hg)
            | exact (g2_hs _ _ _ Hg) | exact (g2_hm _ _ _ Hg)
            | exact (go_maxd _ (g2_geom _ _ _ Hg)) | lia ]. }
  assert (Hins6 : ls_insert (fwp_blit dat l) = 0)
    by (unfold fwp_blit; cbv zeta; lsimp; exact Hins0).
  rewrite (fw_seed_insert0 g (fwp_blit dat l) Hins6).
  destruct (Z.leb_spec MIN_MATCH (ls_lookahead (fwp_blit dat l)))
    as [Hla|Hla].
  - (* re-seed: sync holds definitionally *)
    constructor.
    + unfold fwp_blit. cbv zeta. lsimp. exact Hinv2.
    + unfold fwp_blit. cbv zeta. lsimp. exact Hhi.
    + unfold fwp_blit. cbv zeta. lsimp. exact Hins0.
    + unfold SyncOK. lsimp.
      intros _ _. unfold h3. reflexivity.
  - (* no seed: the guard is dead, sync vacuous *)
    constructor.
    + unfold fwp_blit. cbv zeta. lsimp. exact Hinv2.
    + unfold fwp_blit. cbv zeta. lsimp. exact Hhi.
    + unfold fwp_blit. cbv zeta. lsimp. exact Hins0.
    + unfold SyncOK. intros _ Hla3. exfalso. lia.
Qed.

(** ** 5. One [fw_step], the loop, the high-water bump, [fill_window] *)

Lemma chaincl_highwater : forall g wbits hbits Ins l,
  GeomOk2 g wbits hbits ->
  ChainCl g Ins l ->
  ChainCl g Ins (fw_highwater l).
Proof.
  intros g wbits hbits Ins l Hg Hc.
  destruct Hc as [Hinv Hhi Hins0 Hsync].
  unfold fw_highwater. cbv zeta.
  destruct (Z.ltb (ls_highwater l) (ls_windowsize l)) eqn:H1;
    [|now constructor].
  destruct (Z.ltb (ls_highwater l) (ls_strstart l + ls_lookahead l)) eqn:H2.
  - apply Z.ltb_lt in H2.
    assert (Hext : arr_eq_on (ls_window l)
              (win_zero (ls_strstart l + ls_lookahead l)
                 (if Z.ltb WIN_INIT
                       (ls_windowsize l - (ls_strstart l + ls_lookahead l))
                  then WIN_INIT
                  else ls_windowsize l - (ls_strstart l + ls_lookahead l))
                 (ls_window l))
              0 (ls_strstart l + ls_lookahead l)).
    { intros i Hi. unfold win_zero.
      replace ((ls_strstart l + ls_lookahead l <=? i) && _) with false
        by (symmetry; apply andb_false_iff; left; apply Z.leb_gt; lia).
      reflexivity. }
    constructor; lsimp; try assumption.
    + eapply (window_ext_inv g wbits hbits);
        first [ exact Hinv | exact Hext
              | exact (g2_wb0 _ _ _ Hg) | exact (g2_hb0 _ _ _ Hg)
              | exact (g2_ws _ _ _ Hg) | exact (g2_wm _ _ _ Hg)
              | exact (g2_hs _ _ _ Hg) | exact (g2_hm _ _ _ Hg)
              | exact (go_maxd _ (g2_geom _ _ _ Hg)) | lia ].
    + unfold SyncOK in *. lsimp. intros Hi0 Hla3.
      unfold MIN_MATCH in Hla3.
      unfold win_zero, h3.
      repeat (replace ((ls_strstart l + ls_lookahead l <=? _) && _)
                with false
                by (symmetry; apply andb_false_iff; left;
                    apply Z.leb_gt; lia)).
      unfold h3 in Hsync. apply Hsync; [exact Hi0 | unfold MIN_MATCH; lia].
  - destruct (Z.ltb (ls_highwater l)
                (ls_strstart l + ls_lookahead l + WIN_INIT)) eqn:H3;
      [|now constructor].
    apply Z.ltb_ge in H2.
    assert (Hext : arr_eq_on (ls_window l)
              (win_zero (ls_highwater l)
                 (if Z.ltb (ls_windowsize l - ls_highwater l)
                       (ls_strstart l + ls_lookahead l + WIN_INIT
                        - ls_highwater l)
                  then ls_windowsize l - ls_highwater l
                  else ls_strstart l + ls_lookahead l + WIN_INIT
                       - ls_highwater l)
                 (ls_window l))
              0 (ls_strstart l + ls_lookahead l)).
    { intros i Hi. unfold win_zero.
      replace ((ls_highwater l <=? i) && _) with false
        by (symmetry; apply andb_false_iff; left; apply Z.leb_gt; lia).
      reflexivity. }
    constructor; lsimp; try assumption.
    + eapply (window_ext_inv g wbits hbits);
        first [ exact Hinv | exact Hext
              | exact (g2_wb0 _ _ _ Hg) | exact (g2_hb0 _ _ _ Hg)
              | exact (g2_ws _ _ _ Hg) | exact (g2_wm _ _ _ Hg)
              | exact (g2_hs _ _ _ Hg) | exact (g2_hm _ _ _ Hg)
              | exact (go_maxd _ (g2_geom _ _ _ Hg)) | lia ].
    + unfold SyncOK in *. lsimp. intros Hi0 Hla3.
      unfold MIN_MATCH in Hla3.
      unfold win_zero, h3.
      repeat (replace ((ls_highwater l <=? _) && _)
                with false
                by (symmetry; apply andb_false_iff; left;
                    apply Z.leb_gt; lia)).
      unfold h3 in Hsync. apply Hsync; [exact Hi0 | unfold MIN_MATCH; lia].
Qed.

Lemma fw_step_chain : forall g wbits hbits wrap l st slid Ins,
  GeomOk2 g wbits hbits ->
  WinInv g slid l st ->
  ChainCl g Ins l ->
  exists Ins',
    ChainCl g Ins' (snd (fst (fw_step g wrap l st))).
Proof.
  intros g wbits hbits wrap l st slid Ins Hg Hw Hc.
  rewrite fw_step_shape.
  (* the pre part, shared by both arms *)
  assert (Hpre : exists Ins',
    ChainCl g Ins' (fst (fwp_pre g l))
    /\ (forall p, Ins' p -> p < ls_strstart (fst (fwp_pre g l)))).
  { unfold fwp_pre. cbv zeta.
    destruct (Z.leb_spec (dg_w_size g + dg_max_dist g) (ls_strstart l))
      as [Hsl|Hsl]; cbn [fst].
    - exists (fun p => 0 <= p /\ Ins (p + dg_w_size g)).
      pose proof (chaincl_slide g wbits hbits l st slid Ins Hg Hw Hc Hsl)
        as Hc'.
      split; [exact Hc' | exact (cc_hi _ _ _ Hc')].
    - exists Ins. split; [exact Hc | exact (cc_hi _ _ _ Hc)]. }
  destruct Hpre as (Ins1 & Hc1 & _).
  destruct (Z.eqb (zlen (zs_in st)) 0); cbn [fst snd].
  - exists Ins1. exact Hc1.
  - exists Ins1.
    apply (chaincl_blit_seed g wbits hbits); [exact Hg | exact Hc1|].
    unfold zlen. lia.
Qed.

Lemma fw_loop_chain : forall f g wbits hbits wrap l st slid Ins,
  GeomOk2 g wbits hbits ->
  WinInv g slid l st -> CkInv wrap st ->
  ChainCl g Ins l ->
  exists Ins',
    ChainCl g Ins' (fst (fw_loop f g wrap l st)).
Proof.
  induction f as [|f IH]; intros g wbits hbits wrap l st slid Ins Hg Hw Hck Hc.
  - cbn [fw_loop fst]. exists Ins. exact Hc.
  - cbn [fw_loop].
    destruct (fw_step_chain g wbits hbits wrap l st slid Ins Hg Hw Hc)
      as (Ins1 & Hc1).
    destruct (fw_step_pres g wrap l st slid (g2_geom _ _ _ Hg) Hw Hck)
      as (slid1 & HP1 & Hck1).
    destruct (fw_step g wrap l st) as [[brk l1] st1] eqn:Estep.
    cbn [fst snd] in Hc1, HP1, Hck1.
    destruct brk.
    + exists Ins1. exact Hc1.
    + destruct ((Z.ltb (ls_lookahead l1) MIN_LOOKAHEAD)
                  && negb (Z.eqb (zlen (zs_in st1)) 0)).
      * exact (IH g wbits hbits wrap l1 st1 slid1 Ins1 Hg
                 (sp_inv _ _ _ _ _ _ _ HP1) Hck1 Hc1).
      * exists Ins1. exact Hc1.
Qed.

Theorem fill_window_chain : forall g wbits hbits wrap l st slid Ins,
  GeomOk2 g wbits hbits ->
  WinInv g slid l st -> CkInv wrap st ->
  ChainCl g Ins l ->
  exists Ins',
    ChainCl g Ins' (fst (fill_window g wrap l st)).
Proof.
  intros g wbits hbits wrap l st slid Ins Hg Hw Hck Hc.
  unfold fill_window. cbv zeta. cbn [fst].
  destruct (fw_loop_chain (Z.to_nat (zlen (zs_in st)) + 2) g wbits hbits wrap
              l st slid Ins Hg Hw Hck Hc) as (Ins1 & Hc1).
  exists Ins1.
  apply (chaincl_highwater g wbits hbits); [exact Hg | exact Hc1].
Qed.

Print Assumptions fill_window_chain.
Print Assumptions chaincl_reset.
