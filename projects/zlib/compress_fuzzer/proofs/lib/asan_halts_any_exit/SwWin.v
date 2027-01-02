(* SPDX-License-Identifier: MIT *)
(** * SwWin — the slow-path walk, part W1a: the window/input correspondence
      invariant, [read_buf]'s contract, and the checksum thread.

    Home is the top
    level, not Spec/PngModel, because this file consumes the GtAdlerChunk /
    GtCrcChunk kits (top-level) — the same layering GtItTotal/GtUsedBits use.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    THE INVARIANT.  [zs_done] is [read_buf]'s ghost trace of consumed input
    (in order, already [u8]-normalised).  [WinInv g slid l st] says the
    window's VALID REGION [0 .. strstart+lookahead) is the last
    [strstart+lookahead] consumed bytes — i.e. window index [i] holds input
    byte [slid + i], where [slid] is the total amount the window has slid.
    Everything the emitter ever reads out of the window (match bytes, the
    stored arm's [win_take], the tally's literals) becomes a fact about the
    INPUT through this record.

    [CkInv] is the checksum thread: [zs_adler] equals the closed form over
    [zs_done], per wrap family, so the trailer clause of the frame falls out
    at the end of the walk instead of needing its own induction.  The
    composition steps are GtAdlerChunk's [adler32_z_chunk] (AdWf-guarded —
    that guard is load-bearing, see that file's §5) and GtCrcChunk's
    alignment-agnostic [crc32_z_at_chunk].

    WRAP-GENERICITY.  Everything here takes [wrap] as a parameter; only
    [CkInv]'s arms distinguish 1 (zlib/adler) from 2 (gzip/crc).  The
    level-9 gzip consumer reads the same lemmas. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import
  Base Checksum Chunk Deflate StoredRt.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import GtAdlerChunk GtCrcChunk.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_SwWin () := "I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Chunk8DeflGeom00I47Corelib7Numbers7BinNums1Z00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate3LSt00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate5ZStrm00I89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit5SwWin8StepPres00I89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit5SwWin6WinInv00C56Stdlib6ZArith6BinInt1Z2leI47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z3addC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate;ls_strstartI47Corelib4Init5Logic2or00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Chunk;dg_max_distC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate=ls_blockstartC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate=ls_matchstartC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate<ls_lookaheadC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate;ls_matchlenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate:ls_prevlenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate<ls_prevmatchC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate=ls_matchavailI47Corelib4Init5Logic2ex00I47Corelib4Init9Datatypes4list00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate7zs_doneC47Corelib4Init9Datatypes3appC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate5zs_inC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate6zs_outC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate;zs_availoutC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate;zs_totaloutC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate;zs_datatypeK89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit5SwWin8StepPres01K47Corelib4Init9Datatypes4list02I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K47Corelib4Init9Datatypes4list01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega=RingMicromega3Op201K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findK47Corelib7Numbers7BinNums1Z01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega5Tauto8GFormula06K47Corelib4Init5Logic2ex01C47Corelib4Init5Logic8eq_ind_rC46Stdlib5Lists4List9app_assocC47Corelib4Init5Logic8eq_trans".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. The records *)

(** The geometry facts the walk needs.  All four driver configs satisfy
    them ([swwin_geom_zr] below, by computation through [defl_init2]). *)
Record GeomOk (g : DeflGeom) : Prop := mkGeomOk {
  (* 512, not 262: [deflateInit2_] forces [windowBits = 8] up to 9
     ("until the window handling is fixed"), so every real geometry has
     [w_size >= 512]; the slack past 262 is what keeps a post-slide
     [strstart] strictly positive ([sp_sslb]'s right disjunct). *)
  go_ws_lo  : 512 <= dg_w_size g;
  go_ws_hi  : 2 * dg_w_size g < 4294967296;
  go_maxd   : dg_max_dist g = dg_w_size g - 262
}.

Record WinInv (g : DeflGeom) (slid : Z) (l : LSt) (st : ZStrm) : Prop
  := mkWinInv {
  wi_ss     : 0 <= ls_strstart l;
  wi_la     : 0 <= ls_lookahead l;
  wi_room   : ls_strstart l + ls_lookahead l <= ls_windowsize l;
  wi_wsize  : ls_windowsize l = 2 * dg_w_size g;
  wi_slid   : 0 <= slid;
  wi_done   : zlen (zs_done st) = slid + ls_strstart l + ls_lookahead l;
  wi_totin  : zs_totalin st = zlen (zs_done st);
  wi_bytes  : Forall (fun b => 0 <= b < 256) (zs_done st);
  wi_inbytes: Forall (fun b => 0 <= b < 256) (zs_in st);
  wi_win    : forall i, 0 <= i < ls_strstart l + ls_lookahead l ->
              ls_window l i = nth (Z.to_nat (slid + i)) (zs_done st) 0
}.

(** The checksum thread, per wrap family.  The initial accumulators are the
    tree's own expressions ([deflate_reset]), not literals. *)
Definition CkInv (wrap : Z) (st : ZStrm) : Prop :=
  (wrap = 1 ->
     zs_adler st = adler32_z (adler32_z 0 true []) false (zs_done st))
  /\ (wrap = 2 ->
     zs_adler st = crc32_z_at (crc32_z 0 true 0 []) 0 (zs_done st)).

(** What one state-to-state move of the fill machinery preserves: the
    invariant itself, the INPUT-INDEX conservation of every position field a
    slide adjusts, the fields it never touches, and the stream's untouched
    output side.  [StepPres] composes ([steppres_trans]); the fill lemmas in
    SwFill.v conclude it. *)
Record StepPres (g : DeflGeom) (slid slid' : Z) (l l' : LSt)
                (st st' : ZStrm) : Prop := mkStepPres {
  sp_inv    : WinInv g slid' l' st';
  sp_grow   : slid <= slid';
  sp_ss     : slid' + ls_strstart l' = slid + ls_strstart l;
  (* the slide either did not move strstart or left it above MAX_DIST —
     what keeps window-coordinate lower bounds (e.g. the pending literal's
     [strstart >= 1]) alive across a fill *)
  sp_sslb   : ls_strstart l' = ls_strstart l
              \/ dg_max_dist g <= ls_strstart l';
  sp_bs     : slid' + ls_blockstart l' = slid + ls_blockstart l;
  sp_ms     : slid' + ls_matchstart l' = slid + ls_matchstart l;
  sp_lagrow : ls_lookahead l <= ls_lookahead l';
  sp_ml     : ls_matchlen l' = ls_matchlen l;
  sp_pl     : ls_prevlen l' = ls_prevlen l;
  sp_pm     : ls_prevmatch l' = ls_prevmatch l;
  sp_ma     : ls_matchavail l' = ls_matchavail l;
  sp_donex  : exists nd, zs_done st' = zs_done st ++ nd;
  sp_cons   : zs_done st' ++ zs_in st' = zs_done st ++ zs_in st;
  sp_out    : zs_out st' = zs_out st;
  sp_avout  : zs_availout st' = zs_availout st;
  sp_totout : zs_totalout st' = zs_totalout st;
  sp_dtype  : zs_datatype st' = zs_datatype st
}.

Lemma steppres_refl : forall g slid l st,
  WinInv g slid l st -> StepPres g slid slid l l st st.
Proof.
  intros g slid l st Hinv.
  constructor; try reflexivity; try lia; try (left; reflexivity);
    [exact Hinv|].
  exists []. now rewrite app_nil_r.
Qed.

Lemma steppres_trans : forall g slid slid1 slid2 l l1 l2 st st1 st2,
  StepPres g slid slid1 l l1 st st1 ->
  StepPres g slid1 slid2 l1 l2 st1 st2 ->
  StepPres g slid slid2 l l2 st st2.
Proof.
  ltac2:(KReplay.run1 (kr_t_SwWin ()) [] "p%1p%2p'2g0000g001OS10Q10Q10g001mS11Q11Q11g003IS12Q12Q12g004gS13f9f8f7f5f4f2f1O7Q13f:f8f7f5f4f2f1O7Q13f;f:f9f7f6f4f3Q13f<f;f9f8f6f5f3O7f1g0068S14fLfJfGfDO4g007GS15fLfKO2g007cS16Q10g008=S17fLg008ZS18fIO1O2Q17fMQ18fJO1O2O3g00:<S19Q16Q10Q18fJO1Q18fKO1O3Q15g00:VS1:fOO1Q18fJO1O2O2Q16Q10Q17fNg00<6S1;fKO1O2Q17fOQ1;fLO1O2O3Q16Q10Q17fOg00=ZS1<fLO1O2Q17fPQ1<fMO1O2O3Q15g00?>S1=fNO1Q1=fMO1O2Q16Q10g00@aS1>fNO1Q1>fOO1O3Q16Q10g00BCS1?fOO1Q1?fPO1O3Q16Q10g00CdS1@fPO1Q1@fQO1O3Q16Q10g00EGS1AfQO1Q1AfRO1O3g00FkS1Bg00GES1CQ10O1Q1CQ10O1Q16Q1CQ10O1g00GeS1DfPO1g00ICS1EQ10Q1DfQO1f0O3O3i202ndpB0120O2Q16Q1CQ10O1Q1EQ10Q1DfPO1g00I`S1FfPO1O3Q1EQ10Q1DfQO1Q1FfQO1O3O3Q16Q1CQ10O1g00K<S1GfQO1Q1GfRO1O3Q16Q10g00LYS1HfRO1Q1HfSO1O3Q16Q10g00N;S1IfSO1Q1IfTO1O3Q16Q10g00O]S1JfTO1Q1JfUO1O3Q13f]f[fZfXfWfUfTQ13f^f]f[fZfXfWfUO7fRQ14fnfkfhfeO4Q15fmflO2Q16Q10Q17fmQ18fjO1O2Q17fnQ18fkO1O2O3Q19Q16Q10Q18fkO1Q18flO1O3Q15Q1:fqO1Q18fkO1O2O2Q16Q10Q17foQ1;flO1O2Q17fpQ1;fmO1O2O3Q16Q10Q17fpQ1<fmO1O2Q17fqQ1<fnO1O2O3Q15Q1=foO1Q1=fnO1O2Q16Q10Q1>foO1Q1>fpO1O3Q16Q10Q1?fpO1Q1?fqO1O3Q16Q10Q1@fqO1Q1@frO1O3Q16Q10Q1AfrO1Q1AfsO1O3Q1BQ1CQ10O1Q1CQ10O1Q16Q1CQ10O1Q1DfqO1Q1EQ10Q1DfrO1f0O3O3pB0120O2Q16Q1CQ10O1Q1EQ10Q1DfqO1Q1FfqO1O3Q1EQ10Q1DfrO1Q1FfrO1O3O3Q16Q1CQ10O1Q1GfrO1Q1GfsO1O3Q16Q10Q1HfsO1Q1HftO1O3Q16Q10Q1IftO1Q1IfuO1O3Q16Q10Q1JfuO1Q1JfvO1O3g00Q?p+01@f~f|f{fyfxfvf@Q10Q10Q10Q10Q10Q10g00RPS1Kg00S0S1Lg00S\S1Mg00THS1NQ10g00U1S1OQ10g00UZS1PQ1PQ1Pg00V9S1QO1O1S1RO1S1SO2Q1NQ10Q1OQ10Q1PQ1QO1O2S1TQ1OQ10Q1QO2S1UO3S1VO3g00VXS1WO2g00WDS1XQ1LO1O3Q1CQ1LO1g00WdS1YQ10Q1YQ10g00XBS1ZQ10f4O2S1[f2g00X`S1\Q10O1O4S1]f1Q1YQ10Q1ZQ10f5O2S1^f3Q1YQ10Q1YQ10Q1\Q10O1f6Q1ZQ10f6O2S1_O4f6Q1\Q10O1O4O4O4g00Y>S1`Q10O1g00Y\S1ag00Z@S1bQ10O1g00ZkS1cg00[JS1dQ1dg00[jS1eg00\JS1fQ1bQ10O1Q1cQ1dQ1dQ1eg00\nS1gQ10g00]YS1hQ10g00^<S1iQ10g00^_S1jg00_DS1kO1O2S1lQ1iQ10g00_iS1mQ1mQ1jQ1mQ1kO1O1S1nO1S1oO1O2O3g00`NS1pQ1hQ10Q1iQ10Q1mQ1kO1O2S1qQ1iQ10Q1jQ1jQ1kO1O1S1rO2S1sO3S1tO4g00a5S1uO7g00aUS1vQ1dO1Q1aQ1bQ10O1Q1cQ1dQ1dQ1eQ1fQ1bQ10O1Q1cQ1dQ1dQ1eQ1gQ10Q1qg00b7S1wQ1lO4Q1uO7Q1vQ1dO1Q1aQ1bQ10O1Q1cQ1dQ1dQ1eQ1fQ1bQ10O1Q1cQ1dQ1dQ1eQ1gQ10Q1tQ1pQ1hQ10Q1iQ10Q1kO2S1xQ1iQ10Q1mQ1jQ1kO1O1S1yO2S1zO3O4Q1uO7Q1vQ1dO1Q1aQ1bQ10O1Q1cQ1dQ1dQ1eQ1fQ1bQ10O1Q1cQ1dQ1dQ1eQ1gQ10Q1xQ1wQ1qO4Q1uO7Q1vQ1dO1Q1fQ1bQ10O1Q1cQ1dQ1dQ1eQ1gQ10Q1xQ1wQ1lO4Q1uO7S1{O8O8O8O8g00b^Q1bQ10O1Q1eO2S1|g00c@f0f2g00d2S1}g00dLS1~g00dlS20O2Q16Q1~g00eLf0f2O2Q20O3dg00f8Q10g00fWf1O3O4S21i214__ffpB2121i228__varmappB2122i235__witpB2123i244__x1pB0124i254__x2pB0125i264__x3pB0126i274__x4pB0127i284__x5pB0128i294__x6pB0129Q10Q10Q10Q10Q10Q10Q16Q10Q17f1f5O2Q17f2f3O2S22O3Q15f3f2O2Q16Q10Q17f4f5O2S23Q17f2f6O2O3Q15f3f5O2Q15f4f5O2pB1000pB1000pB1000pB1000pB1124pB1125pB1126pB1127pB1128pB1129f0Q18fzO1Q18f|O1Q18f{O1f~f}p+01@f?f@fafbO:i2:7__arithpB212:Q10Q10Q10Q10Q10Q10Q1KQ1LQ1MQ1NQ10g00g5S24Q10g00g^Q10g00h?Q1kO1O2S25Q1OQ10Q1RO2S26O3Q1NQ10Q24Q10Q25Q1TO3Q1UO3O3Q1WO2Q1KQ1LQ1MQ1NQ10Q26Q1VO3Q1WO2Q1XQ1LO1O3S27O3S28Q1CQ1LO1Q1YQ10Q1YQ10Q1[f2Q1_O4f1Q1YQ10Q1^f3Q1\Q10O1O4O4S29Q1`Q10O1Q1aQ1bQ10O1Q1cQ1dQ1dQ1eQ1fQ1bQ10O1Q1cQ1dQ1dQ1eQ1gQ10Q1hQ10Q1xQ1lO3S2:Q1pQ1hQ10Q1zQ1iQ10Q1nO2S2;O3S2<O4Q1uO7Q1vQ1dO1Q1aQ1bQ10O1Q1cQ1dQ1dQ1eQ1fQ1bQ10O1Q1cQ1dQ1dQ1eQ1gQ10Q2<Q1pQ1tO4Q1uO7Q1vQ1dO1Q1fQ1bQ10O1Q1cQ1dQ1dQ1eQ1gQ10Q2:Q1pQ1tO4Q1uO7S2=O8O8Q1|Q21pB2121pB2122pB2123pB0124pB0125pB0126pB0127pB0128pB0129Q10Q10Q10Q10Q10Q10Q16Q10Q17f0f1O2Q23O3Q16Q10Q17f5f6O2Q17f3f4O2O3Q16Q10Q22Q23O3pB1000pB1000pB1124pB1125pB1126pB1127pB1128pB1129S2>f0Q18f{O1f~Q18f|O1p+01@Q18fzO1f}f?faO8pB212:Q10Q10Q10Q10Q10Q10Q1KQ1LQ1MQ1NQ10Q1OQ10Q1PQ1PQ1SO1S2?O1O2S2@Q1NQ10Q1OQ10Q2?O2S2AQ1TO3O3Q1WO2Q1KQ1LQ1MQ1NQ10Q24Q10Q25Q2@O3S2BQ1NQ10Q24Q10Q25Q2AO3Q1TO3O3Q1WO2Q1KQ1LQ1MQ1NQ10Q2BQ1NQ10Q2AQ1UO3O3Q1WO2S2CQ1KQ1LQ2CQ1XQ1LO1O3O3O3O3Q1CQ1LO1Q29Q1`Q10O1Q1aQ1bQ10O1Q1cQ1dQ1dQ1eg00h]S2DQ1bQ10O1Q1cQ1dQ1dQ1eQ1fQ1bQ10O1Q1cQ1dQ1dQ1eQ1gQ10Q1xQ1pQ2;O4Q1uO7Q1fQ1bQ10O1Q1cQ1dQ1dQ1eQ1gQ10Q1qQ1wQ1xO4Q1uO7S2EO7Q1vQ1dO1Q1aQ1bQ10O1Q1cQ1dQ1dQ1eQ2DQ1bQ10O1Q1cQ1dQ1dQ1eQ1fQ1bQ10O1Q1cQ1dQ1dQ1eQ1gQ10Q2;Q1pQ1lO4Q1uO7Q1fQ1bQ10O1Q1cQ1dQ1dQ1eQ1gQ10Q1qQ1wQ2;O4Q1uO7O7Q1vQ1dO1Q1aQ1bQ10O1Q1cQ1dQ1dQ1eQ1fQ1bQ10O1Q1cQ1dQ1dQ1eQ1gQ10Q2<Q1pQ1hQ10Q1sQ1lO3O4Q1uO7Q1vQ1dO1Q1aQ1bQ10O1Q1cQ1dQ1dQ1eQ1fQ1bQ10O1Q1cQ1dQ1dQ1eQ1gQ10Q1sQ1wQ1zO4Q1uO7Q1vQ1dO1Q2DQ1bQ10O1Q1cQ1dQ1dQ1eQ1fQ1bQ10O1Q1cQ1dQ1dQ1eQ1gQ10Q1xQ1pQ1lO4Q1uO7S2FQ2EO7O8O8O8O8Q1|Q21pB2121pB2122pB2123pB0124pB0125pB0126pB0127pB0128pB0129Q10Q10Q10Q10Q10Q10Q19Q16Q10f0f5O3Q15f2f0O2O2Q19Q16Q10f6f2O3Q15f3f6O2O2Q16Q10Q17f6f7O2Q17f5f3O2O3Q15f6f7O2Q19Q16Q10f4f5O3Q15f6f4O2O2pB1000pB1000pB1000pB1000pB1124pB1125pB1126pB1127pB1128pB1129f0Q18f{O1f~p+01@Q1:p+01AO1Q18f|O1Q18fzO1f>f`fafbO:pB212:Q10Q10Q10Q10Q10Q10Q28Q1CQ1LO1Q1YQ10Q1]f1Q1YQ10Q1YQ10Q1_f5Q1\Q10O1O4f3Q1\Q10O1O4O4Q1`Q10O1Q1aQ1bQ10O1Q1cQ1dQ1dQ1eQ1fQ1bQ10O1Q1cQ1dQ1dQ1eQ1gQ10Q2:Q1pQ1hQ10Q1zQ1iQ10Q1mQ1rO1S2GO2O3S2HO4Q1uO7Q1vQ1dO1Q1aQ1bQ10O1Q1cQ1dQ1dQ1eQ1fQ1bQ10O1Q1cQ1dQ1dQ1eQ1gQ10Q2HQ1pQ1tO4Q1uO7Q1vQ1dO1Q2=O8O8Q1|Q21pB2121pB2122pB2123pB0124pB0125pB0126pB0127pB0128pB0129Q2>f0Q1;f{O1f~Q1;f|O1p+01@Q1;fzO1f}f=f_O8pB212:Q10Q10Q10Q10Q10Q10Q28Q1CQ1LO1Q1YQ10Q1]f1Q1YQ10Q1^f3Q1YQ10Q1_f6Q1\Q10O1O4O4O4Q1`Q10O1Q1aQ1bQ10O1Q1cQ1dQ1dQ1eQ1fQ1bQ10O1Q1cQ1dQ1dQ1eQ1gQ10Q2:Q1pQ1hQ10Q1zQ1iQ10Q1mQ1yO1S2IO2O3S2JO4Q1uO7Q1vQ1dO1Q1aQ1bQ10O1Q1cQ1dQ1dQ1eQ1fQ1bQ10O1Q1cQ1dQ1dQ1eQ1gQ10Q2JQ1pQ1tO4Q1uO7Q1vQ1dO1Q2=O8O8Q1|Q21pB2121pB2122pB2123pB0124pB0125pB0126pB0127pB0128pB0129Q2>f0Q1<f{O1f~Q1<f|O1p+01@Q1<fzO1f}f<f^O8pB212:Q10Q10Q10Q27Q1CQ1LO1Q1YQ10Q1YQ10Q1YQ10Q1\Q10O1f3Q1ZQ10f3O2S2KO4S2Lf2Q1\Q10O1O4f1Q1\Q10O1O4Q1`Q10O1Q1aQ1bQ10O1Q1cQ1dQ1dQ1eQ1fQ1bQ10O1Q1cQ1dQ1dQ1eQ1gQ10Q1iQ10Q1jQ1nO1S2MO2S2NQ1wQ1lO4Q1uO7Q1vQ1dO1Q1aQ1bQ10O1Q1cQ1dQ1dQ1eQ1fQ1bQ10O1Q1cQ1dQ1dQ1eQ1gQ10Q1xQ1wQ2NO4Q1uO7Q1vQ1dO1Q1{O8O8Q1|Q21pB2121pB2122pB2123pB0124pB0125pB0126Q10Q10Q10Q15f2f1O2Q15f1f3O2Q15f2f3O2pB1000pB1000pB1124pB1125pB1126f0Q1=f{O1Q1=fzO1Q1=f|O1f;f]O5pB212:Q10Q10Q10Q28Q1CQ1LO1Q1YQ10Q1YQ10Q1\Q10O1f2Q2LO4f1Q1\Q10O1O4Q1`Q10O1Q1aQ1bQ10O1Q1cQ1dQ1dQ1eQ1fQ1bQ10O1Q1cQ1dQ1dQ1eQ1gQ10Q1xQ1pQ1iQ10Q1jQ1mQ1mQ1kO1O1O1O2S2OO4Q1uO7Q1vQ1dO1Q1aQ1bQ10O1Q1cQ1dQ1dQ1eQ1fQ1bQ10O1Q1cQ1dQ1dQ1eQ1gQ10Q2OQ1pQ1lO4Q1uO7Q1vQ1dO1Q2FO8O8Q1|Q21pB2121pB2122pB2123pB0124pB0125pB0126Q10Q10Q10Q16Q10f0f2O3Q16Q10f3f2O3Q16Q10f2f3O3pB1000pB1000pB1124pB1125pB1126S2Pf0Q1>f{O1Q1>f|O1Q1>fzO1f:f\O5pB212:Q10Q10Q10Q28Q1CQ1LO1Q1YQ10Q1YQ10Q1YQ10Q1YQ10Q2Kf3Q1\Q10O1O4S2Qf3Q1\Q10O1O4S2Rf2Q1\Q10O1O4f1Q1\Q10O1O4Q1`Q10O1Q1aQ1bQ10O1Q1cQ1dQ1dQ1eQ1fQ1bQ10O1Q1cQ1dQ1dQ1eQ1gQ10Q1xQ1pQ1iQ10Q1jQ1jQ1rO1O1O2S2SO4Q1uO7Q1vQ1dO1Q1aQ1bQ10O1Q1cQ1dQ1dQ1eQ1fQ1bQ10O1Q1cQ1dQ1dQ1eQ1gQ10Q2SQ1pQ1lO4Q1uO7Q1vQ1dO1Q2FO8O8Q1|Q21pB2121pB2122pB2123pB0124pB0125pB0126Q2Pf0Q1?f{O1Q1?f|O1Q1?fzO1f9f[O5pB212:Q10Q10Q10Q28Q1CQ1LO1Q1YQ10Q1YQ10Q1\Q10O1f2Q2RO4f1Q1\Q10O1O4Q1`Q10O1Q1aQ1bQ10O1Q1cQ1dQ1dQ1eQ1fQ1bQ10O1Q1cQ1dQ1dQ1eQ1gQ10Q1xQ1pQ1iQ10Q1jQ2GO1O2S2TO4Q1uO7Q1vQ1dO1Q1aQ1bQ10O1Q1cQ1dQ1dQ1eQ1fQ1bQ10O1Q1cQ1dQ1dQ1eQ1gQ10Q2TQ1pQ1lO4Q1uO7Q1vQ1dO1Q2FO8O8Q1|Q21pB2121pB2122pB2123pB0124pB0125pB0126Q2Pf0Q1@f{O1Q1@f|O1Q1@fzO1f8fZO5pB212:Q10Q10Q10Q28Q1CQ1LO1Q1YQ10Q1YQ10Q1YQ10Q1\Q10O1f3Q2QO4S2Uf2Q1\Q10O1O4f1Q1\Q10O1O4Q1`Q10O1Q1aQ1bQ10O1Q1cQ1dQ1dQ1eQ1fQ1bQ10O1Q1cQ1dQ1dQ1eQ1gQ10Q1xQ1pQ1iQ10Q1jQ1jQ1yO1O1O2S2VO4Q1uO7Q1vQ1dO1Q1aQ1bQ10O1Q1cQ1dQ1dQ1eQ1fQ1bQ10O1Q1cQ1dQ1dQ1eQ1gQ10Q2VQ1pQ1lO4Q1uO7Q1vQ1dO1Q2FO8O8Q1|Q21pB2121pB2122pB2123pB0124pB0125pB0126Q2Pf0Q1Af{O1Q1Af|O1Q1AfzO1f7fYO5pB212:Q1BQ1CQ10O1Q1CQ10O1Q16Q1CQ10O1Q1DfxO1Q1EQ10Q1DfyO1f0O3O3pB0120Q1BQ1CQ10O1Q1CQ10O1Q16Q1CQ10O1Q1DfxO1Q1EQ10Q1DfzO1f0O3O3pB0120O2fWQ1CQ10O1Q16Q1CQ10O1Q1DfzO1Q1EQ10Q1Df{O1f0O3O3Q1BQ1CQ10O1Q1CQ10O1Q16Q1CQ10O1Q1Df{O1Q1EQ10Q1Df|O1f0O3O3pB0120Q1BQ1CQ10O1Q1CQ10O1Q16Q1CQ10O1Q1Df|O1Q1EQ10Q1Df~O1f0O3S2WO3pB0120O2f9Q1CQ10O1Q16Q1CQ10O1Q1Df}O1Q2WO3g00iAQ1CQ10O1Q1CQ10O1Q16Q1CQ10O1Q1Dp+01@O1Q1EQ10Q1Dp+01BO1f0O3O3pB0120Q1EQ10f5f1O3S2Xg00i[S2YQ1CQ10O1Q1EQ10Q1Dp+01@O1f1O3Q1CQ10O1Q16Q1CQ10O1f0Q1EQ10Q1Dp+01BO1Q1EQ10f6f2O3O3S2ZO3i2;1lpB012;Q2YQ1CQ10O1Q1EQ10Q1Dp+01AO1f5O3S2[Q1CQ10O1Q16Q1CQ10O1Q1EQ10f0f2O3Q2ZO3pB012;Q2YQ1CQ10O1Q1EQ10Q2[f1O3S2\Q1CQ10O1Q16Q1CQ10O1Q1EQ10Q1EQ10Q1Dp+01BO1f6O3f2O3f0O3pB012;Q1}Q1CQ10O1Q2\O2Q1EQ10Q1Dp+01AO1Q2XO3g00j9Q10Q1Dp+01AO1f5f1O4O6Q1Dp+01@O1f4O6Q1Df~O1f0O6O4i2<2E2pB012<i2=2n2pB012=f1f0O2i2>1xn200100000012112>000i2?2E1pB012?i2@2n1pB012@f1f0O2n200100000012112>000g00jWS2]Q1CQ10O1Q1EQ10Q1DfvO1Q1FfvO1O3Q1EQ10Q1DfwO1Q1FfwO1O3Q1EQ10Q1DfxO1Q1FfxO1O3f4fVO6Q2]Q1CQ10O1Q1GfvO1Q1GfwO1Q1GfxO1f3fUO6Q10Q10Q10Q28Q1CQ1LO1Q1YQ10Q1YQ10Q1\Q10O1f2Q2UO4f1Q1\Q10O1O4Q1`Q10O1Q1aQ1bQ10O1Q1cQ1dQ1dQ1eQ1fQ1bQ10O1Q1cQ1dQ1dQ1eQ1gQ10Q1xQ1pQ1iQ10Q1jQ2IO1O2S2^O4Q1uO7Q1vQ1dO1Q1aQ1bQ10O1Q1cQ1dQ1dQ1eQ1fQ1bQ10O1Q1cQ1dQ1dQ1eQ1gQ10Q2^Q1pQ1lO4Q1uO7Q1vQ1dO1Q2FO8O8Q1|Q21pB2121pB2122pB2123pB0124pB0125pB0126Q2Pf0Q1HfxO1Q1HfyO1Q1HfwO1f3fUO5pB212:Q10Q10Q10Q28Q1CQ1LO1Q1YQ10Q1YQ10Q1YQ10Q2Lf3Q1\Q10O1O4S2_f2Q1\Q10O1O4f1Q1\Q10O1O4Q1`Q10O1Q1aQ1bQ10O1Q1cQ1dQ1dQ1eQ1fQ1bQ10O1Q1cQ1dQ1dQ1eQ1gQ10Q1xQ1pQ1iQ10Q1jQ2MO1O2S2`O4Q1uO7Q1vQ1dO1Q1aQ1bQ10O1Q1cQ1dQ1dQ1eQ1fQ1bQ10O1Q1cQ1dQ1dQ1eQ1gQ10Q2`Q1pQ1lO4Q1uO7Q1vQ1dO1Q2FO8O8Q1|Q21pB2121pB2122pB2123pB0124pB0125pB0126Q2Pf0Q1IfxO1Q1IfyO1Q1IfwO1f2fTO5pB212:Q10Q10Q10Q28Q1CQ1LO1Q1YQ10Q1YQ10Q1\Q10O1f2Q2_O4f1Q1\Q10O1O4Q1`Q10O1Q1aQ1bQ10O1Q1cQ1dQ1dQ1eQ1fQ1bQ10O1Q1cQ1dQ1dQ1eQ1gQ10Q1xQ1pQ1iQ10Q1jQ1oO1O2S2aO4Q1uO7Q1vQ1dO1Q1aQ1bQ10O1Q1cQ1dQ1dQ1eQ1fQ1bQ10O1Q1cQ1dQ1dQ1eQ1gQ10Q2aQ1pQ1lO4Q1uO7Q1vQ1dO1Q2FO8O8Q1|Q21pB2121pB2122pB2123pB0124pB0125pB0126Q2Pf0Q1JfxO1Q1JfyO1Q1JfwO1f1fSO5pB212:OHi2A9sp_dtype1pB012Ai2B:sp_totout1pB012Bi2C9sp_avout1pB012Ci2D7sp_out1pB012Di2E8sp_cons1pB012Ei2F9sp_donex1pB012Fi2G6sp_ma1pB012Gi2H6sp_pm1pB012Hi2I6sp_pl1pB012Ii2J6sp_ml1pB012Ji2K:sp_lagrow1pB012Ki2L6sp_ms1pB012Li2M6sp_bs1pB012Mi2N8sp_sslb1pB012Ni2O6sp_ss1pB012Oi2P8sp_grow1pB012Pi2Q7sp_inv1pB012Qf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OAi2R6sp_invi2S7sp_growi2T5sp_ssi2U7sp_sslbi2V5sp_bsi2W5sp_msi2X9sp_lagrowi2Y5sp_mli2Z5sp_pli2[5sp_pmi2\5sp_mai2]8sp_donexi2^7sp_consi2_6sp_outi2`8sp_avouti2a9sp_totouti2b8sp_dtypen7000000010000001A112R12S12T12U12V12W12X12Y12Z12[12\12]12^12_12`12a12bi2c9sp_dtype0pB012ci2d:sp_totout0pB012di2e9sp_avout0pB012ei2f7sp_out0pB012fi2g8sp_cons0pB012gi2h9sp_donex0pB012hi2i6sp_ma0pB012ii2j6sp_pm0pB012ji2k6sp_pl0pB012ki2l6sp_ml0pB012li2m:sp_lagrow0pB012mi2n6sp_ms0pB012ni2o6sp_bs0pB012oi2p8sp_sslb0pB012pi2q6sp_ss0pB012qi2r8sp_grow0pB012ri2s7sp_inv0pB012sf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OAn7000000010000001A112R12S12T12U12V12W12X12Y12Z12[12\12]12^12_12`12a12bi2t1BpB012ti2u1ApB012ui2v3st2pB012vi2w3st1pB012wi2x2stpB012xi2y2l2pB012yi2z2l1pB012zpB012;i2{5slid2pB012{i2|5slid1pB012|i2}4slidpB012}i2~1gpB012~o").
Qed.

(** ** 2. [read_buf]'s contract *)

Lemma if_ltb_min : forall a b, (if Z.ltb a b then a else b) = Z.min a b.
Proof.
  intros a b. destruct (Z.ltb_spec a b); [rewrite Z.min_l | rewrite Z.min_r];
    lia.
Qed.

Lemma forall_firstn : forall (P : Z -> Prop) n (l : list Z),
  Forall P l -> Forall P (firstn n l).
Proof.
  intros P n l H. revert n. induction H as [|x l Hx Hl IH]; intros n.
  - now rewrite firstn_nil.
  - destruct n as [|n]; cbn [firstn]; constructor; [exact Hx | apply IH].
Qed.

Lemma forall_skipn : forall (P : Z -> Prop) n (l : list Z),
  Forall P l -> Forall P (skipn n l).
Proof.
  intros P n l H. revert n. induction H as [|x l Hx Hl IH]; intros n.
  - now rewrite skipn_nil.
  - destruct n as [|n]; cbn [skipn]; [now constructor | apply IH].
Qed.

Lemma read_buf_spec : forall wrap size st,
  0 <= size ->
  fst (read_buf wrap size st)
    = map u8 (firstn (Z.to_nat (Z.min size (zlen (zs_in st)))) (zs_in st))
  /\ zs_in (snd (read_buf wrap size st))
       = skipn (Z.to_nat (Z.min size (zlen (zs_in st)))) (zs_in st)
  /\ zs_done (snd (read_buf wrap size st))
       = zs_done st ++ fst (read_buf wrap size st)
  /\ zs_totalin (snd (read_buf wrap size st))
       = zs_totalin st + zlen (fst (read_buf wrap size st))
  /\ zs_out (snd (read_buf wrap size st)) = zs_out st
  /\ zs_availout (snd (read_buf wrap size st)) = zs_availout st
  /\ zs_totalout (snd (read_buf wrap size st)) = zs_totalout st
  /\ zs_datatype (snd (read_buf wrap size st)) = zs_datatype st.
Proof.
  intros wrap size st Hsz.
  unfold read_buf. cbv zeta.
  rewrite if_ltb_min.
  destruct (Z.eqb_spec (Z.min size (zlen (zs_in st))) 0) as [En|En].
  - rewrite En. cbn [fst snd].
    change (Z.to_nat 0) with 0%nat.
    rewrite firstn_O, skipn_O. cbn [map].
    rewrite app_nil_r.
    repeat split; try reflexivity.
    unfold zlen. cbn [length]. lia.
  - cbn [fst snd zs_in zs_done zs_out zs_availout zs_totalin zs_totalout
         zs_datatype setZ_in setZ_done setZ_adler setZ_totalin].
    assert (Hlen : zlen (map u8 (firstn (Z.to_nat (Z.min size (zlen (zs_in st))))
                                   (zs_in st)))
                   = Z.min size (zlen (zs_in st))).
    { unfold zlen. rewrite length_map, length_firstn.
      unfold zlen in *. lia. }
    repeat split; try reflexivity. lia.
Qed.

(** The length of what one call consumes. *)
Lemma read_buf_len : forall wrap size st,
  0 <= size ->
  zlen (fst (read_buf wrap size st)) = Z.min size (zlen (zs_in st)).
Proof.
  intros wrap size st Hsz.
  destruct (read_buf_spec wrap size st Hsz) as [Hdat _].
  rewrite Hdat. unfold zlen. rewrite length_map, length_firstn.
  unfold zlen in *. lia.
Qed.

(** The checksum accumulator after one call, per wrap — spelled on the
    NONEMPTY branch only, because the empty branch returns [st] itself. *)
Lemma read_buf_adler_step : forall wrap size st,
  0 < Z.min size (zlen (zs_in st)) ->
  zs_adler (snd (read_buf wrap size st))
  = (if Z.eqb wrap 1
     then adler32_z (zs_adler st) false (fst (read_buf wrap size st))
     else if Z.eqb wrap 2
     then crc32_z_at (zs_adler st) 0 (fst (read_buf wrap size st))
     else zs_adler st).
Proof.
  intros wrap size st Hpos.
  unfold read_buf. cbv zeta.
  rewrite if_ltb_min.
  destruct (Z.eqb_spec (Z.min size (zlen (zs_in st))) 0) as [En|En];
    [lia|].
  cbn [fst snd zs_adler setZ_in setZ_done setZ_adler setZ_totalin].
  reflexivity.
Qed.

Lemma read_buf_adler_id : forall wrap size st,
  0 <= size ->
  Z.min size (zlen (zs_in st)) <= 0 ->
  snd (read_buf wrap size st) = st.
Proof.
  intros wrap size st Hsz Hle.
  unfold read_buf. cbv zeta.
  rewrite if_ltb_min.
  destruct (Z.eqb_spec (Z.min size (zlen (zs_in st))) 0) as [En|En].
  - reflexivity.
  - exfalso. unfold zlen in *. lia.
Qed.

(** [CkInv] survives one [read_buf], for every wrap. *)
Lemma read_buf_ckinv : forall wrap size st,
  0 <= size ->
  Forall (fun b => 0 <= b < 256) (zs_done st) ->
  CkInv wrap st ->
  CkInv wrap (snd (read_buf wrap size st)).
Proof.
  intros wrap size st Hsz Hdb [Ha Hc].
  destruct (Z.leb_spec (Z.min size (zlen (zs_in st))) 0) as [Hle|Hgt].
  { rewrite (read_buf_adler_id wrap size st Hsz Hle). now split. }
  destruct (read_buf_spec wrap size st Hsz)
    as (Hdat & _ & Hdone & _).
  pose proof (read_buf_adler_step wrap size st Hgt) as Hstep.
  split.
  - intros ->. cbn [Z.eqb] in Hstep.
    rewrite Hstep, Hdone, (Ha eq_refl).
    apply adler32_z_chunk.
    + exact (proj1 adval_init).
    + split; [|discriminate].
      intros b Hb. rewrite Forall_forall in Hdb. now apply Hdb.
    + exact (read_buf_chunk_ad_wf 1 size st).
  - intros ->. cbn [Z.eqb] in Hstep.
    rewrite Hstep, Hdone, (Hc eq_refl).
    apply crc32_z_at_chunk.
    + intros b Hb. rewrite Forall_forall in Hdb. now apply Hdb.
    + pose proof (read_buf_chunk_ad_wf 2 size st) as [Hb _].
      exact Hb.
Qed.

(** ...and at the reset state it holds outright, both wrap families. *)
Lemma ckinv_reset : forall g wrap,
  CkInv wrap (d_strm (deflate_reset g wrap)).
Proof.
  intros g wrap. split; intros ->; vm_compute; reflexivity.
Qed.

(** ** 3. Reading the window back as input bytes *)

Lemma nth_skipn_local : forall (l : list Z) m k d,
  nth k (skipn m l) d = nth (m + k) l d.
Proof.
  induction l as [|x l IH]; intros m k d.
  - now rewrite skipn_nil, !nth_overflow by (cbn [length]; lia).
  - destruct m as [|m]; cbn [skipn].
    + reflexivity.
    + cbn [nth]. apply IH.
Qed.

Lemma nth_firstn_local : forall (l : list Z) a k d,
  (k < a)%nat -> nth k (firstn a l) d = nth k l d.
Proof.
  induction l as [|x l IH]; intros a k d Hk.
  - now rewrite firstn_nil.
  - destruct a as [|a]; [lia|]; cbn [firstn].
    destruct k as [|k]; cbn [nth]; [reflexivity|].
    apply IH; lia.
Qed.

(** The window slice an emitter arm reads IS a slice of the consumed input.
    This is the stored arm's [buf] and the resolve tie's byte source. *)
Lemma wininv_take : forall g slid l st base cnt,
  WinInv g slid l st ->
  0 <= base -> 0 <= cnt ->
  base + cnt <= ls_strstart l + ls_lookahead l ->
  win_take (ls_window l) base cnt
  = firstn (Z.to_nat cnt) (skipn (Z.to_nat (slid + base)) (zs_done st)).
Proof.
  intros g slid l st base cnt Hinv Hb Hc Hbc.
  pose proof (wi_done _ _ _ _ Hinv) as Hdone.
  pose proof (wi_slid _ _ _ _ Hinv) as Hslid.
  assert (Hlen : length (firstn (Z.to_nat cnt)
                    (skipn (Z.to_nat (slid + base)) (zs_done st)))
                 = Z.to_nat cnt).
  { rewrite length_firstn, length_skipn.
    unfold zlen in Hdone. lia. }
  apply (nth_ext _ _ 0 0).
  { unfold win_take. rewrite length_map, length_seq. lia. }
  intros k Hk.
  unfold win_take in Hk |- *.
  rewrite length_map, length_seq in Hk.
  set (f := fun j => ls_window l (base + Z.of_nat j)).
  assert (Hlen2 : (k < length (map f (seq 0 (Z.to_nat cnt))))%nat)
    by (rewrite length_map, length_seq; exact Hk).
  rewrite (nth_indep _ _ (f 0%nat) Hlen2).
  rewrite map_nth. rewrite seq_nth by exact Hk.
  cbn [Nat.add]. unfold f.
  rewrite (wi_win _ _ _ _ Hinv (base + Z.of_nat k)) by lia.
  rewrite nth_firstn_local by lia.
  rewrite nth_skipn_local.
  f_equal. lia.
Qed.

(** ** 4. Geometry instances — the four driver configs, by computation

    [defl_init2] at (level, windowBits, memLevel 8, strategy 0) for the four
    driver configs; each geometry satisfies [GeomOk].  The gzip config's
    normalised [w_bits] is 15, so all four share one w_size. *)
Example swwin_geom_zr :
  match defl_init2 (-1) 8 15 8 0, defl_init2 1 8 (-15) 8 0,
        defl_init2 9 8 31 8 0, defl_init2 0 8 15 8 0 with
  | Some g1, Some g2, Some g3, Some g4 =>
      GeomOk g1 /\ GeomOk g2 /\ GeomOk g3 /\ GeomOk g4
  | _, _, _, _ => False
  end.
Proof.
  vm_compute.
  repeat split; vm_compute;
    first [reflexivity | intros H; discriminate H].
Qed.

Print Assumptions read_buf_ckinv.
Print Assumptions wininv_take.
