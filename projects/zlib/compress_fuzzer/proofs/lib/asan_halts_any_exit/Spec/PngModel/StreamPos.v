(* SPDX-License-Identifier: MIT *)
(** * Spec.PngModel.StreamPos — bit-position exactness across the drain
      boundary of the bit writer ([BwStream.bw_stream]).

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.  Depends on
    [Spec.PngModel.{Base, Bits, ZBitsOut, Trees, Deflate, BwStream}].
    Adds no [Definition] any model function calls; edits nothing.

    WHY THIS EXISTS.  [BwStream.bw_stream] speaks about the writer's CURRENT
    queue, but the output is drained in chunks: [Deflate.flush_pending]
    ([deflate.c:904-933]) runs [_tr_flush_bits] and then
    MOVES [firstn len] bytes out of [bw_out] into [zs_out], keeping
    [bi_buf]/[bi_valid].  So after a pump trip [bw_stream] is no longer the
    whole emitted stream — it is the UN-DRAINED SUFFIX plus the pending bits,
    and every bit position established in the per-symbol and seam theorems is
    stated against a queue a drain has since shortened.

    So the exactness property is an invariant ACROSS THE SPLIT: what has been
    handed out, concatenated with what is still held, does not change.  Read
    plainly, [flush_pending_stream] says A PUMP TRIP MOVES BITS ACROSS THE
    BOUNDARY BETWEEN "OUTPUT" AND "HELD" WITHOUT SHIFTING, DUPLICATING OR
    LOSING ONE — which is what every downstream composition silently assumes.

    It is the writer's counterpart of [ZBitsBridge.br_stream_pullbyte] (the
    reader's "buffering is a no-op at spec level").

    SCOPE, so this is not read as more than it is: exactness across the DRAIN
    boundary only.  It says nothing about how many trips a pump takes — that is
    a fuel-sufficiency question, not this file's. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import
  Base Bits ZBitsOut Chunk Trees Deflate BwStream.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_StreamPos () := "I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate3DSt00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8BwStream5bw_wfC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees5ts_bwC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate4d_tsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8BwStream?bw_flush_streamI47Corelib4Init5Logic3and00I47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes4list00I47Corelib4Init9Datatypes4bool00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8BwStream9bw_streamC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8ZBitsOut8bw_flushC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StreamPos:dst_streamC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate=flush_pendingC56Stdlib6ZArith6BinInt1Z8eqb_specI47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z3ltbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate;zs_availoutC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate6d_strmC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Chunk4zlenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8ZBitsOut6bw_outK47Corelib7Numbers7BinNums1Z01I47Corelib4Init9Datatypes7reflect00C56Stdlib6ZArith6BinInt1Z3eqbC47Corelib4Init9Datatypes3appC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Bits:bytes_bitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate6zs_outK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate3DSt01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate5d_cfgC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate8d_statusC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate;d_lastflushC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate6d_wrapK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees3TSt01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees8ts_treesC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees:ts_maxcodeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees:ts_blcountC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees7ts_heapC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees:ts_heaplenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees:ts_heapmaxC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees8ts_depthC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees9ts_symbufC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees:ts_symnextC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees9ts_optlenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees:ts_statlenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees:ts_matchesC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate4d_lsK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8ZBitsOut2BW01C47Corelib5Lists7ListDef5skipnC56Stdlib6ZArith6BinInt1Z6to_natC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8ZBitsOut6bw_bufC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8ZBitsOut8bw_validK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate5ZStrm01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate5zs_inC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate7zs_doneC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate:zs_totalinC56Stdlib6ZArith6BinInt1Z3addC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate;zs_totaloutC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate8zs_adlerC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate;zs_datatypeC56Stdlib6ZArith6BinInt1Z3subC47Corelib5Lists7ListDef6firstnC47Corelib4Init5Logic8eq_ind_rK47Corelib4Init5Logic3and01K47Corelib4Init5Logic2eq01C47Corelib4Init5Logic3notI:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8ZBitsOut2BW00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8BwStream6zwriteC47Corelib4Init5Logic6eq_indC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StreamPosGbytes_bits_firstn_skipnC46Stdlib5Lists4List9app_assocC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Bits>bytes_bits_app".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. The byte split IS the bit split

    This is the whole formal content of "no bit shifts at the boundary". *)

Lemma bytes_bits_firstn_skipn : forall n l,
  bytes_bits (firstn n l) ++ bytes_bits (skipn n l) = bytes_bits l.
Proof.
  intros n l. rewrite <- bytes_bits_app. now rewrite firstn_skipn.
Qed.

(** ** 2. The total emitted stream of a deflate state *)

Definition dst_stream (s : DSt) : list bool :=
  bytes_bits (zs_out (d_strm s)) ++ bw_stream (ts_bw (d_ts s)).

(** ** 3. A pump trip is exact

    Three cases, and the third is the one a statement written for "flush
    everything" would miss: [availout] can CAP the move, so a trip may drain
    FEWER bytes than are pending and the invariant has to hold for a PARTIAL
    drain. *)

Theorem flush_pending_stream : forall s,
  bw_wf (ts_bw (d_ts s)) ->
  dst_stream (flush_pending s) = dst_stream s
  /\ bw_wf (ts_bw (d_ts (flush_pending s))).
Proof.
  ltac2:(KReplay.run1 (kr_t_StreamPos ()) [] "p%1p%2p'2g0000S10g001LS11g002iS12g004CS13f0O1O1O1g005^Q12Q13f1O1O1S14f0O2g007ES15g007`S16g008:S17g008ZS18O1g009:S19g00:[S1:Q14O1S1;O1Q19Q14O1O3Q11Q1;O1O2Q15Q16Q17Q18O1Q19Q1:Q12Q13f2O1O1S1<O1S1=O1Q19Q1<O1O3Q11Q1=O1Q15Q16Q17Q18O1g00<;S1>g00=^S1?f3O1O1Q1>f3O1O3Q11Q12Q13Q1?f3O1O1O1O1O2f0Q16Q17Q18O1Q19Q1:Q12Q13f4O1O1S1@O1O1Q19Q1@O1O3Q11Q1:Q12Q13f5O1O1O1O1g00?BQ18g00?dS1Ag00@BS1Bg00@_S1Cg00BAS1Df6O1O1S1Eg00C^S1Fg00E7S1GQ1:Q12Q13f6O1O1S1HO1S1IO1O1S1JO2Q1EQ1Jn0100000020000S1Kg00FUS1LO2g00G3S1MQ16Q1AQ1KQ1LO3g00GVS1NQ1KQ1LO2O2Q1NQ18Q1AQ1BQ1CQ1Df7O1O1S1OQ1FQ1GQ1:Q12Q13f7O1O1O1O1O1S1PO2Q1OQ1Pn0100000020000Q1LO2Q18Q1MQ16Q1AQ18Q1AQ1BQ1CQ1Df8O1O1S1QQ1FQ1GQ1:Q12Q13f8O1O1O1O1O1S1RO2Q1QQ1Rn0100000020000Q1LO3Q15Q16Q17Q18O1g00H3S1SQ18g00HPS1Tg00InS1UQ1DQ18Q10f1g00KKS1Vg00LgS1Wf:O1g00NCS1Xf:O1g00ObS1Yf:O1g00QDS1Zf:O1g00RaS1[g00T;S1\Q13f:O1O1g00UXS1]Q13f:O1O1g00W7S1^Q13f:O1O1g00XVS1_Q13f:O1O1g00Z2S1`Q13f:O1O1g00[QS1aQ13f:O1O1g00]0S1bQ13f:O1O1g00^MS1cQ13f:O1O1g00_kS1dQ13f:O1O1g00aJS1eQ13f:O1O1g00bhS1fQ13f:O1O1g00dGS1gQ13f:O1O1Q1:Q12Q13f:O1O1S1hO1S1iO=S1jg00efS1kf:O1Q1Df:O1O7S1lQ1VQ1WQ1VQ1Wf:O1Q1Xf:O1Q1Yf:O1Q1Zf:O1Q1[Q1\Q1jO1Q1]Q1jO1Q1^Q1jO1Q1_Q1jO1Q1`Q1jO1Q1aQ1jO1Q1bQ1jO1Q1cQ1jO1Q1dQ1jO1Q1eQ1jO1Q1fQ1jO1Q1gQ1jO1g00gAS1mg00h]S1nQ1Ag00i;S1oQ18Q1AQ1BQ1CQ1Df:O1O1S1pQ1FQ1GQ1iO1S1qO1S1rO2Q1pQ1rn0100000020000S1sO1S1tQ1qO3g00i[S1uQ1iO1g00k9S1vQ1iO1O3O=S1wQ1kf:O1Q1Df:O1O7S1xO1Q1XQ1xO1Q1YQ1xO1Q1ZQ1xO1Q1wQ1kQ1xO1g00lYS1yg00n7S1zQ1yQ1zQ1yQ1zQ1Df:O1O1g00oSS1{Q1Df:O1O1Q1UQ1Df:O1O1S1|Q1pg0111S1}Q1Df:O1O1g012RS1~g012oS20Q1Df:O1O1Q1sO2g014QS21Q1Df:O1O1g0160S22Q1Df:O1O1O8S23O1Q1{Q23O1Q1|g017RS24Q1pQ1sO2Q1}Q23O1Q20Q23O1Q21Q23O1Q22Q23O1O8S25O1Q1{Q25O1Q1SQ1AQ1|g017oS26Q1AQ1tQ1qO3O3Q1CQ25O1Q1}Q25O1Q20Q25O1Q21Q25O1Q22Q25O1O8O7S27n0100000020101S28O1O1O1Q19Q12Q13Q28O1O1S29O1O3Q1SQ18Q1TQ1|O1Q19Q1hO1S2:O3S2;O3Q11Q29O1O2f1Q16Q1AQ18Q1AQ1BQ1CQ1Df9O1O1S2<Q1FQ1GQ1:Q12Q13f9O1O1O1O1O1S2=O2Q2<Q2=n0100000020000Q1LO3S2>g018NS2?Q17Q18O1Q2:Q17Q18O1Q15Q16Q17Q18O1Q1SQ18Q1TQ1UQ1Df;O1O1O1S2@f0O3Q1SQ18Q2@Q19Q12Q13f;O1O1S2AO1O3O3Q11Q1:Q2AO1S2BO1O2i201lpB0120g018lS2CQ16Q17Q18O1Q2;Q2;O3Q11Q1iO1g019GS2DQ17Q18O1Q2;O2f4O4Q19Q1iO1f5O6Q15Q16Q17Q18O1Q1SQ18Q1TQ1UQ1DQ1lO1O1O1Q19Q12Q13Q1lO1O1S2EO1O3Q2;O3Q11Q2EO1O2ei212E0pB0121f0O1g019aQ2>O1Q1sQ1AQ2Bg01::Q2?Q17Q18O1Q1SQ18Q1TQ1UQ1Df<O1O1S2FO1S2GQ1TQ26Q1AQ1of1O1Q1Gf0O1O3S2HO1S2IO3S2JQ17Q18O1Q15Q16Q17Q18O1Q1SQ18f0Q1SQ18Q1TQ1nQ1AQ1of2O1Q1Gf1O1O3S2KO1g01;VS2LQ1vf1O1Q1uf1O1O2S2MO3O3Q1SQ18Q1TQ1UQ1Df=O1O1O1S2NQ1SQ18Q1TQ1GQ12Q13f=O1O1S2OO1O1Q2LQ1vQ2OO1Q1uQ2OO1O2O3O3S2PO3Q11Q1mQ2KQ1uf1O1Q1vf1O1O3O1S2QO2pB0120g01=4S2RQ17Q18O1Q1SQ18Q2GQ1SQ18Q2IQ1SQ18Q1TQ1nQ1AQ1of1O1Q1Gf0O1O3S2SO1S2TQ2LQ1vf0O1Q1uf0O1O2S2UO3S2VO3S2WO3Q17Q18O1Q15Q16Q17Q18O1f0Q2PO3Q2QO2pB0120Q2?Q17Q18O1Q1SQ18Q1SQ18Q2IQ2TO3S2XQ2UO3Q17Q18O1Q15Q16Q17Q18O1Q1SQ18Q2Nf0O3S2YQ2PO3Q2QO2pB0120Q2?Q17Q18O1Q1TQ1Gf0O1O1S2ZQ17Q18O1Q15Q16Q17Q18O1Q1SQ18Q2NQ1SQ18f0Q2MO3O3Q2PO3Q2QO2pB0120Q2CQ16Q17Q18O1Q1SQ18Q2GQ1SQ18Q2ZQ2UO3S2[O3S2\Q1SQ18Q2GQ1SQ18Q1TQ1GQ12Q13f<O1O1S2]O1O1Q2LQ1vQ2]O1Q1uQ2]O1O2O3S2^O3S2_O3Q11Q1mQ2SQ1uf0O1Q1vf0O1O3S2`O1S2aQ2RQ17Q18O1Q2[Q17Q18O1Q16Q17Q18O1Q1SQ18Q2NQ1SQ18Q1TQ1Gf1O1O1Q2MO3O3Q2YO3pB0120Q2DQ17Q18O1Q2\O2Q2^f7O6f6O4Q2Xg01=PQ1of1O1Q1Gf0O1O2O6Q2Wg01?@S2bQ18Q2IQ2TQ2UO4O6Q1SQ18Q2JQ2VO3Q2bQ18Q2GQ2IQ2VO4O6Q1TQ1SQ1AQ2FQ2HO3O1S2cg01?^Q2FQ2HO2O6Q15Q16Q17Q18O1Q1SQ18Q2cQ1SQ18Q1TQ1GQ2`O1O1Q2LQ1vQ2`O1Q1uQ2`O1O2O3O3Q2_O3Q2aO2eQ15Q16Q17Q18O1Q1SQ18Q2cQ19Q2`O1O3Q1SQ18Q2GQ19Q2]O1O3O3Q2aO2ei222bfpB2122i233lenpB2123Q15Q16Q17Q18O1Q1SQ18Q1TQ1UQ1DQ27O1O1O1Q19Q12Q13Q27O1O1S2dO1O3Q2;O3Q11Q2dO1O2ei243EnepB0124f0O1i251bi261ri271ei281nn10212512601021112711128pB2125pB2126Q15Q16Q17Q18O1Q1SQ18Q1TQ1UQ1DQ18Q10Q1NQ18Q1AQ1BQ1EQ1FQ1GQ12Q1[Q1\Q13f6O1O1Q1]Q13f6O1O1Q1^Q13f6O1O1Q1_Q13f6O1O1Q1`Q13f6O1O1Q1aQ13f6O1O1Q1bQ13f6O1O1Q1cQ13f6O1O1Q1dQ13f6O1O1Q1eQ13f6O1O1Q1fQ13f6O1O1Q1gQ13f6O1O1Q1IO=S2eO1S2fO1S2gO1S2hO2Q1EQ2hn0100000020001S2iQ1LO2Q1VQ1Wf6O1Q1Xf6O1Q1Yf6O1Q1Zf6O1Q2eQ1kf6O1Q1Df6O1O7Q1VQ1WQ1VQ1Wf6O1Q1Xf6O1Q1Yf6O1Q1Zf6O1Q1[Q1\Q2eO1Q1]Q2eO1Q1^Q2eO1Q1_Q2eO1Q1`Q2eO1Q1aQ2eO1Q1bQ2eO1Q1cQ2eO1Q1dQ2eO1Q1eQ2eO1Q1fQ2eO1Q1gQ2eO1Q1mQ1nQ1AQ1oQ2iO1S2jQ2gO3Q1uQ2fO1Q1vQ2fO1O3O=Q1kf6O1Q1Df6O1O7S2kO1Q1XQ2kO1Q1YQ2kO1Q1ZQ2kO1Q13Q2kO1Q1kQ2kO1Q1yQ1zQ1yQ1zQ1yQ1zQ1Df6O1O1Q1{Q1Df6O1O1Q1UQ1Df6O1O1S2lQ1EQ1}Q1Df6O1O1Q1~Q20Q1Df6O1O1Q2iO2Q21Q1Df6O1O1Q22Q1Df6O1O1O8S2mO1Q1{Q2mO1Q1UQ2mO1Q24Q1EQ2iO2Q1}Q2mO1Q20Q2mO1Q21Q2mO1Q22Q2mO1O8S2nO1Q1{Q2nO1Q1SQ1AQ2lQ26Q1AQ2jQ2gO3O3Q1CQ2nO1Q1}Q2nO1Q20Q2nO1Q21Q2nO1Q22Q2nO1O8O7n0100000020101S2oO1O1O1Q19Q12Q13Q2oO1O1S2pO1O3Q1SQ18Q1TQ2lO1Q19Q1HO1O3O3Q11Q2pO1O2eQ15Q16Q17Q18O1Q1>Q1?f6O1O1Q1>f6O1O3Q11Q12Q13Q1?f6O1O1O1O1O2ei292WfpB0129i2:2SfpB012:f1f0O2n2001000000121000000i2;1apB212;i2<3HwfpB012<i2=1spB012=o").
Qed.

(** ** 4. What it buys: a bit position survives an arbitrary drain schedule

    The corollary the compositions need.  If two states have the same total
    stream, they still do after a trip — so any statement about bit positions
    in the emitted stream is stable under whatever interleaving of emission and
    drainage the pump happens to choose. *)

Corollary flush_pending_stream_stable : forall s1 s2,
  bw_wf (ts_bw (d_ts s1)) -> bw_wf (ts_bw (d_ts s2)) ->
  dst_stream s1 = dst_stream s2 ->
  dst_stream (flush_pending s1) = dst_stream (flush_pending s2).
Proof.
  intros s1 s2 H1 H2 Heq.
  destruct (flush_pending_stream s1 H1) as [E1 _].
  destruct (flush_pending_stream s2 H2) as [E2 _].
  rewrite E1, E2. exact Heq.
Qed.

(** And the form a consumer holding a per-symbol fact wants: the bits the
    writer had appended are still there, as a suffix of the total, after a
    trip. *)
Corollary flush_pending_preserves_suffix : forall s pre bits,
  bw_wf (ts_bw (d_ts s)) ->
  dst_stream s = pre ++ bits ->
  dst_stream (flush_pending s) = pre ++ bits.
Proof.
  intros s pre bits Hwf Heq.
  destruct (flush_pending_stream s Hwf) as [E _]. rewrite E. exact Heq.
Qed.

(** ** 5. THE UNKILLABLE CLASS, DECLARED RATHER THAN RUN

    A better instrument discipline applies here:
    when a mutation class CANNOT kill a theorem, say so up front with a proof
    instead of running the mutants and interpreting the silence.  Two classes
    are unkillable against [flush_pending_stream], and both for the same
    reason — THIS FILE IS ABOUT STREAM CONTENT, NOT ABOUT WHERE OR WHEN BITS
    SIT.

    (i) THE SPLIT POINT.  [bytes_bits_firstn_skipn] holds for EVERY [n], and
    that generality is not incidental: it is exactly what the
    [availout]-capped partial drain needs.  So perturbing where the drain cuts
    perturbs nothing.  One line from the lemma above; the same statement is
    proved independently elsewhere, and it is stated here rather than
    imported across files, as a one-line consequence of a lemma
    above. *)

Lemma drain_split_point_unobservable : forall n m l,
  bytes_bits (firstn n l) ++ bytes_bits (skipn n l)
  = bytes_bits (firstn m l) ++ bytes_bits (skipn m l).
Proof. intros n m l. now rewrite !bytes_bits_firstn_skipn. Qed.

(** (ii) THE OPENING [_tr_flush_bits].  Removing it cannot change
    [dst_stream], because [BwStream.bw_flush_stream] proves [bi_flush] is a
    stream no-op.  It DOES change how many bytes a given trip moves — [len]
    is computed from the post-flush queue — but the theorem fixes the TOTAL
    and is silent about the division, so both sides of that change satisfy it.
    So this change is UNKILLABLE BY CONSTRUCTION, and the witness is a
    theorem already in BwStream.v rather than a mutant run. *)

(** What DOES kill is the PAIRING class — [firstn n] and [skipn n] must use
    the same [n] and appear in that order — and the suite covers all three of
    its members: LOSS (a byte dropped at the boundary), DUPLICATION (the
    drained prefix output AND retained), REORDER (prefix and suffix swapped).
    All three kill inside [flush_pending_stream]'s assembly.
    The sharpest point, which is why REORDER is the expensive half:
    swapping PRESERVES THE BIT COUNT, so any length-based or bits-drained-
    per-trip check passes it.  Only comparing the sequence catches it — and
    this theorem compares sequences, which is what the REORDER kill
    demonstrates. *)
