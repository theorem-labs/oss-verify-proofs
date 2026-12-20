(* SPDX-License-Identifier: MIT *)
(** * ZREmitGz — the gzip-side plumbing for the level-9 emitter face.


    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    The walk/body core is already wrap-generic; what gzip adds is the
    10-byte header ([deflate_body]'s GZIP arm) and the 8-byte
    little-endian CRC32+ISIZE trailer ([deflate_trailer]'s wrap-2 arm) —
    the mirrors of G5Chain's A2/A4.  Includes the general
    [flush_pending_all] drain (any queue that fits [avail_out]). *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees
  CresChain CbFold.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import
  SwWin SwFill SwTally SwChain SwLm SwInv SwEv SwDrain ZREmitShell.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_ZREmitGz () := "I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate3DSt00I47Corelib4Init5Logic2eq00I47Corelib7Numbers7BinNums1Z00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate8d_statusC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate:GZIP_STATEI47Corelib4Init9Datatypes4list00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8ZBitsOut6bw_outC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees5ts_bwC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate4d_tsK47Corelib4Init9Datatypes4list01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8ZBitsOut8bw_validK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums8positive03C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate;zs_availoutC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate6d_strmC47Corelib4Init5Logic8eq_ind_rI:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate5DfOut00I47Corelib4Init9Datatypes4bool00C47Corelib4Init9Datatypes4andbC56Stdlib6ZArith6BinInt1Z3eqbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate<FINISH_STATEC47Corelib4Init9Datatypes4negbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Chunk4zlenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate5zs_inK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate5DfOut01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base;Z_BUF_ERRORC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate:INIT_STATEC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate6d_wrapC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate;setD_statusC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate:BUSY_STATEC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate=flush_pendingC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate;zlib_headerC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base4Z_OKC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate>setD_lastflushK47Corelib7Numbers7BinNums1Z03C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate;deflate_runC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base8Z_FINISHC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate;gzip_headerC47Corelib4Init9Datatypes3appK47Corelib4Init9Datatypes4list02C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base2u8C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Chunk8dg_levelC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate5d_cfgC47Corelib4Init9Datatypes3orbC56Stdlib6ZArith6BinInt1Z3lebC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate>Z_HUFFMAN_ONLYC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Chunk;dg_strategyC56Stdlib6ZArith6BinInt1Z3ltbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate7OS_CODEK47Corelib4Init5Logic2eq01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees6set_bwK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8ZBitsOut2BW01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8ZBitsOut6bw_bufC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate8put_byteC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate7setD_tsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate9setD_strmC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate:setZ_adlerC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Checksum7crc32_zK47Corelib4Init9Datatypes4bool01C89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit8ZREmitGzAflush_pending_allI46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC56Stdlib6ZArith6BinInt1Z6of_natC47Corelib4Init9Datatypes6lengthI47Corelib4Init5Logic3and00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate6zs_outC56Stdlib6ZArith6BinInt1Z3subI:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Chunk8DeflGeom00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate3LSt00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate4d_lsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate7zs_doneC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate:zs_totalinC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate8zs_adlerC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base4zarrC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees9ts_symbufC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees:ts_symnextI:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees4Tree00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees8ts_treesC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees4TK_LC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees4TK_DK47Corelib4Init9Datatypes4bool02C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate<deflate_body".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Local Ltac dsimp :=
  cbn [d_cfg d_status d_lastflush d_wrap d_ts d_ls d_strm
       setD_cfg setD_status setD_lastflush setD_wrap setD_ts setD_ls
       setD_strm
       zs_in zs_done zs_out zs_availout zs_totalin zs_totalout zs_adler
       zs_datatype
       setZ_in setZ_done setZ_out setZ_availout setZ_totalin setZ_totalout
       setZ_adler setZ_datatype
       fst snd].

Local Ltac tsimp :=
  cbn [ts_bw ts_symbuf ts_symnext ts_trees ts_maxcode set_bw
       bw_out bw_buf bw_valid].

(* ==========================================================================
   1.  The general drain: an aligned queue that fits avail_out empties.
   ========================================================================== *)

Lemma flush_pending_all : forall s,
  bw_valid (ts_bw (d_ts s)) = 0 ->
  zlen (bw_out (ts_bw (d_ts s))) <= zs_availout (d_strm s) ->
  zs_out (d_strm (flush_pending s))
    = zs_out (d_strm s) ++ bw_out (ts_bw (d_ts s))
  /\ zs_availout (d_strm (flush_pending s))
     = zs_availout (d_strm s) - zlen (bw_out (ts_bw (d_ts s)))
  /\ bw_out (ts_bw (d_ts (flush_pending s))) = []
  /\ bw_valid (ts_bw (d_ts (flush_pending s))) = 0
  /\ d_status (flush_pending s) = d_status s
  /\ d_wrap (flush_pending s) = d_wrap s
  /\ d_cfg (flush_pending s) = d_cfg s
  /\ d_ls (flush_pending s) = d_ls s
  /\ zs_in (d_strm (flush_pending s)) = zs_in (d_strm s)
  /\ zs_done (d_strm (flush_pending s)) = zs_done (d_strm s)
  /\ zs_totalin (d_strm (flush_pending s)) = zs_totalin (d_strm s)
  /\ zs_adler (d_strm (flush_pending s)) = zs_adler (d_strm s)
  /\ ts_symbuf (d_ts (flush_pending s)) = ts_symbuf (d_ts s)
  /\ ts_symnext (d_ts (flush_pending s)) = ts_symnext (d_ts s)
  /\ ts_trees (d_ts (flush_pending s)) TK_L = ts_trees (d_ts s) TK_L
  /\ ts_trees (d_ts (flush_pending s)) TK_D = ts_trees (d_ts s) TK_D.
Proof.
  intros s Hbv Hfit.
  assert (Hfbw : ts_bw (tr_flush_bits (d_ts s)) = ts_bw (d_ts s))
    by (unfold tr_flush_bits; tsimp; apply bw_flush_valid0; exact Hbv).
  unfold flush_pending. cbv zeta.
  rewrite Hfbw.
  rewrite (proj2 (Z.ltb_ge (zs_availout (d_strm s))
                           (zlen (bw_out (ts_bw (d_ts s))))) Hfit).
  destruct (Z.eqb (zlen (bw_out (ts_bw (d_ts s)))) 0) eqn:E0.
  - apply Z.eqb_eq in E0.
    apply zlen_nil in E0.
    dsimp.
    rewrite ?E0, ?Hfbw.
    repeat split;
      first [ reflexivity
            | rewrite app_nil_r; reflexivity
            | change (zlen (@nil Z)) with 0; lia
            | exact Hbv
            | rewrite E0; reflexivity
            | (unfold tr_flush_bits; tsimp; rewrite ?E0; reflexivity) ].
  - assert (Efull : firstn (Z.to_nat (zlen (bw_out (ts_bw (d_ts s)))))
                      (bw_out (ts_bw (d_ts s)))
                    = bw_out (ts_bw (d_ts s))).
    { unfold zlen. rewrite Nat2Z.id. apply firstn_all. }
    assert (Eskip : skipn (Z.to_nat (zlen (bw_out (ts_bw (d_ts s)))))
                      (bw_out (ts_bw (d_ts s))) = []).
    { unfold zlen. rewrite Nat2Z.id. apply skipn_all. }
    dsimp. tsimp.
    rewrite ?Efull, ?Eskip, ?Hfbw.
    repeat split;
      first [ reflexivity
            | lia
            | exact Hbv
            | (unfold tr_flush_bits; tsimp; reflexivity) ].
Qed.

(* ==========================================================================
   2.  The ten header bytes, pinned at level 9 / strategy 0.
   ========================================================================== *)

Lemma gzip_header_pinned : forall s,
  dg_level (d_cfg s) = 9 ->
  gzip_header s
  = setD_status BUSY_STATE
      (setD_ts
         (put_byte OS_CODE (put_byte 2 (put_byte 0 (put_byte 0
            (put_byte 0 (put_byte 0 (put_byte 0 (put_byte 8
              (put_byte 139 (put_byte 31
                (d_ts (setD_strm (setZ_adler (crc32_z 0 true 0 [])
                                    (d_strm s)) s))))))))))))
         (setD_strm (setZ_adler (crc32_z 0 true 0 []) (d_strm s)) s)).
Proof.
  intros s Hlvl.
  unfold gzip_header. cbv zeta.
  rewrite Hlvl.
  reflexivity.
Qed.

(** GZIP-state entry: the ten bytes are written and drained. *)
Lemma deflate_body_gzheader : forall s,
  d_status s = GZIP_STATE ->
  bw_out (ts_bw (d_ts s)) = [] ->
  bw_valid (ts_bw (d_ts s)) = 0 ->
  10 <= zs_availout (d_strm s) ->
  deflate_body Z_FINISH s
  = deflate_run Z_FINISH (flush_pending (gzip_header s)).
Proof.
  ltac2:(KReplay.run1 (kr_t_ZREmitGz ()) [] "p%1p%2p%3p%4p'2g0000S10g001LS11g001fS12g002DS13f0O1g003cS14O3Q11g005DS15Q12O1g005dS16g007BS17g008\S18f1O1O1O1g00:7S19Q12O1O3Q11Q12g00:WS1:Q17Q18f2O1O1O1g00<7S1;O3g00<US1<g00=1S1=g00=OS1>g00>4S1?Q1>g00>YS1@O1O1O1O1S1Ag00?>S1Bg00@`S1Cf3O1O1O2g00B=S1DQ12Q14Q12Q11g00B[S1Eg00D9S1FQ1Eg00DYS1Gg00E7S1Hf0g00ETS1IO2g00G7S1JQ1Hg00GUS1Kg00HnS1LQ1Cf5O1O1O1Q1;O2O1O2g00JJS1Mg00KhS1Nf5O2Q1FQ1EQ1HQ13Q1FQ10Q1GQ1Hf0g00MGS1OO2S1PQ1Hg00NhS1Qf5O1Q1;O2O2g00PES1Rg00QgS1Sf5O2f5n0100000020000S1TO1S1UQ1OO2Q1FQ1EQ1JQ1HQ1KQ16Q17Q18g00SHS1Vg00TlS1WQ1TO1O1S1XO1O1O1O1Q1;O2O1Q1Mg00VNS1Yg00WfS1Zg00YKS1[Q1@O1Q1XO2O2g00YiS1\g00[KS1]Q1XO2n0100000020000Q1FQ1EQ1HQ1UQ14O2Q1FQ1EQ1JQ1HQ1KQ16Q17Q18Q1Vg00\gS1^Q1TO1O1S1_O1O1O1O1Q1;O2O1Q1MQ1YQ1ZQ1[Q1@O1Q1_O2O2Q1\Q1]Q1_O2n0100000020000Q1\Q1]Q1TO2n0100000020100n0100000020101n0100000020001Q1\Q1]Q1VQ1^f5O1O1S1`O2S1aO3i201zpB0120Q1DQ12Q14Q12Q11Q1EQ1FQ1EQ1PQ1FQ1EQ1JQ1HQ1KQ16Q17Q18Q1VQ1Wf5O1O1S1bO1O1O1O1Q1;O2O1Q1MQ1YQ1ZQ1[Q1@O1Q1bO2O2Q1\Q1]Q1bO2n0100000020000Q1FQ1EQ1Hf0Q14O2Q1FQ1EQ1JQ1HQ1KQ16Q17Q18Q1`O1O1O1O1Q1;O2O1Q1MQ1YQ1ZQ1[Q1@O1Q1`O2O2Q1an0100000020000Q1\Q1]f5O2n0100000020000n0100000020000Q1aO3pB0120Q1DQ15Q12O1Q19Q12O1Q15Q12O1Q11Q15Q12O1g00^IS1cQ12Q1cQ12Q1cQ12Q1cQ12Q1cQ12Q1cQ12Q1cQ12Q1cQ12Q1cQ12Q1cQ12f0g00^fS1dQ12g00_FS1eQ1=Q1?Q1?Q1?Q1?Q1@O1O1O1O1O1S1fO1Q19Q12O1O3S1gO3Q1dQ12Q1eQ1=Q1?Q1?Q1>Q1?Q1>Q1>Q1>Q1@O1O1S1hO1S1iO1O1O1O1O1S1jO1Q19Q12O1O3S1kO3Q1dQ12Q1eQ1=Q1iO1S1lO1Q19Q12O1O3S1mO3Q1dQ12Q1eQ1;O1Q19Q12O1O3S1nO3Q1nO3Q1nO3Q1nO3Q1nO3Q1dQ12Q1eQ1FQ12Q1Hg00`\S1og00b9S1pf5O1O1S1qQ1=Q1?Q1hO1O1S1rO2Q1=Q1>Q1@O1O1S1sQ1FQ12g00cUS1tg00d2S1ug00dOS1vg00f4S1wQ1pf5O1O1O2g00gTS1xQ1qQ1sO2O2Q1=Q1hO1S1yQ1;n0100000020000n0100000020000S1zO1S1{Q19Q12O1O3S1|O3Q1dQ12Q1eg00h1S1}O1Q19Q12O1O3S1~O3Q1dQ12Q1fQ1dQ12Q1jQ1dQ12Q1lQ1dQ12Q1;Q1dQ12Q1;Q1dQ12Q1;Q1dQ12Q1;Q1dQ12Q1;Q1dQ12Q1{Q1dQ12Q1}Q19Q12O1O3S20O3O3O3O3O3O3O3O3O3O3i211lpB0121g00iOS21Q15Q12O1Q1dQ12Q1fQ1dQ12Q1jQ1dQ12Q1lQ1dQ12Q1;Q1dQ12Q1;Q1dQ12Q1;Q1dQ12Q1;Q1dQ12Q1;Q1dQ12Q1eQ1FQ12Q1HQ1oQ1pf4O1O1S22Q1rO2Q1sQ1FQ12Q1tQ1uQ1vQ1wQ1pf4O1O1O2Q1xQ22Q1sO2O2Q1yQ1;n0100000020000n0100000020000S23O1S24Q20O3O3O3O3O3O3O3O3O3S25O2Q16Q17Q18f4O1O1S26O1S27f2O6Q11Q15Q12O1Q16Q17g00iiS28g00kDS29Q1cQ12Q16Q17Q28Q29Q1cQ12Q16Q17Q28Q29Q1cQ12Q16Q17Q28Q29Q1cQ12Q16Q17Q28Q29Q1cQ12Q16Q17Q28Q29Q1cQ12Q16Q17Q28Q29Q1cQ12Q16Q17Q28Q29Q1cQ12Q16Q17Q28Q29Q1cQ12Q16Q17Q28Q29Q1cQ12Q27Q1gO3g00l`S2:Q26O1Q1:Q26O1O3Q18f4O1O2S2;O1S2<O1Q1kO3Q2:Q2<O1Q1:Q2<O1O3Q2;O2S2=O1S2>O1Q1mO3Q2:Q2>O1Q1:Q2>O1O3Q2=O2S2?O1S2@O1Q1nO3Q2:Q2@O1Q1:Q2@O1O3Q2?O2S2AO1S2BO1Q1nO3Q2:Q2BO1Q1:Q2BO1O3Q2AO2S2CO1S2DO1Q1nO3Q2:Q2DO1Q1:Q2DO1O3Q2CO2S2EO1S2FO1Q1nO3Q2:Q2FO1Q1:Q2FO1O3Q2EO2S2GO1S2HO1Q1nO3Q2:Q2HO1Q1:Q2HO1O3Q2GO2S2IO1S2JO1Q1dQ12Q24Q19Q12O1O3O3Q2:Q2JO1Q1:Q2JO1O3Q2IO2S2KO1S2LO1Q1~O3Q2:Q2LO1Q1:Q2LO1O3Q2KO2O1O1Q25O3eQ11Q15Q12O1Q16Q17g00n>S2MQ1}Q2MQ23Q2MQ1;Q2MQ1;Q2MQ1;Q2MQ1;Q2MQ1;Q2MQ1lQ2MQ1jQ2MQ1fQ18f4O1O2O2O2O2O2O2O2O2O2O2O1O1Q25O3eQ11Q15Q12O1Q16Q17Q18Q1RQ1Sg00o]S2NQ2MQ1}Q2MQ23Q2MQ1;Q2MQ1;Q2MQ1;Q2MQ1;Q2MQ1;Q2MQ1lQ2MQ1jQ2MQ1fQ18g011;S2Og012[S2Pg014<Q1;g015[S2QQ1;Q19Q12O1O4S2RQ1Cf4O1O2f4O2S2SO1O2O2O2O2O2O2O2O2O2O2Q2SO2O2O1O1O1Q25O3S2TeQ2TeQ11Q15Q12O1Q16Q17Q18Q1^f4O1O1O1O1Q25O3S2UeQ2Uf2Q11Q12Q1:Q17Q28Q29Q1cQ12Q16Q17Q28Q29Q1cQ12Q16Q17Q28Q29Q1cQ12Q16Q17Q28Q29Q1cQ12Q16Q17Q28Q29Q1cQ12Q16Q17Q28Q29Q1cQ12Q16Q17Q28Q29Q1cQ12Q16Q17Q28Q29Q1cQ12Q16Q17Q28Q29Q1cQ12Q16Q17Q28Q29Q1cQ12Q16Q17Q18f5O1O1S2VO1Q1gO3Q2:Q2VO1Q1:Q2VO1O3Q18f5O1O2S2WO1S2XO1Q1kO3Q2:Q2XO1Q1:Q2XO1O3Q2WO2S2YO1S2ZO1Q1mO3Q2:Q2ZO1Q1:Q2ZO1O3Q2YO2S2[O1S2\O1Q1nO3Q2:Q2\O1Q1:Q2\O1O3Q2[O2S2]O1S2^O1Q1nO3Q2:Q2^O1Q1:Q2^O1O3Q2]O2S2_O1S2`O1Q1nO3Q2:Q2`O1Q1:Q2`O1O3Q2_O2S2aO1S2bO1Q1nO3Q2:Q2bO1Q1:Q2bO1O3Q2aO2S2cO1S2dO1Q1nO3Q2:Q2dO1Q1:Q2dO1O3Q2cO2S2eO1S2fO1Q1|O3Q2:Q2fO1Q1:Q2fO1O3Q2eO2S2gO1S2hO1Q1~O3Q2:Q2hO1Q1:Q2hO1O3Q2gO2O1O1Q1;O3eQ11Q12Q1:Q17Q2MQ1}Q2MQ1zQ2MQ1;Q2MQ1;Q2MQ1;Q2MQ1;Q2MQ1;Q2MQ1lQ2MQ1jQ2MQ1fQ18f5O1O2O2O2O2O2O2O2O2O2O2O1O1Q1;O3eQ11Q12Q1:Q17Q18Q1RQ1SQ2NQ2MQ1}Q2MQ1zQ2MQ1;Q2MQ1;Q2MQ1;Q2MQ1;Q2MQ1;Q2MQ1lQ2MQ1jQ2MQ1fQ18Q2OQ2PQ2RQ1Cf5O1O2f5O2S2iO1O2O2O2O2O2O2O2O2O2O2Q2iO2O2O1O1O1Q1;O3S2jeQ2jeQ11Q12Q1:Q17Q18Q1^f5O1O1O1O1Q1;O3S2keQ2kQ21Q12Q1BQ1Cf6O1O1S2lO2Q11Q12Q1BQ1CQ1RQ1SQ2NQ2MQ1}Q2MQ1FQ12Q1HQ1oQ1pf6O1O1S2mQ1rO2Q1sQ1FQ12Q1tQ1uQ1vQ1wQ1pf6O1O1O2Q1xQ2mQ1sO2O2Q1yQ1;n0100000020000n0100000020000Q2MQ1;Q2MQ1;Q2MQ1;Q2MQ1;Q2MQ1;Q2MQ1lQ2MQ1jQ2MQ1fQ18Q2OQ2PQ2RQ1Cf6O1O2f6O2S2nO1O2O2O2O2O2O2O2O2O2O2Q2nO2O2O1O1Q2lO3S2oeQ2oeQ11Q12Q1BQ1CQ1^f6O1O1O1Q2lO3S2peQ2pg016;Q1^f7O1f1Q1DQ15Q12O1Q1dQ12Q1fQ1dQ12Q1jQ1dQ12Q1lQ1dQ12Q1;Q1dQ12Q1;Q1dQ12Q1;Q1dQ12Q1;Q1dQ12Q1;Q1dQ12Q1eQ1FQ12Q1HQ1oQ1pf7O1O1S2qQ1rO2Q1sQ1FQ12Q1tQ1uQ1vQ1wQ1pf7O1O1O2Q1xQ2qQ1sO2O2Q1yQ1;n0100000020000n0100000020000O1Q20O3O3O3O3O3O3O3O3O3S2rQ15Q12O1Q1<Q1Kf0O1Q1BQ1CQ1^f8O1O1S2sO1S2tO2pB0121Q1DQ12Q1BQ1Cf7O1O1S2uQ12Q1<Q1KQ1dQ12Q1fQ1dQ12Q1jQ1dQ12Q1lQ1dQ12Q1;Q1dQ12Q1;Q1dQ12Q1;Q1dQ12Q1;Q1dQ12Q1;Q1dQ12Q1eQ1FQ12Q1HQ1oQ1pf8O1O1S2vQ1rO2Q1sQ1FQ12Q1tQ1uQ1vQ1wQ1pf8O1O1O2Q1xQ2vQ1sO2O2Q1yQ1;n0100000020000n0100000020000O1Q20O3O3O3O3O3O3O3O3O3O1f0O2pB0120Q12Q19g017VS2wO1Q15Q2wO1g018BQ12f1O2g018`Q12O1g019>g019bS2xQ12O1g01:MS2yg01:lS2zQ2zg01;LS2{g01;lQ2xQ12O1Q2yQ2zQ2zQ2{g01<PQ12g01=;Q12Q1AO2g01=^g01>EQ12Q1@O2O4g01>hO7S2|g01?HQ2zO1Q2|O8g01?jQ2xQ12O1Q2{O2g01@Lf0f2Q21Q1FQ2QO2Q11Q1Fg01A>f0f2O2Q2QO3dg01AjQ12Q1;f1O3O4i224__ffpB2122i238__varmappB2123i245__witpB2124i254__x1pB0125Q12Q1<Q1Af0O2Q1<Q1Af1O2pB1000pB1125f0Q1BQ1Cf8O1O1f4O2i267__arithpB2126Q1<g01BIg01BiQ12Q2rO2O1Q2uO2eQ1<Q1KQ2rO1Q2uO2eQ1BQ1CQ1^f7O1O1S2}O1S2~f0O6Q16Q17Q18Q1^f7O1O1S30O1O1S31f2O6O3g01CIS32Q11Q15Q12O1g01CdS33Q1CQ1VQ1^f7O1O1S34O1S35O1Q1cQ12Q33Q2}O1Q31O3O3Q32Q11Q12Q1BQ35O1g01EAS36Q2~Q1KQ31O1O2O3Q32Q11Q15Q12O1Q16Q17Q18Q34O1S37O1S38O1Q19Q12O1O3Q32Q11Q12Q1:Q38O1Q1;O3Q32Q11Q12Q13Q34O1Q13Q1^f7O1O1O3Q32Q11Q12Q1QQ34O1Q1QQ1^f7O1O1O3Q32Q11g01E^S39Q1pQ34O1Q1pQ1^f7O1O1O3Q32Q11g01G=S3:g01HYS3;Q34O1Q3;Q1^f7O1O1O3Q32Q11Q15Q12O1Q1LQ35O1Q1LQ2}O1O3Q32Q11Q15Q12O1g01J4S3<Q35O1Q3<Q2}O1O3Q32Q11Q12g01KRS3=Q35O1Q3=Q2}O1O3Q32Q11Q12g01M3S3>Q35O1Q3>Q2}O1O3Q32Q11g01NRS3?g01OjS3@Q37O1Q3@Q30O1O3Q32Q11Q12g01QHS3AQ37O1Q3AQ30O1O3Q32Q11g01RgS3Bg01TBS3CQ37g01U_S3DO2Q3CQ30Q3DO2O3Q11Q3BQ3CQ37g01W8S3EO2Q3CQ30Q3EO2O3O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2Q32Q11Q15Q12O1Q33Q1CQ1VQ1^f8O1O1S3FO1S3GO1Q1cQ12Q33Q2sO1Q16Q17Q18Q1^f8O1O1S3HO1O1S3IO3O3Q32Q11Q12Q1BQ3GO1Q36Q2tQ1KQ3IO1O2O3Q32Q11Q15Q12O1Q16Q17Q18Q3FO1S3JO1S3KO1Q19Q12O1O3Q32Q11Q12Q1:Q3KO1Q1;O3Q32Q11Q12Q13Q3FO1Q13Q1^f8O1O1O3Q32Q11Q12Q1QQ3FO1Q1QQ1^f8O1O1O3Q32Q11Q39Q1pQ3FO1Q1pQ1^f8O1O1O3Q32Q11Q3:Q3;Q3FO1Q3;Q1^f8O1O1O3Q32Q11Q15Q12O1Q1LQ3GO1Q1LQ2sO1O3Q32Q11Q15Q12O1Q3<Q3GO1Q3<Q2sO1O3Q32Q11Q12Q3=Q3GO1Q3=Q2sO1O3Q32Q11Q12Q3>Q3GO1Q3>Q2sO1O3Q32Q11Q3?Q3@Q3JO1Q3@Q3HO1O3Q32Q11Q12Q3AQ3JO1Q3AQ3HO1O3Q32Q11Q3BQ3CQ3JQ3DO2Q3CQ3HQ3DO2O3Q11Q3BQ3CQ3JQ3EO2Q3CQ3HQ3EO2O3O2O2O2O2O2O2O2O2O2O2O2O2O2O2Q11Q1EQ1FQ1EQ1JQ1HQ1KQ16Q17Q18Q1VQ1^f9O1O1S3LO1O1O1O1Q1;O2O1Q1MQ1YQ1ZQ1[Q1@O1Q3LO2O2Q1\Q1]Q3LO2S3Mn0100000020000Q3MO3f0Q11Q15Q12O1Q33Q1CQ1VQ1^f:O1O1O1O1Q1cQ12Q33Q1CQ1^f:O1O1O1Q16Q17Q18Q1^f:O1O1O1O1O3O3Q32Q11Q12Q1BQ1CQ1VQ1^f;O1O1S3NO1S3OO1Q36Q1BQ1CQ1^f;O1O1S3PO1Q1KQ16Q17Q18Q1^f;O1O1S3QO1O1O1O2O3Q32Q11Q15Q12O1Q16Q17Q18Q3NO1S3RO1S3SO1Q19Q12O1O3Q32Q11Q12Q1:Q3SO1Q1;O3Q32Q11Q12Q13Q3NO1Q13Q1^f;O1O1O3Q32Q11Q12Q1QQ3NO1Q1QQ1^f;O1O1O3Q32Q11Q39Q1pQ3NO1Q1pQ1^f;O1O1O3Q32Q11Q3:Q3;Q3NO1Q3;Q1^f;O1O1O3Q32Q11Q15Q12O1Q1LQ3OO1Q1LQ3PO1O3Q32Q11Q15Q12O1Q3<Q3OO1Q3<Q3PO1O3Q32Q11Q12Q3=Q3OO1Q3=Q3PO1O3Q32Q11Q12Q3>Q3OO1Q3>Q3PO1O3Q32Q11Q3?Q3@Q3RO1Q3@Q3QO1O3Q32Q11Q12Q3AQ3RO1Q3AQ3QO1O3Q32Q11Q3BQ3CQ3RQ3DO2Q3CQ3QQ3DO2O3Q11Q3BQ3CQ3RQ3EO2Q3CQ3QQ3EO2O3O2O2O2O2O2O2O2O2O2O2O2O2O2O2Q32Q11Q12Q1BQ1CQ1VQ1^f<O1O1S3TO1S3UO1Q36Q1BQ1CQ1^f<O1O1S3VO1Q1KQ16Q17Q18Q1^f<O1O1S3WO1O1O1O2O3Q32Q11Q15Q12O1Q16Q17Q18Q3TO1S3XO1S3YO1Q19Q12O1O3Q32Q11Q12Q1:Q3YO1Q1;O3Q32Q11Q12Q13Q3TO1Q13Q1^f<O1O1O3Q32Q11Q12Q1QQ3TO1Q1QQ1^f<O1O1O3Q32Q11Q39Q1pQ3TO1Q1pQ1^f<O1O1O3Q32Q11Q3:Q3;Q3TO1Q3;Q1^f<O1O1O3Q32Q11Q15Q12O1Q1LQ3UO1Q1LQ3VO1O3Q32Q11Q15Q12O1Q3<Q3UO1Q3<Q3VO1O3Q32Q11Q12Q3=Q3UO1Q3=Q3VO1O3Q32Q11Q12Q3>Q3UO1Q3>Q3VO1O3Q32Q11Q3?Q3@Q3XO1Q3@Q3WO1O3Q32Q11Q12Q3AQ3XO1Q3AQ3WO1O3Q32Q11Q3BQ3CQ3XQ3DO2Q3CQ3WQ3DO2O3Q11Q3BQ3CQ3XQ3EO2Q3CQ3WQ3EO2O3O2O2O2O2O2O2O2O2O2O2O2O2O2Q11Q1EQ1FQ1EQ1JQ1HQ1KQ16Q17Q18Q1VQ1^f=O1O1S3ZO1O1O1O1Q1;O2O1Q1MQ1YQ1ZQ1[Q1@O1Q3ZO2O2Q1\Q1]Q3ZO2S3[n0100000020000Q3[O3f0Q11Q12Q1BQ1CQ1VQ1^f>O1O1O1O1Q36Q1BQ1CQ1^f>O1O1O1Q1KQ16Q17Q18Q1^f>O1O1O1O1O1O2O3Q32Q11Q15Q12O1Q16Q17Q18Q1VQ1^f?O1O1S3\O1S3]O1S3^O1Q19Q12O1O3Q32Q11Q12Q1:Q3^O1Q1;O3Q32Q11Q12Q13Q3\O1Q13Q1^f?O1O1O3Q32Q11Q12Q1QQ3\O1Q1QQ1^f?O1O1O3Q32Q11Q39Q1pQ3\O1Q1pQ1^f?O1O1O3Q32Q11Q3:Q3;Q3\O1Q3;Q1^f?O1O1O3Q32Q11Q15Q12O1Q1LQ1CQ3\O1S3_O1Q1LQ1CQ1^f?O1O1S3`O1O3Q32Q11Q15Q12O1Q3<Q3_O1Q3<Q3`O1O3Q32Q11Q12Q3=Q3_O1Q3=Q3`O1O3Q32Q11Q12Q3>Q3_O1Q3>Q3`O1O3Q32Q11Q3?Q3@Q3]O1Q3@Q18Q1^f?O1O1S3aO1O3Q32Q11Q12Q3AQ3]O1Q3AQ3aO1O3Q32Q11Q3BQ3CQ3]Q3DO2Q3CQ3aQ3DO2O3Q11Q3BQ3CQ3]Q3EO2Q3CQ3aQ3EO2O3O2O2O2O2O2O2O2O2O2O2O2O2O2Q32Q11Q15Q12O1Q16Q17Q18Q1VQ1^f@O1O1S3bO1S3cO1S3dO1Q19Q12O1O3Q32Q11Q12Q1:Q3dO1Q1;O3Q32Q11Q12Q13Q3bO1Q13Q1^f@O1O1O3Q32Q11Q12Q1QQ3bO1Q1QQ1^f@O1O1O3Q32Q11Q39Q1pQ3bO1Q1pQ1^f@O1O1O3Q32Q11Q3:Q3;Q3bO1Q3;Q1^f@O1O1O3Q32Q11Q15Q12O1Q1LQ1CQ3bO1S3eO1Q1LQ1CQ1^f@O1O1S3fO1O3Q32Q11Q15Q12O1Q3<Q3eO1Q3<Q3fO1O3Q32Q11Q12Q3=Q3eO1Q3=Q3fO1O3Q32Q11Q12Q3>Q3eO1Q3>Q3fO1O3Q32Q11Q3?Q3@Q3cO1Q3@Q18Q1^f@O1O1S3gO1O3Q32Q11Q12Q3AQ3cO1Q3AQ3gO1O3Q32Q11Q3BQ3CQ3cQ3DO2Q3CQ3gQ3DO2O3Q11Q3BQ3CQ3cQ3EO2Q3CQ3gQ3EO2O3O2O2O2O2O2O2O2O2O2O2O2O2Q11Q1EQ1FQ1EQ1JQ1HQ1KQ16Q17Q18Q1VQ1^fAO1O1S3hO1O1O1O1Q1;O2O1Q1MQ1YQ1ZQ1[Q1@O1Q3hO2O2Q1\Q1]Q3hO2S3in0100000020000Q3iO3f0Q11Q15Q12O1Q16Q17Q18Q1VQ1^fBO1O1O1O1O1Q19Q12O1O3Q32Q11Q12Q1:Q17Q18Q1VQ1^fCO1O1S3jO1S3kO1O1Q1;O3Q32Q11Q12Q13Q3jO1Q13Q1^fCO1O1O3Q32Q11Q12Q1QQ3jO1Q1QQ1^fCO1O1O3Q32Q11Q39Q1pQ3jO1Q1pQ1^fCO1O1O3Q32Q11Q3:Q3;Q3jO1Q3;Q1^fCO1O1O3Q32Q11Q15Q12O1Q1LQ1CQ3jO1S3lO1Q1LQ1CQ1^fCO1O1S3mO1O3Q32Q11Q15Q12O1Q3<Q3lO1Q3<Q3mO1O3Q32Q11Q12Q3=Q3lO1Q3=Q3mO1O3Q32Q11Q12Q3>Q3lO1Q3>Q3mO1O3Q32Q11Q3?Q3@Q3kO1Q3@Q18Q1^fCO1O1S3nO1O3Q32Q11Q12Q3AQ3kO1Q3AQ3nO1O3Q32Q11Q3BQ3CQ3kQ3DO2Q3CQ3nQ3DO2O3Q11Q3BQ3CQ3kQ3EO2Q3CQ3nQ3EO2O3O2O2O2O2O2O2O2O2O2O2O2O2Q1DQ15Q12O1Q19Q12O1Q15Q12O1Q11Q1EQ1FQ1EQ1JQ1HQ1Kf0O1Q1;O2O1Q1MQ1YQ1ZQ1[Q1@O1Q1VQ1^fEO1O1S3oO2O2Q1\Q1]Q3oO2S3pn0100000020000Q3pO3pB0121Q21Q1EQ1\Q1]Q1VQ1^fDO1O1S3qO2S3rO2Q11Q1EQ1FQ1Eg01XQS3sQ1MQ1YQ1ZQ1[Q1@O1Q3qO2O2Q3rn0100000020000Q3rO3eQ16Q17Q18Q3qO1O1O1f1O6i273_H1pB0127i283HdrpB0128f1f0O2n2011000000121000000i291HpB0129i2:3_H0pB012:f1f0O2n2011000000121000000pB0129i2;2_HpB012;f1f0O2n2011000000121000000i2<1apB212<i2=5HavohpB212=i2>4HvalpB212>i2?5HpendpB212?Q11Q1EQ1FQ1EQ2QQ1FQ1EQ1JQ1HQ1KQ16Q17Q18Q1VQ1^f4O1O1S3tO1O1O1O1Q1;O2O1Q1MQ1YQ1ZQ1[Q1@O1Q3tO2O2Q1\Q1]Q3tO2S3un0100000020000S3vQ1\Q1]f4O2S3wn0100000020000Q3uO3eQ11Q1EQ1FQ1EQ3sQ1FQ1EQ1JQ1HQ1KQ16Q17Q18Q1VQ1Wf4O1O1S3xO1O1O1O1Q1;O2O1Q1MQ1YQ1ZQ1[Q1@O1Q3xO2O2Q1\Q1]Q3xO2n0100000020000S3yQ1FQ1EQ1HQ14Q14O2Q3vQ3wn0100000020000n0100000020000Q3uO3eQ13f4O1f3O6Q11Q1EQ1FQ1EQ1HQ13f4O1Q1OO2S3zQ3yQ1FQ1EQ1HQ13f4O1Q14O2Q3vQ3wn0100000020000n0100000020000Q3uO3eQ11Q1EQ1FQ1EQ1HQ13Q1FQ10Q1GQ3sQ1HQ1Qf4O1Q1;O2S3{O2Q1RQ1Sf4O2S3|f4n0100000020000S3}O1S3~Q1OO2Q1FQ1EQ1JQ1HQ1KQ16Q17Q18Q1VQ1WQ3}O1O1S40O1O1O1O1Q1;O2O1Q1MQ1YQ1ZQ1[Q1@O1Q40O2O2Q1\Q1]Q40O2n0100000020000Q1FQ1EQ1HQ3~Q14O2Q1FQ1EQ1JQ1HQ1KQ16Q17Q18Q1VQ1^Q3}O1O1S41O1O1O1O1Q1;O2O1Q1MQ1YQ1ZQ1[Q1@O1Q41O2O2Q1\Q1]Q41O2n0100000020000Q1\Q1]Q3}O2n0100000020100n0100000020101Q3uO3eQ11Q1EQ1FQ1EQ1HQ13Q1FQ10Q1GQ1HQ14Q1OO2Q3{O2Q3|f4n0100000020000S42O1S43Q1OO2Q1FQ1EQ1JQ1HQ1KQ16Q17Q18Q1VQ1WQ42O1O1S44O1O1O1O1Q1;O2O1Q1MQ1YQ1ZQ1[Q1@O1Q44O2O2Q1\Q1]Q44O2n0100000020000Q1FQ1EQ1HQ43Q14O2Q1FQ1EQ1JQ1HQ1KQ16Q17Q18Q1VQ1^Q42O1O1S45O1O1O1O1Q1;O2O1Q1MQ1YQ1ZQ1[Q1@O1Q45O2O2Q1\Q1]Q45O2n0100000020000Q1\Q1]Q42O2n0100000020100n0100000020101S46Q3uO3eQ11Q1EQ1FQ1EQ1GQ3sQ1JQ1HQ1KQ1LQ1Cf4O1O1O1Q1;O2O1S47O2Q1MQ1Nf4O2S48Q46n0100000020001Q3uO3eQ13f4O1f3O6Q11Q1EQ1FQ1EQ1GQ1HQ13f4O1Q1IO2Q47O2Q48Q1FQ1EQ1HQ13Q1FQ10Q1GQ3zQ3{O2Q3|f4n0100000020000S49O1S4:Q1OO2Q1FQ1EQ1JQ1HQ1KQ16Q17Q18Q1VQ1WQ49O1O1S4;O1O1O1O1Q1;O2O1Q1MQ1YQ1ZQ1[Q1@O1Q4;O2O2Q1\Q1]Q4;O2n0100000020000Q1FQ1EQ1HQ4:Q14O2Q1FQ1EQ1JQ1HQ1KQ16Q17Q18Q1VQ1^Q49O1O1S4<O1O1O1O1Q1;O2O1Q1MQ1YQ1ZQ1[Q1@O1Q4<O2O2Q1\Q1]Q4<O2n0100000020000Q1\Q1]Q49O2n0100000020100n0100000020101n0100000020001Q3uO3eQ11Q1Eg01Y1Q1]f4O2Q3uO3ei2@4HavopB012@i2A3HbvpB012Ai2B3HbwpB012Bi2C3HstpB012Ci2D1spB012Do").
Qed.

(* ==========================================================================
   3.  The gzip trailer: CRC32 then ISIZE, both little-endian, drained.
   ========================================================================== *)

Lemma deflate_trailer_gzip : forall s,
  d_wrap s = 2 ->
  bw_out (ts_bw (d_ts s)) = [] ->
  bw_valid (ts_bw (d_ts s)) = 0 ->
  8 <= zs_availout (d_strm s) ->
  let ad := zs_adler (d_strm s) in
  let ti := zs_totalin (d_strm s) in
  let tb := [u8 ad; u8 (Z.shiftr ad 8); u8 (Z.shiftr ad 16);
             u8 (Z.shiftr ad 24);
             u8 ti; u8 (Z.shiftr ti 8); u8 (Z.shiftr ti 16);
             u8 (Z.shiftr ti 24)] in
  let s' := setD_wrap (-2)
              (flush_pending
                 (setD_ts
                    (put_byte (Z.shiftr ti 24) (put_byte (Z.shiftr ti 16)
                      (put_byte (Z.shiftr ti 8) (put_byte ti
                        (put_byte (Z.shiftr ad 24) (put_byte (Z.shiftr ad 16)
                          (put_byte (Z.shiftr ad 8) (put_byte ad
                            (d_ts s)))))))))
                    s)) in
  deflate_trailer s = DfRet Z_STREAM_END s'
  /\ zs_out (d_strm s') = zs_out (d_strm s) ++ tb
  /\ d_wrap s' = -2
  /\ zs_in (d_strm s') = zs_in (d_strm s)
  /\ zs_done (d_strm s') = zs_done (d_strm s)
  /\ zs_adler (d_strm s') = zs_adler (d_strm s)
  /\ zs_totalin (d_strm s') = zs_totalin (d_strm s).
Proof.
  intros s Hwrap Hbw Hbv Havo.
  cbv zeta.
  set (ad := zs_adler (d_strm s)) in *.
  set (ti := zs_totalin (d_strm s)) in *.
  set (tst := put_byte (Z.shiftr ti 24) (put_byte (Z.shiftr ti 16)
                (put_byte (Z.shiftr ti 8) (put_byte ti
                  (put_byte (Z.shiftr ad 24) (put_byte (Z.shiftr ad 16)
                    (put_byte (Z.shiftr ad 8) (put_byte ad
                      (d_ts s))))))))) in *.
  set (sc := setD_ts tst s) in *.
  assert (Hpend : bw_out (ts_bw tst)
                  = [u8 ad; u8 (Z.shiftr ad 8); u8 (Z.shiftr ad 16);
                     u8 (Z.shiftr ad 24);
                     u8 ti; u8 (Z.shiftr ti 8); u8 (Z.shiftr ti 16);
                     u8 (Z.shiftr ti 24)]).
  { unfold tst, put_byte, bw_put_byte. tsimp.
    rewrite Hbw. reflexivity. }
  assert (HvalC : bw_valid (ts_bw (d_ts sc)) = 0).
  { unfold sc. dsimp.
    unfold tst, put_byte, bw_put_byte. tsimp. exact Hbv. }
  assert (HbwC : bw_out (ts_bw (d_ts sc))
                 = [u8 ad; u8 (Z.shiftr ad 8); u8 (Z.shiftr ad 16);
                    u8 (Z.shiftr ad 24);
                    u8 ti; u8 (Z.shiftr ti 8); u8 (Z.shiftr ti 16);
                    u8 (Z.shiftr ti 24)])
    by (unfold sc; dsimp; exact Hpend).
  destruct (flush_pending_all sc HvalC
              ltac:(rewrite HbwC; unfold sc; dsimp;
                    unfold zlen; cbn [length];
                    change (Z.of_nat 8) with 8; lia))
    as (Fout & Favo & Fbw & Fbv & Fstat & Fwrap & Fcfg & Fls & Fin & Fdn
        & Fti & Fad & Fsb & Fsn & FtL & FtD).
  unfold deflate_trailer. cbv zeta.
  rewrite Hwrap.
  change (Z.eqb 2 2) with true. cbv iota.
  fold ad. fold ti. fold tst. fold sc.
  assert (Ewfp : d_wrap (flush_pending sc) = 2).
  { rewrite Fwrap. unfold sc. dsimp. exact Hwrap. }
  rewrite Ewfp.
  change (Z.ltb 0 2) with true. cbv iota.
  change (- 2) with (-2).
  dsimp.
  rewrite Fbw.
  change (zlen (@nil Z)) with 0.
  change (negb (Z.eqb 0 0)) with false. cbv iota.
  split; [reflexivity|].
  split.
  { dsimp. rewrite Fout, HbwC.
    unfold sc. dsimp. reflexivity. }
  split; [dsimp; reflexivity|].
  split; [dsimp; rewrite Fin; unfold sc; dsimp; reflexivity|].
  split; [dsimp; rewrite Fdn; unfold sc; dsimp; reflexivity|].
  split; [dsimp; rewrite Fad; unfold sc; dsimp; reflexivity|].
  dsimp; rewrite Fti; unfold sc; dsimp; reflexivity.
Qed.

Print Assumptions deflate_body_gzheader.
Print Assumptions deflate_trailer_gzip.
