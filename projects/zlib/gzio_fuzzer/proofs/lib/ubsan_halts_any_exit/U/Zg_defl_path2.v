(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zg_defl_path2.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 11 of its 76 lines of code are new or changed and 16 lines of the source are left out. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe DeflateOverlay RefDeflFast6 RefDeflSlow6 RefDeflSafeS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_defl_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_defl_iface Z_defl_path Zg_defl_path Zg_fast_fe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Zg_defl_path2 () := "C5ARocqVerifyHarness?AgentSubmission1Z6ZIface3arrC47Corelib4Init9Datatypes3fstC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState8ds_levelI47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z3eqbC56Stdlib6ZArith6BinInt1Z6eqb_eqC47Corelib4Init5Logic6eq_symI47Corelib4Init9Datatypes4prod00C5ARocqVerifyHarness?AgentSubmission1Z:DeflateBlk>deflate_storedK47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3lebC5ARocqVerifyHarness?AgentSubmission1Z:DeflateBlk<deflate_fastC5ARocqVerifyHarness?AgentSubmission1Z:DeflateBlk<deflate_slowK47Corelib4Init5Logic2eq01C47Corelib4Init5Logic6eq_indc5ARocqVerifyHarness?AgentSubmission1U=Zg_defl_path25dblk2I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I5ARocqVerifyHarness?AgentSubmission1Z<DeflateState=deflate_state00I47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums1Z01I47Corelib4Init5Logic3and00I5ARocqVerifyHarness?AgentSubmission1Z9DeflateLz;block_state00K47Corelib7Numbers7BinNums8positive03C56Stdlib6ZArith6BinInt1Z2leC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z7eqb_neqK47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula03K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula07C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z6leb_leK46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula08K47Corelib4Init9Datatypes4bool02C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega=RingMicromega3Op201I47Corelib4Init5Logic5False00K47Corelib7Numbers7BinNums8positive02C56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z6leb_gtK46Stdlib9micromega=RingMicromega3Op205".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition dblk2 (X : deflate_state) (flush : Z) : deflate_state * block_state :=
  if ds_level X =? 0 then deflate_stored X flush
  else if ds_level X <=? 3 then deflate_fast X flush
  else deflate_slow X flush.

Lemma dblk2_stored : forall X flush, ds_level X = 0 -> dblk2 X flush = deflate_stored X flush.
Proof.
ltac2:(KReplay.run1 (kr_t_Zg_defl_path2 ()) [] "h01Hh11mh21nh31Eh41Xh51bh65flushp;1p;3p;2p;4p;6p10000p4p70p1000ap4p710p8g001>j12Tg002:j30Tg002Tj21Tg0031j2?Tg003Qj4;Tg003mj2:Tg004Mj23Tg005Mj16Tg0062j17Tg006Pj25Tg006mj28Tg007kj29Tg008ij2>Tg009Cj6=Tg009_j2<Tg00:YR0f0R1g00;9R230p=4g00;YR3g00<\R4f1R5#2g00=:R6504P0f2R7#2/16R8P2g00=X1151#4A0475R9[A04511175#4[R:f3R;/17#4\91?51P1n2001000000120000000X14X24P:^14^24P1%2;R4P6P5O3b0C;A0028P0P2g00>3,:3R3P0P3P1f4R2/3;R8P0P3%22g00?1#6#7'5182;192;n0100000020000n0100000020000;08X5013;7R;,>3A03;;e1146P1E=b01<751375503eW3W6W4o"). Qed.

Lemma dblk2_fast : forall X flush, 1 <= ds_level X <= 3 -> dblk2 X flush = deflate_fast X flush.
Proof.
ltac2:(KReplay.run1 (kr_t_Zg_defl_path2 ()) [] "h01Hh14__p1h24__x1h37__arithh44__ffh58__varmaph65__with71bh81mh91nh:1xh;1yh<1Eh=1Xh>5flushp;1p;2p;3p;4p;6p;7p;8g0062j1CTg001>j12Tg00?Vj21Tg005Mj1GTg00=XR0j2;Tg002Tj23Tg002:j30Tg00@2j1=Tg00@Kj2HTg00@lj1FTg00ALj1ETg00Alj2DTg00BJj1YTg00Bhj1VTg00CSj2:Tg00D6j2UTg00DYj49Tg00EDj6RTg00Ehj1QTg00FJj6OTg00Fnj2NTg008ij2>Tg00GPj2KTg00H<j3ITg00H[j4JTg003Qj4?Tg003mj2LTg004Mj2MTg006Pj24Tg006mj26Tg007kj2<Tg00IMj2PTg009Cj6BTg009_j2STg00Imj7TTg00JQj7XTg00K5j8WTg00:YR1f0R2g00KYR330p=8f1R4g00L9R5g00LXR6P6g00M8R7P2g00MXFTp=7f2R8P5P6P6P7P4P2FXp=Af3R9P5P6P6P7P8P4P2GWp=@g00;9R:9012p=5g00;YR;g00<\R<g00?1R=#CR>%24R?'1%G=#CR@,1?';P1%28g00=:R?'3RAP3P01342#8A0<84#=RB[A0<42#=1384#8[RC1398#8\B1H42P2n2001000000120000000X;<X:<PC^;<^:<P2%29RCP?p-0RBg00N8RD#FRE%EDRD1D<4RF%Y<RG%V<RHP<1:<>g00NdRI1U<=R=C9,7HPHP5P6P6P7P9ERRJ5AH%Q6RKPHP5P6P6P7P<P=g00OK1:<?C9,7HEOC@1NH7R7P2P81>1:1K28#5dAI<?4CJR6b4b5b6X2<W111>2/;4A0<4?g00P2[[^2<^1BP2f4R5#2RL/1@PLP8O3b3O3b0C?A013AP1P3g00>3,L;R;P1P;P21M59P1P;14L@R31659RA1<59n0100000020000n0100000020000;0AX71P114C@RMP:P01442#51184R0[11421484#5[RN1498#5\01P42P2n2001000000120000000X8<X9<PN^8<^9<P2PLP@PEPDPFPGPHP<P=PI1:<@C9,7HRI9AHJPKPIC@P7P6b4b5b6X2<X1B112@,;4114@[^2<^1BP2f5RB#2R<,1>P<P9O3b3O3b0C?A01:MP1P:P1P;P216B5R:1<B5n0100000020000=0;:X711>;AA0;AAeP3P2EBb013C?P2EBb01S84168450;eW<W>W=o"). Qed.

Lemma dblk2_slow : forall X flush, 4 <= ds_level X -> dblk2 X flush = deflate_slow X flush.
Proof.
ltac2:(KReplay.run1 (kr_t_Zg_defl_path2 ()) [] "h01Hh14__x1h21xh31yh47__arithh54__ffh68__varmaph75__with81bh91Eh:1Xh;5flushp;1p;2p;3p;4p;6p;7p;8g00POj1BTg0062j1ATg001>j12Tg00?Vj2:Tg002Tj24Tg002:j30Tg00@2j1<Tg00@Kj2KTg00@lj1FTg00ALj1ETg00Alj2DTg00BJj1CTg00Bhj1VTg00CSj29Tg00D6j2UTg00DYj48Tg00Ehj1TTg00FJj6PTg00Fnj2OTg008ij2=Tg00GPj2MTg00H<j3LTg00H[j4JTg003Qj4;Tg003mj2GTg004Mj2HTg005Mj1ITg006Pj23Tg006mj2@Tg007kj25Tg00Q4j26Tg00QPj2NTg009Cj6?Tg009_j2QTg00Imj7RTg00K5j8STg00:YR0f0R1g00KYR230p=1f1R3g00L9R4g00LXR5P5g00M8R6P1g00MXFRp=7f3R7P4P5P5P6f2R8P3P1GSp=>g00;YR9g00<\R:g00?1R;#B#B#AR<%23':P0%28g00=:R='4R>P2g00=XR?1431#1A0:83#<R@[A0:31#<1483#1[RA1478#1\@1K31P1n2001000000120000000X3:X2:PA^3:^2:P1%27RAP=g00N8R@#FRB%E@R@1D:3RC%C:RD%V:REP:19:<g00Nd1U:;RFC8,7ERG%T5RHPEP4P5P5P6P:PFg00OK19:=C8,7EEPC>1OE6R6P1P8g00;9R5,=01M18=005dAL:=3CJR5b5b6b7X1:1:<1R<A0:3=g00P2[[^1:P1f4R4#2RIP8O2b4O3b0C;A002>P0P2g00>3,G9R9P0P9P11H47P0P9%I;#AR;,3IR>1@471547RJn0100000020000n0100000020000;0JX80P013A;RKP2P?1331#11638R?[16131383#1[RL1378#1\?1N31P1n2001000000120000000X3:X2:PL^3:^2:P1PIP;PBP@PCPDPEPGPHP:19:;g00R0PFC8,7EC>P6P5b5b6b7X1:16;3\<^1:P1f5R:#2P7O2b4O3b0C;A002KP0P2P0P9P11@:415:4R:n0100000020000=09:X801=9JA09JJeP>P1E?b014A=P1E?b01Q831583509eW9W;W:o"). Qed.

Section PathDefs2.
  Variables (inp : list Z) (flush : Z) (R : deflate_state * Z).

  Definition blocks_pathg2 (X : deflate_state) : Prop :=
    ole R X /\ 0 <= cs_avail_in (ds_strm X) < 2^31 /\ 0 <= ds_lookahead X < 2^31 /\ 0 <= ds_status X < 1000
    /\ (blk_cond X flush = true ->
        let X1 := fst (dblk2 X flush) in
        0 <= ds_level X <= 9 /\ 0 <= ds_strategy X <= 1 /\ din_tieg inp X
        /\ ds_w_size X = 32768 /\ ds_hash_size X = 32768 /\ ds_lit_bufsize X = 16384 /\ ds_wrap X <> 2
        /\ 0 <= cs_avail_out (ds_strm X) < 2^31
        /\ (ds_level X = 0 -> st_entry X /\ ds_pending_buf_size X = 65536)
        /\ (1 <= ds_level X <= 3 -> fast_safe X flush /\ fbs_ok (lz_fuel X) X flush /\ fast_fe X flush)
        /\ (4 <= ds_level X -> slow_safe X flush /\ Z_defl_iface.sbs_ok (lz_fuel X) X flush /\ slow_fe X flush)
        /\ ole R X1 /\ 0 <= cs_avail_out (ds_strm X1) < 2^31
        /\ (snd (dblk2 X flush) = need_more -> cs_avail_out (ds_strm X1) = 0 -> R = (set_last_flush X1 (-1), 0))
        /\ (snd (dblk2 X flush) = need_more -> cs_avail_out (ds_strm X1) <> 0 -> R = (X1, 0))
        /\ (snd (dblk2 X flush) = finish_started -> cs_avail_out (ds_strm X1) = 0 -> R = (set_last_flush (set_status X1 FINISH_STATE) (-1), 0))
        /\ (snd (dblk2 X flush) = finish_started -> cs_avail_out (ds_strm X1) <> 0 -> R = (set_status X1 FINISH_STATE, 0))
        /\ (snd (dblk2 X flush) = finish_done -> fin_path flush R (set_status X1 FINISH_STATE))
        /\ (snd (dblk2 X flush) = block_done ->
            flush = 5 /\ fp_ok X1 /\ ds_lit_bufsize X1 = 16384 /\ ole R (flush_pending X1)
            /\ 0 <= cs_avail_out (ds_strm (flush_pending X1)) < 2^31
            /\ (cs_avail_out (ds_strm (flush_pending X1)) = 0 -> R = (set_last_flush (flush_pending X1) (-1), 0))
            /\ (cs_avail_out (ds_strm (flush_pending X1)) <> 0 -> fin_path flush R (flush_pending X1))))
    /\ (blk_cond X flush = false -> fin_path flush R X).

  Definition body_pathg2 (X : deflate_state) : Prop :=
    ole R X /\ (ds_status X = 42 \/ ds_status X = 113 \/ ds_status X = 666) /\ 0 <= cs_avail_in (ds_strm X) < 2^31
    /\ (ds_status X = 666 -> cs_avail_in (ds_strm X) <> 0 -> R = (fst (err_return X Z_BUF_ERROR), -5))
    /\ (ds_status X = 666 -> cs_avail_in (ds_strm X) = 0 -> blocks_pathg2 X)
    /\ (ds_status X = 113 -> blocks_pathg2 X)
    /\ (ds_status X = 42 ->
        let X5 := flush_pending (zhdr_st X) in
        ds_wrap X = 1 /\ ds_w_bits X = 15 /\ 0 <= ds_level X <= 9 /\ 0 <= ds_strategy X <= 1 /\ 0 <= ds_strstart X < 2^31
        /\ 0 <= ds_pending X /\ ds_pending X + 6 <= 65536 /\ ds_lit_bufsize X = 16384 /\ 0 <= cs_adler (ds_strm X) < 2^64
        /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ fp_ok (zhdr_st X) /\ ds_status X5 = 113 /\ 0 <= ds_pending X5 < 2^64 /\ ole R X5
        /\ (ds_pending X5 <> 0 -> R = (set_last_flush X5 (-1), 0))
        /\ (ds_pending X5 = 0 -> blocks_pathg2 X5)).

  Definition defl_pathg2 (d : deflate_state) : Prop :=
    let s1 := set_last_flush d flush in
    ole R d /\ (ds_status d = 42 \/ ds_status d = 113 \/ ds_status d = 666) /\ 0 <= cs_avail_in (ds_strm d) < 2^31
    /\ (0 <= cs_next_in (ds_strm d) /\ cs_next_in (ds_strm d) + cs_avail_in (ds_strm d) <= Z.of_nat (length inp))
    /\ (ds_status d = 666 /\ flush <> 4 -> R = (fst (err_return d Z_STREAM_ERROR), -2))
    /\ (~ (ds_status d = 666 /\ flush <> 4) ->
        0 <= cs_avail_out (ds_strm d) < 2^31 /\ - 2 <= ds_last_flush d <= 5 /\ 0 <= ds_pending d <= 65536 /\ ds_lit_bufsize d = 16384
        /\ (cs_avail_out (ds_strm d) = 0 -> R = (fst (err_return d Z_BUF_ERROR), -5))
        /\ (cs_avail_out (ds_strm d) <> 0 ->
            (ds_pending d <> 0 ->
             let s2 := flush_pending s1 in
             fp_ok s1 /\ 0 <= ds_status s2 < 1000 /\ ole R s2
             /\ (cs_avail_out (ds_strm s2) = 0 -> R = (set_last_flush s2 (-1), 0))
             /\ (cs_avail_out (ds_strm s2) <> 0 -> body_pathg2 s2))
            /\ (ds_pending d = 0 ->
                (rank_err d flush -> R = (fst (err_return s1 Z_BUF_ERROR), -5))
                /\ (~ rank_err d flush -> body_pathg2 s1)))).

End PathDefs2.
