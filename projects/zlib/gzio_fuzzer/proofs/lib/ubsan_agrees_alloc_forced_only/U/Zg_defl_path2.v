(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zg_defl_path2.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 12 of its 77 lines of code are new or changed and 16 lines of the source are left out. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe DeflateOverlay RefDeflFast6 RefDeflSlow6 RefDeflSafeS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Z_defl_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require Import Z_defl_iface Z_defl_path Zg_defl_path Zg_fast_fe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Zg_defl_path2_r2 () := "C99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1Z6ZIface3arrC47Corelib4Init9Datatypes3fstC99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1Z<DeflateState8ds_levelI47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z3eqbC56Stdlib6ZArith6BinInt1Z6eqb_eqC47Corelib4Init5Logic6eq_symI47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1Z:DeflateBlk>deflate_storedK47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3lebC99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1Z:DeflateBlk<deflate_fastC99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1Z:DeflateBlk<deflate_slowK47Corelib4Init5Logic2eq01C47Corelib4Init5Logic6eq_indc99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1U=Zg_defl_path25dblk2I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1Z<DeflateState=deflate_state00I47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums1Z01I47Corelib4Init5Logic3and00I99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1Z9DeflateLz;block_state00K47Corelib7Numbers7BinNums8positive03C56Stdlib6ZArith6BinInt1Z2leC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z7eqb_neqK47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula03K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula07C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z6leb_leK46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula08K47Corelib4Init9Datatypes4bool02C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega=RingMicromega3Op201I47Corelib4Init5Logic5False00K47Corelib7Numbers7BinNums8positive02C56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z6leb_gtK46Stdlib9micromega=RingMicromega3Op205".

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition dblk2 (X : deflate_state) (flush : Z) : deflate_state * block_state :=
  if ds_level X =? 0 then deflate_stored X flush
  else if ds_level X <=? 3 then deflate_fast X flush
  else deflate_slow X flush.

Lemma dblk2_stored : forall X flush, ds_level X = 0 -> dblk2 X flush = deflate_stored X flush.
Proof.
ltac2:(KReplay.run1 (kr_t_Zg_defl_path2_r2 ()) [] "h01Hh11mh21nh31Eh41Xh51bh65flushp;1p;3p;2p;4p;6p10000p4p70p1001Dp4p710p8g001aj12Tg003@j30Tg003Zj21Tg0047j2?Tg004Wj4;Tg0053j2:Tg005Sj23Tg0076j16Tg007[j17Tg0089j25Tg008Vj28Tg00:7j29Tg00;Xj2>Tg00<2j6=Tg00<Nj2<Tg00=kR0f0R1g00>KR230p=4g00>kR3g00@QR4f1R5#2g00@oR6504P0f2R7#2/16R8P2g00AM1151#4A0475R9[A04511175#4[R:f3R;/17#4\91?51P1n2001000000120000000X14X24P:^14^24P1%2;R4P6P5O3b0C;A0028P0P2g00Ah,:3R3P0P3P1f4R2/3;R8P0P3%22g00CI#6#7'5182;192;n0100000020000n0100000020000;08X5013;7R;,>3A03;;e1146P1E=b01<751375503eW3W6W4o"). Qed.

Lemma dblk2_fast : forall X flush, 1 <= ds_level X <= 3 -> dblk2 X flush = deflate_fast X flush.
Proof.
ltac2:(KReplay.run1 (kr_t_Zg_defl_path2_r2 ()) [] "h01Hh14__p1h24__x1h37__arithh44__ffh58__varmaph65__with71bh81mh91nh:1xh;1yh<1Eh=1Xh>5flushp;1p;2p;3p;4p;6p;7p;8g007[j1CTg001aj12Tg00Cnj21Tg0076j1GTg00AMR0j2;Tg003Zj23Tg003@j30Tg00DJj1=Tg00Dcj2HTg00EDj1FTg00Edj1ETg00FDj2DTg00Fbj1YTg00G@j1VTg00Gkj2:Tg00HNj2UTg00I1j49Tg00I\j6RTg00J@j1QTg00Jbj6OTg00KFj2NTg00;Xj2>Tg00Khj2KTg00LTj3ITg00M3j4JTg004Wj4?Tg0053j2LTg005Sj2MTg0089j24Tg008Vj26Tg00:7j2<Tg00Mej2PTg00<2j6BTg00<Nj2STg00NEj7TTg00Nij7XTg00OMj8WTg00=kR1f0R2g00P1R330p=8f1R4g00PQR5g00Q0R6P6g00QPR7P2g00R0FTp=7f2R8P5P6P6P7P4P2FXp=Af3R9P5P6P6P7P8P4P2GWp=@g00>KR:9012p=5g00>kR;g00@QR<g00CIR=#CR>%24R?'1%G=#CR@,1?';P1%28g00@oR?'3RAP3P01342#8A0<84#=RB[A0<42#=1384#8[RC1398#8\B1H42P2n2001000000120000000X;<X:<PC^;<^:<P2%29RCP?p-0RBg00RPRD#FRE%EDRD1D<4RF%Y<RG%V<RHP<1:<>g00S<RI1U<=R=C9,7HPHP5P6P6P7P9ERRJ5AH%Q6RKPHP5P6P6P7P<P=g00Sc1:<?C9,7HEOC@1NH7R7P2P81>1:1K28#5dAI<?4CJR6b4b5b6X2<W111>2/;4A0<4?g00TJ[[^2<^1BP2f4R5#2RL/1@PLP8O3b3O3b0C?A013AP1P3g00Ah,L;R;P1P;P21M59P1P;14L@R31659RA1<59n0100000020000n0100000020000;0AX71P114C@RMP:P01442#51184R0[11421484#5[RN1498#5\01P42P2n2001000000120000000X8<X9<PN^8<^9<P2PLP@PEPDPFPGPHP<P=PI1:<@C9,7HRI9AHJPKPIC@P7P6b4b5b6X2<X1B112@,;4114@[^2<^1BP2f5RB#2R<,1>P<P9O3b3O3b0C?A01:MP1P:P1P;P216B5R:1<B5n0100000020000=0;:X711>;AA0;AAeP3P2EBb013C?P2EBb01S84168450;eW<W>W=o"). Qed.

Lemma dblk2_slow : forall X flush, 4 <= ds_level X -> dblk2 X flush = deflate_slow X flush.
Proof.
ltac2:(KReplay.run1 (kr_t_Zg_defl_path2_r2 ()) [] "h01Hh14__x1h21xh31yh47__arithh54__ffh68__varmaph75__with81bh91Eh:1Xh;5flushp;1p;2p;3p;4p;6p;7p;8g00Tgj1BTg007[j1ATg001aj12Tg00Cnj2:Tg003Zj24Tg003@j30Tg00DJj1<Tg00Dcj2KTg00EDj1FTg00Edj1ETg00FDj2DTg00Fbj1CTg00G@j1VTg00Gkj29Tg00HNj2UTg00I1j48Tg00J@j1TTg00Jbj6PTg00KFj2OTg00;Xj2=Tg00Khj2MTg00LTj3LTg00M3j4JTg004Wj4;Tg0053j2GTg005Sj2HTg0076j1ITg0089j23Tg008Vj2@Tg00:7j25Tg00ULj26Tg00Uhj2NTg00<2j6?Tg00<Nj2QTg00NEj7RTg00OMj8STg00=kR0f0R1g00P1R230p=1f1R3g00PQR4g00Q0R5P5g00QPR6P1g00R0FRp=7f3R7P4P5P5P6f2R8P3P1GSp=>g00>kR9g00@QR:g00CIR;#B#B#AR<%23':P0%28g00@oR='4R>P2g00AMR?1431#1A0:83#<R@[A0:31#<1483#1[RA1478#1\@1K31P1n2001000000120000000X3:X2:PA^3:^2:P1%27RAP=g00RPR@#FRB%E@R@1D:3RC%C:RD%V:REP:19:<g00S<1U:;RFC8,7ERG%T5RHPEP4P5P5P6P:PFg00Sc19:=C8,7EEPC>1OE6R6P1P8g00>KR5,=01M18=005dAL:=3CJR5b5b6b7X1:1:<1R<A0:3=g00TJ[[^1:P1f4R4#2RIP8O2b4O3b0C;A002>P0P2g00Ah,G9R9P0P9P11H47P0P9%I;#AR;,3IR>1@471547RJn0100000020000n0100000020000;0JX80P013A;RKP2P?1331#11638R?[16131383#1[RL1378#1\?1N31P1n2001000000120000000X3:X2:PL^3:^2:P1PIP;PBP@PCPDPEPGPHP:19:;g00VHPFC8,7EC>P6P5b5b6b7X1:16;3\<^1:P1f5R:#2P7O2b4O3b0C;A002KP0P2P0P9P11@:415:4R:n0100000020000=09:X801=9JA09JJeP>P1E?b014A=P1E?b01Q831583509eW9W;W:o"). Qed.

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
