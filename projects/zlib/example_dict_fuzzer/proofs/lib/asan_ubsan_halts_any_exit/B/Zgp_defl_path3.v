(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe DeflateOverlay RefDeflFast1 RefDeflFast6 RefDeflSlow6 RefDeflSafeS RefDeflSafeI2 BoundFw BoundSlow.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_defl_model.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Zgp_huff_model Zgp_rle_model.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Z_defl_path Zp_defl_iface Zg_fast_fe Zgp_hr_fe Zgp_defl_path2.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Zgp_defl_path3 () := "C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface3arrC47Corelib4Init5Logic8eq_ind_rC47Corelib4Init9Datatypes3fstC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_strategyK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1Z02I47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes4prod00C56Stdlib6ZArith6BinInt1Z3eqbC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z:DeflateBlk<deflate_huffK47Corelib7Numbers7BinNums8positive01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z:DeflateBlk;deflate_rleC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B>Zgp_defl_path25dblk2K47Corelib4Init5Logic2eq01c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B>Zgp_defl_path35dblk3I99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=deflate_state00I47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums8positive03I99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z9DeflateLz;block_state00I47Corelib4Init9Datatypes4bool00C47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z7eqb_neqK47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list01K47Corelib4Init9Datatypes4list02I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega7Formula01K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC47Corelib4Init5Logic6eq_symC47Corelib4Init5Logic6eq_indK46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega5Tauto8GFormula08K47Corelib4Init9Datatypes4bool02C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I47Corelib4Init5Logic3and00I46Stdlib9micromega:ZMicromega;ZArithProof00K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op201K47Corelib4Init9Datatypes4bool01K47Corelib7Numbers7BinNums1Z01I47Corelib4Init5Logic5False00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8ds_levelC56Stdlib6ZArith6BinInt1Z2leC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z:DeflateBlk<deflate_fastC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B>Zgp_defl_path2:dblk2_fastc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B>Zgp_defl_path3;dblk3_otherC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z:DeflateBlk<deflate_slowC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B>Zgp_defl_path2:dblk2_slow".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition dblk3 (X : deflate_state) (flush : Z) : deflate_state * block_state :=
  if ds_strategy X =? 2 then deflate_huff X flush
  else if ds_strategy X =? 3 then deflate_rle X flush
  else dblk2 X flush.

Lemma dblk3_huff : forall X flush, ds_strategy X = 2 -> dblk3 X flush = deflate_huff X flush.
Proof.
ltac2:(KReplay.run1 (kr_t_Zgp_defl_path3 ()) [] "h01Eh11Xh25flushh31zp;1p;3p;2p;6p10000p4p70R0g001GR1p4p710p8P0p1001ep4p710p8g002Bj14Tg003gj1<Tg004Lj12Tg004jj30Tg005Dj2;Tg005dj23Tg006Aj21Tg007ej18Tg008Jj27Tg009mj26Tg00;Nj25TP1j69Tg00;hj2:Tg00=IR1g00?2R0f1R2#4g00?PR3#<#2R4500P0P4g00@5,;1R1g00AYR5P1f0R6/34f3R4f2R7'1R8P5P1%83#2,3617471647n0100000020000n0100000020000;08X301172R0,51%47P6E91:72=010eW0W2W1o"). Qed.

Lemma dblk3_rle : forall X flush, ds_strategy X = 3 -> dblk3 X flush = deflate_rle X flush.
Proof.
ltac2:(KReplay.run1 (kr_t_Zgp_defl_path3 ()) [] "h01Eh11Xh25flushh31zp;1p;3p;2p;6g002Bj14Tg007ej1<Tg004Lj12Tg004jj30Tg005Dj2;Tg003gj1:Tg005dj21Tg006Aj26Tg008Jj23Tg009mj27Tg00;Nj25Tg001Gj68Tg00;hj29Tg00=IR0g00?2R1f1R2#4g00?PR3#<#2R4501P1P4g00@5,;0R0g00AYR5P0f0R6%:3#2'1f3R3f2R7'6P5P011641337R41737n0100000020000n0100000020000;04X311372R1,50%47P6E81972=001eW0W2W1o"). Qed.

Lemma dblk3_other : forall X flush, ds_strategy X <> 2 -> ds_strategy X <> 3 -> dblk3 X flush = dblk2 X flush.
Proof.
ltac2:(KReplay.run1 (kr_t_Zgp_defl_path3 ()) [] "h01Hh14__x1h27__arithh34__ffh48__varmaph55__with61bh71xh81yh92N2h:2N3h;1Xh<5flushp;1p;2p;3p;4p;6p;7p;8g002Bj13Tg003gj1\Tg004Lj1<Tg00B9j15Tg007ej1TTg005dj22Tg00BRj2GTg00C3j1FTg00CRj2=Tg00D;j1CTg00DYj2BTg00E:j3[Tg00Ecj3VTg00FLj2UTg00G8j1STg00GXj3RTg00H8j1OTg00HXj2MTg00I6j1LTg00ITj1KTg00J?j2HTg00Jbj2;Tg00KEj49Tg00L0j1ITg00LRj2JTg00;Nj28Tg00M4j2ETg004jj31Tg00M`j3DTg00N?j4NTg00O1j4>Tg005Dj2PTg006Aj2QTg008Jj2?Tg009mj27Tg00OMj6ATg00;hj2ZTg00Oij7YTg00PMj6WTg00Q1j8XTg00?2R0f1R1f0R231p=0g00AYR3g00QUR4712p=6P1g00R5R5g00RTR6P6g00S4R7P2g00STFYp=:P1P5P6P6P7P2EWp=@f3R8P5P6P6P7f2R5P1P2GXp=4g00=IR9%31g00?PR:#\#<R;'0#5%35%T:#<R<'0#5P3%38/2;R=P4g00T41212#61051#5R>[1012#51251#6[R?1285#6\>1G12P2n2001000000120000000X80X70R>P?^80^70R?P2f4R@#3RAP;g00TORBg00U;RC#F,=0%C:,B01=0C5[05V0g00UZ'U%SB3RRC%OBRB1M01RD%L0RE%K0RFP01H0:R:g00VFRG1;0<C9,:F,@FRH%I6R6PFP0P:PG1;0;C9,:F,@FRGP6PGC4C41JF7R7P2P5g00VmR:,831E25=13:dg00WM=D01CNR:b3b4b5X10102<g00WkRI[RJ101;PI[R1105;PI[[[^10P2f5RK#3RLP5P8O3b2O3b0C>A134=P3P4g00@5,P9R9P3P9P21QK@P3P912L<R=1?K@17K@RMn0100000020000n0100000020000;1MX63P312A<RNP4P>P?P2PLP<PCPBPDPEPFPHP6PFPGP6PHC4C4P7P:b3b4b5X10105<PI[\1\J^10P2f6RJ#3P8P@O3b2O3b0C>A134NP3P4P3P9P21?JK17JKRJn0100000020000=19JX63189MP=P2EAb012A;P2EAb01Z851785519eW:W9X<0W;o"). Qed.

Lemma dblk3_fast : forall X flush, ds_strategy X <> 2 -> ds_strategy X <> 3 -> 1 <= ds_level X <= 3 -> dblk3 X flush = deflate_fast X flush.
Proof.
ltac2:(KReplay.run1 (kr_t_Zgp_defl_path3 ()) [] "h01Eh12N2h22N3h31Xh45flushh51pp;1p;3p;2p;4p;6g002Bj13Tg003gj1?Tg004Lj11Tg004jj30Tg00B9j14Tg007ej1;Tg00XHj1:Tg00Yjj22Tg00T4j26Tg005Dj27Tg009mj25Tg00ZFj28Tg00[jj39Tg00;hj2>Tg00]Pj4=Tg001Gj6<Tg00=IR0g00?2R1f1R2#3g00?PR3#?#1501#4f2R4#3%;3#1R5501#4%13f3R3#:R1'21215'6g00@5,70R0f4R1/53f0R5f5/81500X50A91351>13P1P3P4P2C=E<W0W2W1W4W3o"). Qed.

Lemma dblk3_slow : forall X flush, ds_strategy X <> 2 -> ds_strategy X <> 3 -> 4 <= ds_level X -> dblk3 X flush = deflate_slow X flush.
Proof.
ltac2:(KReplay.run1 (kr_t_Zgp_defl_path3 ()) [] "h01Eh12N2h22N3h31Xh45flushh51pp;1p;3p;2p;4p;6g002Bj14Tg003gj13Tg004Lj10Tg004jj31Tg00B9j12Tg007ej1<Tg00XHj1;Tg00Yjj28Tg005Dj27Tg009mj26Tg00_7j25Tg00`[j39Tg00;hj2:Tg00]Pj4>Tg001Gj6=Tg00=IR0g00?2R1f1R2#4g00?PR3#3R4#0511#2f2R5#4%<3#0511#2%34#0f3R4#;'8g00@5,70R0f4R1/64f0R3f5/51510X50A91431:14P1P4P5P2C>E=W0W2W1W4W3o"). Qed.

Section PathDefs3.
  Variables (inp : list Z) (flush : Z) (R : deflate_state * Z).
  Variables (ws hs lb : Z).
  Local Notation ole := (ole R).
  Local Notation fin_path := (fin_path flush R lb).

  Definition blocks_pathg3_w2 (X : deflate_state) : Prop :=
    ole X /\ 0 <= cs_avail_in (ds_strm X) < 2^31 /\ 0 <= ds_lookahead X < 2^31 /\ 0 <= ds_status X < 1000
    /\ (blk_cond X flush = true ->
        let X1 := fst (dblk3 X flush) in
        1 <= ds_level X <= 9 /\ 0 <= ds_strategy X <= 4 /\ din_tieg inp X
        /\ ds_w_size X = ws /\ ds_hash_size X = hs /\ ds_lit_bufsize X = lb /\ ds_wrap X <> 2
        /\ 0 <= cs_avail_out (ds_strm X) < 2^31
        /\ (ds_strategy X = 2 -> huff_safe X flush /\ hbs_ok (lz_fuel X) X flush /\ huff_fe X flush)
        /\ (ds_strategy X = 3 -> rle_safe X flush /\ rbs_ok (lz_fuel X) X flush /\ rle_fe X flush)
        /\ (ds_strategy X <> 2 -> ds_strategy X <> 3 -> 1 <= ds_level X <= 3 -> fast_safe X flush /\ fbs_ok (lz_fuel X) X flush /\ fast_fe X flush)
        /\ (ds_strategy X <> 2 -> ds_strategy X <> 3 -> 4 <= ds_level X -> slow_safe X flush /\ Z_defl_path.sbs_ok (lz_fuel X) X flush /\ slow_fe X flush)
        /\ ole X1 /\ 0 <= cs_avail_out (ds_strm X1) < 2^31
        /\ (snd (dblk3 X flush) = need_more -> cs_avail_out (ds_strm X1) = 0 -> R = (set_last_flush X1 (-1), 0))
        /\ (snd (dblk3 X flush) = need_more -> cs_avail_out (ds_strm X1) <> 0 -> R = (X1, 0))
        /\ (snd (dblk3 X flush) = finish_started -> cs_avail_out (ds_strm X1) = 0 -> R = (set_last_flush (set_status X1 FINISH_STATE) (-1), 0))
        /\ (snd (dblk3 X flush) = finish_started -> cs_avail_out (ds_strm X1) <> 0 -> R = (set_status X1 FINISH_STATE, 0))
        /\ (snd (dblk3 X flush) = finish_done -> fin_path (set_status X1 FINISH_STATE))
        /\ (snd (dblk3 X flush) = block_done ->
            flush = 5 /\ fp_ok X1 /\ ds_lit_bufsize X1 = lb /\ ole (flush_pending X1)
            /\ 0 <= cs_avail_out (ds_strm (flush_pending X1)) < 2^31
            /\ (cs_avail_out (ds_strm (flush_pending X1)) = 0 -> R = (set_last_flush (flush_pending X1) (-1), 0))
            /\ (cs_avail_out (ds_strm (flush_pending X1)) <> 0 -> fin_path (flush_pending X1))))
    /\ (blk_cond X flush = false -> fin_path X).

  Definition blocks_pathg3 (X : deflate_state) : Prop :=
    ole X /\ 0 <= cs_avail_in (ds_strm X) < 2^31 /\ 0 <= ds_lookahead X < 2^31 /\ 0 <= ds_status X < 1000
    /\ (blk_cond X flush = true ->
        let X1 := fst (dblk3 X flush) in
        1 <= ds_level X <= 9 /\ 0 <= ds_strategy X <= 4 /\ din_tieg inp X
        /\ ds_w_size X = ws /\ ds_hash_size X = hs /\ ds_lit_bufsize X = lb /\ ds_wrap X = 1
        /\ 0 <= cs_avail_out (ds_strm X) < 2^31
        /\ (ds_strategy X = 2 -> huff_safe X flush /\ hbs_ok (lz_fuel X) X flush /\ huff_fe X flush)
        /\ (ds_strategy X = 3 -> rle_safe X flush /\ rbs_ok (lz_fuel X) X flush /\ rle_fe X flush)
        /\ (ds_strategy X <> 2 -> ds_strategy X <> 3 -> 1 <= ds_level X <= 3 -> fast_safe X flush /\ fbs_ok (lz_fuel X) X flush /\ fast_fe X flush)
        /\ (ds_strategy X <> 2 -> ds_strategy X <> 3 -> 4 <= ds_level X -> slow_safe X flush /\ Z_defl_path.sbs_ok (lz_fuel X) X flush /\ slow_fe X flush)
        /\ ole X1 /\ 0 <= cs_avail_out (ds_strm X1) < 2^31
        /\ (snd (dblk3 X flush) = need_more -> cs_avail_out (ds_strm X1) = 0 -> R = (set_last_flush X1 (-1), 0))
        /\ (snd (dblk3 X flush) = need_more -> cs_avail_out (ds_strm X1) <> 0 -> R = (X1, 0))
        /\ (snd (dblk3 X flush) = finish_started -> cs_avail_out (ds_strm X1) = 0 -> R = (set_last_flush (set_status X1 FINISH_STATE) (-1), 0))
        /\ (snd (dblk3 X flush) = finish_started -> cs_avail_out (ds_strm X1) <> 0 -> R = (set_status X1 FINISH_STATE, 0))
        /\ (snd (dblk3 X flush) = finish_done -> fin_path (set_status X1 FINISH_STATE))
        /\ (snd (dblk3 X flush) = block_done ->
            flush = 5 /\ fp_ok X1 /\ ds_lit_bufsize X1 = lb /\ ole (flush_pending X1)
            /\ 0 <= cs_avail_out (ds_strm (flush_pending X1)) < 2^31
            /\ (cs_avail_out (ds_strm (flush_pending X1)) = 0 -> R = (set_last_flush (flush_pending X1) (-1), 0))
            /\ (cs_avail_out (ds_strm (flush_pending X1)) <> 0 -> fin_path (flush_pending X1))))
    /\ (blk_cond X flush = false -> fin_path X).

  Definition body_pathg3_w2 (X : deflate_state) : Prop :=
    ole X /\ (ds_status X = 42 \/ ds_status X = 113 \/ ds_status X = 666) /\ 0 <= cs_avail_in (ds_strm X) < 2^31
    /\ (ds_status X = 666 -> cs_avail_in (ds_strm X) <> 0 -> R = (fst (err_return X Z_BUF_ERROR), -5))
    /\ (ds_status X = 666 -> cs_avail_in (ds_strm X) = 0 -> blocks_pathg3_w2 X)
    /\ (ds_status X = 113 -> blocks_pathg3_w2 X)
    /\ (ds_status X = 42 ->
        let X5 := flush_pending (zhdr_st X) in
        ds_wrap X = 1 /\ 9 <= ds_w_bits X <= 15 /\ 1 <= ds_level X <= 9 /\ 0 <= ds_strategy X <= 4 /\ 0 <= ds_strstart X < 2^31
        /\ 0 <= ds_pending X /\ ds_pending X + 6 <= lb * 4 /\ ds_lit_bufsize X = lb /\ 0 <= cs_adler (ds_strm X) < 2^64
        /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ fp_ok (zhdr_st X) /\ ds_status X5 = 113 /\ 0 <= ds_pending X5 < 2^64 /\ ole X5
        /\ (ds_pending X5 <> 0 -> R = (set_last_flush X5 (-1), 0))
        /\ (ds_pending X5 = 0 -> blocks_pathg3_w2 X5)).

  Definition body_pathg3 (X : deflate_state) : Prop :=
    ole X /\ (ds_status X = 42 \/ ds_status X = 113 \/ ds_status X = 666) /\ 0 <= cs_avail_in (ds_strm X) < 2^31
    /\ (ds_status X = 666 -> cs_avail_in (ds_strm X) <> 0 -> R = (fst (err_return X Z_BUF_ERROR), -5))
    /\ (ds_status X = 666 -> cs_avail_in (ds_strm X) = 0 -> blocks_pathg3 X)
    /\ (ds_status X = 113 -> blocks_pathg3 X)
    /\ (ds_status X = 42 ->
        let X5 := flush_pending (zhdr_st X) in
        ds_wrap X = 1 /\ 9 <= ds_w_bits X <= 15 /\ 1 <= ds_level X <= 9 /\ 0 <= ds_strategy X <= 4 /\ 0 <= ds_strstart X < 2^31
        /\ 0 <= ds_pending X /\ ds_pending X + 6 <= lb * 4 /\ ds_lit_bufsize X = lb /\ 0 <= cs_adler (ds_strm X) < 2^64
        /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ fp_ok (zhdr_st X) /\ ds_status X5 = 113 /\ 0 <= ds_pending X5 < 2^64 /\ ole X5
        /\ (ds_pending X5 <> 0 -> R = (set_last_flush X5 (-1), 0))
        /\ (ds_pending X5 = 0 -> blocks_pathg3 X5)).

  Definition defl_pathg3 (d : deflate_state) : Prop :=
    let s1 := set_last_flush d flush in
    ole d /\ (ds_status d = 42 \/ ds_status d = 113 \/ ds_status d = 666) /\ 0 <= cs_avail_in (ds_strm d) < 2^31
    /\ 0 <= cs_next_in (ds_strm d) <= Z.of_nat (length inp)
    /\ (ds_status d = 666 /\ flush <> 4 -> R = (fst (err_return d Z_STREAM_ERROR), -2))
    /\ (~ (ds_status d = 666 /\ flush <> 4) ->
        0 <= cs_avail_out (ds_strm d) < 2^31 /\ - 2 <= ds_last_flush d <= 5 /\ 0 <= ds_pending d <= lb * 4 /\ ds_lit_bufsize d = lb
        /\ (cs_avail_out (ds_strm d) = 0 -> R = (fst (err_return d Z_BUF_ERROR), -5))
        /\ (cs_avail_out (ds_strm d) <> 0 ->
            (ds_pending d <> 0 ->
             let s2 := flush_pending s1 in
             fp_ok s1 /\ 0 <= ds_status s2 < 1000 /\ ole s2
             /\ (cs_avail_out (ds_strm s2) = 0 -> R = (set_last_flush s2 (-1), 0))
             /\ (cs_avail_out (ds_strm s2) <> 0 -> body_pathg3 s2))
            /\ (ds_pending d = 0 ->
                (rank_err d flush -> R = (fst (err_return s1 Z_BUF_ERROR), -5))
                /\ (~ rank_err d flush -> body_pathg3 s1)))).
End PathDefs3.
