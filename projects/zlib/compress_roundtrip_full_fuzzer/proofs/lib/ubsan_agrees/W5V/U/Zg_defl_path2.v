(* W5V (                  , the UBSan bridge): copy of                       md5                                 ; module paths of W5U's Z_drep / Z_irep dependents moved to W5V; in W5V, Z_ZCALLOC / Z_ZCFREE are the stream's allocator words, the harness's rt_zalloc         / rt_zfree         (             , after unit-d's                     ). *)
(* w5u-carry (       ): U/Zg_defl_path2.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe DeflateOverlay RefDeflFast6 RefDeflSlow6 RefDeflSafeS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import Z_defl_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_path.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_defl_path.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zg_fast_fe.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.KReplay.
Ltac2 kr_t_Zg_defl_path2 () := "C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z6ZIface3arrC47Corelib4Init9Datatypes3fstC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<DeflateState8ds_levelI47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z3eqbC56Stdlib6ZArith6BinInt1Z6eqb_eqC47Corelib4Init5Logic6eq_symI47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z:DeflateBlk>deflate_storedK47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3lebC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z:DeflateBlk<deflate_fastC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z:DeflateBlk<deflate_slowK47Corelib4Init5Logic2eq01C47Corelib4Init5Logic6eq_indc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U=Zg_defl_path25dblk2I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<DeflateState=deflate_state00I47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums1Z01I47Corelib4Init5Logic3and00I99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z9DeflateLz;block_state00K47Corelib7Numbers7BinNums8positive03C56Stdlib6ZArith6BinInt1Z2leC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z7eqb_neqK47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula03K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula07C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z6leb_leK46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula08K47Corelib4Init9Datatypes4bool02C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega=RingMicromega3Op201I47Corelib4Init5Logic5False00K47Corelib7Numbers7BinNums8positive02C56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z6leb_gtK46Stdlib9micromega=RingMicromega3Op205".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition dblk2 (X : deflate_state) (flush : Z) : deflate_state * block_state :=
  if ds_level X =? 0 then deflate_stored X flush
  else if ds_level X <=? 3 then deflate_fast X flush
  else deflate_slow X flush.

Lemma dblk2_stored : forall X flush, ds_level X = 0 -> dblk2 X flush = deflate_stored X flush.
Proof.
ltac2:(KReplay.run1 (kr_t_Zg_defl_path2 ()) [] "h01Hh11mh21nh31Eh41Xh51bh65flushp;1p;3p;2p;4p;6p10000p4p70p1001Ep4p710p8g001bj12Tg003Bj30Tg003\j21Tg0049j2?Tg004Yj4;Tg0055j2:Tg005Uj23Tg0079j16Tg007^j17Tg008<j25Tg008Yj28Tg00:;j29Tg00;]j2>Tg00<7j6=Tg00<Sj2<Tg00>5R0f0R1g00>UR230p=4g00?5R3g00@\R4f1R5#2g00A:R6504P0f2R7#2/16R8P2g00AX1151#4A0475R9[A04511175#4[R:f3R;/17#4\91?51P1n2001000000120000000X14X24P:^14^24P1%2;R4P6P5O3b0C;A0028P0P2g00B3,:3R3P0P3P1f4R2/3;R8P0P3%22g00CU#6#7'5182;192;n0100000020000n0100000020000;08X5013;7R;,>3A03;;e1146P1E=b01<751375503eW3W6W4o"). Qed.

Lemma dblk2_fast : forall X flush, 1 <= ds_level X <= 3 -> dblk2 X flush = deflate_fast X flush.
Proof.
ltac2:(KReplay.run1 (kr_t_Zg_defl_path2 ()) [] "h01Hh14__p1h24__x1h37__arithh44__ffh58__varmaph65__with71bh81mh91nh:1xh;1yh<1Eh=1Xh>5flushp;1p;2p;3p;4p;6p;7p;8g007^j1CTg001bj12Tg00D:j21Tg0079j1GTg00AXR0j2;Tg003\j23Tg003Bj30Tg00DVj1=Tg00Doj2HTg00EPj1FTg00F0j1ETg00FPj2DTg00Fnj1YTg00GLj1VTg00H7j2:Tg00HZj2UTg00I=j49Tg00Ihj6RTg00JLj1QTg00Jnj6OTg00KRj2NTg00;]j2>Tg00L4j2KTg00L`j3ITg00M?j4JTg004Yj4?Tg0055j2LTg005Uj2MTg008<j24Tg008Yj26Tg00:;j2<Tg00N1j2PTg00<7j6BTg00<Sj2STg00NQj7TTg00O5j7XTg00OYj8WTg00>5R1f0R2g00P=R330p=8f1R4g00P]R5g00Q<R6P6g00Q\R7P2g00R<FTp=7f2R8P5P6P6P7P4P2FXp=Af3R9P5P6P6P7P8P4P2GWp=@g00>UR:9012p=5g00?5R;g00@\R<g00CUR=#CR>%24R?'1%G=#CR@,1?';P1%28g00A:R?'3RAP3P01342#8A0<84#=RB[A0<42#=1384#8[RC1398#8\B1H42P2n2001000000120000000X;<X:<PC^;<^:<P2%29RCP?p-0RBg00R\RD#FRE%EDRD1D<4RF%Y<RG%V<RHP<1:<>g00SHRI1U<=R=C9,7HPHP5P6P6P7P9ERRJ5AH%Q6RKPHP5P6P6P7P<P=g00So1:<?C9,7HEOC@1NH7R7P2P81>1:1K28#5dAI<?4CJR6b4b5b6X2<W111>2/;4A0<4?g00TV[[^2<^1BP2f4R5#2RL/1@PLP8O3b3O3b0C?A013AP1P3g00B3,L;R;P1P;P21M59P1P;14L@R31659RA1<59n0100000020000n0100000020000;0AX71P114C@RMP:P01442#51184R0[11421484#5[RN1498#5\01P42P2n2001000000120000000X8<X9<PN^8<^9<P2PLP@PEPDPFPGPHP<P=PI1:<@C9,7HRI9AHJPKPIC@P7P6b4b5b6X2<X1B112@,;4114@[^2<^1BP2f5RB#2R<,1>P<P9O3b3O3b0C?A01:MP1P:P1P;P216B5R:1<B5n0100000020000=0;:X711>;AA0;AAeP3P2EBb013C?P2EBb01S84168450;eW<W>W=o"). Qed.

Lemma dblk2_slow : forall X flush, 4 <= ds_level X -> dblk2 X flush = deflate_slow X flush.
Proof.
ltac2:(KReplay.run1 (kr_t_Zg_defl_path2 ()) [] "h01Hh14__x1h21xh31yh47__arithh54__ffh68__varmaph75__with81bh91Eh:1Xh;5flushp;1p;2p;3p;4p;6p;7p;8g00U3j1BTg007^j1ATg001bj12Tg00D:j2:Tg003\j24Tg003Bj30Tg00DVj1<Tg00Doj2KTg00EPj1FTg00F0j1ETg00FPj2DTg00Fnj1CTg00GLj1VTg00H7j29Tg00HZj2UTg00I=j48Tg00JLj1TTg00Jnj6PTg00KRj2OTg00;]j2=Tg00L4j2MTg00L`j3LTg00M?j4JTg004Yj4;Tg0055j2GTg005Uj2HTg0079j1ITg008<j23Tg008Yj2@Tg00:;j25Tg00UXj26Tg00V4j2NTg00<7j6?Tg00<Sj2QTg00NQj7RTg00OYj8STg00>5R0f0R1g00P=R230p=1f1R3g00P]R4g00Q<R5P5g00Q\R6P1g00R<FRp=7f3R7P4P5P5P6f2R8P3P1GSp=>g00?5R9g00@\R:g00CUR;#B#B#AR<%23':P0%28g00A:R='4R>P2g00AXR?1431#1A0:83#<R@[A0:31#<1483#1[RA1478#1\@1K31P1n2001000000120000000X3:X2:PA^3:^2:P1%27RAP=g00R\R@#FRB%E@R@1D:3RC%C:RD%V:REP:19:<g00SH1U:;RFC8,7ERG%T5RHPEP4P5P5P6P:PFg00So19:=C8,7EEPC>1OE6R6P1P8g00>UR5,=01M18=005dAL:=3CJR5b5b6b7X1:1:<1R<A0:3=g00TV[[^1:P1f4R4#2RIP8O2b4O3b0C;A002>P0P2g00B3,G9R9P0P9P11H47P0P9%I;#AR;,3IR>1@471547RJn0100000020000n0100000020000;0JX80P013A;RKP2P?1331#11638R?[16131383#1[RL1378#1\?1N31P1n2001000000120000000X3:X2:PL^3:^2:P1PIP;PBP@PCPDPEPGPHP:19:;g00VTPFC8,7EC>P6P5b5b6b7X1:16;3\<^1:P1f5R:#2P7O2b4O3b0C;A002KP0P2P0P9P11@:415:4R:n0100000020000=09:X801=9JA09JJeP>P1E?b014A=P1E?b01Q831583509eW9W;W:o"). Qed.

Section PathDefs2.
  Variables (inp : list Z) (flush : Z) (R : deflate_state * Z).

  Definition blocks_pathg2 (X : deflate_state) : Prop :=
    ole R X /\ 0 <= cs_avail_in (ds_strm X) < 2^31 /\ 0 <= ds_lookahead X < 2^31 /\ 0 <= ds_status X < 1000
    /\ (blk_cond X flush = true ->
        let X1 := fst (dblk2 X flush) in
        0 <= ds_level X <= 9 /\ 0 <= ds_strategy X <= 1 /\ din_tieg inp X
        /\ ds_w_size X = 32768 /\ ds_hash_size X = 32768 /\ ds_lit_bufsize X = 16384 /\ ds_wrap X = 1  (* 1.4 (zl14-cmp): was <> 2; the blocks need wrap <> 0 and a range (FLUSH_BLOCK's finish test) *)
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
    /\ 0 <= cs_next_in (ds_strm d) <= Z.of_nat (length inp)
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
