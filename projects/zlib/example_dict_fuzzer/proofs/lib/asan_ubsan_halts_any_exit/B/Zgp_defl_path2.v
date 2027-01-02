(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe DeflateOverlay RefDeflFast6 RefDeflSlow6 RefDeflSafeS RefDeflSafeI2 BoundFw BoundSlow.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_defl_model.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Z_defl_path Zg_fast_fe.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Zgp_defl_path2 () := "C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface3arrC47Corelib4Init5Logic8eq_ind_rC47Corelib4Init9Datatypes3fstK47Corelib7Numbers7BinNums1Z02C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8ds_levelC56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums8positive01I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z3lebC56Stdlib6ZArith6BinInt1Z6leb_leK47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula05K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula08C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC47Corelib4Init5Logic6eq_symI47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z:DeflateBlk<deflate_fastC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z:DeflateBlk<deflate_slowC47Corelib4Init5Logic6eq_indc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B>Zgp_defl_path25dblk2I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=deflate_state00I47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums8positive03I46Stdlib9micromega:ZMicromega;ZArithProof00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01K47Corelib7Numbers7BinNums1Z01I99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z9DeflateLz;block_state00K47Corelib7Numbers7BinNums8positive02C56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z6leb_gtK47Corelib4Init9Datatypes4bool02K46Stdlib9micromega=RingMicromega3Op205C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7ds_strmC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:cs_out_revC47Corelib4Init9Datatypes6lengthI47Corelib4Init5Peano2le00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;cs_total_inC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:cs_next_inC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface6wrap64C56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC46Stdlib9micromega;ZifyClasses;rew_iff_revK47Corelib4Init5Logic3and01c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B>Zgp_defl_path23oleC46Stdlib9micromega;ZifyClasses5mkrelI47Corelib4Init9Datatypes3nat00C56Stdlib6ZArith4Znat5Nat2Z6inj_leI99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState5cstrm00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z=RefDeflSafeI25OUTLEC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z7BoundFw3fwTC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z=RefDeflSafeI29OUTLE_lenC46Stdlib9micromega;ZifyClasses7rew_iffK47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list02K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z9DeflateLz=flush_pendingC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_statusC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7ds_wrapC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_strategyC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z9BoundSlow@CF_flush_pendingC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z7BoundFw9CF_fieldsC47Corelib4Init5Logic5proj2C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7MSG_ERRC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8cset_msgC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8set_strmC56Stdlib5Arith8PeanoNat3Nat7le_reflC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z7Deflate:err_returnK47Corelib4Init9Datatypes4prod01".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition din_tieg (inp : list Z) (d : deflate_state) : Prop :=
  cs_input (ds_strm d) = arr_of_list inp /\ Forall (fun b => 0 <= b < 256) inp.

Definition dblk2 (X : deflate_state) (flush : Z) : deflate_state * block_state :=
  if ds_level X <=? 3 then deflate_fast X flush else deflate_slow X flush.

Lemma dblk2_fast : forall X flush, 1 <= ds_level X <= 3 -> dblk2 X flush = deflate_fast X flush.
Proof.
ltac2:(KReplay.run1 (kr_t_Zgp_defl_path2 ()) [] "h01Hh14__p1h24__x1h31mh41nh51Eh61Xh77__arithh84__ffh98__varmaph:5__with;1bh<5flushp;1p;2p;6p;4p;7p;8p;3p10000p4p70R0p1001Gp4p710p8P0p1001ep4p710p8g002Bj17Tg002`j13Tg004Bj20Tg004^j1<Tg005CR0j28Tg005^j22Tg006;j2@Tg006[j1>Tg007;j1=Tg007[j2;Tg0089j1:Tg008Wj19Tg009Bj6PTg009fj2OTg00:Ij2NTg00:lj4JTg00;Wj7ITg00<;j7GTg00<_j1CTg00=Aj8BTg00=ej2ATg00>Gj26Tg00>aj2?Tg00?Mj3DTg00?lj4ETg00@^j4FTg00A:j31Tg00ATj2HTg00B4j25Tg00CXj2KTg00E<j6LTg00EXj2MTg00G9R1f0R2g00GYR331p=4g00H9R4g00IbR5g00J@R6#7R7f1R8#3R9'0%<6#7R:,09'8P1f2R9#3/2:R;P3P01282#41098R0[10821298#4[R<f3R=/29#4\01@82P2n2001000000120000000X35X45P<^35^45P2%3=R<P:p-0R0g00JeR>#>%=>1;58%:5%95R>g00KQR?g00L0R@P@g00LPRAP>P?P@P@PAP>P?P@P@PAP=EPP>P?P@P@PAP51O56g00M01N5:CJg00MWFIR6FG%C@P6GB1A>AP2P916131?29#4dg00N7=D58CEb8b9b:X25W1102:,88108:[^25^10P2f4R0#3R5,07P5P9O3b7O3b0CFA113;P1P3g00NU,H4R4P1P4P2150=R31K0=n0100000020000;13X;115=9R=,64A14==e12<:P2ELb01M981598514eW5W<W6o"). Qed.

Lemma dblk2_slow : forall X flush, 4 <= ds_level X -> dblk2 X flush = deflate_slow X flush.
Proof.
ltac2:(KReplay.run1 (kr_t_Zgp_defl_path2 ()) [] "h01Hh14__x1h21xh31yh41Eh51Xh67__arithh74__ffh88__varmaph95__with:1bh;5flushp;1p;2p;4p;8p;3p;6p;7g00P9j19Tg002Bj1<Tg002`j12Tg004Bj2;Tg004^j1PTg005^j21Tg00P^j25Tg00Q:j2BTg006[j1ATg007;j1@Tg007[j2>Tg0089j1=Tg008Wj1OTg00:Ij27Tg009fj2NTg00:lj4:Tg00<_j1LTg00=Aj8JTg00=ej2ITg00>Gj28Tg00>aj2DTg00A:j30Tg00?Mj3CTg00?lj4ETg00@^j4FTg00ATj2GTg00B4j2HTg00CXj24Tg00E<j6KTg00EXj2?Tg00;Wj7MTg00G9R0f0R1g00QZR230p=3f1R3g00KQR4g00L0R5P5g00LPR6P1g00MWFMp=6g00H9R7g00IbR8g00J@R9#9#9#<R:%23';P0f2R;#2%P9#<R<'1R=P2g005C1131#3153;R>[151311;3#3[R?f3R@/1;#3\>1B31P1n2001000000120000000X38X28P?^38^28P1%2@R?P<g00JeR>#A%@>1>83%=8%O8R>P4P5P5P6P8178:g00M01N89R9C:,6>%L5P8178<g00R:P9C:,6>GJ1I>6P1P;g00GYR>,801D1;=00>dg00N7=C83CEb7b8b9X181;:115<3[^18P1f4R8#2P;O2b6O3b0CFA002=P0P2g00NU,G7R7P0P7P11H8@148@R8n0100000020000;08X:014@;R@,87A07@@e11?<P1EKb01?;314;3507eW4W;W5o"). Qed.

Definition blk_cond (X : deflate_state) (flush : Z) : bool :=
  negb (Z.eqb (cs_avail_in (ds_strm X)) 0) || negb (Z.eqb (ds_lookahead X) 0)
  || (negb (Z.eqb flush Z_NO_FLUSH) && negb (Z.eqb (ds_status X) FINISH_STATE)).

Section PathDefs2.
  Variables (inp : list Z) (flush : Z) (R : deflate_state * Z).

  Variables (ws hs lb : Z).

  Definition ole (X : deflate_state) : Prop :=
    (length (cs_out_rev (ds_strm X)) <= length (cs_out_rev (ds_strm (fst R))))%nat /\ fwT (fst R) = fwT X.

  Definition fin_path (X : deflate_state) : Prop :=
    ole X /\ - 2 <= ds_wrap X <= 2 /\ ds_wrap X <> 2
    /\ (flush <> 4 -> R = (X, 0))
    /\ (flush = 4 -> ds_wrap X <= 0 -> R = (X, 1))
    /\ (flush = 4 -> 0 < ds_wrap X ->
        let s2 := flush_pending (put_adler X) in
        0 <= ds_pending X /\ ds_pending X + 4 <= lb * 4 /\ 0 <= cs_adler (ds_strm X) < 2^64 /\ ds_lit_bufsize X = lb
        /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ fp_ok (put_adler X)
        /\ ds_wrap s2 = ds_wrap X /\ 0 <= ds_pending s2 < 2^64 /\ ole s2
        /\ (ds_pending s2 = 0 -> R = (set_wrap s2 (- ds_wrap s2), 1))
        /\ (ds_pending s2 <> 0 -> R = (set_wrap s2 (- ds_wrap s2), 0))).

  Definition blocks_pathg2 (X : deflate_state) : Prop :=
    ole X /\ 0 <= cs_avail_in (ds_strm X) < 2^31 /\ 0 <= ds_lookahead X < 2^31 /\ 0 <= ds_status X < 1000
    /\ (blk_cond X flush = true ->
        let X1 := fst (dblk2 X flush) in
        1 <= ds_level X <= 9 /\ 0 <= ds_strategy X <= 1 /\ din_tieg inp X
        /\ ds_w_size X = ws /\ ds_hash_size X = hs /\ ds_lit_bufsize X = lb /\ ds_wrap X <> 2
        /\ 0 <= cs_avail_out (ds_strm X) < 2^31
        /\ (1 <= ds_level X <= 3 -> fast_safe X flush /\ fbs_ok (lz_fuel X) X flush /\ fast_fe X flush)
        /\ (4 <= ds_level X -> slow_safe X flush /\ sbs_ok (lz_fuel X) X flush /\ slow_fe X flush)
        /\ ole X1 /\ 0 <= cs_avail_out (ds_strm X1) < 2^31
        /\ (snd (dblk2 X flush) = need_more -> cs_avail_out (ds_strm X1) = 0 -> R = (set_last_flush X1 (-1), 0))
        /\ (snd (dblk2 X flush) = need_more -> cs_avail_out (ds_strm X1) <> 0 -> R = (X1, 0))
        /\ (snd (dblk2 X flush) = finish_started -> cs_avail_out (ds_strm X1) = 0 -> R = (set_last_flush (set_status X1 FINISH_STATE) (-1), 0))
        /\ (snd (dblk2 X flush) = finish_started -> cs_avail_out (ds_strm X1) <> 0 -> R = (set_status X1 FINISH_STATE, 0))
        /\ (snd (dblk2 X flush) = finish_done -> fin_path (set_status X1 FINISH_STATE))
        /\ (snd (dblk2 X flush) = block_done ->
            flush = 5 /\ fp_ok X1 /\ ds_lit_bufsize X1 = lb /\ ole (flush_pending X1)
            /\ 0 <= cs_avail_out (ds_strm (flush_pending X1)) < 2^31
            /\ (cs_avail_out (ds_strm (flush_pending X1)) = 0 -> R = (set_last_flush (flush_pending X1) (-1), 0))
            /\ (cs_avail_out (ds_strm (flush_pending X1)) <> 0 -> fin_path (flush_pending X1))))
    /\ (blk_cond X flush = false -> fin_path X).

  Definition body_pathg2 (X : deflate_state) : Prop :=
    ole X /\ (ds_status X = 42 \/ ds_status X = 113 \/ ds_status X = 666) /\ 0 <= cs_avail_in (ds_strm X) < 2^31
    /\ (ds_status X = 666 -> cs_avail_in (ds_strm X) <> 0 -> R = (fst (err_return X Z_BUF_ERROR), -5))
    /\ (ds_status X = 666 -> cs_avail_in (ds_strm X) = 0 -> blocks_pathg2 X)
    /\ (ds_status X = 113 -> blocks_pathg2 X)
    /\ (ds_status X = 42 ->
        let X5 := flush_pending (zhdr_st X) in
        ds_wrap X = 1 /\ 9 <= ds_w_bits X <= 15 /\ 1 <= ds_level X <= 9 /\ 0 <= ds_strategy X <= 1 /\ 0 <= ds_strstart X < 2^31
        /\ 0 <= ds_pending X /\ ds_pending X + 6 <= lb * 4 /\ ds_lit_bufsize X = lb /\ 0 <= cs_adler (ds_strm X) < 2^64
        /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ fp_ok (zhdr_st X) /\ ds_status X5 = 113 /\ 0 <= ds_pending X5 < 2^64 /\ ole X5
        /\ (ds_pending X5 <> 0 -> R = (set_last_flush X5 (-1), 0))
        /\ (ds_pending X5 = 0 -> blocks_pathg2 X5)).

  Definition defl_pathg2 (d : deflate_state) : Prop :=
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
             /\ (cs_avail_out (ds_strm s2) <> 0 -> body_pathg2 s2))
            /\ (ds_pending d = 0 ->
                (rank_err d flush -> R = (fst (err_return s1 Z_BUF_ERROR), -5))
                /\ (~ rank_err d flush -> body_pathg2 s1)))).
End PathDefs2.

Lemma ole_strm : forall (R : deflate_state * Z) X, ds_strm (fst R) = ds_strm X -> ole R X.
Proof.
ltac2:(KReplay.run1 (kr_t_Zgp_defl_path2 ()) [] "h04__x1h11Eh21Rh31Xh47__arithh54__ffh68__varmaph75__with81ch94cstrp;2p;3p;1p;4p;7p;6p;<g00ATj2QTg001ej3<Tg00Raj10Tg00A:j32Tg00TBj13Tg00Ufj21Tg00VFR0j2;Tg00V`j15Tg00XEj14Tg00Yij26Tg00ZFj17Tg005Cj2=Tg00[`R1j1:Tg004BR2j29Tg00>Gj28Tg00\@j1OTg006[j1NTg007;j1LTg007[j2ITg0089j1HTg008Wj1ETg009fj2CTg00:lj4BTg00;Wj7DTg00=ej2ATg00>aj2FTg00?Mj3GTg00?lj4@Tg00\ej4JTg00]Pj4KTg001Gj6?Tg00]kj2>Tg00_Jl<MTg00_og00IbR3P0P1P2g00`Nf5f4f3R2f2R1f1R0f0R4M<Mp=Pg00H9R5/Q3g00a0R6A<530#0%0432P6%00R7%01R8#3,13%34,13';%54%44'6#7%58%48'6#7523'=X86%37,13R6/;6R8%57%47'6#7R7=237P8%:6R8/98P6P81838R9P6P8P9EP%O6g00N7R6/98g00JeR8#N%L81I30%H3%E3R8g00KQg00L0R9P9g00LPR9P3g00J@,C3R:g00M0P:CBg00MWFD1A89P4P1g00G9R9g00GYR8'81F41=298dAG360C@b5b6b7X031944^03P4%02#3,13#:O1b4b9CJ1837CKA<531#0P4E?1>10eW1X35W2o"). Qed.

Lemma ole_step : forall (R : deflate_state * Z) X Y, OUTLE X Y -> fwT Y = fwT X -> ole R Y -> ole R X.
Proof.
ltac2:(KReplay.run1 (kr_t_Zgp_defl_path2 ()) [] "h01Hh12H0h24__x1h34__x2h44__x3h51Eh62H1h72H2h81Oh91Rh:1Xh;1Yh<7__arithh=4__ffh>8__varmaph?5__with@4cstrhA5cstr0hB5cstr1hC1zp;2p;1p;3p;4p;6p;<p;7p;8g00ATj2`Tg00bQj2_Tg00d1j11Tg00A:j36Tg00]kj2BTg00VFR0j25Tg00eIj3KTg00[`R1j12Tg004BR2j23Tg00>Gj27Tg00fmj4DTg00\@j1=Tg00gTj1CTg00h3j2;Tg00h\j3ATg00iEj2UTg006[j1RTg00j1j3QTg007;j1NTg00jQj1MTg007[j2LTg00joj4@Tg0089j1JTg008Wj1ITg004^j1HTg00P9j1?Tg009fj29Tg00<_j1GTg00=ej2FTg00>aj2OTg00?Mj3PTg00?lj4ETg00\ej4STg001Gj6TTg00]Pj4^Tg00Raj1]Tg00TBj1\Tg00Ufj2WTg001ej3XTg00_Jl<YTg00:lj4VTg00;Wj7ZTg00=Aj8[Tg00IbR3f0R4#]#\'Wp=0g00H9R5?X34p=4g00_oP3P0P1P2g00`Nf5R2f4R1f3R0f2R6f1R7P4M<Yp=8P3P7g00M0P4CVp=:P7g00KQR8g00L0R9P9g00LPR:P4g00MWFZp=<P0P8P9P9P:P6P7P4G[p=>1`531_74%17%165631B16g005C%00%42R8#0'5%18%10563f6R8/B2P4%02f7R;#4#0'5f8R<#4#1%18563AK<;8%0<R=%0;'5f9R;#0R>f:R?#4R@#0RA'5RB%1@R@%1;563PB%2>RB%2AR;'3P>PB173BRCPAP;173;E815>=%2=R;,3BRAP>PBPCP=P;173;E8P4CDPAf;#4#0RA,5>%2AR;,3BR=P>PBPCPAP;173;E8P0CDP=%0?R=#=g00N7R;%2='3f<#0R=#=%2=,3;f>R=#4#0RA#=%2A,3;g00JeRAg00kMRC#CRB#C,;31;3B1;3C5A35A3g00kl'U%RA3Q%NAP3P3%M3RAP61L30C@P7PAC@%J3%I3RAg00J@RC#H#?,93RB%?C,93R>':,<A%G9R9PA193CRC/:B,<AP91:C>,<AC>C>1FA:P4P6g00G9RAg00GYR:'71O46=6A:dAP3;7CEb=b>b?X23X33X43136713701360[[^23^33^43P4%0=#2f@#4#0#2f?#0#2P1P2O5b<bBbAb@b1b1CSP3%1<%1?9634XC3P8P@P7ETC^b0W7W6P7P4O2n2001000000121000000W0W5W8X;5X:5W9o"). Qed.

Lemma fwT_flush_pending : forall s, fwT (flush_pending s) = fwT s.
Proof.
ltac2:(KReplay.run1 (kr_t_Zgp_defl_path2 ()) [] "h01sp;1p;3p;2g00lXj1:Tg00n<j17Tg00A:j30Tg00d1j13Tg00o_j16Tg005Cj22Tg011@j15Tg002`j14Tg012ej19Tg014Lj38Tg015jj31Tg00H9g00IbR0f0R1#:R2#7%7130R3%32%31500R4%62%61500R51234R4%52%51500R31254R4%42%415001234%91981231313131W0o"). Qed.
Lemma fwT_put_adler : forall s, fwT (put_adler s) = fwT s.
Proof.
ltac2:(KReplay.run1 (kr_t_Zgp_defl_path2 ()) [] "h01sp;1p;2g00d1j11Tg00>Gj20Tg00H9g00Ibf0#1'0W0o"). Qed.
Lemma ole_err : forall s e rc, ole (fst (err_return s e), rc) s.
Proof.
ltac2:(KReplay.run1 (kr_t_Zgp_defl_path2 ()) [] "h01eh12rch21sp;1p;2p;3p;4g00Raj17Tg00TBj18Tg00Ufj20Tg016Ej1<Tg017`j2ETg019Bj2@Tg00VFj2:Tg00V`j14Tg00XEj15Tg00Yij26Tg00ZFj11Tg00A:j39Tg01:dj1;Tg00>Gj2DTg00]Pj4CTg005Cj2?Tg01;Hj2>Tg00]kj2=Tg01<gj4ATg001ej3BTg00H9R0g00IbR1f1R2f0R3CAp=3AB013p=2f2R4#7R5#8,01R6%<2,E5,@4R7#7R8#8,01R9':%48%58'6#1%45%55'6#1R5591%;91D15CC1372#2/33#2#7R7#8,01,:6%47%57'6#1=915'?e1>42#2/33/=4eX11X01X20o"). Qed.
