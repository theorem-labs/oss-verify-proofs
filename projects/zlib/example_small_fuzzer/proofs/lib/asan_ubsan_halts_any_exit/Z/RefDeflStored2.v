(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DSLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZSLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import FillWinMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import TreeMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import BitsModel2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import TreesTab.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import TreesRod.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import FlushBlockModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import Trees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefBitsLib.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefTreesApi.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflBlkApi.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflFast1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflFastM.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflStored1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflStored4.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefDeflStored2 () := "C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_bi_validC56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1Z02I47Corelib4Init5Logic3and00K47Corelib7Numbers7BinNums8positive01C56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z3divK47Corelib4Init5Logic2eq01C56Stdlib6ZArith6BinInt1Z7div_modI47Corelib4Init5Logic2eq00C47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extK47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list01K47Corelib4Init9Datatypes4list02I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega7Formula01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr05C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic3and01C56Stdlib6ZArith6BinInt1Z6shiftrK46Stdlib9micromega6VarMap1t01C56Stdlib6ZArith6BinInt1Z?shiftr_div_pow2C47Corelib4Init5Logic8eq_ind_rc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z>RefDeflStored26sb_hdrK46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula08I47Corelib7Numbers7BinNums1Z00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op203I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=deflate_state00K47Corelib7Numbers7BinNums1Z01K47Corelib7Numbers7BinNums8positive03I46Stdlib9micromega:ZMicromega;ZArithProof00K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega=RingMicromega3Op201I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I47Corelib4Init5Logic5False00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_strstartC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_block_startC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib7Numbers7BinNums1N02K46Stdlib9micromega7EnvRing5PExpr07C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface6wrap32C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface:wrap32_modc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z>RefDeflStored27sb_leftI47Corelib4Init5Logic4True00c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z>RefDeflStored2=sb_left_rangeC56Stdlib6ZArith6BinInt1Z8ltb_specC56Stdlib6ZArith6BinInt1Z3ltbI47Corelib4Init9Datatypes8BoolSpec00K46Stdlib9micromega5Tauto8GFormula03C56Stdlib6ZArith6BinInt1Z9mod_smallc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z>RefDeflStored27sb_len1C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7ds_strmC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;cs_avail_inc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z>RefDeflStored2:sb_len1_eqc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z>RefDeflStored26sb_lenK46Stdlib9micromega7EnvRing5PExpr04C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState<cs_avail_outC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:ds_pendingC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<RefDeflFastM6fp_len".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section Walk.
Variable S : Z.
Variable p : ds_ptrs.
Variable zp : zs_ptrs.
Variable ds : deflate_state.
Variable flush : Z.
Variable sp : Z.
Local Notation W := (p_window p).
Local Notation PV := (p_prev p).
Local Notation HD := (p_head p).
Local Notation PB := (p_pending_buf p).
Local Notation strm := (p_strm p).
Local Notation INP := (zp_in zp).
Local Notation OUTB := (zp_out zp).
Local Notation ws := (ds_w_size ds).
Local Notation hs := (ds_hash_size ds).
Local Notation lbs := (ds_lit_bufsize ds).
Local Notation PBL := (ds_lit_bufsize ds * 4).
Local Notation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Notation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Notation AV0 := (cs_avail_out (ds_strm ds)).
Local Notation SP := (sp - 128).

Local Ltac nf := cbn [dfF].

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P19 := fresh "P19" in let P20 := fresh "P20" in
  let P21 := fresh "P21" in let P23 := fresh "P23" in let Hmb := fresh "Hmb" in
  pose proof HRG as (Hmb & P8 & P2 & P19 & P20 & P21 & P23).
Local Ltac open_tregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P23 := fresh "P23" in pose proof HRG as (P8 & P2 & P23).

Ltac mod_norm :=
  rewrite ?wrap8_mod', ?wrap16_mod', ?wrap32_mod; unfold pb, wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite mm16_8 | rewrite mm32_16 | rewrite mm32_8 | rewrite mm16_16 | rewrite mm8_8 | rewrite addm16 | rewrite addm8 ].

Ltac mod_leaf := first [ reflexivity | lia | progress f_equal; mod_leaf ].

Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_norm; mod_leaf ].

Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

Ltac st_leaf extra := first [ reflexivity | lia | progress extra; st_leaf extra | rewrite (szwrap_small 32) by lia; st_leaf extra | progress f_equal; st_leaf extra ].
Ltac st_peel extra :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel extra | st_leaf extra]
  end.
Ltac st_close extra := cbn [set_tree_fc tree_fc]; dsred; st_peel extra.

Definition sb_hdr (X : deflate_state) : Z := Z.shiftr (ds_bi_valid X + 42) 3.
Definition sb_left (X : deflate_state) : Z := wrap32 (ds_strstart X - ds_block_start X).
Definition sb_len1 (X : deflate_state) : Z :=
  if sb_left X + cs_avail_in (ds_strm X) <? 65535 then wrap32 (sb_left X + cs_avail_in (ds_strm X)) else 65535.
Definition sb_len (X : deflate_state) : Z :=
  let have := cs_avail_out (ds_strm X) - sb_hdr X in
  if have <? sb_len1 X then have else sb_len1 X.

Lemma sb_hdr_eq : forall X, 0 <= ds_bi_valid X <= 16 -> sb_hdr X = (ds_bi_valid X + 42) / 2 ^ 3 /\ 5 <= (ds_bi_valid X + 42) / 2 ^ 3 <= 7.
Proof.
ltac2:(KReplay.run1 (kr_t_RefDeflStored2 ()) ["Walk"] "h07__arithh14__ffh28__varmaph35__with44__x1h54__x2h64__x3h71Hh82H0h92H1h:2H2h;2H3h<2H4h=1Xh>1qh?1rh@1zp;1p;2p;3p;4p;6p;7p;8g0000j14Tg001Vj20Tg0022j17Tg002Wj15Tg0035j21Tg003Pj1CTg0045j22Tg004Rj2XTg004oj29Tg005Lj2JTg005fj2MTg006Gj3BTg006aj1nTg007:j2LTg007Wj2ATg0087j2aTg008^j2?Tg009:j2\Tg009aj2[Tg00:Gj2YTg00:mj1@Tg00;Lj2:Tg00<5j1WTg00<Sj2VTg00=4j3UTg00=]j2TTg00>Fj3STg00>oj2ITg00?[j1RTg00@;j3GTg00@[j1NTg00A;j2HTg00AYj4OTg00B7j1PTg00BUj1QTg00C@j2FTg00Ccj4=Tg00DNj1mTg00E0j2ETg00ESj6lTg00F7j3KTg00FZj3kTg00G=j2`Tg00G_j2_Tg00HKj3^Tg00Hjj4]Tg00I\j4bTg00J7j2cTg00JWj1dTg00K5j3eTg00K^j6fTg00L<j1ZTg00M_j3gTg00NHj7hTg00Nlj7iTg00OPj8jTg00P4R0f1R1f0R23Bp=6Ag012p=<1F02p=;P1g00PRR3g00Q1R4P4g00QQR5P2g00R1Fhp=3P0P1g00RQP2C=p=8f2R6P3P4P4P5P1P2Fip=Df3R7P3P4P4P5P6P1P2Gjp=>g00S8g00TbR8%42R9'0g00U@R:#7R;#7#7R<#7#5R=,09'1P0%41%C;R9#7#C#7#5R>'2R?%5;%C:R@#5RA'XRB'9RC%46/2>RD/9BRB,62%59R9/0B%C@#5RE,0B'1'1X@0%5<R<,9?RB/6B109B10BE'11J0B1M?<AB0<8RB#n19D<,L<1AD<'2,6D[1aD<1?8<RD%47/2>RF/A<RG,081?G<'1[1\F<1?<8f4RF#4/2>RG/A<RH,?<10H8'1[1[G<f5#4/2>RG/9<=B08\B1YG<f6RG#4/2>RH/A</6H\B19H<P0f7RH#4/2>/A<P0g00UeRIg00VQRJ#@RK#@RL#@RM#@RN#@,:0%W:,V01:0MRM5U01:0K1T0<1:0J5S0RJ'<'<'<g00W0RK'I1:0N1:0L/<J,<M'</IK%RIRK5GI3G%NIRIP01H06P11H07CO%P0RM%Q0RJPJP01F08RLg00W\RN%;<ROC=,3J%m4RP1E0@R@,8L,3JP0P@PNPOC=,3J5DJC>PPPJPJPJP3P4P4P5P0POg00XCR4PLC=,3JElPPP01E0;R;%;>5K0P41E0:R:9k0O=K0@C=,3JC>PPPJ18L;,3J%;=,8;,3J5DJPP%;9/8:,3J%;E,8:,3J5DJC>C>C>1`J5R5P2P6g00XjR:g00YJRP'J1_26=B:PdA^081C]RPb1b2b3X40X50X601087R:1?7<'1\Dg00Yj\B127>1L<6/2F'6[107=,1:1097107E'1[[[^40^50^60P2P1f9#4P6PGPHf8O6b0b?b>b<b;b:b9b8Cb1c?APKPI%d0PM%;A,8L,3JP5PPb1b2b3108AP2b09e?AEf%Z1/6C109C10CE'1'1eW7W=o"). Qed.

Lemma sb_left_range : forall X, 0 <= sb_left X < 2 ^ 32.
Proof.
ltac2:(KReplay.run1 (kr_t_RefDeflStored2 ()) ["Walk"] "h02Hah11Xh27__arithh34__ffh46__sat0h56__sat1h68__varmaph75__with81zp;1p;2p;3p;4p;7p;6g00ZGj1PTg00[mj1OTg00]Vj2=Tg0022j10Tg002Wj15Tg004Rj2FTg007Wj2>Tg001Vj21Tg008^j22Tg0035j24Tg00^3j26Tg00^[j38Tg00?[j19Tg00@[j1NTg00JWj1MTg00B7j1KTg00BUj1ETg00C@j23Tg00_?j1BTg00_]j3?Tg00Ccj4@Tg00NHj7ATg00G=j2<Tg005Lj2CTg00G_j2DTg006Gj3;Tg00HKj3GTg00Hjj4HTg0087j3:Tg00`@j1ITg00a[j1JTg00K^j67Tg00c:j1LTg00S8g00P4R0f0R1#P%O1'=R2g00U@#0R3#5R4%03#0#0#0R3#5R5'FR6'>g00TbR7/111216'4X801645127411751276R8[[1174R9g00d^R:f1R;9845UW01176\:^09g00UeR9#9%N9%M0%K0%E0R9g00PRg00Q1R:P:g00QQR:P01307g00W\1304%B35?0C@g00R1FA1<9:P1f2R:g00XjR9g00YJR3'C1D1:=;93dAG07;CHb3b6b7P8P1b2b4b59:26%I2%J2E7%L1R1,171216'4eW1o"). Qed.

Lemma sb_len1_eq : forall X, 0 <= cs_avail_in (ds_strm X) ->
  sb_len1 X = (if sb_left X + cs_avail_in (ds_strm X) <? 65535 then sb_left X + cs_avail_in (ds_strm X) else 65535)
  /\ 0 <= sb_len1 X <= 65535 /\ sb_len1 X <= sb_left X + cs_avail_in (ds_strm X).
Proof.
ltac2:(KReplay.run1 (kr_t_RefDeflStored2 ()) ["Walk"] "p'0h04__x1h14__x2h24__p1h37__arithh44__ffh56__sat1h66__sat2h78__varmaph85__with92H0h:2Hah;1Hh<3Haih=1Xh>1bi001bh?2b0h@1zp;1p;2p;3p;4p;6p;7p;8g00e:j1VTg00c:j15Tg0022j1>Tg002Wj1CTg004Rj2ZTg008^j22Tg0035j23Tg0045j24Tg003Pj1BTg00fdj2JTg001Vj2;Tg00gFj2ITg00gcR0j3hTg00`@j1^Tg006Gj3<Tg007Wj2YTg00^3j2XTg00^[j3WTg00:mj1FTg00;Lj2ATg00M_j3ETg00>oj2UTg00?[j1TTg00@;j3RTg00@[j1QTg00A;j2PTg00JWj1OTg00AYj4MTg00B7j1LTg00BUj1NTg00E0j2DTg00F7j3KTg00C@j2@Tg00Ccj4=Tg00DNj1STg00hGj6kTg00G=j2jTg005Lj2iTg00G_j2gTg00HKj3dTg00Hjj4bTg00_?j1]Tg00_]j3_Tg00hkj3`Tg00K^j6GTg00a[j1\Tg00iNj1aTg00k2j1[Tg00lTj1cTg00NHj7HTg00Nlj7eTg00OPj8fTf0R1#[#cp=7g00TbR2/;1p=0%B1#Bp=9f2R3f1R4/;1'3p=1P4g00PRR5g00Q1R6P6g00QQR7P1g00R1R8FHp=?P3P5P6P6P7g00P4R9P4g00RQP1C=P8FHp=8P3P5P6P6P7P4P1Fep=6f3R8P5P6P6P7P3P4P1Gfp=:g00S8%71#0%V4%54R:#0g00U@R;#>R<#CR=%><#>#>#>R>#CR?'ZR@,2:'3%53%73'4R:%B;#9#9#9#9#9#9#9#CRA'J12:A1;A:1I:ARB3h%58%78'4/IAg00XjRCP0f4R0#5%70'4RD/2A1;ADPCP9P4f6RD#5%7D'4RD#^REPAn0100000020000RFPCP9P4PDPAn01000000200005<9%0F?1FA?1FD'3P4f5RF#5%7F'4RF/2AP91YD@RGf7RH#5%7H'4RI9<91%01?11A?11I'3X@9RIP9PDPI1X=?RI122=%0?122@[[RJ%0=RKg00d^RLAW=?4UW:R?%0@\L^:KRKp-0RLg00UeRMg00VQRN#FRO#F,A91A9O1A9N5E95E9g00W0'U%TMRN3RRO%QMRMP91P93P4%O9CMRP%L9RQ%N9RRP91D9;R;1D9<R<5K9RSg00W\RT1@9ARUC=,?RRV%S6RWPR1@92RX=8R;PRP5P6P6P7P0Ek56RR6PWPRA8RX<R<PWP9PSg00XCR5PSC=,?RA8RXSR;A8RSU56RA8RSS56R56RC:C:C:1jR7R7P1P3g00YJRY,iC1g13=<CYdAd924CbR2b4b7b8X09X19W21414RY/2ARZ%04/38R[%08R\1480R0=<90%00R]?10A?100'3[[[^09^19^2LP1f9R^#5R_/2@%7^R^P_P8PHf8O6RHb3b5b6PGPIPJP?PKPOPMPPPQPRPVPWPRP6PWPRP<PWP9PSPT1@9=%]>5_9C=,?R96R;C:C:C:P7P2b4b7b8X09X19X2L120@,3]\\\[\Z^09^19^2LPHb3b5b69`D@EGPE%\DEGW9P1O11;AFPIPJP?PKPNPMPPPQPRA8RUSRSPWP9PUP5PUC=,?RA8RXUA8RUU56R=6RS56RC:P7P2b4b7b8X09X191;AYA<9AA%0A?1AA144371A'3[^09^19P1P^P_P8O3b3b5b6W9P1O1n200210000000021100011000b?b>%a3R3PCP9PBP:PAn01000000200005<9%03?13A?13:'3eb;W<W=o"). Qed.

Lemma sb_len_range : forall X, 0 <= cs_avail_in (ds_strm X) -> sb_hdr X <= cs_avail_out (ds_strm X) ->
  0 <= sb_len X <= 65535 /\ sb_len X <= cs_avail_out (ds_strm X) - sb_hdr X /\ sb_len X <= sb_len1 X.
Proof.
ltac2:(KReplay.run1 (kr_t_RefDeflStored2 ()) ["Walk"] "p'0h04__x1h14__x2h24__x3h31Hh47__arithh54__ffh64__p1h78__varmaph85__with92H1h:3Haih;2Hhh<1Xh=2_Hh>3_H0h?1ah@1bi001bhA2b0p;1p;2p;3p;4p;6p;7p;8g00k2j17Tg00lTj19Tg00L<j15Tg001Vj20Tg00n:j2\Tg00iNj11Tg00c:j1<Tg0045j2=Tg003Pj1HTg002Wj1PTg00gFj2@Tg006Gj3BTg0035R0j2?Tg00oaj1GTg00]Vj22Tg00fdj2[Tg008^j2ATg00gcR1j3ZTg00:mj1ETg00;Lj2DTg00M_j3KTg00>oj2YTg00?[j1XTg00@;j3WTg00@[j1VTg00A;j2JTg00AYj4TTg00B7j1STg00BUj1RTg00E0j2CTg0022j1QTg011Dj3ITg00Ccj4LTg00DNj1fTg00hGj6eTg00C@j2OTg00G=j2dTg005Lj2cTg00G_j2bTg00HKj3_Tg00Hjj4^Tg011gj1`Tg00NHj7NTg00Nlj7]Tg00OPj8aTg00TbR2f0R3'0p=M%73#`p=6%H3#Hp=8f3R4,02f2R5f1R6'0'?/?3p=41063,?5p=:1026/?3p=FP6g00PRR7g00Q1R8P8g00QQR9P3g00R1R:FNp=UP5P7P8P8P9g00P4R;P6g00RQP3CLP:FNp=3P5P7P8P8P9P6P3F]p=;P4P7P8P8P9P5P6P3Gap=>g00S8%73#9#M%56%66'01\56%15R:g00XjR<P;%<5%75#9'=R=g00U@R>#HR?#8#8#8#8#8#8#8#PR@'@P=P@n01000000200005B;P:P:P@10:=C4'?P0%14R=P<P;%<4%74#9'=R:/@@P:P@n01000000200005B;P=P=P@10=:C4f4R:#GR=P=P@%6:%5:'2,0=%1:7:=C4P3f5R=#1P<P;%<=%7=#9'=RA/@@PAP@n01000000200005B;f6RA#1RBPBP@%<A%7A#9'=,0BC4P0f7R0#1RB10B@'F%<0%70#9'=,0Bf8RB#GR0P0P@%6B%5B'2,00%1B7:0C4P3f9#1R0100@'Ff:R0#1%<0%70#9'='0f;R0#6%50'2RB%10RC'[1ABC10CB1@BC3Zf<RD#6%5D'2%1D'@P<P1f=R1#6%51'2RD%11R1'A101DP<P;P6f?R1#6%51'2RD%11R1n0100000020000REPEP@10ED?:E1C4P6f>RE#6%5E'2R1%1ERD'Ap-0RFg00UeRGg00VQRH#E#ERI#E,D;1D;I1D;H5K;5K;g00W0'Y%XGRH3W%VGRGP;1J;5P61J;4CTRI%S;RJ%R;RKP;1C;>RL%Q>,C;R>5I;RMg00W\1C;?R?CL,UK%f8RNPKPKP7P8P8P9P=Ee1O;@R893K?5;KPNPKA3K>LPN1O;2R7=3KMA3KM85;KA3KMMA3KM?5;K5;KC>C>C>1dK9R9P3P5g00YJRM,c<1b35=B<MdA_;26C^R2b5b7b8X0;X1;X2;W61236/A5A::4@1045124:R:P:P@10::?::=C4[[[^0;^1;^2;^6FP3f@RF#1R=#MP=%5FR4%6FRFP6PAPEO7b4W3P3O110D1PHPGPIPJPKAI;>?93KLR?PNPKA3K7LA3KL85;KR8PNA3KLL9;K?9;K8C>C>P9P2b5b7b8X0;X1;X2;1265,03106@,F6P5P5P@105:?:55C4[[^0;^1;^2;P3P4PFP=P6PAO5b4W3P3O1n200210000000021100011000bAb@%G0R0P0P@100B?:0CC4eW>W9P6P3O2n2001000000121000000W3W=P6P3O2n2001000000121000000b?W;W:W<o"). Qed.

Definition sb_brk (X : deflate_state) (flush mb : Z) : bool :=
  (sb_len X <? mb)
  && (((sb_len X =? 0) && negb (flush =? Z_FINISH)) || (flush =? Z_NO_FLUSH)
      || negb (sb_len X =? wrap32 (sb_left X + cs_avail_in (ds_strm X)))).

Definition sb_patch (X : deflate_state) (len : Z) : deflate_state :=
  let pb := ds_pending_buf X in
  let p := ds_pending X in
  let pb := arr_set pb (p - 4) (wrap8 len) in
  let pb := arr_set pb (p - 3) (wrap8 (Z.shiftr len 8)) in
  let pb := arr_set pb (p - 2) (wrap8 (Z.lnot len)) in
  let pb := arr_set pb (p - 1) (wrap8 (Z.shiftr (wrap32 (Z.lnot len)) 8)) in
  set_pending_buf X pb.

Lemma fp_len_eq : forall X, 0 <= ds_pending X < 2 ^ 31 -> 0 <= cs_avail_out (ds_strm X) ->
  fp_len X = (if cs_avail_out (ds_strm X) <? ds_pending X then cs_avail_out (ds_strm X) else ds_pending X)
  /\ 0 <= fp_len X <= ds_pending X /\ fp_len X <= cs_avail_out (ds_strm X).
Proof.
ltac2:(KReplay.run1 (kr_t_RefDeflStored2 ()) ["Walk"] "p'0h04__x1h12Hah24__x2h37__arithh44__ffh56__sat0h66__sat1h78__varmaph85__with91Hh:4__p1h;2Hph<1Xh=6__sat2h>6__sat3h?1bi001bh@2b0hA1zp;1p;2p;3p;4p;6p;7p;8g013Nj15Tg0022j19Tg002Wj1>Tg003Pj1<Tg004Rj2GTg008^j23Tg0035j20Tg00k2j17Tg011gj16Tg007Wj2MTg00gFj2@Tg006Gj3;Tg001Vj21Tg00fdj2`Tg00gcR0j3]Tg00^3j2ETg00^[j3FTg00?[j1XTg00@[j1WTg00A;j2DTg00JWj1VTg00AYj4STg00B7j1RTg00BUj1QTg00E0j2CTg00DNj1NTg00C@j2BTg00Ccj4ATg00G=j2LTg005Lj2OTg00G_j2PTg00HKj3KTg00Hjj4TTg00hGj6UTg00_?j1JTg00_]j3ITg00hkj3aTg00K^j6HTg00`@j1_Tg00a[j1^Tg0153j1\Tg00NHj7ZTg00Nlj7[Tg00OPj8YTg00TbR1f0R2'1p=2g00P4R3f1R4g00W\P2CAp=?P4g00PRR5g00Q1R6P6g00QQR7P2g00R1FZp=8P3P4g00RQP2CAp==f2R8P5P6P6P7P4P2F[p=4f3R9P5P6P6P7P8P4P2GYp=:g00S8%52R:#2g00U@R;#9R<#>R=%<;#<#<#<R>#>R?'GR@,3:'0%74#6#2P3%58R:%9<#9#9#9RA#>RB,G=RC'MRDg00XjREP3%79#6RF/@2PFP2n0100000020000RGPEP3%59RH,@FRIPFPHn01000000200005;3%2G11GH'011GF'0'0XA3RGP3P:PG%78#6RG/`:13G:11:G1@G:RF3]PIPEP0f4R0#7#6RI%50RH'311HIPEP3P4f6RH#7#6RI%5HRJn0100000020000RK=;3K%2K11KJ'011KI'0'0P4f5RK#7#6RI%5KRK'31E=?RJ131=RL%2?131@[[RM%2=RNg00d^ROAF=?4UW1R?%2@\O^1NRPg00UeRQ#XRR%WQRQP31D38P4%V3CSRS%R3RT%Q3RU1C3;R;1C3<R<'?,8U%N6RVPU1B31/=;,8URWPVP3P;g00XCP;CA,8URX1=;<,8UR<94UW1=;;,8URY54U54UC:C:1LU7RZP2P8g00YJR[,OE1P28=;E[dAK314CTR[b4b7b8X03X231324%24R\A;388R]%28R^1189R_'01188R`'0'0[[^03^23P2f9Ra#5Rb%7a#6RaP9f7RcO4b3b5b6W9P2O111KIPJPMP?PPp-0RKPRPQPSPTPUP<PVPUPUP5P6P6P7P0EU94UWPVA4UWY=4U<94UXC:C:PZP[b4b7b8X03X23W:112410\910^`/0_,0][[^03^23^:KP213b@PaPbP9f8O5b3b5b6W9P2O1n200210000000021100011000b@b?PD1E=B%2B131C[\LAF=B4VOX1N%2C\O^1NPJPMP?PPPRPQ1D34PTPU1B3=R=%J>5I3,?;,8U94UWPV%JA9I3=,?;,8U94UWC:PZP[b4b7b8X03%22132@'0134C,0\[^03P2%5cPHO2b3b5b6b=b>9a:CEH%_:%^:EH%\8R8PEP3PFPGP:n01000000200005;3%28118:'0118G'0'0eW1W;W<o"). Qed.

Definition lc_len (left len : Z) : Z := if len <? left then len else left.

Definition st_rbfin (X : deflate_state) (l : list Z) (len : Z) : deflate_state :=
  let st := ds_strm X in
  let st1 := cset_next_in st (cs_next_in st + len) in
  let st2 := cset_total_in st1 (wrap64 (cs_total_in st + len)) in
  let st3 := cset_avail_out (cs_emit st2 l) (cs_avail_out st - len) in
  let st4 := cset_total_out st3 (wrap64 (cs_total_out st + len)) in
  set_strm X st4.

End Walk.
