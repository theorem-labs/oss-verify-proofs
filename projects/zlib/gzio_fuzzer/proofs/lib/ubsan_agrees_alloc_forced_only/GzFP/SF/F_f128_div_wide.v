(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_element/proofs/lib/U/F_f128_div_wide.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 1 of its 46 lines of code is new or changed and 1 line of the source is left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzFP.Lib Require Import SFModelF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzFP.SF Require Import F_sf_helpers F_sf_helpers2 F_f128_mul_core1 F_sf_helpers3.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_f128_div_wide () := KReplay.lz_vm "##UVI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>t!sB<3pow!s}@2!sD=8positive!sKI3C!ul78eq_ind_r!tq=sub!t-G1!vt82eq!vs>3b2z!sC=ltb!sC<4land!sa=ad!sC>eq!s~?xor!u@29Datatypes4bool!uF>6modulo!sF<8eqb_spec!t0<7reflect00!wu86eq_symK!toA2!to=ltb_ge!sF<7div_mod!tK83no!{0>mul!sC=div!sC<=mod_pos_bou!xB>!sM$neg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL4!tA3>pow!th$nonneg!{G84True!y%>:pow!sf&!w|=list02I4!sj&9micr!u$$:ZM!s1';!t#%Proof00K!sRM3!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!t5K4!sO67EnvRing3Pol01!#69?3!vBN2!sRN1!x6B1I!sFA!x&76VarMap1t!u+8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!wbC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!y<8!t|34K!t|L1!yb>5PExpr!zVF3Op205!spE7!zV>N!|,>!v8%!yv=6option!xt8!v:35!uDI3!uDE!t<G3!sJF7!t`I!wpF!u'F!wlF4!{#<8B!u&&!sH6!~t-CZ!sT$Checker_soundK!#8r62eq!#3<>bool01!t:A=!t:0!sR6!~F&4f!}15!tS%5False!#?>=i!#<k=8land_0_lC35stdpp7tactics<f_equal_help!te+4Bool!s'$>eq_true_iff_eq!#?>8iff!s?,7Classes9MorphismsMtrans_co_!tt$v_impl_m!sE&!s`5?Relation!s6&>iff_Tran!#F$$!t9??eq_proper_proxy!#B#@lt!sr?N!u,%sym_co!u-W?Equivalence_PER!sXF!w+%!s\+!}$D!#<X%5!sOK7!~FF9C:9OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only4GzFP2SF=F_sf!yv$ers2;!zH$ones_l!|{83and!#<r=:comparison00K!sLG2!sLH3!t[8!#DL$1!{]89!}G$_i!#3;3!t/91!vuo3Lib7SFModel!~:%W64!t/tZBridge<zb_lxor_eqb0!t3~!t3%ones".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac flia ::= flia_fast.
Local Ltac unfold_sf_in H ::= unfold_sf_in_recast H.
Local Ltac blia ::= blia_fast.
Local Ltac step ::= step_fast.
Local Ltac zsimp ::= zsimp_fast.


Definition saved_dc (bSigHiI : Z) (bLo s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) (j : list byte) : list cell :=
  [C8 (Z_to_bv 64 bSigHiI); C8 bLo; CB 8 j; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Ltac sf_vocab ::=
  cbv beta delta [add64 sub64 mul64 shl64 not64 ltu64 eqz64 nez64 zext32 sext32 srliw mulhu
         is_neg64 sra63 lt_s64 lo64 hi64 wrap64
         ONES64 M32 SIGN64 MASK48 MASKLO ABS_HI INF_HI QUIET_HI QNAN_HI IMPLICIT_HI IMPL3_HI SPEC_K HALF60 DQUIET
         C_HW X_ADJ EXPK EXPK2];
  rewrite ?b2z_Zb2z.
Ltac folded_check :=
  lazymatch goal with
  | |- (let x := ?b in _) = _ => fail 0 "fold_model_lets stuck at a let with body" b
  | |- _ => idtac
  end.

Lemma carry_gcc : forall r0c r1, 0 <= r0c < 2^64 -> 0 <= r1 < 2^64 ->
  Z.b2z (Z.land (r0c + r1) 18446744073709551615 <? r0c)
  = Z.land (Z.land (Z.b2z (Z.lxor r1 (Z.lxor r0c 18446744073709551615) =? 0) - 1) 18446744073709551615) (Z.b2z (Z.lxor r0c 18446744073709551615 <? r1)).
Proof.
  ltac2:(KReplay.run1z (kr_t_F_f128_div_wide ()) [] "##y=p%1p%2p%3p'2g0000S10Q10g000NS11g000iS12g001ES13f1O!s2$cS14f1g002?g002\S15g003:S16g003_S17O1O1S18Q15Q16!s%4!sE&9O1!s$%S1:O1S1;O2S1<O2O2S1=Q1=g004DS1>!ta%4bS1?Q!t9$5?S1@Q!s%~!s%~!s%$7!up'!s$~!s$@S1Af3O2S1B!v{%5dS1C!s1%6>S1Dg006[S1Eg0078S1Fg007VS1Gf4!s]%HQ1AO2f4O2O1S1IQ1F!s%$?Q!sa$83S1Jg008PS1Kf3f0O2Q13O2O1!y#$7O1O2!sg$Q1DQ1Ef0f!sC$O2O3i201zpB0120Q1>g008nS1LQ1Jf2Q1BO2S1MQ1LQ!t{$Q!tG1f0!t-:!sE$Af4O2S1N!t9%S1O!t<%11b!t<$1Q!y~'9NS1PQ1Gf3f!zH$QQ1<O2!t=$!tC%!u%&!ur$!tN/Q1Jf3Q1NO2S1R!tY6!t@$!uQ+!sq$P!s`'M!sV/S1S!tB7!sU$H!s@$!tK+f0!s~0g009n!vH&g00:PS1T!si%!s;%3Q1MO2Q1R!vb$!sA'4!v?&5O2S1UO3!tC4Gf7f6O2S1V!tL$S1Wf7O2S1XO1S1Y!uw$!u@&f1!uo1<!wJ2!s]$Z!ss%[O1S1\O2O3f1!tX&5!sM&6O2O3S1]!vF'3!v%7Gf8!sv%^!td&_f8O2S1`O1f0!v0'S1ag00;3!ug$Xg00;OS1b!so$0Q1!tF%LQ1Ef1!zd%bO3Q12f1!xj%cpB1000Q12f0f!uG$!sU'2!s5%bO3!sI%S1dQ1c!sF,!yS$!sF-g00;o!t3%f0n20010!s#$12!s-%0i221y!u&$2i231x!s1$3!tw'dpB1122!s+$3f0Q1_f8g00<OS1eQ!uw&g00=0S1f!vG'<Q13O3S1gO1S1h!s<'Gf9!vE%iQ1Gg00=IS1jQ1<g00=fS1kQ1i!st$O2!w'$!s3%S1l!y{%!uA&>CS1m!sC'Q14!wh$!sN$n!vs$2!s7$!wj$:f9O2S1o!sF&p!sV&p!t3&!sy,jS1qQ!sN&!sI$!u6$2S1r!sy$!s7%!sy$;f:O2S1s!sy&tO2!t@$t!#3j$!sy,?QS1uQ!sN&Q1g!uy'kQ1Gf<f;O2S1v!sk&w!vK$!sa+@7S1xQ!sD&!sa-!tN$=f!sY$y!sa&zQ1y!sa'!t'$!s?%!sV,>f=!{r+!t'$]Q18Q!#;5${!v\'8!u<&3!s?$Q1n!sw%!yt'|!sC'!x&$}g00AES1~g00Aa!st%f1!{Z$!ya$42Ha!yW$4S20Q1}Q1~!sf'<!v?'!yb$4S21p-0p-0!z$'!#>?%BES22g00BeS23g00CQS24g00D=S25!sI%DfS26!s1%EOS27Q!s%'g00EnS28O1O1S29O1S2:O1S2;O2S2<Q!sf'FMS2=!s1%G!sn&GW!#5Y&2>Q!t'$Q2:O2S2?O3!s6'9O2S2@O3O3Q24!ss%Q!s|'Q2@!sM'7Q!tO$2S2AO3O3g00H5S2B!sN'A!sN'8O2S2C!sG%aS2DO2O2!|Z$IMS2EQ23O1!sC$ImS2F!s5$g00JMS2G!se$G!u/%JkS2HQ10f4O2f2g00KIQ10O1O4f1Q!s@%3O2O4S2Ig00KgS2J!sF$g00LES2Kg00LiS2L!s;'MTS2Mg00N3S2NQ2Ng00NSS2OQ2KQ!sL&Q2MQ!sB$Q2Og00O3S2P!sB;WS2Q!tw%PBS2R!xT$3O2S2Sg00PeS2Tg00QL!uH$!sD%8!uz$QoQ1:O1O3S2UO4g00RMS2VO7S2Wg00RmS2XQ2N!u$$SOS2Y!tN7Q!te9Q!t`$Q!tP$T3S2Zg00TZS2[!tM$6!xv+\O4Q2VO7g00U=S2]!sr7f6O6O7O8Q!t]&!vD:!v[=UaS2^!u3VUg00VES2_Q2S!tv&O6S2`!tW,!se>g00VlS2a!sp$!um%7O2S2b!s4'@!u{+cO3Q2_Q!sR$g00WO!tL%!sO'9O2O3S2dQ2\O3!tV'!v+E!uQ@cQ2_g00X2S2e!y--AO2S2fQ2b!t7+!t5D!y+XQ2ZQ2c!t1&S2gQ!xh:7O6!tQ/!s{@b!s{$!yg'O8!s$%g00XU!s],OO2S2hg00Y7f0!~%$YiS2iQ1Lg00ZCS2j!#>E&g00Zcf0f2O2Q2jO3dg00[!w`$13f1O3O4S2ki254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128i294__x2!s4$9i2:4__x!#@g$:i2;4__x4!s4$;i2<4__p!s^%<i2=4__p!s^%=!#8-4Q!#==,f2O2f5!#8c&Q1gg00[nS2l!#9p%2m!#>x+2f4O2Q1GQ1jQ1<f5O2S2nf3!#>Y+!#E#12O2O3!t8,!sV$of!#;0$f4!tD,!s+8128!s+$9!s+$:!s+$;!s+$<!s+$=f0Q14fA!#>o&f!#:{$f4fAf3fBf8f9f;f?O:i2>7__arith!w'$>i2?6__sat6!s6$?i2@!s6%7!s6$@i2A1r!s1$Ai2B1q!s1$Bi2C2H5!s2$Ci2D2H4!s2$Di2E2H3!s2$Ei2F2H2!s2$Fi2G1H!s1$GO!sE%GO4!#DO&bQ1XO3g00\KS2p!s9'!#LF'!#L:%3!#FD%1Q2i!yn%O2Q1`f0O!u0%GQ1FQ13Q1\O2g00\gQ1\O1O6!sm'!#Hi/Q2j!#Hj5\O2O3ei2H1E!t9$H!tH%fQ1]O!#M&%Q1\Q1ag00]I!tq$!#HR$DQ1XQ1[!th$LQ1!w~&Q1D!tY$]f!sE%g00^HS2q!un'X!|8$Q14Q!#Jb$!sS$^ap-0Q2qg00_[!sP'`!sP,!#IN$2rf0!#H-'!yw&!s>$sf7!}8&S2tQ2tg00`L!sx$tO2O9i2I5lemm!#AG$Ig00a8S2u!tO&Q!tj,[!t@,Zf6!tj&aX!tj+bS!s1+cEO3Q2rQ2tQ14Q!tP%f0O7!t1%Q2u!si&Q1eQ!#MK%Q!#HQ+^!|Q+Q1k!#I4&O2Q1_!|X/m!s@'!}d/Q1l!{S$Q1l!#Gg/Q1q!#H]+!#GW-p!#E,%p!#GC/Q1u!#H9+!#G>-!#GR&!#G2'Q1x!#Gh5P!#GA+v!sP,w!sB$z!s+${Q1|Q20Q21!#4#/22Q2!#C>-!#C2'7Q2;O1S2vO1S2wO2S2x!sJ1vO2S2yQ!#CT$Q!#CO&g00d7!s-&`!t2$!#\_7!s%~!s%d:O1!s$~!s$=2Q2CO3S2z!w-'=!s+$>Q2xO3S2{!s='?!w:$S2|!w?%D!zi$!x63yQ2|!w]-Q!s|,!xP/w!tG'!sA%{Q2yO3!s}0!#H?&O3Q!#H<%Q2IQ!#GS%!#C]PQ2W!#>V+!#?j\b!#@u'!#?BBTQ2U!#?B&7S2}!#EfZQ!#DnI!#D=$Q2\Q!#DN/Q2d!#B}-!tTF!#FxVc!t>$!#DH$fQ2\O3S2~!#G%'!#DBZg!tDE!w+0Q!#KF+eI!u<V!w|%\!xQI~!sS$!#Ej&!#Do+Q2hQ2k!#Cg$!#C[$!#CR$!#CJ$!#CB$!#C:$!#C2$Q1!#Bh1=!#6?%!#BI-3!#BI&2n!#A}$!#B?2BO3Q!#C'&Q11Q2oQ14f5!#9B&2qQ14!#BB$Q14Q1U!#:p$!#BNRf0f4f@fAf3f8f9f:f>O8!#A{$!#Aq$!#Ag$!#Ab$!#A]$!#AW$!#AQ$!#AK$!#AE$!#A8%!uB$O8Q1FQ1A!#@G&emQ1\Q1[Q1L!s%$!#;3'Df0!#@:$4!#AJ'!uU$f0g00gVS30Q1Cg00h1S31g00hWS32g00i=S33O3S34!vB-CQ31Q32Q32O3S35Q34f0Q34Q2p!s?'1Q31p-0f0Q2lQ1~Q2li2J1cn0112J0003!#`9&K1e!x:$Kg00icS36Q33f0O6Q2lg00j?Q2lf0O2S3!#E$$Fi2L3He!#Dw$L!s`$GQ2i!tE%O2S38O4!ul/Q2j!um,!#C>%!un$eQ3!u?&g00j^S39Q!u^%:!u^,35Q3:f0Q3:!uP'9!uP/!uM$Q2l!uK3!uF%Q!uA/Q!u5'!u-0!t{41b!t{-1b!t{,!t1$100020101!sk$1O2!#Eu:!s`%!#Eu9M2N!#Ev$Mf0O1i2N1nn11212112A01021112K1112N!t6%!zQ%!t/$SQ1A!y}$kDS3;Q1S!#GI$FQ1Q!#k`$3;Q1Q!s;%JQ1K!#j^%Q13!s\$le!s7&O6Q1Kf3!st'nJf3!#@v2!#:^%!#:Z+HQ1!#g_$!#:aB}!#61+}!#3YB!v[$!#Mk&0!wA$f0!#Ds'=!~0/f0f6f4O!#KY$>i2O!#LW$!s6%Oi2P!s6%!#Kf$PO2O6i2Q2H!#PV$Qi2R2H!y0%Ri2S2r!s>%Si2T3r0c!s3$To").
Qed.

Ltac carry_fix r0c r1 nr0c ltc eqx neMask :=
  match goal with |- context [Z_to_bv 64 (Z.b2z (Z.land (r0c + r1) 18446744073709551615 <? r0c))] =>
    replace (Z_to_bv 64 (Z.b2z (Z.land (r0c + r1) 18446744073709551615 <? r0c))) with (Z_to_bv 64 (Z.land neMask ltc))
      by (f_equal; subst neMask eqx ltc nr0c; symmetry; apply carry_gcc; assumption)
  end.



