(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_printf_core_common.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 44 of its 58 lines of code are new or changed and 1746 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
(* gzio c3: the binary128 value pop_arg leaves in printf_core's arg union, read back as one number.  The range
   lemmas are Section Ranges128 of projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_printf_core_common.v, restated over the source's
   library names. *)
From Stdlib Require Import ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Bytes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Common Require PropExec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Common Require Import SoftFloat.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Printf_f128 () := KReplay.lz_vm "##O~I47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libDubsan_halts_any_exit6Common9SoftFloat4lo64C56Stdlib6ZArith6BinInt1Z6shiftr!tAq5shl64K!u[?2!sD=8positive03!sKG1!sKG2!uWq<wrap64_range!x;,4Init5Logic3and00!w=<2le!v=@1!s`>t!sB<3pow!u_`1P;Printf_f128=shr!u['!yYDlK!u}72eq01I!s@;!v>=>pow_pos_nonneg!sh84True!sj>:pow!sf99Datatypes:comparison!sp>7!sL%eK!sm;4list01I4!sg&9micromega:ZM!s1';!s|%!wZ$00I!srA0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op2!#3`-!u'81!uj<8B!t\&C!x[@CZ!sT$Checker_sou!vG?bool00K!sFA1!t@A=!t@0C!y7<4find!y8F5!vhI5!wZE7!#5A=N!#7Ar6INF_HI!s{q;IMPLICIT!t$j8PropExec;Z_lor!#6a$!#7}<lor!~m@2!x=F8!wnE2!z?<6option02C!za<negb!u8=eqb!#?Iqmk128!szradd64!#AArub!szs<clz64_mirror!w:<4lxo!#C^q8is_neg!#>J=4land!~/rsext3!#3+q5sra63!#Abm;!zN$!~#&!#3$n<Z_lx!#3%&!#B$8or!#@J=;land!#A=%!#3,E6!sJF!vVa3Lib5Bytes<!ti$lt_pow2!wRo!xK$!wRm!zJ-!#In$!s{q9f128_of_d".
Local Open Scope Z_scope.

Lemma lo64_range : forall y, 0 <= lo64 y < 2^64.
Proof. intros y. unfold lo64. rewrite wrap64_mod. apply Z.mod_pos_bound. lia. Qed.
Lemma hi64_range : forall y, 0 <= hi64 y < 2^64.
Proof. intros y. unfold hi64. rewrite wrap64_mod. apply Z.mod_pos_bound. lia. Qed.
Lemma lo64_hi64 : forall y, 0 <= y < 2^128 -> lo64 y + 2^64 * hi64 y = y.
Proof.
  intros y Hy. unfold lo64, hi64. rewrite !wrap64_mod. rewrite Z.shiftr_div_pow2 by lia.
  rewrite (Z.mod_small (y / 2^64)) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; [lia|]; change (2^64 * 2^64)%Z with (2^128)%Z; lia]).
  pose proof (Z.div_mod y (2^64) ltac:(lia)). lia.
Qed.

Lemma mk128_range : forall hi lo, 0 <= hi < 2^64 -> 0 <= lo < 2^64 -> 0 <= mk128 hi lo < 2^128.
Proof.
  intros hi lo Hh Hl. unfold mk128. apply Bytes.lor_lt_pow2; [|lia].
  rewrite Z.shiftl_mul_pow2 by lia. change (2^128) with (2^64 * 2^64). nia.
Qed.
Lemma shr64_range64 : forall a k, 0 <= a < 2^64 -> 0 <= k -> 0 <= Z.shiftr a k < 2^64.
Proof. intros. apply PropExec.Z_shiftr_range; lia. Qed.
Lemma sra63_range : forall x, 0 <= sra63 x < 2^64.
Proof. intros x. unfold sra63, ONES64. destruct (is_neg64 x); cbn; lia. Qed.

Lemma f128_of_d_range : forall d, 0 <= f128_of_d d < 2^128.
Proof.
  ltac2:(KReplay.run1z (kr_t_Printf_f128 ()) [] "#$,|p%1p%2p%3p'2g0000S10g000NS11f0O1Q!s5$1aS12g002AS13f0g003US14g0043S15O1O2Q!s5%XS16g005=S17Q16Q!s+&5O1O1S18O1!s$%S19O2Q10Q12Q13f1Q14!sQ$8O1S1:O1S1;O2Q!s'%0Q13Q12f2!sK$6!s%1!t#&<O1S1=!s2%>O1S1?O2Q!s'%0g005bS1@f4O1g007=S1Ag007XS1Bg0084S1CQ11f4O1O2g008RS1D!s7&g008nS1E!tn'!t=&F!s6'!s%2!sE&G!u],HO1S1IO2S1JO2O2eQ1AQ1BQ1Cf3O2Q1Df3Q!s@%g009KS1KQ13f4!up&;Q1@g00:dS1L!s;&!ta$;DS1M!v7,4Q!ue+S1N!sq$;^S1OQ10f1Q1NO3S1PeQ1PQ!s\&!w:$5!u:$!x&&9O2S1QO2Q!s\%4Q1QO3S1ReQ1R!s\'1f7!sS%!sI$6!s7'3S1SeQ1Sg00<8Q1FQ!ue%TQ1DQ1CQ1FO2S1U!uk%!sB$!s?'JO2S1VpB1!z4$W!s/'X!sQ'!s_$Yg00<`S1Zg00=<!t,%f1O3pB0000i202HapB0120S1[Q1YQ1Z!sf'JO2!sz%pB1!sF$\f1Q1Mg00=`g00>F!t4'O2Q1UeO1S1]Q1Wg00>gS1^g00?GS1_!w8$@3S1`Q!s3'SS1aQ10!s3$A1S1b!s3+OS1cg00B3S1d!s;'B^S1eg00C=S1fQ1fg00C]S1gg00D=S1h!za%DhS1i!w-$CO2S1jg00EKS1kQ!s<&;O2O4g00F2S1lO7g00FRQ!t3&Q1gO2S1mg00G4f0f2!u]%GfS1ng00HFS1o!x#&!s6$ff0f!ul$oO3dg00IR!tG%f1O3O4S1pi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3!w8';O2f0i247__arith!sD$4i256__sat1!s6$5i26!s6%0!s6$6!s<'78heq_aRe!t3%7i28!s8%Ex!s8%8i29:heq_signHi!s:$9O4!|a,2O2S1qQ1Df2!|d&S1rQ1@Q1LQ12f5!|6,O1Q1rQ!|S/6!|S/s!{M+3Q1sO3S1teQ1t!|N07!}['O2S1u!sW+5Q1uO3S1veQ1v!sW08!}#4w!s\+7Q1wO3S1xeQ1x!}#,:!}#-9!s7'3S1yeQ1yQ1TQ1XQ1[Q1\Q!zy$Q1^!zb$Q!zj&Q!ze&Q!z`,J1S1z!yN,eQ!zQ$Q1gQ1c!s=9h!tZ$jQ!zI,!#5Q7!s%~!s%F6!s%=>!#73&O1S1{!s3,!s$~!s$$S1|O2S1}O4Q1lO7!v~B}g00JUS1~g00K<!s9$!w3%FO2g00K_Q1H!xj$20!sw&O7Q1mQ1!|%%!|i%2!}E'!{w&Q1|!#6m%|!{v&f!}&%4!}&%!}6/!}&%!|v':!}0%Sig!s8$:!|z%!t#+g00L=S2!z[$DQ21!||'22eQ22!|f07!|f-23!{4+4Q23O3S24eQ24!|53!|f+25!sW+6Q25O3S26eQ26!sW09!|f327!s\+8Q27O3S28eQ28!|f,;!|f-:!s7'3S29eQ29!|fUQ!|a~!|a~!|a/HO1S2:!{<E!s$US2!x8$<!{nH2<Q1~Q!{JP2;!zD&;!{JP!{>;MRS2=!sx&=!{>+>eQ2>!wp$0!#9e+1O2S2?Q1Df!{g,@Q2@g00NlS2Ag00PES2Bf3f!sB$Cf9Q2Af3f!|01<!|0/D!#8>,2DO3S2EeS2FQ2E!{Z0=!|3/G!sZ+;Q2GO3S2HeS2IQ2H!sZ0>!|64J!s_+=Q2JO3S2KeS2LQ2K!|9,@!|9-?!s7'3S2MeS2NQ2M!|<70!|?3g00PbQ10!vQ%O!#:-,Q@S2P!y#9!|b[g00Qd!s4$5O2S2Q!yb&S2R!z:BQ!z:2S2Sg00RGS2TQ1fO1Q2SO8!zO;i2;4__x1pB012;S2U!yA00O2S2VQ1Df0!yA&Q2@!#Et,;S2Wf0f;f9O2!z|T!y5%!x_%!x+%!w`;2UQ!t6$:f8!t6UO4!t8VAf>!t8=S2X!t;=i2<2Hs!vm$<i2=2He!s2$=i2>1!s=%>i2?1!s<%?!}R&!}6$!~z-BQ2Cf!{R$Y!~2&Y!wF&!wC+!wI'>!s+$?g00RiS2Zg00SGS2[f8!#H`$2\O1S2]Q1n!s%$!#<P'nQ10f0!s-%Q2ZQ2[f:!|w${O1S2^!#Np%SdS2_!t]$BQ13g00U8S2`!sP&!#7@@!#R4$2a!#6N+b!#6[-cO2S2d!sn-:O1S2e!sC%fO2S2gQ12!#;k%GO1S2hO2S2iO2f8O2S2j!#<1'2aO1S2kO2S2lO2Q!t~+21Q!sU,mQ2lO2n010!s#$2010!us+[f9!vJ$!sa,13!wL$!tU$n!vf&o!so%pf9!sP1g00VLS2q!uA-6Q16Q!ue1rg00W`S2sf9O1O2S2t!t,&ug00Y;S2v!wQ+g00YYS2wQ2qQ!sV%!t%$=O1S2xO2S2y!sy%z!ux$g00[0S2{Q2y!#J@$2Q12!vX,!#65$2{g00[NS2|Q!tw,<!sm%}!t3&!#J{$!sh$!vE-000S2~Q2=O2S30!vl&31!sx%\cS32Q2yO1S33!wV%2{Q2`!u,/6Q!xC&34!#8{&35O2S36O2S37!t;21!wh01S38!{e%38Q1EQ!#Wf$2:!v`$39!#;{$!z{&9Q!zs%!{O;!xJ/2`f;Q2cO2!wJ$Q12f:Q!yu$3:O2!xN$13f:Q!yj$3;!yj2!sJ+3;!yg3S3<!t}&<Q!tm'g00^7S3=Q2jQ2lf2Q2gQ2i!#OC%2d!tP$O1Q1Kf9Q2h!#<O/;!#<O,3>!#:l'8Q3>O3S3?eS3@Q3?!#;s/<!#<O,3A!sZ+:Q3AO3S3BeS3CQ3B!#='2!#<O03!#=d+<Q3DO3S3EeS3FQ3!#=d'1f?!#<O,>!s7'3S3GeS3HQ3GQ!#5{<S3IQ!u1%!t[%!t$%!s\%!#FCU!#F+J2hO2!#CT'!#B}:!#6~$h!#BmVO4S3JO4!xJ%f9!yV$O1S3KO4Q3=Q2m!xo&1Q2if4Q!sR$3KO4i2@1bn0112@01!{_%!sw$@Q2\!{5Bof9O2f:!#4j12qQ2rQ2s!#T6%!{K$!#3g,Q!#3b':O1Q2xO2S3LO1O1!{]&{Q3L!z4&M!#3U':!y;,S3N!~F$|!sl$}!t7+!#3F%S3O!#3I2Q2=!{t$9O2!t,$2Q3L!t=-!#38$:O1Q!#3''O2S3P!#4:31S3Q!|p&Q!|p+!vz$pf9f2Q2n!vB$!#Y/$C!|j'!z%n!#MF\j!#SVHj!#JfS1CO2Q1V!zoYQ3I!z[%31Q37f2Q2uQ30!#4L&!#:B$O1g00_NQ2~Q2=Q2z!#?1;3f;!x<$!yq$;!yq&!#:30;!#:3/!yY0;!yY%S3R!#9|83S!xh&S!#MF'!|x&:Q3M!#6C%Q3NQ3OQ1K!zn,!#D'UBf?!#FM~!#5$l!vk+!#5,H!sU+!yAX1!#PT/Q2{f1f0O!#lq$`hS3TQ1qQ2!~_$U!#Ev$Q3TQ2?Q2VO2!s[,2f1!#FF+S3VQ3U!sC,3f2!sC,g00aB!t3%f0n20!x~'1!y#$000pB012@i2A1!#jj$A!tr&3VpB112@!s+$Af0Q!yj$!#<J/=!#<J-W!#;n-WO3S3XeQ3X!#Q<2!#<G+Y!#;f-YO3S3ZeQ3Z!sW0?!#<D3[!#;v,3[O3S3\eQ3\!#<A+A!#<A,@!s7'3S3]eQ3]!y^5p-0!#dhEag!yc7g00bKS3^!sB7f2O6!zBN?!z=+!z?=i2B4__p!#Pt$Bp-0Q3Tf0!zU'?!xb&12B!s;+!~y/C!~y%O2O1!zvT3i2C1H!s3$CO4!#<T,0!#<T&f3O4O4g00boQ33Q36Q1Ig00dCQ2yO1!#=d'!#F4$!w&$!#Yl+eZS3`Q3_O1S3a!#4N%a!#S0'!~oK!x7$!x:5!#Vo+Q!#VjP2RQ!xH:3O6O7Q!#Un'R!#Un<!#Uf$!wv,!~Y%2Vf1O2Q2?!#UZ-!x$,DQ3`Q1LfB!#=l+B!#=l0O1S3b!v?$Q3bf8O3!x?S!y5&3PO2e!xD&5!xF0!#At'!#B07!#:T0Q!#Rw%!#Jc&8!#Jc&!#JL18!#JL07!#JL%cO2f6O!#pd%!#JL$d!#JL2!sJ'3d!#Q5<7!#Q5/of6O2f7!#CZ:7!#CZA7!#CZ'e!#CZ&7Q2{Q3e!#<y07!#<y<7O!#Ot<!#CQ&6!#CQ+e!t4-!xc%7!xc22!#OMBf!|J&f!#C\%ei2D1G!wz$Di2E4RIMP!s4$Ei2F4RINF!s4$Fi2G7R!#vU,Gi2H5R!#ln'Hi2I5R!#wA'Ii2J6!sT-Ji2K4!sS+Ki2L4!#w['Li2M4!s`+M!~S/foS3gf0!#7S$DQ!s2%!u/,N1d!|E$No").
Qed.

(* the two words pop_arg stores (lo, hi) give back f128_of_d of the double *)
Lemma f128_arg_words : forall dd : Z,
  (bv_unsigned (Z_to_bv 64 (lo64 (f128_of_d dd))) + 2^64 * bv_unsigned (Z_to_bv 64 (hi64 (f128_of_d dd))) = f128_of_d dd)%Z.
Proof.
  intros dd. pose proof (lo64_range (f128_of_d dd)) as R1. pose proof (hi64_range (f128_of_d dd)) as R2.
  rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.of_N].
  rewrite !Z.mod_small by (change (2 ^ Z.pos 64) with (2^64); lia).
  apply lo64_hi64, f128_of_d_range.
Qed.
