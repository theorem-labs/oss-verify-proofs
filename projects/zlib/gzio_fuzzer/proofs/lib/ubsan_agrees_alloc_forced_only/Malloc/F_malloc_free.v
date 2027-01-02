(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Malloc/F_malloc_free.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 5 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep SFModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocRep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_malloc_free () := KReplay.lz_vm "##r{I47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only6M!s9$7CeilWinAceil_window_holds!t6y;!t6-C!u^+4Init5Logic8eq_ind_r!tNq=F_m!sB&ree3sxvI!tL72eq00I45stdpp9bitvector;definitions2bv00K!wi=N02!sD=8positive!sKI3C!tY@7Z_to_bv!sLA8bv_swrapC56Stdlib6ZArith6BinInt1Z3add!uH>Z01!wSq9!s,%Rep2wz!xt86!xt%!u$<6modulo!uH=pow!uH@2C3!vR%7tactics<f_equal_helpK!y2;1!t@=sub!xAG!sh=7div_mod!v/83not!tJ=mul!sC=div!sC<=mod_pos_bou!w5>2lt!|=83and00!s]>e!tHAneg!tH25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'!tx29Datatypes:comparison!u'>7!sL%eK!sm;4list02I4!sg&9micr!t_$:ZM!s1';!s|%!|9$00K!sRM3!sR6=Ring!sU+5Psatz06!sOK5!sOK7!sOK2!v:<3nat!sEC1!t5K4!sO67EnvRing3Pol01!~A@3!w<N!t9D2!sGC!t<O2!sRN1!zFB1I!sFA!z:76VarMap1t!u+8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!xxC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!zR8!t|35!sJF4K!uHL1!yh>5PExpr!|8F3Op2!x38!sp2!}I=!v>%!t8J5!sm<6option!yI8!vC37!t;I!v?F!upF5!sIE4!yr<8B!u&&!sH6!}g-CZ!sT$Checker_sou!zO?bool!#Dp-!sF81!t@A=!t@0!sR6!}?&4f!|&5!#=Q$5False!#Jmr!#H50;swrap32_eq'!t6j3Lib7ZBridge=!#F}%_mod64!#=g<add_0_r!#GL@;bv_unsigned!#Flz;wz!t2z!w>19sxv_rang!#B]<6shift!#Dd<>pow_pos_nonneg!yY84True!#B$=:pow!sf&!z`69SatDivModCZ_mod!sP&!s,&!}lE7!tF<9pow_add_rK!#D9F2K!uS=1!zun9LiaTuning9zify_don!wf=?!wf%_mul_pow2!tVn6MStateA!zH'_lit_!#P-?7testbit!#4bA2!wX=bits_inj'!sI<4la!#KG=3lorC!tL<andb!sD<3orb!s~<;lt_ge_cases!#Ug8or!{H>3eq!t&=8eqb_spec!#8Y;7reflect00C:!~l}<WithCeiling1>sxv_!x=&_!#SG==pow2_!w}$eqb!#=kE3!u9~!u919sxv_small!}o83and!#Sl==pow_lt_mono_r!#Sr79False_in!#T99iff!s?,7Classes9Morphisms5flip2!sH-Program6Basics4impl!sf?Iiff_flip_impl_subrelation!uK<<!x@'true!#_=;trans!sj39!sj%Def!~F,!#Z1;sym!#3'<eqb_neq!sG<6eq_d!{t46Specif7sum!#AO$!sf=!zL$!sF=?!sF$above_log2!~S@le!v,9!#4>,!si?<log2_lt!#7B$!|+'4Bool!s'$<andb_f!y^$r!#3$<lor_spec!sH<9land!sI%!yH>M!uA$_co_eq_inv!yO%m!sE&!s`5?R!yg'!s6%>iff_Tran!#]:$!t9??eq_proper_proxy!~T~!~T1:sxv!uU$ff!~:Be!~:'!#B@iCommon8PropExec;Z_lor!#B=%!t1yAZ!#^T$ed_by_bit!ze=:lor!#BB&!t[y>Z!#8~'high!#8YE9!{5=mod!#7a$!#8|~!#8|4mod3!}],!td&4ZdivAZplus_mod_idemp_!th~!th2=!~\$!tlQr".
Open Scope bv_scope.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Section WithCeiling0. Context {CE__ : Ceiling}.
Definition sxv (v : Z) : Z := (bv_swrap 32 v) mod 2^64.

Lemma sxv_range v : 0 <= sxv v < 2^64.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold sxv. apply Z.mod_pos_bound. lia. Qed.

Lemma swrap32_eq' z : bv_swrap 32 z = (z + 2^31) mod 2^32 - 2^31.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). reflexivity. Qed.

End WithCeiling0.
Ltac pow_lits :=
  change (2^64)%Z with 18446744073709551616%Z in *;
  change (2^63)%Z with 9223372036854775808%Z in *;
  change (2^33)%Z with 8589934592%Z in *;
  change (2^32)%Z with 4294967296%Z in *;
  change (2^31)%Z with 2147483648%Z in *.
Ltac mlia := pow_lits; Z.div_mod_to_equations; lia.

Section WithCeiling1. Context {CE__ : Ceiling}.
Lemma sxv_small v : 0 <= v < 2^31 -> sxv v = v.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros. unfold sxv. rewrite swrap32_eq'. rewrite (Z.mod_small (v + 2^31)) by lia. rewrite Z.mod_small by lia. lia. Qed.

Lemma mod64_mod32 z : (z mod 2^64) mod 2^32 = z mod 2^32.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). apply mod_mod_pow2. lia. Qed.

Lemma sxv_mod32 v : (sxv v) mod 2^32 = v mod 2^32.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold sxv. rewrite mod64_mod32, swrap32_eq'. mlia. Qed.

Lemma sx32_wz_sxv v : 0 <= v < 2^64 -> sx32 (wz v) = wz (sxv v).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros. unfold sx32, sxv. rewrite wz_unsigned by lia. unfold wz. rewrite Z_to_bv_mod64. reflexivity. Qed.

Lemma sextw_sxv v : Z_to_bv 64 (bv_swrap 32 (bv_unsigned (wz (sxv v)) + 0)) = wz (sxv v).
Proof. ltac2:(KReplay.run1z (kr_t_F_malloc_free ()) [] "#$3Gp%1p%2p%3p'2g0000S10g000Np,4CE__O1g0026!s4/3XS11Q!sM$46S12f1O!s5&5VS13g0060g006SS14g0071S15Q!s%1g007VS16O1O1S17O1S18!s2%9O1S1:O1S1;O1S1<g008;S1=Q1;g008aS1>Q14Q!sN%?g009HS1@f0g009eS1AO2O2O2g00:CS1BQ12f2!t#%CO3i201zpB0120Q!u8$Q!u3+Q13Q1<Q!t6$Q1>Q1?f0O2O2Q1CO3!sY%g00;^!sK+g00<:S1D!sS%Q!s/'f1O2S1Eg00<ZS1Fg00=7S1G!ul$!ud&HQ1GQ1:O!sP$IO2S1JO2S1KQ!s3%LO2!t3$3Q1<f0!t`'!t,'!ta$!sN$MO2O3i211b!tm$1g00=U!u@$!tp&O1S1NQ1NQ1LQ1Jg00>2S1O!sH%pB1000Q1NO2Q!x:'>LS1P!t8$@Q1JQ1FQ!ty$g00>iS1QQ!s%,!u?&R!s,%S!u@%TO2!sZ+!we$O2S1UO2Q!s@%!w$%0Q1Df0!u8&VQ1M!v{'!wV'!tO&f1!s]&!sg7!sL+Q1V!sM4IO2Q1V!wz-?NS1W!sY-D!t30GQ!zZ4!s%^:O1!s$QS1XO1S1YO1S1ZO2!t^'!s6$[O1S1\O2Q!s@/!s%~Q1[!u#E!s$CS1]!u$+!u2,]!}H$?oS1^!x4']Q1AO3S1_O1S1`!s<'!wl7!su8!s:2S1aQ1@g00@HS1bQ1]g00@eS1cQ1a!sV$O2!st$!s3'O3!{h%g00ABS1d!s@'g00AiS1eQ1A!s6$S1fg00BES1gg00B`S1h!sA$D!ty93!t[&i!t|Cj!t+&kO2Q1eQ1k!tf&!td+C<S1lQ!sN&!sI$!vO$2S1mQ1g!s7'!tU:4!vPHn!tR&oO2Q1hQ1o!t/$!tR/cS1pQ!sN&Q1_!wk'c!tD95!tDHq!s=&A!wI-DIS1rQ!sA+_!~H7!t7-6!t7Hs!s=&s!t7'!u/$!s<'!t+=7!sf&t!t/A!sn,!#3c+f8!sb&u!sN$S1v!sQ/!{K3f9!sT&w!sT&x!s6&y!ta$b!xP$cQ1y!y2&!s\$!s3'!uK,d!s;'Q1f!y1$!z`3f:!s~&z!t6&{!s6&|!xo&}O!yx%}!t&&!t$'lQ!sI&Q!z3:f;!sp&~!w?-20!s}%21O!yn$21!yn0Q1pQ!sI&!yi8f<!sm&!w2%S2!|b&24!yO3Q1rQ!s<+!yJ6f=!wy,S2!z\%S26!sW%26!y,/!s<'!sg2>!xb?@f?!sE/!#5/'\!#5/$27O1S28!s<'@f@!tO&9!xL'\!tH$9!sf$O!xL$!s3+!xL/!s;&Q!#4C%!uC$:!xW1@fA!t'&;!sG&<!sW%2<!sw&!xA,!sI&!su$!ty$2S2=!xL'\!su&B!su&>!su&?!x9&?!x95!sI%Q27!x9-@fC!sg&@!t;&!w{1@!sZ3!tC$D!sZ&!u[%Q2A!wh0!s<&!sT+E!wC/!wX%!}h&!w;,u!w10!}L&O2Q1v!|O2!s@%Q!vv0x!vC&x!va4!}g&Q!vV0{!vA%1{!vA4!}-&!vA1~!v77!s<'!sP+23Q22!u}0!uh,25Q10f5Q1Og00DoS2Bg00EUS2C!y>'!uH$eS2DO1!uN+f0!uM$f0!sH&f=Q!sF18!sF%8!sF'EQ1OQ2BQ!s}&!#48%feS2E!s]/@!s]%@!sH&fMQ!sF1H!sF%H!sh+0!s%;g00F6S2Fg00FVS2Gg00GBS2Hg00GnS2I!sI%HWS2J!s1%I@S2K!sb$!zj$Lg00IiS2M!sD%JRS2NQ!s%Cg00K1S2OO1O1S2PO1S2QO1S2RO1S2SO1S2TO1S2UO1S2VO1S2WO1S2XO1S2YO1S2ZO2O3Q!tk'KPS2[!s1%L9S2\!s1&ZS2]!#BC$2S2^Q!tp$Q2XO2S2_O3Q!uF$Q2L!s?'SO2S2`O3O3O3Q2H!t+%!sC'YO2S2a!s:1PO2S2b!s4'NQ!uE$2S2c!sh2c!sI'OO2S2d!sB&dg00M8S2eg00MdS2f!vq$QQ1!#L$'2gg00NES2h!sd$\!w:,iQ16!s7'G!sU%2S2jO4O3S2k!tI-[!s+$^!tr-!s%%ZO1S2lO1S2mO1S2nO2S2oO3S2p!s`'!v;2lO2S2q!w:'!t#4W!wV,!sa4VO2S2rO3!s[4TO2S2sO3O3S2t!w>:NQ2nO1S2uO2S2v!sB1UO2S2wQ!si%g00NfS2x!w;-!s/%d!t_-b!t4%g00ORS2yO2!}k%!tB+!ut5_O3S2zQ!tn%Q!t,,!sG+dO3S2{!s=1!|+%]O2S2|Q2c!v83|!tW$!u^4uO1S2}O2!s?'!ud+o!tU$!s$,Q!u0&3!u6%O2Q2FQ2G!u>-!zg+z!t~4w!wn<RO2S2~!sE3!uB%GQ!#QG/!s%hSO1!s$US30!s/$2S31!ve&!tv$31!w/$!vC/H!xj$eQ!|h&8Q!|V0HO2!|S,2]!|S'32O4!zE0!vC+o!{c6q!vk6a!{P0w!t^0!vw85!s%~15!w1$!#3V$33O1!s$b2!{W$!y8@X!sQ'S34!yq'mO2S35!s_234!v_534Q!#31$!s:2s!xW,4Q!#7K&!xW1!#5J032Q2v!wx232!{e&s!wW2dQ!{^%!yH+k!xo7!#6A1!s%%}O1S3!v}&7!un%O!#5{937O2S38O!}6:36!sa%!s['35!uX,x!tx-!sb2cO3S39!vT$O!~x'!v'6!tF/!v'+aO3S3:!#3d%!t4639!xX=6!x~'!}:$!#;}'!#4H1!t\%!}:5!#:_0!~2$!}/3!u0+5O3S3;!u34`O3!w}$!x83bO!y%5`!uG'!sm+qQ3:O!#3/8!uS%!#340Z!#34%j!ts%x!v67Z!|+2!yF%QO2!z/+yO2!sb331!sZ0c!#38%!vg%!ve-!s^-!#9c'o!uL'5!#8o'!s^'!s`$g00P>Q2GO1O!#;;$P^!s4$g00Q>S3<!sb$!s+,g00Q\S3=Q10f8O2f4g00R:S3>Q10O1O4f2Q!sC%6O2O4f1!sb/!s@&9O2f5Q!sX,3!s>&7!xL$!sw$X!sB$g00S6S3?g00SZS3@!s;'TES3Ag00TdS3BQ3Bg00UDS3Cg00UdS3DQ!sQ&Q3AQ!sG$Q!sB$VHS3E!sB;lS3F!uU%WWS3G!wr$AO2S3Hg00X:S3Ig00XaS3!wW$!{B'2S3K!u$$YDS3LO7Q!t/9Q!t&$Q3Kg00YdS3MQ!t0&\O2S3NO4Q3LO7O7g00ZKS3OQ3BO1Q3?!sr9?!u::ZmS3P!sY9!td@Ng00[QS3QQ3H!tY'6S3RQ!tW+!se>g00\8S3S!sp$!v:%5!v:+T!u^'ZO2S3UO3Q3QQ!sR$g00\[S3V!tO%Q!vt,7!#5s%3KO3!t['8Q!v1CD!umVHQ3I!tG&2gO2S3W!t>&!s^BWQ3MQ!w{-Q!wvXQ!v~JQ!vy0RO2Q!vf0Q!va38!v\%W!v\~!v\-T!vQITQ!{Y,]O2S3X!v\d!{OWXQ!{J3Y!{JK]>S3Z!xm'!wG7X!wG&33!wG%T!z}~!z}316O2S3[!wRI[!wR$!wGe!vYIQ!vT&K!vTA17!vT%[!vT8!uFCQ!zG,O8!s$1g00]a!se,CO2g00^Cf0f2!#ZB$_5S3\g00_US3]O2Q13Q!s6$`5f0f2O2Q3]O3dg00`a!tw$Af1O3O4i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x2!s4$6i274__x!#ur$7i284__x4!s4$8i294__x5!s4$9i2:4__x6!s4$:i2;4__x7!s4$;i2<4__x8!s4$<i2=4__x9!s4$=!u/$!s%;!#[R&2!#[R$2!#];'7g00a@S3^!#^#$S3!#fL'i!#`P'f:O2f4!#`F-!su'!zQ$`Q1ef6!sx'!sg,z!sg,;O2f8!sg75!t^%5!#]2'_Q!tY,a!#k|'!#jf&3b!#kf'f;O2S3cf7!s}1!t\+!sv%!sj+!s`%3c!tU13Q10f8f9!s8'!s+P125!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=f0f6f=fRfDf<fKf5fCfJf4f;f3fBf2fIf1fPOAi2>7__arith!yo$>i2?2H0!s2$?i2@2H5!s2$@i2A3H1!s?%Ai2B3H1!s@%Bi2C2r2!s2$Ci2D2q!s2%Di2E3H18!s3$Ei2F3H17!s3$Fi2G3H16!s3$G!sk'H3H14!s3$Hi2I2r1!s2$Ii2J2q!s2%Ji2K3H13!s3$Ki2L3H1!t:%Li2M3H1!sM%M!tr'N2H9!s2$Ni2O2r!u2%Oi2P2q!s2%Pi2Q2H!tp%Qi2R2H!to%Ri2S2H!tn%S!s+$@i2T2H!tm%Ti2U1r!s1$Ui2V1q!s1$Vi2W2H!tj%Wi2X2H!ti%Xi2Y2H!th%Y!s+$?i2Z1H!s1$ZQ1Eg00a]S3d!$0I%f1O2O6Q1KQ!s9+Q1JO2O6O8!$+T&KO2g00cEQ1KO1O6!yr$!$-S/!$-o%!{M%B!s4'1S3eO3e!{=$!$/7%A!sp$df!sI+O6g00eGQ1;Q3e!sC$f1!tU+!sJ$g00gU!t{/3O6i2[<CEIL_RANGE__!uS$[i2\1vpB012\o").
Qed.
Lemma sextw_sxv' v : Z_to_bv 64 (bv_swrap 32 (bv_unsigned (wz (sxv v)))) = wz (sxv v).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). rewrite <- (Z.add_0_r (bv_unsigned _)). apply sextw_sxv. Qed.

Lemma all_word mword : 0 <= mword ->
  Z_to_bv 64 (bv_swrap 32 (bv_unsigned (Z_to_bv 64 (bv_swrap 32 (Z.shiftl 2 (mword mod 32)))) + -1))
  = wz (sxv (2 ^ (mword mod 32 + 1) - 1)).
Proof. ltac2:(KReplay.run1z (kr_t_F_malloc_free ()) [] "#$x>p%1p%2p%3p%4p'2p'3g0000S10g000Np,4CE__O1g0026!s4/B`S11g009eS12f1O2g003XS13Q!sa$<:S14g008aS15g006SS16g0071S17Q!s%-g007VS18O1O1S19O1S1:O1S1;O1S1<O1S1=g00i;g00=7S1>!s\$!sT&?Q14f2Q1>Q!sP%@O2S1AO2S1BO2S1Cg00<ZS1DQ1?Q!s`&!sN$EO1O2S1FO2!t{%5VS1Gg0060Q16Q1EO1S1HO1S1Ig008;S1JQ1HQ15Q!tZ$9HS1Kf0g00LZS1L!t\%2O2!uy$:CS1Mg0046S1Ng00>LS1OQ!tQ&KQ14f3Q!tv%P!ta$!sb&S1Q!s5,S1R!uV%SO3i201zpB0120Q!vz'@HS1T!sw$!s}%!uh$UO2S1VQ10Q1GQ1IQ!u&-!tG%!s2%f0O2S1WQ!us%!u3'S1XO2S1YO2S1ZQ1SO3!tA/Q1TQ1UQ!vf,!sZ&[!v^$!t>$0f!sL%!tb+P!uL%\!sp'g00i[S1]!u#'g00AiS1^Q12Q1?O2S1_Q11!s4$PO2Q!s?&!sr%4f4!vR&`O2O2pB1000!s+%!sZ'!sh$ag00jCS1bg00j_S1c!sd&5!sd&df1!t]$000i212Ha!ti$1Q1aQ1b!sp'!tA%d!t70!sK$]!ut0Q!t~,!v/,e!u-'[!sc'S1f!tw'!t3%c!sl-!t],!tW7[!tO1g00kCS1gf6Q1@f4O3!sN'!uQ$h!s4'4f7!s9$!sc'f2g00>2S1ig00DoS1jg00EUS1k!vV'!uB$eS1lO1Q1ff5Q!s0%!su'8!su&!wY39!s>&!t7'!zY%P>S1mg00FVS1nO1g00P^S1oQ!s3&Q\S1pQ10!#36%RXS1qQ10!sB$VHS1rg00SZS1s!s;'TES1tg00TdS1uQ1ug00UDS1vg00VlS1w!tD%\[S1x!s1%XaS1y!zT$8O2S1zg00l4!sA%WWS1{!sA$!yD$|!~J$8O1O3O3g00[QS1}Q!sn$Q1|Q1zO3O4g00YDS1~O7g00]aQ!th&Q1vO2S!{<$^Cf0f2Q!v~$_5S!wo$_US2!vQ$GQ!s6$`5f0f2O2Q22O3dg00`a!t4$2f1O3O4S23i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!yN$5!};+Q1Tf0!yP$!}C%f0O2O3!yV$5f0!x&,:!x&'1i267__arith!t$$6i276__sat4!s6$7i28!s6%2!s6$8i29!s6%0!s6$9i2:!s6%1!s6$:!sL';!s<%3!s6$;!sr%!#5],A!#5S/24g00lW!~z%!s@'!uF$0!z5%f0O2S25g00BES26!z\,2f1O2S27O2S28Q1^Q27f!}T$!sG'3f!#7@&ABS29f2f1f0O3f1n20010!s#$12!s-%0!~z'<1b!vx$<i2=1!#3+$=!t]&25Q28!}N-<!s+$=f0f3Q1@Q1m!{Q$Q!{Y,R:S2:!yK&!{R%Q1r!y^,tQ!{>$Q1vQ!{4$Q!za&!v5$;g00YdS2<!s<'@O2S2=O4Q1~O7Q20Q2!w#%!wc%!s2%4!}`'!sS$>f!wo%6O3i2>2H!s4%>S2?!tz3Q!tuP!tj$X:S2@!tj'!#5]'2A!toDe!td+5O6!zz&24Q1V!}@$;^S2B!sz$Q!{A'IQ1ZQ1MQ1NQ!#<=/`!y^/!tR/CO1O1!#:e'2B!#;Y,4!#;\4Q1QO2!#;Z1O2S2D!s:$S2EO2!sg$GQ1If0!so32C!sc&!||%012<g00=U!u3$!tE&O1S2FQ2FQ2E!tD-R!tD+i!sS%!#6J%2!s:$!ut%!#<p$O!s\$KQ1X!#<v'g00>iS2GQ!s%+!#AN%2!t<$IO1S2J!v+%KO!#7`'!y+$LO2Q!s;%!#3@'4f0!uc&M!to-Of1!w$1!sH$N!#>^2!tl&f0!s|%!t-8!u:-KQ2M!w/,!sZ4FO2Q!t2<Q1Of!z+0O!tBK!s5-f1!tC8!taBM!#@[,?NS2P!t,<0!#EE&!s%kE!{5$!s$PS2QO1S2!yy$!t[$!s6%SO1S2TO2Q!s@-!s%~7Q2S!tzE!s$CS2U!we1RO2Q!u<,2UO2g00?oS2V!#3T&UQ12O3S2WO1S2X!y$'!x}=!sx5!t><S2Y!sg$TQ2Ug00@eS2ZQ2Y!s[$O2Q14!s3,O3!~0'9!s;'!#7E%2UO2S2[Q!#:l,!tm<2!tmR\!t+&]!t<%2]!t\&!tZ%g00C<S2^Q!sN&!sI$U!#9i%_!t_$!s7%!t_=3!t_R`!t_&aO2Q11Q2a!t<$!t_/cS2bQ!sN&Q2W!x4'Z!tQ<4!tQRc!sG&!wY+g00DIS2dQ!sA'!tD+!uo>5!tDRe!t%&e!xw,ZQ!s<'!t9A6!t9P!sx+!#4D/Of7!#Ky,!sX7!|%6Of8!s[<S2f!{a+!uA$f!yq&Q14!s3,!{\0!s;%Q!{Q<Of9!t=>g!yP&h!zf&h!t1&!t/'^Q!sI&Q!zy<Of:!t/>i!t/&j!zY&j!zY0Q2bQ!sI&!zT:Of;!t+>k!z43Q2dQ!s<'!z/9Of<!sw>l!sa&l!yg0l!yg9Of=!xmB!yG&!sR$>!sR9!#6P'T!#6P%mO1S2n!u1'!sa$?!sa2S2o!y='T!to$o!ss$!y=&!s3'!y=0!s;%!#5s&TO2S2p!yH1!t8$@!t84q!sT&r!y8&r!t+&!y8-q!t&+!u;%2S2s!yC'T!t&,A!t&4t!t&&u!y3&u!y35!sI%Q2m!y3-!st$B!st4v!tU&!x{1v!sg2!t]+C!sg4w!sQ&w!xk0!s<&!sa/D!x98!x[,!#3p0E!y19!#3p6!xe/!sk1F!skFS2x!y,1x!wr&!y,$!s3'!y,0!s;%Q!xz6!tM1G!tMHy!x>&z!x|&z!tA&!yB-!sI%Q!y76!t?1H!t?H{!t?&|!yW&|!yW5{!xn2!yW&!t<1I!t<H}!xV&!yw1}!t/2!uE8J!t/H~!sG&~!z?0!s<&!t%;K!t%F!sh+!#:],fL!s_8!#:P3fM!sN2S30!y}'UQ2ZQ30!s`$!y}%!s3+!y}/!s;&!#:C:fN!t041!sW$S3!#^X%3!tk%!y`/!sI&!#:6:fO!sz43!sz&4!yC%34!yC4!sI&!#:%7fP!sw45!w1&!x~0!s<'!#9t6fQ!sj46!sT%36!xa/!s<'!sd2R!xX9!#3}%fS!sE/!#3P+fT!t9&7!~{037!sP$!w|&!s3'!w|0!s;%!~{5fU!sx&8!sG$S39!wl&9!sl&!wl-!sI%!~N5fV!sj&:!sj&;!w\&;!w\5!sI%!}y2fW!sg&<!sD%!wL2<!sZ2!tC%X!sZ&=!sD%3=!w<0!s<&!sT+Y!vo-10f5Q1iQ1jQ!#fZ$!v[&2peS3>O1!vA+f0!v'$f0!sH&f=!s]1!|8%2[eS3?!s]/8!s]%8!sH&fEQ!s}1@!sF%@!s}'M!sF2H!sF%H!sF'UQ!t-1!#le$fP!t-']!sF2X!sF%X!~&+!#Y%$!#ph,dQ1!tS$!#WV+S3!s7$GQ10f`Q3@O3S3AeQ3A!#l=&!s^$e!s^4!#lL,!sH$f!sH6!#j,-!sK$g!sK4!#l0,0!#lq2!sY$h!#Z-$3!#>j,S3C!#m-@!t@$3CO!#n_3g!tP$feO3Q!#l~'3B!zg,P!t=&!#CY+1@!zT$O1!vA&i!}7&1@Q2Zfi!#lh'4!s2&S3D!}80!s=$!yT%g00m:O2Q2>eO3!}E,3D!vI%3D!ss&g00m`g00n<fj!sz&EeQ3Ef0!uY$af6f0f1O2!#eK&a!um0!vT%m!w/2S3F!v+&12=f7!#o#-3F!wq8n!wq<!v5$!s%Kg00F6S3GQ1ng00GBS3Hg00GnS3I!sD%KPS3J!s1%L9S3K!s]$!#;?&S3Lg00IiS3M!sI%JRS3NQ!s%Ig00K1S3OO1O1S3PO1S3QO1S3RO1S3SO1S3TO1S3UO1S3VO1S3WO1S3XO1S3YO1S3ZO1S3[O1S3\O2S3]O3S3^Q!u-$Q!u%$Q3LQ!tg$Q3[O2S3_O3!sE'!s<%ZO2S3`!sY:XO2S3aO3S3b!s\1VO2S3c!s4'UO2S3dO3!s$%S3eO3Q3H!sD'OO2S3f!s7$!t38!v%%\O1S3gO1S3hO2S3iO3S3j!sX:gO2S3k!u@,!sE+`O3S3l!ty1WO2S3m!s:1TO2S3n!t+:QO2S3oO3!s6'PO2S3p!uT'O3!uS&!sv/NQ3hO1S3qO2S3r!sB'i!s/']!s/'_!s/'`Q3b!svAO!yr%sQ3fO3S3t!sJ$f!sP7!s%%qO1S3uO1S3vO1S3wO2S3x!sR1vO2S3y!tl-e!tM%g00NfS3z!s@'f!s/%g00HWS3{!s1%I@S3|Q1!#9e$S3}Q3sO3S3~!t''SO2S40!su&ORS4!}F&!s$,Q!|p$!u8-!v>+!zp+d!s/&4!u&+RO2S42!vG6!sc+k!s/'a!x8-c!sXH!wU/!vG/YO2!sr-mO!xi9!xV5!sv+!|<+!sk+d!zl+42Q3o!sy:o!s/'pQ3t!sB+!|J8xO3S4!{h5yO3S44!uE1uO2!s7'!|`+]Q3_O3S45!tT0!t8/fQ3p!tO<!#5Y'!$1<&O2!zP4!s%/wO1S46O1O1S47O1S48O1S49O1S4:O1S4;O2S4<!#4J149O2S4=!s:'{!s+$!zB$1?O2S4>!sN'8O2S4?!sd37O2S4@!s:16O2S4A!v\$!wE6f!vV1NQ4;O1S4BO2S4C!w134=!#4/4!tS/!s:+A!s:,]Q3l!xi94<!tw1:O2S4D!sC'AQ44!sX<!sM,!uc'!y-6rO3S4EQ!x^,!uo0!vy/>!#t1+O2S4F!xu&!sO%s!sX04>Q3fO3!s4'FQ3nO!ye;!#8C64BO1S4GO1S4HO2S4I!v\5!v,&GO2S4J!v{6DO3S4K!uw4A!sO'!#5Y'yQ4E!wA/!tq'g00M8g00MdQ10Q17!#w#,4Lg00NE!se$!{W$!#Hp$8!{e'>Q!#w\-!s%iJO1!s$Z2O4O!#9@7!w1%HO!uI$MO1S4NO2S4O!sO04MO2S4P!v^'J!s/'K!w84@!wL,xQ3y!vp1z!yh1}!y6&!s:/!y|'17!s%~!s%~7Q4LO1S4Q!wXD!s$~O2Q3s!vx3}Q42O3!xn:NO1S4R!sb'!|s8RO!se,4CQ4<!xJ0!#=g$!#4-,!yW'!yL,I!yU4CQ4K!y68!#6i'~!s/'p!yK-a!tD2O3!#?32!s$7!$/1&!s_$!$9d,>S4S!t\$!s+4!$9|$?O2f7!$/^&O4f3!s>&;O2O4f2!sR09O2f5!s2&=!}&$4f1!sz68O2f4!s2&<!sn$?!sF0:O2f6!s2&>!sn%O4Q!$;M+S6S4T!$1/7!s=:!$1]AQ2@Q!$39'g00ZKS4UQ1u!$2?DQ2@Q!$<:%!v/$!sh$O8Q!se'!t^W!sv&:O2S4VQ1}!s7&2I!t/+!t,Bg00UdS4W!v%[!t>%4QO2S4X!tA'!s^@4XQ!$7#'2TO2S4Y!v&'!t{C!u:=ZmS4Z!u:U4YQ1}Q2;!tO'6S4[Q!x=Gg00\8S4\!sk$V!uD'RO2S4]O3Q1}Q!sB%!$A5$4Y!wo'7Q2HO1!~}$4XO3!xsL!s=;!ujV!tz&UO2S4^!uu4_!uuK]>S4`!x>&!uj8^!zJ'GQ4L!uj&!u|,GQ1!$Q-'4a!#AX$b!v/O!zpb19O2S4c!zpIcQ2<Q!zedQ!yrJ!ve&!s+&b!$>N&!#Xu&O3Q!yz@2GQ!vo%O3Q4c!vq~!vq34LO2S4d!vqId!vq~!vq=!zo%VQ2A!vdF19!vd'd!zW~!zW4!{}&2S4e!viIe!vi$^!vid!~YI!vc'd!~TBH!vY%e!vY~!vY-z!vIH1z!vI~!vI=c!vIA4a!#5r$z!vI7!uFC1}Q!y>+O8!s$;!$JX:!$RN$i2?4__x!#h2$?i2@4__x!$By$@i2A4__x!sP%Ai2B4__x5!s4$Bi2C4__x6!s4$Ci2D4__x7!s4$Di2E4__x8!s4$Ei2F4__x9!s4$Fi2G5__x1!#l=$Gi2H!s5$!$T+$Hi2I!s5$!t]%Ii2J!s5$!t^%Ji2K!s5$!t_%Ki2L!s5$!t`%L!v3$!s%M!#m+%f?!#id+GQ10f7f>!#k{,f<!#px$<!#sI'mg00a@S4!$\z%S4g!#wc+:!#t2$!#w`&f@O2S4hf>!#m?-WQ!sa,i!#}T'f?!#?$%j!#}D'!sd%kf=!sd,S4l!th,7!th%!#xh'!tW-Q1Kf?!$#<21KQ4hf9!tZ/!sq';O2S4mQ1^f;!st4!$4+$4h!tV/!s`,:!tS%:!#t7&!uI+!u?%4kf<!s]1!t5+!sV&l!w=&=f>!sM'!s+n125!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$Lf0Q14fo!#qj$4n!#p]+4n!#pV-fBfIfAfPfHfWfkf^fVfefOf]fdf7f:f@fGfNf>fUf=f\f<fcf;fjOL!$T{$i2M7!$[<$!}k%Mi2N!s7&!$[d$Ni2O2z!$\X$O!#w}&fYO3ei2P3H!s]&Pi2Q3H!sY&Qi2R3H3!$V,$Ri2S!sw&!s7%S!s}%!t<'T5heq_y!s5$Ti2U2H!sk%Ui2V2H6!s2$Vi2W3H1!s?%Wi2X3H1!s@%Xi2Y3H2!s@%Yi2Z3H2!s@%Zi2[2r!$^P$[i2\2q!s2%\i2]3H29!s3$]i2^3H28!s3$^i2_3H27!s3$_!sk'`3H25!s3$`i2a2r!#5+$ai2b2q!s2%bi2c3H2!t,%ci2d3H!#5R%di2e3H!#5e%e!tr'f3H2!v%%fi2g2r!sE%gi2h2q!s2%hi2i3H1!tr%ii2j3H1!tr%ji2k3H1!tr%k!s+$Xi2l3H1!tr%li2m2r!v,%mi2n2q!s2%ni2o3H1!tr%oi2p3H1!tr%pi2q3H1!tG%q!s+$Wi2r3H1!tr%ri2s2r!s2%si2t2q!s2%ti2u2H!tq%ui2v2H!tp%vi2w2H!to%w!s+$Vi2x2H!tn%xi2y1r!s1$yi2z1!t?%zi2{2H!tk%{i2|2H!tj%|i2}2H!ti%}!s+$U!s+$>!$Zc&OO2g00a]S4o!$u>%!s:$O6Q1WQ!s:+f0!s9%Y!s9,Q1XO2O6i2~1!z9%~O8!$[i%2DO2S4pg00cEQ2DO1!$^+%IQ4pQ1SO3eQ1\f0O6!tY'Bg00o[!$d7%2?O3O6g00eGQ1H!$\d&CO2O2g010DQ1CO1O6!$c<%30<CEIL_RANGE_!z2$30i315mwordpB0131o").
Qed.

Lemma lor_range64 a b : 0 <= a < 2^64 -> 0 <= b < 2^64 -> 0 <= Z.lor a b < 2^64.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros. apply (zr_lor a b); unfold inr64; lia. Qed.

Lemma land_range64 a b : 0 <= a < 2^64 -> 0 <= b -> 0 <= Z.land a b < 2^64.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros. apply (zr_land_l a b); unfold inr64; lia. Qed.

Lemma sxv_testbit_lo v i : 0 <= v < 2^32 -> 0 <= i < 32 -> Z.testbit (sxv v) i = Z.testbit v i.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros. rewrite <- (Z.mod_pow2_bits_low (sxv v) 32 i) by lia. rewrite sxv_mod32. rewrite Z.mod_pow2_bits_low by lia. reflexivity.
Qed.

Lemma sxv_cases v : 0 <= v < 2^32 -> (v < 2^31 /\ sxv v = v) \/ (2^31 <= v /\ sxv v = v + 2^64 - 2^32).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros. unfold sxv. rewrite swrap32_eq'.
  destruct (Z.lt_ge_cases v (2^31)); [left|right]; split; auto; pow_lits; Z.div_mod_to_equations; nia.
Qed.

Lemma free_assert_ok freed avail idx :
  0 <= freed < 2^32 -> 0 <= avail < 2^32 -> 0 <= idx < 32 ->
  Z.testbit freed idx = false -> Z.testbit avail idx = false ->
  Z.land (sxv (2^idx)) (Z.lor (sxv freed) (sxv avail)) = 0.
Proof. ltac2:(KReplay.run1z (kr_t_F_malloc_free ()) [] "#$sRp%1p%2p%3p%4p'2g0000S10Q!s%$g000Np,4CE__O1g0026!s4/BES1!s-$`S12g009eS13f3O2S14g00AiS15f3g00<ZS16g00=7S17g0071S18g007VS19O1O1S1:Q17Q18!s%1!sB$!s$%S1;O1S1<O2S1=O2O2S1>Q1>Q11Q14Q15f3Q1<O2O2g005VS1?g00_5S1@g011hS1Af6f4O2g012IS1BO3Q1?Q1@Q!s?$5O2Q1BO3g012ig013LS1Cg0046S1DQ16Q1:f6O2O1g013jS1EQ1Df8O1Q1Df7O1O2O2Q13!vR$2Q13f0O2S1Fg003XS1GQ!tS$4GS1HQ1AQ!sx+8O2O1S1If1O2!s?$!s}$:!s}%9O1O2S1Jf!s,$KO2!t{$?Q1@f0!sS$3f!u{$LO3i201bpB0120Q!t<+eS1M!t<%f:O1!t1+!t#$f!u$&!sw&Q!tf29O2O1!t+%Nf0O2Q1LO3!t-/Q1B!sc1NQ!t;+;!sa%!tI-2O!s$$f0!sk'g015BS1Of1!xb'!xI$PO1S1Q!wi$5gS1RQ15f1Q1QO2S1S!vw$Q!v'%TO2Q!sE%2!sE$!sB&!tD$!uF7:!uF$3O2!tt,<!s7'!u&+3!tt%!xu$f0!yg&!t'$Of;Q!zt$>iS1UQ!s%,!z\+S1VO1S1W!tf+;Q!s3%2Q1Wf;!s~%!s?$<!s?/<!u#;=!y/%Xf6!u&/?O1!s7%!s4$>!s4%!u&2=!t-&G!zJ$!ss$>O2S1Y!s6$!t:,f0f8!t&/AO1!s7%!s4$@!s4%O2S1Z!t,&i211z!x,$1!yz+6AS1[f>f7O2S1\!y$/f0Q!s`+!xb+6^!sR%g017@S1]!sT$0!s:$3Q1\O2Q1[f?!tU%@Q!sF+@f9!}c,Hf1!u',DO1f;!u'+C!s4%!v/,1!sg&Af:O3S1^g00;^S1_Q10fB!v-$FQ1S!t$+g00_US1`!t-,G!{10F!{1,!v0&21HpB1122i232Hn!s2$3i241n!uj$4!~k&BO2S1aQ15fC!yh&!|R%AfFfDO2S1b!vY-M!~<&!t>%E!t<+!}51AfE!sa%c!sa/Q1AfGfE!|y$!s\7B!t64fF!t1<!sS0Q1B!#5&$d!xA00>2S1e!sU%O2S1fQ1cf>O6Q1bf?O6!u?&EO1!t{%gg017cS1hfEfDg00i[S1iQ1:Q!#7|$jQ15Q13Q1:O2S1k!v\%!sB$!s?'=O2pB1000S1l!s/'m!sN'!s\$ng00jCS1og00j_S1p!t,%f1!u'$000i252Ha!u7$5S1qQ1nQ1o!si'!t-+!x9$5S1rf1Q1eg00DoS1sg00EUS1t!t='O2Q1keS1uO1S1vQ1l!#;x$P>S1wg00FVS1xO1g00P^S1yQ!s3&Q\S1zQ10!#4z${g00RXS1|Q10!sE$S6S1}g00SZS1~!s;'TES!w6$TdS21Q21g00UDS22g00UdS23Q!sQ&Q20Q!sG$Q!sB$VHS24!sB;lS25!u#%WWS26!{w$3O2S27g00X:S28g00XaS29!sA$9O2S2:O4g00YDS2;O7S2<Q!t,9Q!t$$Q2:g00YdS2=g00l4S2>!s<$!t9%:O2S2?g006SS2@Q1;O1O3S2AO4Q2;O7O7S2Bg00ZKS2CQ21O1Q2BO8g00]a!tA,2O2S2Dg00^Cf0f2Q!zK&`O!#6W%g00`5f0!}|%`O3dg00`a!ua%f1O3O4S2Ei264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!yZ$9S2F!su$1Q1FQ15f0Q!#@+%2G!s;$!~`$1O2S2H!#:n%!sE$!y}-9S2If0fIfEO2i2:7__arith!t;$:i2;6__sat2!s6$;i2<!s6%1!s6$<!s<%Q1jQ1mQ1qQ1rQ!zH'Q1w!z1$Q!z9&Q1{Q!y}&Q1}!w}9!y_8Q!xVEQ2=!xF'<O2!x1&S2JO7S2KQ!x/+KO8Q2DQ2E!w1%!v}%!vt%!vl%!vi3<!vi%LQ11Q!v_+<O2S2M!vb1f0fHfDO!vD%:!v4%!v@/S2NO4!#4@'F!#4@%2OQ1hfFfD!v_62FQ!w^$JfF!s}=Q!s}'!#<H'`Q1MQ2OQ1g!#6V'e!uR$2!s+$3f;f0f:f7O8i2=1!sA%=f!~D%?oS2PQ1^O1Q1fi2>2n0!sF$>f0O1i2?1rn10212012?00021112=10124!t\$0!s+$?!uZ$Y!#<W%9[S2Qf>f7!uX5p-0!y<rg01:BS2R!sE7f3O6S2SO7S2T!y#,<!y#Ci2@4__p!|{%@S2U!u+'1Q1Ff1O2Q2H!xv/!s+$@S2V!#AE$B!yD$fBf>O3!x2;O3O6Q1DQ1YO1S2Wg01:fS2XQ1Yg01<Y!#8j&Y!#9}%Y!#B5$Q1WO2S2!s<$pQ1:f>!};7!vz1g00R:S2Z!v|&!w+&!|iA7Q28Q2?!|a&!vK;Q1nf0!uW=g01=4!ts&W!tvEQ!tqQ!~V%7!#G6$2S2[!~l$!u%E5!s['Q1:O2!u6=!u#t!vr%!u,%!x4$\!tzD!xr%!sS$]!tx'S2^!t{I!|sX!#6oE!u,'S2_!|a,_!#6bG5f!ur'`!#6T%W!#6O3Bf4!#5P<O6O4O2O6i2A2H!#4U$Af!uF$2Q1Wf=O2!#3xn!v'@\!x=$:!v'+a!v'+!#4oQSQ2JO7!vi,!#@jC[QS2b!wN,O8!wBC!#4u$!u~'!vH$0O2S2cQ11f2Q2M!#@G%0f2Q1WO3!wX+!#571f0Q1afBf4f>O4!wi;!#Mv&!sp$!#Oy&W!u3$L!#:P&AfC!#Uq$!#X_/Cf!#:Z&!ts&3O!#Q`94O2O1!x\%M!#<K,!s7$!#Is'=!#ML,!u6$Ai2B2TA!s2$Bi2C2TF!s2$Ci2D2HI!s2$Di2E3idx!vQ$EQ11Q2]Q15!u8$<O!#UB,AfB!#RS%BO3S2dQ2d!u+%!s<&0Q2G!sR,1!sR/eQ1Of2Q!#7l$!#VO%2YO2S2fQ12Q2Y!#OW$!sB&3!sO&!s?$3O2S2gQ15f4!sY&hf0Q2hf0i2F2H!#:O$F!{x'2Y!#\j%=[S2iQ15f5!s\$g01>:S2j!tn,5!tn&`O3S2k!x1%g00<:S2lg00@eS2m!sc&S2nQ1:O2!#6z'3!sw%Sp-0Q2jp-0p-0g01?5f0f1O2i2G1y!tf$Gi2H1!vx%Hg01?!#Rc'Af6!tN,!tK%Q2lQ2mf6!tA&o!tA2f0O7i2I5lemm!#Mm$Ig01@I!u?$!~a1i!#;}+pQ1k!x>'!vu%S2q!#O8%2r!s/'s!#N\&!#O+$W!#O++!t7$5S2t!#N~/!sn%u!#O%/2vQ1vQ2rf4Q1uO1S2wQ1lQ2^i2J!#Go$5!|;$Ji2K!s6%!#>f$K!|]-Ki2L!sB%!|y%L!sX%O3g00?N!wS&Q2P!vN'YQ13O3S2xO!#W$&6g009HS2yg00@HS2zQ2YQ2oO2Q2l!vx&O2!~L'g00AB!s<&Q2q!#Jd'Q2lf7!uZ&{O2Q15Q2{!sb&!s`+C<!sJ&!sE$!tX$2!sh$!s4$2lf8!sh&|!{0&|!sI$!sh/c!sJ&Q2x!uH'mf9!s{&3!tt-DI!s='!sP,lf:!s9$f:!sO'Q2m!s:&!sG&;!s3'f5Q1eQ1sQ!#SX$!u@%Q2qeO1!#I{-!t~%}O2S2~!yg02pQ2sQ2tQ!xR'Q!xK$!#6\&!#i6%F6S30Q1xg00NfS31g00GnS32!sD%IiS33!s1%JRS34Q!s%-g00K1S35O1O1S36O1S37O1S38O1O2Q!sh'KP!s-%L9!s-&Z!#A?%Q!t#$Q37O2S39O3!sX%!s<'4Q!t#$2g00HW!tZ&@Q!#B#%8!s%mP!#j`+!s$N!u3+5O2O3S3:O3O3!{W$ORS3;O2Q!vr$Q31!uL18!v7'Q39!s@16O2Q!sm'Q!sh$!#>E%!s7$!#Xl,>S3<!sX$!s+$!#C_%f3Q!#Y&$3O2O4f1!sD&!s:%2O2f3!sP'O4O4!#L/Z!#DcE!#At$8!#f},2S3=!#Dm'!sh?3=Q2=Q!#XR%?Q2@Q1VO1O3S3>!#XB'!#@HB!s=9g00ZmS3?!uLU3>Q2bQ27!tO'6!#A3I!u}%U!v$$!u}+@Q2bg00\8!{5%\[!t0':O3Q3=O3!#A]'!#C#C!u&C8Q3@!w;+!#CsX!#Q\85O6!tLB@!x4$A!wy5!vPA[!w/$:!#DX,!#D\Di2M4__x!#V8$Mi2N4__x!#eS$N!#Dx0!#Rr'2!#rv&3AQ2fO2S3BQ2xg00a@S3C!#78%!#:3$3Q2yQ2z!#@t%f4!#9x+Q2gQ11f6!#@l$!#]G$!#8/%!#>6%f4!#Er3!#E~6M!s+$N!#F2+!tm$DO2f8fDf9f7f>f?fCO8!#FA$i2O7!#]s$!#Mx$Oi2P!#<g$!sG%Pi2Q!s6%!vE%Q!s<'R!s<%9!s6$R!sb'S2H!#=c$S!s+$?i2T1q!s1$Ti2U2H!w8%Ui2V2H!#>D$Vi2W2H!#=|$W!sa%i2X2H!#Lt$X!uz1Q2nO3Q1_!s9/10!#;O+0!#A`1!wx$1Q1e!sW-O2Q2of0O!tY%XO2Q2kg01@o!#cM$g01AM!#Bq%S3DQ1Bg01B1S3EQ1@Q3DQ1`f0O4f!#\q,`!#I,%_!s4'@Q1@p-0f0Q1oQ3Cn011200002!#A~'=g00m`!#lQ$6Q3CQ2iQ3Cf0!#Oc%Si2Y3He!vX%Y!tw'!#F^+n20010!s#$2!s-$11000i2Z1o!sS$Zi2[2H!#z>$[i2\2Hv!s2$\i2]1!s1%]!vQ$GQ2eQ2f!yb4]f0fFfBf3O3Q15fF!#>P$3Ff1!s=+3F!#LN$fH!wI'!#Kp,2YO1S3Gf@O2S3H!#p6%0!s5%I!#Km%HO1f@!#Km/!#u@'0fG!s{0!si+If@O2Q3I!s[4Of?Q!#x[,!s3'2Q1Wf?!#Jo,@!s?/@O!#My03GfAO!#Mm%fJ!s2%AfIfAO!#xB2A!sm%!y'%!s`%BO2S3JQ1B!#s7'Q2Y!s<%K!s6$?!$#-%!#r''S3L!sR'[Q1WfBO2Q3L!#3`,!ti%[f1!#sc'!#Fq'f2f1O3O1S3M!#3G&!s@'1f0O3O!se-2!#P}'!#I\%3NQ3M!sF,3f2!sF0g01BM!tC%f0!z%-!{'%!{%'G!s+$!xk%0Q3!#3x$G!s+$Hf0Q1WfC!#DiF!sf$!#WDT!#Yt+!#<rV2\!#8i06!#Z_F2`!#4;&Wf1O3Q!#8&&!#7%-f0fJf8!#Za/!#60$J!s+$!#L5%i2^!#6<$!t8%!#]i$Q!#d]%WQ3KQ2Q!y#$!v_H!sf'!t65!t+1O6Q3JQ1h!zU$!waI!#a%B!#C[[!#B^'!#?^D!#>81!#ad:1Q2u!#N?&=O2!#cc1!v;B!zg~!zg,!sH;<!#qc/!zHJ2HQ11Q3A!#Y7$!#Z<$!zM8If7fH!#kP/!y?C4O6O4!~|'BQ3J!#:z+!$3I/f0!#6$%MfD!#6$$LfDO2S3OO!$$m2f!#5z%CO2S3P!#<k'W!sF$S!#cJ,AO!#Qi$~g01BnS3Qf1Q1!#YZ$CNS3R!#59&!#UE$3SQ2PQ3S!#MT$!sC'!#S9$S3T!sC$T!#5`+Af3fF!#7m,!#Bq%!sT%U!#`<&3!tO%!s[,1fI!#5u+12\!#<,&!#Uz&13O2Q2q!ts%nS3VfHO!#\z$\f4f0f3O7!#>2$!u^$2PQ3UO1g01DNS3Wf4fG!~DIUQ!#pp&!#T|$f;!#UG$!xFKg01E7S3Xg01E\S3Yf4O1Q1W!#<X%0!#[^$f1O2S3Z!#We$f2!#bP%!$9q%5Q3Yf3!$0a$!#9@&[!s=&2!$:N&5f3!s\&2O2O2S3\!#:>%3\!sQ&4!$7`$!#9b'F:f2!#:S$f1!#9d9!#9j&0i2_1!#^1$_S3]!#9r&ZQ3[!{]-!s+%_S3^f0!#^R4!#WiA!~@T!#9vW:!#Oj:!#3':T!#LbI7Q2=!#k_,3_!#j?JS3`!uy'!{~$0!{~$!#;''!#~L$!#LU$a!yB&!#3y7!#K?$S3b!zj%<!zj%<f8f;!#jU/!#78e!#|<sS!#raF!#:Y'S3c!#QA,3c!#nGP1f1Q2}!|@%1!vC$!vd5!#N}'<!va$;!#7mP!s-$W!#:y}!#rS+2a!#:UGc!#84%1!#uN3Nf<!#AkB!uS05O4!s~$!$',%`1sn200112`!$''+1!$''&`!#73$!#7^&!#8+2D!#F{/!#Lm$!$GZ9AQ3G!#;&$d!$<}$!#;25!s_73dQ1d!sN0g01F`Q3PO1Q1AfKfCO2f0fK!#4X~Q3c!#3mN!$3^;3c!#vuLS3e!t}&2}Q3aQ3B!#38<f!#38$RQ1=O2fRf;fN!#38NO2O6!#?k$!vj%L!{`H3eQ!tG'S!tG%Sf<fO!tGSi2a2Lg!s6$!#:=$S!#TU31!#TU&!sL$Z!$F'%Q2X!#>?I!tx-N!tx%Nf7fJ!tx0^!tr-K!t~5!vA%DfH!tF%H!tFSO!tF%Of8fK!tFS!s0$X!s+$Fi2b3Hl!$=2$!#WK$A!s+$B!s+$C!s+$Df?f0f;f:f9f1O!t5%F!sR%!vyC!sL$2!#E+'Q!#|9$G!#F@<!$NZ&5O!#|1&=!s4%!#FG8!#|x';O2S3gO1S3hf4O2Q3WQ3hf4!#8-$!#DL&Df0!#f&$iQ15!s5&!$4>&QO2S3jO2!sR,1!#n_%gUS3k!$ZV%f0O2!#AQ;!#5%%3i!#ZV&!tj&<O2S3lO!$?Z$AQ!ss+Q3gO2!tm,3h!#C`%hQ3j!ue$3QQ1DQ3lO1S3m!#F[$!#H%&Q!s7%3S3nQ2PQ3n!#HG/Q1X!sD&o!sD$oO1!#Cx$Q2WO1f7O2!#HC&Q2W!sP&p!#HD/!#DN$0O1f9!#^+%1!#zm4fAO2S3qQ1kQ1!#?p%!ui&C!#Ls2S3r!#zm-fD!#zl33s!$Jl0!sn$DO2S3t!#:B/5S3u!#|<&!w{$vQ!$L\+QO!$L\&3j!#G@+w!s/'x!#|A0Q!tS5y!tS0!sk,!tI'zQ1vQ3w!}G$2Q1!#L4%!up-G!up,S3{f7!#|f$3|!$4yy!$7,$QO2!$1|03}!#AD+!$5%H!}T$0O2S3~Q3Z!#>R1Bf>O2S40!#3n9!$0F/!s+$!#4$5!z?&13!$Xl$e!}r,?O2O1S41!#QC$!#N]/pO1Q3XQ3YQ41O1Q1Qf8Q3]Q3^f0!sf,@O2!sB$!z_6BO2S42!y7+fC!y6,t!z_243!z_0E!y2444!z_6E!{O0!sM$5Q3vQ3xQ3yQ!yE5G!yE2H!yE-46Q!y>%3`Q!#I'%!u[,J!vC%7!zR$Q47f;!$4k1!wWV!vM-42Q43Q44Q!u5;!tk'!#I`~!#I`<!#y-/PO1!#vL'S48!#Ip,48!#IpT15f0!#6o&15f1!~S3!#Iw1Q47!wF%!$G:0!wDT!x&&F!wL03qQ3rQ3sQ3u!wL93{Q!#3Q]!~t/}!~tG3~Q1T!v&/Q!~baO5!t&$>!#>u'!#JD;212AO4!~n&2!#CHDA!#Y$%Q3Vf1O1O6Q1Kg01G@Q!$m&/f1!$Kv$AQ1CQ1IQ1JO2f1O2g01Gb!s7%!sI%!tF$!#?R$4!#?Z%!#AI/i2c2H!#Aa$ci2d2H!#AG$di2e<CEIL_RANGE__!tn$!$Q^$Ei2f5avail!s5$fi2g5freed!s5$go").
Qed.

Lemma sxv_zero v : 0 <= v < 2^32 -> sxv v = 0 <-> v = 0.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros. destruct (sxv_cases v H) as [[? ->]|[? ->]]; lia. Qed.

Lemma add_bit_nocarry v idx : 0 <= v < 2^32 -> 0 <= idx < 32 -> Z.testbit v idx = false ->
  v + 2^idx < 2^32.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hv Hi Hb.
  assert (HL : Z.land v (2^idx) = 0).
  { apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.bits_0, Z.pow2_bits_eqb by lia.
    destruct (Z.eqb_spec idx n); [subst; rewrite Hb; reflexivity | apply andb_false_r]. }
  rewrite (Z.add_nocarry_lxor _ _ HL).
  assert (0 <= 2^idx < 2^32) by (split; [apply Z.pow_nonneg; lia | apply Z.pow_lt_mono_r; lia]).
  apply Z_bounded_by_bits; [lia | apply Z.lxor_nonneg; lia |].
  intros k Hk. rewrite Z.lxor_spec, (Z_testbit_high 32 v k), (Z_testbit_high 32 (2^idx) k) by lia. reflexivity.
Qed.

Lemma sxv_congr v w : v mod 2^32 = w mod 2^32 -> sxv v = sxv w.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros E. unfold sxv. rewrite !swrap32_eq'. f_equal. f_equal. rewrite <- Zplus_mod_idemp_l, E, Zplus_mod_idemp_l. reflexivity. Qed.

Lemma lor_sxv_mod32 f a : 0 <= f < 2^32 -> 0 <= a < 2^32 ->
  (Z.lor (sxv f) (sxv a)) mod 2^32 = Z.lor f a.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros. rewrite <- zb_land_mask, zb_land_lor_distr_l, !zb_land_mask, !sxv_mod32, !Z.mod_small by lia. reflexivity.
Qed.

Lemma addw_word x y : Z_to_bv 64 (bv_swrap 32 (x + y)) = wz (sxv (x + y)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold wz, sxv. rewrite Z_to_bv_mod64. reflexivity. Qed.

Lemma sxv_eq_iff v w : sxv v = sxv w <-> v mod 2^32 = w mod 2^32.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). split; [| apply sxv_congr]. intros E. rewrite <- (sxv_mod32 v), <- (sxv_mod32 w), E. reflexivity. Qed.

Lemma free_all_test freed avail idx li :
  0 <= freed < 2^32 -> 0 <= avail < 2^32 -> 0 <= idx <= li -> li < 32 ->
  (sxv (sxv (2^idx) + Z.lor (sxv freed) (sxv avail)) = sxv (2^(li + 1) - 1)
   <-> Z.lor freed avail + 2^idx = 2^(li+1) - 1).
Proof. ltac2:(KReplay.run1z (kr_t_F_malloc_free ()) [] "#$mep%1p%2p%3p%4p'2g0000S10Q!s%'g000Np,4CE__O1g0026!s4/BES1!s-$`S12g009eS13f4O2S14g00AiS15f4g00<ZS16g00=7S17g0071S18g007VS19O1O1S1:Q17Q18!s%1!sB&;O1!s/%<O1S1=O2S1>O2O2S1?Q1?Q11Q14Q12f4f3O2O2Q15f4Q1=O2g01>:S1@g005VS1A!uI%46S1Bg009HS1CQ1BQ16Q1:f6O2S1DO1S1Eg013jS1FQ1Bf8O1Q1Bf7O1O2S1GO2S1H!s9$g00>LS1I!se%Q1Cf5!u:$9O1!tT%!s2'S1JO1O3Q!tN'<:S1KQ1HQ1>O2S1LQ1KQ1J!s4$O3!u'$HEp-0Q1@g01I?!s^%!tv$!t|-7O2S1MO1S1NQ!tw%9!tw%8!tM%S1O!s6$Q!to/6!tc/PO2S1Q!s8/R!tu,!tb$O!tb$!s1$R!t{&SO3f0!sI'CQ1Ff9f8O2S1TQ1MO2Q1RO3S1UQ1Ug01J0!u=$UO2O9i205lemmapB0120g01J\!uz$JO2g00;^S1V!tF'CQ1E!s/$G!tD&WO2!tY&0Q1@!tM%f0Q1SO3!t,$i211z!t#$1S1Xg003XS1Y!sT$Ff8!vJ%Z!sc/!t5'Nf0!t%+!ss'!sn%Q!t]0K!t`$!tZ$[Q1Z!sZ+XQ!t5&KQ1D!tq4!sd%f0Q1T!t4:g00i[S1\!z>$Q!s-$!zw$S1]Q15Q13Q1:O2S1^Q12!s4$!sB$_!sB'>O2pB1!}k$`!s/'a!sQ'!s_$bg00jCS1cg00j_S1d!t0%f1O3pB0000i222H!w[%2S1eQ1bQ1c!si'!t-+pB1!sF$ff1g00>2S1gg00DoS1hg00EUS1i!tB'O2Q1^eS1jO1S1kQ1`g00P>S1lg00FVS1mO1g00P^S1nQ!s3&R:S1oQ10!s3%XS1p!s3'VHS1qg00SZS1r!s;'TES1sg00TdS1tQ1tg00UDS1ug00VlS1v!|t%WWS1w!wK$3O2S1xg00YdS1yQ!s<&!v=$zO4g00YDS1{O7g00]aQ!t6&Q1uO2S1|g00^Cf0f2Q!ui$_5S1}g00_US1~O2!xV$}g00`5f0f!ur$~O3dg00`a!tJ%f1O3O4S20i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5Q1^f0i267__arith!s<$6S21i276__sat1!s9$7i28!s6%0!s6$8!s<%Q1]Q1aQ1eQ1fQ!wM$!}A$0Q1l!w<$Q!wD,Q\S22Q10f1O2S23Q!wD,S6S24!v/,sQ!w5$Q!w0$UdS25!sB7Q1q!s=9v!tM$xg00X:S26g00XaS27!s<$9O2S28O4Q1{O7S29g01:BS2:!sp7f3O6!ws$ZKS2;Q1tO1Q29O8Q1|Q2!u{%3!vq%!vh%i294__x1!{J$9i2:4__p!s4%:!v3'1!{X%f0O2S2<f1O2!s7&!v2$=!{k-9!s+$:f0Q12f:f9O2f:f5O!t@%6!wC%!wO/O4!}c'DO2g01=4Q1:f7Q1P!wi1!~a$!u}$>Q!~M'f:O2!sd'6Q1:f;O2S2?!}K-000S2@!}k'dQ1:f<!~:,!~4&2A!~41!sq$<O2S2B!~>22C!yB$!tJ$;!tJ+!sM,S2Df4Q!~9$2EQ1`!yd3Q!}}&!yZ'!xzB!}?%!#9v'2FQ1yQ1z!xu&!x>;!td$!s[%!}|$f!sJ%6i2;!{o%5!s6$;i2<!s6%!sd%<i2=!s6%2!s6$=!s<'>!s<%!t+%>!sb%!wb02>Q2@Q2AQ!v=%2DQ!us&!#AY%F6S2GQ1mg00NfS2Hg00GnS2I!sD%IiS2J!s1%JRS2KQ2Kg00K1S2LO1O1S2MO2S2NQ!sV$Q!sQ$Q2KQ!sD$2S2O!s9'LO2S2PO3S2QO3g00ORS2RO2!wI'O3!~1/>S2S!s\$!s+%!~=$2O2S2Tf2!wk'O4f!ww+O4!wy+!~P9Q!~KYQ26Q!~A&!zz$U!xJ+!s^?2U!s^$!~n'O7Q!~F'!t=Eg00\8S2V!sn$8Q2FO3S2W!sp'!#3';!~{'?4__x!#=3$?!xO%Q11Q2=Q12f1f0!#:}$!|U%Cf1!z{/X!|Z0!#3,$?f0f>f=f9!~~0;!z8%!zD/!z:S!#4f&!#7v3!x`'T!xJ/S2Y!xMZ!#7$94O6S2Z!x3B8!xk-8!vE+[!xCR28Q1yQ!x>&[!x>$!x;J!x3%!#8600Q11f2Q12f0f!#Ht%5f1Q1Cf!#H~,!x77!#8D,Q13f>O2S2\f=f>f9O4!xJMO6Q15Q1MQ1QO2g01LP!#Hh%7!ya/]Q1=!#8l5:O2S2^Q1^Q2D!#76&_!#8J/=!#8J4`!#8J5=O2S2a!#8J2b!#EV&Cf;!t\/cO2S2d!#:3'Q1Cf<!#LW0!#:@+Q1Cf=!sc/e!vm0!u%$f!u%/Q1Cf>!sW/g!u95h!u95Q2gO2S2i!u:3j!#:^'Q2e!#:_+!sN+S2k!|O$!x3$?!#<L1@O2S2l!sQ,mf7!#;2%nQ1`Q21i2@!#8z$!#=x$@!x`Gi2A!sZ%!y6%A!s`%!~B1^Q2_Q2`Q2bQ2dQ2fQ2hQ!uA%!t}%2mQ!tQ%!~N73!~9C!|mF!#<x%!y-$o!#7I&!}UIW!~D$o!}JJ!t5$5f!t:%Q12Q2X!s1$!}#/f0fAf<O!#=<$6!w0M!v~/O5!xR$!yA%]!#N;%g01M7f;f:!|j6;O2S2p!#BX+<!yS,a!{#3q!}&0>!zo5r!}&6>O2S2s!zn3t!}&'!#XJ$<O1S2uO1S2vO2S2w!}',2v!|w2!sH%x!zl,y!s/'z!|n02v!tn5{!tn0!sk,!td'|!td&!|s%}!~Y0?!}c/~!~\5@!sF-30!~\431!~\3A!sW/2!t{433!~\632O2S34!u-235!~\,30!ti+!sN,S36!|]$y!|]$!xV$C!~b2D!u$,S37f:!~_%38!}4\!#<G:9!}NFg00l4S3!|D%zg006SS3:!y=$O3S3;!#<9'S3<!}e+!t?_Q!t:'Q3:Q2uO1!#<[+!~9DS3=!#<N$Q2<!~B&!#`3$3>!#Ay&5f1!z+$!~N1S3?f0fHfC!~Q'i2B7!#Ha$!t;%Bi2C!s7%3!#Mk$Ci2D!s7&!~~%Di2E!s7&!tb%Ei2F!s7&!ty%F!s='G!s=&!#JC$G!se'H!s=&!#8$$H!t5'I!s=&9!s7$I!t]%!#7c0pQ2qQ2rQ2tQ2wQ2zQ2{Q2|Q2}Q31Q33Q!zT%!z8/37Q!yg%3=Q!ur$GfB!#5E/B!tM%!tj%!u/%!u;/!u0/!t}/!tr/O4!#R3'Q1Ff;f:O2S3@!{T%3@!wM&g01NZQ1=Q1Ff<f;O2S3A!#5s5<O2!#5p+=!#5p+s!~;1!#5m/?!~$3!#5j5?O2S3!#Q:1!vc0!#45%~!tN%36!t65Q1CfB!#3H-C!tFEQ3CO2S3D!tG2!#3B+!#@c+!sK,S3E!#3B2D!#3B1E!{@,!xO&!#R}`x!#<I/!#Rm<_!#R`&!xi%S3F!yVe!#GT'!yZ,!#Lm'!#X{&!~;$GQ2=O2S3H!wb'!~I$2!yI$!s`'2f!#G|,S3IQ3H!sC,!sn$!sC'g01PC!t8%f0n20010!s#$12!s-%0i2J1b!xG$Ji2K1!#c?$K!t|&3I!x9$J!s+$Kf0f=f<!{56!{$$^Q2\!xS'B!{->@!yf@!#D]+!z|<!#:$$^Q3E!z|9C!z|/J!z|GJO2S3K!z|<!#:q+!sK,S3L!z|3E!z|2F!z|3p-0!#Pu=Y!#V/}!#P2&S3MQ2Z!#Ea,!#<RS!#Qv95O6!s|/!se<3MO7O8!#PwNi2L4__p!#V@$L!va11Q2=!#gJ$!s0$4!s0%3G!wW&3O2S3N!zI1!#Q94!s+$Lf0Q15f!#s:$Q15fI!s0$fIfJfDfEO6!~n/!~keO3i2M2H!uw%M!uB$2Q1=f0O2S3OQ1YQ1}g014eS3Pg011hS3Qf>f!{8$RQ3Qf=!s2%SO2Q1}!#jR$f0g012IS3T!{W$12J!sn%Q3T!sJ+Q3Pf0Q!sr$2O2O2Q!sSBQ3Tf0!sM2g!sM%O2Q3Sg01PgS3UQ1=f=f1!~y6>O2S3V!~|$m!|H'W!~n0A!#Ex4X!#:y5A!#@t12S3Y!~{72O2S3Z!~~$L!t?'[!#3%2D!#3%-\!tO5]!#3+6\O2S3^!tS3_!#3/,J!#3/+!sN+S3`!#3/2F!#3/1G!#7r-aQ!#9dfS3b!wS03VQ3WQ3XQ!vS23ZQ3[Q3]Q!u>%!tz/3aQ!#Ht]!#Gf,3<!#FhDcQ10Q!#FV0!#Fk$!}l/S3df0fJfEO!#Cbq!vI~!vIF!#Jd@o!#f8/S3e!vv,e!#UsF3O!#3b%1!vk1!#dw$!vhsS3fO6O6Q3RQ!~t%>f1Q!zJn3cQ!xs$KfF!xst!u1'QQ1F!v:%f1O2g01G@f>!#a@$O6i2N2Hk!v}$Ni2O1!s1%OO5Q15Q3A!#96$!#i`%!#VU$cO!$$Q$Ff?f!$$]&YQ10f!$$h7!#v$$!$+S&I!#dt-S3g!{{%!$,$'Cf1f3O2Q3gO3O!$%7+?NS3hQ1Cf2!$&k$!$1}4!s%a2u!$2]$!s$QS3iO1S3jO2g00?o!u:&3jQ13O3S3kO1S3l!uP,!#xx$3mQ1Cg00@HS3nQ3jg00@eS3oQ3mQ3j!#Gd$K!s3,O3!{I%g00ABS3p!s@'!#7<&jO2S3q!#HS,!w;$4!#HG$r!sF&s!sV%3s!s{&!sy+C<S3tQ!sN&!sI$!u3$2S3u!sy$!s7%!sy$5!#?c$v!sy&wO2Q12Q3w!sV$!sy/cS3xQ!sN&Q3k!v4'oQ1Cf6f4O2S3y!t>&3!uT-DIS3zQ!sA'!s^+!tK%7f5O2S3{!sC&{!s^'Q3oQ!s<'!sS+8f6O2!s:+3hQ1If8!z3,!sj&!w_+If9!zP/|Q1CQ!w`$!t'$|!w[/|!w[2Q3p!s;'Q!wK3If:!s}/}!vV&!#^M%3~!wQ0Q3tQ!sI&Q!wA3I!#k1/40!so%4!$#f%41!wG0Q3xQ!sI&!wB1I!#kW-S42!wH3Q3zQ!s<'!wC0I!#ks/4!z1%Q4!s_-oQ!s<'!sY+>!w5310f5Q1gQ1hQ!$1}$!vt&3qeS44O1!#[Z-!sA%f=Q!s?'!#?J$8!vX$f8!vW'!#G[+!s%12GQ1mQ2HQ!#|L&KPS45!s1%L9!s-&Z!uG+6Q2OO3Q2PO3S47Q2RO2S48Q!#}D&GBS49!#|g3!s%8MO1S4:O1S4;O1S4<O1S4=O1S4>O1S4?O1S4@O1S4AO2S4B!sz&!th$Q46!t'&4>O2S4CO3S4DQ47O3O3!uA/HW!#~o%@!xF$jO2!u/&E!su92KQ4AO1S4FO2S4GO3S4H!uC04?O2S4I!s:1=O2!s71<!s73:O2S4JQ2NO3!s$,!vZ$O2!wG&!vT+!ta+4BO3S4K!s='CQ2Q!uV0Q!u<,G!sb4IO3S4L!sb-!t]/;O2!up-NO3S4M!tf<8!to4!ta-!w92!ta,!vn,FO1S4N!v0+!tz,!xA+L!v70!v5;!sU+D!v#=!tD,N!|Z$!sE&!x22@!s@,IQ!up7!$+-'!sA-!#~K1!$+3,4O2f2!s806O2f7!#~j+O4f1!sF05O2f3!s807!sX3!$+l[3M!#D}A[!#tL+!#5p$O!#~}4!tA;!$9p:Zm!#FVT4Og00[QS4PQ1x!tQ'6S4Q!#u|Gg00]>!uF$7!s4%>iS4RQ1!$Kh'4SO2S4T!$-+$4UQ4P!$%$$g00\[S4V!tQ%!$&'%4RQ4SO1O2O3Q2[!$%E-!#Xu[!#m0E!w@dQ!vKJ!$'r&U!ue,!#7u&WO3!v9+Q!v4218!v4-8!v4N!xfAW!ur0!w$Z!#^2E4!$3i&!#]I:9!#]I0!uBWT!t7$!uBK!wjAU!v6$T!srg1xQ1yQ!$8%+!sr&g01RM!thV8!y9$!#ay&!z%G4WQ2U!yq%4!tT'!#a-$!s$1!#a<Fi2P4__x!#\m$Pi2Q4__x4!s4$Qi2R4__x!sV%Ri2S4__x6!s4$Si2T4__x7!s4$T!s+$:!#A<;!#Vu,!#BI&kg00a@!#Z4%4X!#F~+!$Ta,!#F{'f8O2f3!#Fi,!#be%5f2!sw'!si,Cf7f6!sc/9O2f4!sc/5f6!#D7%!#CU&7O2!#s;$2f:!sA&5f:!$DA+!s0%!$T7&9f:!#P3-;!sa$43!#P3$1!#d:-!s+M!#dd0P!s+$Q!s+$R!s+$S!s+$T!#e&$!#d|$A!#Q1t!s%53iO1!s$d2f4f;fBfCfAf3f:f2f9f1f@fDfEfFfGfHO!$/,$6i2U2H!$ON$Ui2V2H!#V}$Vi2W2r!{0%Wi2X2q!s2%Xi2Y2H!#{2$Yi2Z2H!#|^$Zi2[2H!#{a$[!sh'\2H!#|2$\i2]1r!s1$]i2^1q!s1$^i2_2H!|0%_i2`2H!|B%`i2a2H!#X[$a!th%!s+$MQ1Kf!$0v'S1!s2$!#|X0!#dl-kQ2y!$Gm-!#J81Q4J!#A}&NQ2P!#Af'!$Fl4!#AZ/!#@b%f2Q2T!$F]P!#3m@!#:@'!#:j%1O2S4YQ26Q!$'K'!#75`!#=9$Y!#75m8!sr33<!#5\L!#4V&2!#dG%Q15f1f!#|E'!#ok&3NQ15f3!#dj2!}~8f0f8f9f<f=f>O!z7%!$+&%!s+$!#^~;!#^D$b1L!s5$bi2c1Y!s1$ci2d1X!s1$di2e3HL!{&%ei2f1!#_W$fi2g3Y3!zk%gi2h2X!sb%hi2i2X!|g%iQ1[g01STQ1DO1O6!$a%&E!$`v+g01UG!s8%Q1>O3O6Q1Wg01Unf8f!$Ya5!#an'<f7!#an/!$Up/!s^>;f6!s^=O4O6Q1Lg01WeQ1!tf%!tc$O2i2j2HL!x2$ji2k2HI!s2$ki2l2HA!s2$li2m2HF!s2$mi2n<CEIL_RANGE__!t/$ni2o2li!sH$oi2p3idx!s3$pi2q5avail!s5$qi2r5freed!s5$ro").
Qed.

Lemma le4_congr (a b : word) : bv_unsigned a mod 2^32 = bv_unsigned b mod 2^32 -> le4 a = le4 b.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros E. unfold le4. rewrite <- (Z_to_le_bytes_mod 4 (bv_unsigned a) 32), <- (Z_to_le_bytes_mod 4 (bv_unsigned b) 32) by (cbn; lia). rewrite E. reflexivity. Qed.

Lemma free_store_val freed idx : 0 <= freed < 2^32 -> 0 <= idx < 32 -> Z.testbit freed idx = false ->
  le4 (wz (sxv (sxv (2^idx) + sxv freed))) = le4 (wz (freed + 2^idx)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros. pose proof (add_bit_nocarry freed idx ltac:(lia) ltac:(lia) ltac:(eassumption)).
  assert (0 < 2^idx) by (apply Z.pow_pos_nonneg; lia).
  apply le4_congr. rewrite !wz_unsigned by (first [apply sxv_range | lia]).
  rewrite sxv_mod32, <- Zplus_mod_idemp_r, sxv_mod32, <- Zplus_mod_idemp_l, sxv_mod32, !Z.mod_small by lia. lia.
Qed.

Lemma sllw2_word e : 0 <= e ->
  Z_to_bv 64 (bv_swrap 32 (Z.shiftl 2 (e mod 32))) = wz (sxv (2 ^ (e mod 32 + 1))).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros. rewrite Z.shiftl_mul_pow2 by (apply Z.mod_pos_bound; lia).
  replace (2 * 2 ^ (e mod 32)) with (2 ^ (e mod 32 + 1)) by (rewrite Z.pow_add_r by (try apply Z.mod_pos_bound; lia); lia).
  unfold wz, sxv. rewrite Z_to_bv_mod64. reflexivity.
Qed.

Lemma addiw_m1_word y : Z_to_bv 64 (bv_swrap 32 (bv_unsigned (wz (sxv y)) + -1)) = wz (sxv (y - 1)).
Proof. ltac2:(KReplay.run1z (kr_t_F_malloc_free ()) [] "#%L+p%1p%2p%3p%4p%5p'2g0000S10g000Np,4CE__O1g0026!s4/3XS11Q!sM$46S12f1O!s5&5VS13g0060g006SS14g0071S15Q!s%1g007VS16O1O1S17O1S18!s2%9O1S1:O1S1;O1S1<g008;S1=Q1;g008aS1>Q14Q!sN%?g009HS1@f0g00LZS1AQ!s{$2O2O2g00:CS1BQ12g00>LS1Cf2g00=7S1D!sN&S1EO1O1O3i201zpB0120g00;^Q1<Q!tD'<:S1FQ1>Q1?Q1@Q!s2'f!sf$Gg00<ZS1HQ1D!uS$!uK&I!s6$:!t3%JO2Q!tj+S1KO2S1LQ1JO2S1MO2!t;$3Q1<f0!tC%!t2+Q1EO2!sO&NO2O3i211b!tv$1g00=UQ10!ty+O1S1OQ1OQ1M!sg-Cf1Q!uf-PO2S1Q!sy$g00>2S1R!sj%pB1000Q1OO2Q!xN$Q1C!sm$@Q1KQ1HQ!uI$g00>iS1SQ!s%,!ug&T!s,%U!t5%VO2!sZ+!wt$O2S1WO2Q!s@%0!uf$0Q1Ff0!uU&XQ1NO3!wI%!tO2f1!s]&!sg7!tu-@Q1X!w-,!sZ4!wL$!t2;Q1P!t3L!s5,f!t4:!tRAX!tR'g00?NS1Y!t,<1!yl'!s%k:!{U$!s$LS1ZO1S1[O1S1\O1S1]O2!ta'!s6$^O1S1_O2Q!s@/!s%~Q!t@%`!u1E!s$;S1aO1S1bO1S1cO1S1d!ww1!u>$!uH,d!|6$?oS1e!x|'dg009eS1fO3S1gO1S1h!sA'!y<=!s}5!tC<S1iQ1@g00@HS1j!t>%@eS1kQ1i!s`$O2!s~$!s3'O3!}r%g00ABS1l!s@'g00AiS1mQ1f!s6$S1ng00BES1og00B`S1p!sA$!{D=3!u-Rq!t6&rO2Q1mQ1r!tp&!tn+C<S1sQ!sN&!sI$dQ1fO2S1tQ1o!s7'!t_=4!t_Ru!t_&vO2Q1pQ1v!t<$!t_/cS1wQ!sN&Q1g!x7'k!tQ<5!tQRx!sG&f!wm-DIS1yQ!sA+g!#3nD6!tDRz!sG&z!tD'!uI$!s<'!t9@7!t9P!sx,!#4t-Cf8!#9k+!sX9!|B5Cf9!s[<S1{!sJ$j!y7$kQ1{!yq&!sc$!s3'!uc,l!s;'Q1n!yp$!{Q5Cf:!t=>|!yP&}O!zf%}!t1&!t/'sQ!sI&Q!zy<Cf;!t/>~!t/%20O!zY$20!zY0Q1wQ!sI&!zT:Cf<!t+=21!z43Q1yQ!s<+!z/8Cf=!sw>!w}&2!w&-kQ22!yg9Cf>!sq2S23!yJ:!sU$?!tH9!#6q'_!u@$S24O1S25!s<'!sa$@!t846!y@'_!tr$6!ss$O!y@$!s3+!y@/!s;&Q!#6$%_O2S27!yK1!t8$A!t848!sT&9!sd%29!t+&!y;,!sI&!t&$!u;$2S2:!yF'_!t&,B!t&4;!t&&<O!y6%<!y64!sI&Q24!y6-!st$C!st4=!tU&!x~1=!sg3!t]'D!sg4>!sQ&>!xn0!s<&!sa/E!x99!x[+!#3s0F!z#2!#3s<!xe0!sk1G!skFS2?!y,1?!wr&!y,$!s3'!y,0!s;%Q!xz6!tM1H!tMH@!x>&AO!yB%A!tA&!yB-!sI%Q!y76!t?1I!t?HB!t?&CO!yW%C!yW5B!xn3k!t<6J!t<HD!sG&!yw1D!t/3!uE7K!t/HE!sq&E!z?0!s<&!t%;L!t%F!sh,!#:`+fM!s_9!#:S2fN!sN2S2F!y}'d!to$F!s`$O!y}%!s3'!y}0!s;%!#:F:fO!t04G!sW$S2HO!y`%H!s|&!y`-!sI%!#:9:fP!sz4I!sz&JO!yC%J!yC5!sI%!#:+7fQ!sw4K!sT&!x~1K!sj3!tc-R!sj4L!sT%2L!xa0!s<&!sd2S!ww9!#3}%fT!sE-!#3P,fU!t9&M!~{1M!sP$O!w|%!s3'!w|0!s;%!~{5fV!sx&N!sG$S2OO!wl%O!sl&!wl-!sI%!~N5fW!sj&P!sj&Q!w\&Q!w\5!sI%!}y2fX!sg&R!v/&!wL1R!sZ3!tC$Y!sZ&S!sD&S!w<0!s<&!sT+Z!w6/0f5Q1Rg00DoS2Tg00EUS2U!#<<&!vE$eS2VO1!vK+f0!v5$f0!sH&f=Q1RQ2TQ!s]&!|B&neS2W!s]/8!s]%8!sH&fEQ!s}1@!sF%@!s}'M!sF2!|B%fH!sF'UQ!t-1P!sF%P!t-']!sF2X!sF%X!tp+0!s%Gg00F6S2Xg00FVS2Yg00GBS2Zg00GnS2[!sI%IiS2\!s1%JRS2]Q!s%Ug00K1S2^O1O1S2_O1S2`O1S2aO1S2bO1S2cO1S2dO1S2eO1S2fO1S2gO1S2hO1S2iO1S2jO1S2kO1S2lO1S2mO1S2nO1S2oO2S2pQ!t~$Q!ty$Q2mO2S2q!s:1fO2S2rg00KPS2s!uH%L9S2t!v+$!#6{&S2u!sW'dO2S2vO3S2wO3O3O3Q2Z!sB'^O2S2xg00M8S2yg00MdS2z!sp$!#\k$g00NES2{!sT$!t1%!~Y$6!s4'D!sP$5!s%~15Q!#^Q/!s%eUO1!s$QS2|!s,%}O1S2~O1!s$]S30O1S3!s4%2O4!wU&!xP/!z,%oO1S32O1S33O2S34!sJ's!s+$uQ2qO3S35!s=4!sj%jO2S36O3S37!t'1cO2S38!sV4aO2S39!y6%!y:+xQ2yQ!x},!#eV'3:Q!y$0_O2S3;!y'3!vK$3<O1S3=O2S3>O4O3S3?!uf933O1S3@O1S3AO2S3B!sJ032O2S3C!s:'!{y'!uS,!uE2gO2S3DO3S3E!sH'vQ38!uV,O3g00NfS3FQ!#3$&HWS3G!#33%@S3H!uQ,IQ2xO3S3J!tE'G!s+$!sH%dO2S3K!uB-^!}6$3LO3S3M!tn:]Q3AO1S3NO2S3OO3S3P!sP33!vL$Q!sg:nO2S3RO3S3S!vk1lO2S3T!s:1kO2S3U!u3'D!ss4eO2S3V!v;/!vA+ORS3W!#9\$Z!tp4BO3S3X!v36!x_%YQ3CO3!sE1YQ3R!s:5!{2%!t/'36!u51hO2S3[Q3D!tj/!z_63:O1S3\!zZ1DQ1`!#Ed$!z\1!zW%]!};A3NO1S3^O1S3!xw$`!uy1!#6q&3<!xa%a!v1$!sJ03a!u{/!#8-'!}n+!uy,!tE%iO2S3bO3!se-!um0!uo,!#3;7]Q3_O1S3cO1S3dO1S3!xJ$f!x%3!|d&!zz$gO3S3h!tp32qQ3TO3S3iO3S3j!tH+!tB13eO1S3!yv$l!uH'!vC'3O!v,$O3S3m!sc/3L!|O1DQ2}!v^%n!|v&oO3S3p!xP45!xP&q!xP&3>!xC-AQ15!s%~1SQ1\!#8$@!s$CS3r!s/$!z-2!v&21[!v&%sQ3L!|73s!x{$!s^:S!s%y!uq%!#8F%tO1S3uO1!s$\2S3vQ3[!u;3vQ36!uc5!{@3kO1S3wO1S3xO1S3yO2S3z!vB6`!|M+!y2,!vt$Q3O!|ZH!~J${!|B9!tZ&yO!v/$|O2S3}O3S3~Q3mO3S40!s|+!#9Q&!uG-x!t|,{!x59!y:$2Q3U!xV;2|!sG%TO3!xq~!xq/2~O1S4!xJE!s$=2Q3R!w;-!#9G$!s$%!{n4!#<8&3xO2S42O!#6M0!~K0c!t''l!sL<c!z2$43!s{'cO2S44!vz3K!#7J%!sc$43!t|1!to6xO3S45!u-:wO2S46!t16f!wx,KQ3g!v,,F!xX915!s%~15!#;H$47!x+D!s$@S48!w%%9!v5&:!uC1YQ3{!v&3IQ2v!#4u;5!s%~15Q!t}$!s$`S4;!z4$2r!xR6bO3S4<!uQ<!sa$!}u+40!#4:/!{}+3!|,,!|/83O!{V243!#?K-4<!s=-D!{-6!#>L344O3S4=!sF'R!s/'TQ3U!ze<Y!#:?/o!sC049!xe$S4>!t9'!#6:$`O2S4?!v=:bO1S4@O2S4A!sV'bO2S4B!w-249Q3VO3!wG$!v]=3!v[2!#JZ4!#E<&!#JA+w!s8'9Q4?!t'1!us+!#Iz'!#IQ&!#Hq'!#HX+!#T`'!#GP'!#7u,[!sC'rQ!#HB4!u<'!u4&XQ2Y!u:-b!s/'{!wB$O!#:^3!#P4+p!tQ3!zm/V!th-8O3S4C!tN+2!#O]47O1S4D!#G|0IO2S4E!#B]/!#Gr7!#EF1!xL$F!z|22uQ2p!s:53TO3S4G!ur32r!s/&4CQ4B!vZ0!#B1;5!s%~1!#WDs!s%$3!#ECYS4HO1S4I!sPE!s$D2!#@>-!#<G2SQ1ZO1S4J!#8L$K!#Lh44K!#Oe5!wY'!s^'L!xi54KQ2q!~Q3L!|Q%!s4,6!|F2!#CO73^O2S4!}_+!#VQ&4!~'+RQ4G!si;!#5='!#>n-P!sr3!#TO13a!#R>/Z!s=-U!u$9!|x'!#YJ2DQ4IO1S4N!#Qq25Q4H!wf%!|z:3lO3S4O!uc'!#7}'`!u;34F!#Vc$4P!tc2!#894!xx-!#7z'!#7o2IQ3DO3S4!#5f'lQ3f!ug-!#7G&!#A#84NO2S4R!t80!t/'4!w4+V!xq'RQ3[!t&3!#;~/!#8K/BQ3j!#3#/!v<'!#8e5VQ2v!v-/!#Q?4!#5c'!#5X%u!wO1!w8,!yD+!v1+!#<I'!#Z+&!w|,[O3!#X16!vG4!#5#~!#5#,!s+p3q!#3tC!s$4S4S!s,%TO1!s$d!#4z/!vl6S!s+x47O1S4!#h<S!s$,S4V!u3%!#GV<SQ4SO1S4W!#6O$X!#L|=!sJ'YQ4M!sv24X!#E+%!#7%$YQ4F!zH4!#4[-q!#_K3aO!#_K0!#8r$S!v|~!y/i!}r%!uO+!#at04@!#oR~!#oR/!#Sg_1!u@+!#6Z'!#QV2IQ!#Go-z!#4,3fO3S4!#3v'g!s@-`O3S4!#6k2!t77L!s8'!#5E'!#K0&44!sm$!sh0!#56/z!tG-!sX%MQ3i!#5]A3!um$S4\!~;?S!s%{!~6[S4]!s3+2!#`s5!u0/[!sL%S4^!#V=$!sO/4^!#@$$!s4+!w$02!#I>46O1!}l45Q4V!tc%_!{P~!{P13tO1S4!$P3]!#A243~!{63!#\$,!{<,!#A8'B!sU3!#F$$pO!#5J-!#Z6:2~!#9G>!vg$!xD-!#@J+!sl/IO2Q38!}F546Q3l!tT1!#q4%!#4P3!#vo26!~b6!#Z'1n!z,0!#b`1Y!#P1-!v7,zO3S4a!sw'2Q4O!tm4Q!#HE1!#f0+|O1S4bO1S4cO1S4dO2!ug33lQ!#EU&!u-,2x!ti1I!|56I!#\G$3T!vF0!s3$!#U]-!#D4-!#3b'!#C#&2p!#`y'!u:-!tK'44!ye-MO3S4eO3S4f!|l/!#zl-!#4L20!~?94\Q39!~S<5!#M1$1O2!#7V-!#M0'!#b74!#35-5Q!#3b'2S4gQ3g!tJ3g!#>95L!#Nz-!s:+!#TU,!sb+2q!#3v+g!wA+!s$1!v:'!v42IQ4?!sw,}!w%'!yo+M!#kb,!si4!sU+!yU+!#ss'!#9X'[!sp-X!t_@9!s/&2v!s/'!zt$4c!z\,hQ4f!sf;!y&+!{S+4dO1S4hO2S4iO3!sM94bO2S4j!sE+!up+!uA+4!#ZZ&3P!#v6%!tP0!s{%x!ve&!#nu7!$3v04h!#6--!t3'i!s/'j!t<'gQ44!t8+!}9<!#GS1!s%z^!#8;7!s$O!}#19!u;1n!#ao%!s:-4AQ3bO!#pY1]O2!{R$!wI-!#nr-!s$3!y26!}^/!#|I&4e!s/'!w'+!#`4&4G!#Uv1!#bO>!{l,!{c'!#:w'!#X:+!$&t'R!u@2!uD/!#6%1!s0/g00P>Q2YO1O!$+7$P^!s4$g00Q>S4k!t<$!s+,g00Q\S4lQ10f8O2f4Q!s2%<O2O4f2!sQ'!s:$:O2f6g00R:S4mQ10O1O4O4f1!sv/!sQ&9O2f5!s2&=!sq$3!sF0;O2f7Q!sl-O4g00RX!s6$g00S6S4ng00SZS4o!s;'TES4pg00TdS4qQ4qg00UDS4rg00UdS4sQ!sQ&Q4pQ!sG$Q!sB$VHS4t!sB;lS4u!u}%WWS4vQ1!$[w$S4wg00X:S4xg00XaS4y!w[$\O2S4z!t{$YDS4{O7Q!t&9Q!s}$Q4zg00YdS4|Q!t'&_O2S4}O4Q4{O7O7g00ZKS4~Q4qO1Q4n!sr9n!u5:ZmS50!sY9!td@}g00[QS51Q4w!tY'6S52Q!tW+!se>g00\8S53!sp$!v5$1TO2S54!uY']O2S55O3Q51Q!sM$g00\[S56!tJ%!s[&3uO2O3Q4zO3!tQ'8Q!v#Cs!ucVwQ4x!tB&4DO2S57!t>&!s^A57Q!w|,dO2S58!w|+Q!wwXQ!wrW58Q!wm39!wmK]>S5:!zE%Q!wW0Q!wR%58!v6'`!wR$57!wR~!wR31!$,t%2S5;!wWI;!wW$}!wLd!{MI!vH'3!x{'!xx%!$H6&O3!vq8!{E,q!sJ%;!vq~!vq33:O2S5<!vlI<!vl~!vl=!zM$!#31+D!vlJ18!sJ%<!z_~!z_45!z_+=!vqI=Q4|Q!#3,e!~?I!vk'<!~:A3t!vY%=!vY~!vY46O2S5>!vTI>!vT~!vT=;!vTA17!vT%>!vT8!uFB51Q!yI+O8!s$9g00]a!sm,rO2g00^Cf0f2!$[;$_5S5?g00_US5@O2Q13Q!s6$`5f0f2O2Q5@O3dg00`a!u#$ff1O3O4i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x2!s4$6i274__x!%/|$7i284__x4!s4$8i294__x5!s4$9i2:4__x6!s4$:i2;4__x7!s4$;i2<4__x8!s4$<i2=4__x9!s4$=i2>5__x10!s5$>i2?!s5$!t\%?i2@!s5$!t]%@i2A!s5$!t^%A!uk$!s%G!$\S&:O2S5AQ1mf:!$]>%S5BQ24g00a@S5C!$_}$S5D!$cN+8!$_u%!$cK%f>O2f<O!$c9,oQ!sx+d!sx%EQ1gQ!ss,F!$iQ'f>!#AP%G!$iA'f?O2S5H!sy/S5I!u$,6!$^U$!$vi'!ti-Q1@f>!$k93!tv'!s~$Jf8!ty-5B!se,23Q1@Q5J!uB3!tD%!$vu$f9!$_s&!u:+!u0%5Hf;!s~/EQ5I!sG%f<f=!s>'!s+h125!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$Af0f8f?f7fFf>fMfbfTfLf[fEfSfZf6f=f5fDf4fKf3fRf2fYf1f`OIi2B7__arith!|=$Bi2C2H0!s2$Ci2D2H5!s2$Di2E3H1!s?%Ei2F3H1!s@%Fi2G3H2!s@%Gi2H3H2!s@%Hi2I2r4!s2$Ii2J2q!s2%Ji2K3H28!s3$Ki2L3H27!s3$Li2M3H26!s3$M!sk'N3H2!s`%Ni2O2r3!s2$Oi2P2q!s2%Pi2Q3H2!s3%Qi2R3H22!s3$Ri2S3H21!s3$S!tr'T3H19!s3$Ti2U2r!sR%Ui2V2q!s2%Vi2W3H1!tr%Wi2X3H1!tr%Xi2Y3H1!tr%Y!s+$Fi2Z3H1!tr%Zi2[2r!t?%[i2\2q!s2%\i2]3H1!tr%]i2^3H1!t:%^i2_3H1!sM%_!s+$Ei2`2H!tq%`i2a2r!v~%ai2b2q!s2%bi2c2H!tp%ci2d2H!to%di2e2H!tn%e!s+$Di2f2H!tm%fi2g1r!s1$gi2h1q!s1$hi2i2H!tj%ii2j2H!ti%ji2k2H!th%k!s+$Ci2l1H!s1$lQ1Qg00a]S5K!%Hw%Q1PO2O6Q1GQ!s:+f1!s9%L!s9,Q1KO2O6O8!%EM&LO2g00cEQ1LO1O6!||$!%E4%!%G#,!%Ii%!#Ew'2O2Q1BQ12Q1PO1O1O3eg00eG!s\$B!sV&O1!t&$f1!tJ+!s=$g00gU!tp/3O6i2m<CEIL_RANGE_!wQ%mi2n1ypB012no").
Qed.

Lemma rw_cells_congr segs m A cs cs' :
  cells_bytes cs = cells_bytes cs' -> cells_size cs = cells_size cs' -> cells_wf cs' ->
  rw_cells segs m A cs -> rw_cells segs m A cs'.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros EB ES WF [[_ B] W]. split; [split; [exact WF| rewrite <- EB; exact B] | rewrite <- ES; exact W]. Qed.

Lemma le1_neg1 : le1 (Z_to_bv 64 (-1)) = [b8 255].
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). cbn. f_equal. apply bv_eq. vm_compute. reflexivity. Qed.

End WithCeiling1.
Ltac mem_after_store ::=
  lazymatch goal with
  | |- evt ?segs ?Q (MS ?R ?F ?pc ?fc ?rv (write_to_mem ?m (wa (?A + Z.of_nat ?kn)) ?bs) ?ro) =>
    let c' := cell_of_bytes bs in
    let n := eval cbv in (csize c') in
    lazymatch goal with
    | H : rw_cells segs m A ?cs0 |- _ =>
        split_for_access H segs m A cs0 kn n;
        let cs := lazymatch type of H with rw_cells _ _ _ ?cs => cs end in
        let c := eval_cell_at cs kn in
        lazymatch c with Some ?c0 =>
          let HB := fresh "HB" in
          pose proof (rw_cells_bound segs m A cs H) as HB; cbn [cells_size csize Nat.add] in HB;
          try lazymatch goal with
          | HI : mem_inv segs m |- _ =>
              apply (mem_inv_store_cbytes segs m (wa (A + Z.of_nat kn)) c') in HI;
              [ | exact I | apply (rw_cells_store_ok segs m A cs kn c0 _ H); [cells_cbv; reflexivity | reflexivity] ]
          end;
          change bs with (cbytes c');
          let H' := fresh "CH" in
          pose proof (rw_cells_write segs m A cs kn c0 c' H ltac:(cells_cbv; reflexivity) ltac:(reflexivity) I) as H';
          clear H;
          cbv beta iota zeta delta [cell_upd csize Nat.eqb Nat.sub] in H';
          transport_chunks segs m (A + Z.of_nat kn)%Z (cbytes c');
          footprint_after_store segs m (A + Z.of_nat kn)%Z (cbytes c');
          let m' := fresh "m" in
          let E := fresh "EQ" m' in
          remember (write_to_mem m (wa (A + Z.of_nat kn)) (cbytes c')) as m' eqn:E;
          clear HB; try rename H' into H
        end
    end
  end.

Section WithCeiling2. Context {CE__ : Ceiling}.
Definition frozen (P : Prop) : Prop := P.

End WithCeiling2.
Ltac mem_after_store ::=
  lazymatch goal with
  | |- evt ?segs ?Q (MS ?R ?F ?pc ?fc ?rv (write_to_mem ?m (wa (?A + Z.of_nat ?kn)) ?bs) ?ro) =>
    let c' := cell_of_bytes bs in
    let n := eval cbv in (csize c') in
    lazymatch goal with
    | H : rw_cells segs m A ?cs0 |- _ =>
        split_for_access H segs m A cs0 kn n;
        let cs := lazymatch type of H with rw_cells _ _ _ ?cs => cs end in
        let c := eval_cell_at cs kn in
        lazymatch c with Some ?c0 =>
          let HB := fresh "HB" in
          pose proof (rw_cells_bound segs m A cs H) as HB; cbn [cells_size csize Nat.add] in HB;
          try lazymatch goal with
          | HI : mem_inv segs m |- _ =>
              apply (mem_inv_store_cbytes segs m (wa (A + Z.of_nat kn)) c') in HI;
              [ | exact I | apply (rw_cells_store_ok segs m A cs kn c0 _ H); [cells_cbv; reflexivity | reflexivity] ]
          end;
          change bs with (cbytes c');
          let H' := fresh "CH" in
          pose proof (rw_cells_write segs m A cs kn c0 c' H ltac:(cells_cbv; reflexivity) ltac:(reflexivity) I) as H';
          clear H;
          cbv beta iota zeta delta [cell_upd csize Nat.eqb Nat.sub] in H';
          transport_chunks segs m (A + Z.of_nat kn)%Z (cbytes c');
          footprint_after_store segs m (A + Z.of_nat kn)%Z (cbytes c');
          let m' := fresh "m" in
          remember (write_to_mem m (wa (A + Z.of_nat kn)) (cbytes c')) as m' eqn:Heqm;
          clear Heqm; clear HB; try clear m; try rename H' into H
        end
    end
  end.

Section WithCeiling3. Context {CE__ : Ceiling}.
Lemma wr_at_sub : forall segs m A n A' n',
  wr_at segs m A n -> A <= A' -> A' + n' <= A + n -> wr_at segs m A' n'.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros segs m A n A' n' (H0 & H1 & H) LA LB. split; [lia|]. split; [lia|].
  intros i Hi. replace (A' + i) with (A + (A' - A + i)) by lia. apply H. lia.
Qed.

Lemma rw_cells_prefix : forall segs m A cs1 cs2,
  rw_cells segs m A (cs1 ++ cs2) -> rw_cells segs m A cs1.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros segs m A cs1 cs2 [[WF B] W].
  apply cells_wf_app in WF. destruct WF as [WF1 WF2].
  rewrite cells_bytes_app in B. apply bytes_at_app in B. destruct B as [B1 _].
  split; [split; [exact WF1 | exact B1] |].
  rewrite cells_size_app in W. eapply wr_at_sub; [exact W | lia | lia].
Qed.

Lemma bytes_at_at : forall segs m a a' bs, bytes_at segs m a bs -> a = a' -> bytes_at segs m a' bs.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros; subst; assumption. Qed.

Lemma rw_cells_of_bytes : forall segs m A cs,
  cells_wf cs -> bytes_at segs m A (cells_bytes cs) -> wr_at segs m A (Z.of_nat (cells_size cs)) -> rw_cells segs m A cs.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros. split; [split|]; assumption. Qed.

Lemma area_of_slot : forall (a : aptr) k, snd a mod 4096 = 0 -> 0 <= k < 101 ->
  area_of (aadd a (24 + 40 * k)) = a.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros [ar ao] k Hm Hk. unfold area_of, aadd. cbn [fst snd] in *. f_equal.
  replace (ao + (24 + 40 * k)) with ((24 + 40 * k) + (ao / 4096) * 4096) by (Z.div_mod_to_equations; nia).
  rewrite Z.mod_add, Z.mod_small by lia. Z.div_mod_to_equations; nia.
Qed.

Lemma page_off_mod : forall b o x, b mod 4096 = 0 -> o mod 4096 = 0 -> 0 <= x < 4096 -> (b + o + x) mod 4096 = x.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros b o x Hb Ho Hx.
  replace (b + o + x) with (x + (b / 4096 + o / 4096) * 4096) by (Z.div_mod_to_equations; nia).
  rewrite Z.mod_add, Z.mod_small by lia. reflexivity.
Qed.

Lemma base16_mod : forall b po, b mod 4096 = 0 -> po mod 16 = 0 -> (b + po) mod 16 = 0.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros b po Hb Hp. replace (b + po) with ((b / 4096) * 256 * 16 + (po / 16) * 16) by (Z.div_mod_to_equations; lia).
  rewrite <- Z.mul_add_distr_r, Z.mod_mul. reflexivity. lia.
Qed.

Lemma optr_eqb_refl : forall q : aptr, optr_eqb (Some q) (Some q) = true.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros [qa qb]. unfold optr_eqb, aptr_eqb. cbn. rewrite N.eqb_refl, Z.eqb_refl. reflexivity. Qed.
End WithCeiling3.
