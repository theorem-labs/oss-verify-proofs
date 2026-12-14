(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Lib Require Import Tac Image. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Lib Require Import SysStep SFModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocRep F_malloc_free.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl.
Import ListNotations.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_malloc_fast () := KReplay.lz_vm "##V0I47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only6M!s9$7CeilWinAceil_window_holds!t?~lWin;!t?-!up,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!vO?2!sD=8positive01!sKG3!tR>t!sgG2C!uV78eq_ind_r!ut29Datatypes4bool!uy>3leb!sC=pow!sC<6modulo!w>82eq!tB>7testbitC:!y4q4UnpW!y9&=F_m!sG&ree3sxv!u\=eq!uy>di!s`==pow_le_mono_rK!wJ<list01I4!sm&9micromega:ZM!s1';!t&%!u}$00I!srA0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!}b?1Z!t:F3Op205K!uIA1!v0<8B!tz&C!xy@CZ!sT$Checker_soundK!|u;1K!~YA1!t:A=!t:0C!yO<4find!z4@2!ynF8!sJF5!wLI3!x\E!t`G3!v]<6option02!~]<>pow_pos_nonneg!#5`74True!#5b=:pow!sf9!tX,:comparison!#6T>!sL%e!#8w76!#8w$!#5=<ad!sC>subC35stdpp7tactics<f_equal_help!wxI!}VF!xCF4!tu=mul!sC<9pow_add_r!sI<4succ!woAsucc_rC;!#:V~!#:V'ast<WithCeiling0:sxv_cases'!#<c8or00!xl<sym!#30A!{O=6leb_gt!~|69SatDivModCZ_mod!{1&!s,&!x<E7!#77=N!t`>9div_smal!x`=7div_mod!v083not!#=m<mod!~6$b!#6x5!}M92K!~[=1!#G+r3Lib9LiaTuning9zify_done!#?gA!#5e6!#?g:2!~1D5Psatz06!sOK2!tl<3nat!sEC1!u2N1!#:E?3!xeAneg!xe%!sM+5!sg$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!vBK5!sOK!#5~>3Pol!x-8!sG0!shD1!tZK4!sOK!~J?Z!t_8!#=C21!sJF7!#3{D5!#6=75Fals!#=A>6leb_le!#3w<mod_!#<6>;!#Lf%_eqb!#9:~!#9:=@!tQ'31_mod32".
Open Scope bv_scope.
Open Scope Z_scope.

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(* [comment removed for export] *)
Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Section WithCeiling0. Context {CE__ : Ceiling}.
Lemma swrap_word x : Z_to_bv 64 (bv_swrap 32 x) = wz (sxv x).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold wz, sxv. rewrite Z_to_bv_mod64. reflexivity. Qed.

Lemma sxv_testbit_lo' v i : 0 <= i < 32 -> Z.testbit (sxv v) i = Z.testbit v i.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros. rewrite <- (Z.mod_pow2_bits_low (sxv v) 32 i) by lia. rewrite sxv_mod32. apply Z.mod_pow2_bits_low. lia.
Qed.

(* [comment removed for export] *)
Lemma sxv_cases' v : let u := v mod 2^32 in
  (u < 2^31 /\ sxv v = u) \/ (2^31 <= u /\ sxv v = u + 2^64 - 2^32).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  cbv zeta. pose proof (Z.mod_pos_bound v (2^32) ltac:(lia)).
  rewrite <- (sxv_congr (v mod 2^32) v) by (apply Z.mod_mod; lia).
  destruct (sxv_cases (v mod 2^32) ltac:(lia)); tauto.
Qed.

Lemma testbit_31_mod32 v : Z.testbit v 31 = (2^31 <=? v mod 2^32).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  rewrite <- (Z.mod_pow2_bits_low v 32 31) by lia. rewrite Z.testbit_eqb by lia.
  pose proof (Z.mod_pos_bound v (2^32) ltac:(lia)).
  destruct (Z.leb_spec (2^31) (v mod 2^32)).
  - replace (v mod 2^32 / 2^31) with 1 by (Z.div_mod_to_equations; nia). reflexivity.
  - rewrite Z.div_small by lia. reflexivity.
Qed.

Lemma sxv_testbit_hi v i : 31 <= i < 64 -> Z.testbit (sxv v) i = Z.testbit v 31.
Proof. ltac2:(KReplay.run1z (kr_t_F_malloc_fast ()) [] "#%n?p%1p%2p%3p%4p%5p%6p'2g0000S10Q10g000Np,4CE__O1g002?!s4/3jS11g004ES12g004aS13g005?S14Q!s%'g005dS15O1!s$%S16O1S17f1O2S18g006IS19f1Q!sc$6eS1:Q!s%3!sd$S1;O1S1<!s2%=O1S1>O1S1?O2O2g007JS1@g007hS1Ag008HS1Bg008eS1CQ13!sp/DQ17O2S1Eg009BS1Ff3Q1CQ1D!sN$!t&$GO2S1HO2O2Q!su$9bS1I!s1%:<S1Jg00:]S1Kf4O1f3O2f0O3i201bpB0120Q1@!sS%<KS1LQ1Fg00<hS1MQ1Kf3O1!t=%f2O2S1NO2Q1DO2!tK$5O1!tA$Q!t<$f0Q1BQ1EQ1Ff4Q!t^%O3!t1%g00=ES1O!u,$7f2g00=lS1Pg00>LS1Q!wl$?8S1RQ!s3'XS1SQ10!s3$@6S1T!s3+TS1Ug00A8S1V!s;'AcS1Wg00BBS1XQ1Xg00BbS1Yg00CBS1Z!y:%CmS1[!s1%DPS1\O2S1]g00DnS1^Q!sA$!uT$S1_O4g00EUS1`O7g00F5Q!t;&Q1YO2S1ag00FWf0!uB$GIS1b!vb%GcS1cO2Q!wG'HCf0f!w`$cO3dg00Ho!t4$\f1O3O4S1di214__ffpB2121i228__varmap!s8$2i235__wit!s5$3Q19Q1\!tu&ef0i247__arith!sG$4S1fp-0!t3$P!vl$Q!vt,INS1gQ10!{9%hQ!vt,IlS1i!uZ,WQ!ve$Q!v`$JPS1j!sB7Q1U!s=9Z!tM$!vn%!z|$kg00K4S1lg00K[S1m!sA$5O2S1nO4Q1`O7S1og00L>S1p!s{7f3O6S1qO7S1rg00LbS1sQ1XO1Q1oO8Q1aQ1d!va%!vU%!vL%i254__x1!zE$5i264__p!s4%6!vD'1Q12Q17f0O2!v6%tQ18pB1000pB1125!s+$6f0Q19f3Q1?O2f3f1O3S1u!w9%O5!si$EQ!|-%OQ1Df3!|1$4Q!#3K$vO1S1wg00MDS1xQ!~4+yQ1e!sb$\!s7$!xK'EO2!tO%S1z!s/'{!sN'!xh$|g00MlS1}g00NHS1~!|i&1!}%$000i272Ha!u`$7S20Q1|Q1}!si'EO2S21!uZ-7S22Q!tg$f5O2S23!tf+f6!te,!~f$7O2!tl'!ti&24!t+'~Q1Df8!tS,!tM'5!tM1!sn$8O2S26!sq-!sP$7f1Q1bg00NlS28g00ORS2!{X+O2Q1eeS2:O1S2;!to&!vV,!su,S2<f4Q!sN%=Q1zQ1fi287__sat35!w|$8i29!s7&3!s7$9i2:!s7&!yT%:!s=';!s=&4!s7$;!se%Q1yQ1{Q20Q22Q23Q24Q25Q27Q2;Q2<Q!tE$!}?9Q!}0,Q!}'9Q!|~;q!}%BnQ!#4w+?O2S2>!|l&O7S2?Q!|A+!skCl!sk'wO2!sh'!|s<!|k%!|c2f1Q19f!tU%O2S2@Q12f1!sw$!|j9!}:$:O2f:f8O!wX%!w6%8!wM%!wY/!wN/!}3&!yj$3O!s0&!t6$S2AO2g00P3S2B!td$CQ1Dg00POS2Cg00PlS2DQ1?f4O2S2E!s,%FO2!sR$I!sX+!vi&G!#;~$<1z!ua$<g00QIS2H!sN$!sQ&O1S2IQ2IQ1?Q2FQ1b!sC%!uh%Q2IO2S2J!|w%!tq&K!~`-w!{0,A!{0,L!s/'M!|u/Q1w!|v5N!|v02AO2S2O!|o1P!zv0!~Q%!}A$Q!~Q,9!~Q2:!~Q5R!~Q0;!tY5S!~Q6;O2S2T!~Q3UQ!~%+:!uw,!sM+S2V!|[%f7!~/&WQ2L!|eC!{G?2>g00QfS2Xg00RMS2Y!#>R$S0S2!sG&Q1nO3S2[!s-$!{g&!{eA!yJ-?Q2CQ!yo%0O2S2\f0!#AA$1125f0f>O!sf%4i2=!#3`$6!{8%=i2>!s7&7!s7$>i2?!s7&!#4c$?i2@!s7&!|'%@!s='A!s=&6!s7$A!se'B!s=&!|S%B!t5%O8g00SSS2]!{G&2E!|G'f4!}e%^g00T0!sB%f4Q2KQ2MQ2NQ!yV22QQ2RQ2SQ!x4%!wq'Q!wj$!#5T[!#4XK]Q1lQ2[!#4PV2@!|4'!wo$1O2S2_!#4J?>O2S2`f>f<!#4M/=!w1%!wN%!wZ/!wO/!wD/!vk~!vk71r!vkO!#Bm+2a!vnIS2b!tj't!}}&1!vf7S2c!#Ay$>!#6N%d!vieO5O6!}+&2GQ2^O3Q!#880TSQ2D!xQ&5O2S2e!#L$+S2fO1S2g!#8>4!sV%6O2S2h!#ME$!#8@$Q!#8;'!#83$2eQ2gQ!#7w'2eO2S2i!#7w+2h!#6G0!t#&7O2S2j!#6R4k!#8-/!sR%8O2S2l!#6]4m!#6]4Q2lO2S2n!#6^2o!z/1x!#:p+p!#9r,?!#6y+G!#6y+q!s/'r!#9r0?!t`5s!#9r0GO2S2t!se'u!t['v!#9u5=O2S2w!#9u+>!#9u1!tz$x!vL3y!#9x/@!t_5z!#9x5@O2S2{!v@3|!#9x+!t:$}!v$'{O2S2~!t@&30!}F-qf:!#:+$31Q2Lf=!s3&2!#3[/CO2S33!xr8DO2S34O2S35!w4+36Q!#:t^[Q2XQ2Y!s2$!s8'!#CL%!{Y+37O3S38Q37!#:uS2\!#:u%2\!#UT-!s0'!#:~,E!#:~+C!#9u$7!~>%Ci2D!s7&!t3%Di2E!s7&0!s7$E!~<-A!~ZA!sV%i2F!sg&!tB%F!s~'G!s=&!#3f$G!tN%O8Q2]!{#$!wQ%fO2O2S39g00U1!s8%Q2iQ2kQ2mQ!|G22pQ2rQ2sQ!{&22wQ2yQ2zQ!y]%!y<1Q!y5$Q32Q36!#;U~!#;U,38!#;UOS3:!#;X52_!xH-!#7s63;!#;^'EO2fEfC!#7p/C!wM%!wj%!w|-!xBH!s+$F!sh-!x+'3!#8<'!x-&eO2Q39O3!#Sz$!u2'h!{W/<!#7C&hO2S3=!#7C,j!#5H+n!#3c13>!#7159O2S3!#5O43@!#7153?!vV27S3A!yeH!t|&!tC'>!|r02S3B!u8-!sK'?O2S3C!sN/!#3x2!sN%@O2S3D!sv1E!uq3F!uq3!sb%AO2S3G!vx/H!v%5I!v%7HO2S3J!v+3K!#8K%!tb$L!#8K+!t6$M!#8N/BO2S3N!tv3O!#8N/C!t[5P!#8N5CO2S3Q!tZ3R!#8N+!t:$S!tM&!sP,S3T!~5$!w>'33!w4?34!sD/!sj,UQ2WQ1z!~s$qQ32Q2Lf@!#90%V!#90/G!s}71?fH!sw1WQ1fi2H!#5A%!#Iq$H!}7}i2I!t9&!#KT$I!s+$HQ3=Q3>Q3@Q!{JJ3BQ3FQ3IQ3KQ3LQ3OQ3PQ!wL%!w-%!vH7Q3VQ3WQ3:Q!#4&,IO2fIfG!#4&/!uw~!s+$!ul&!#Vv%!xV%!{R'<O!#lP$UUf8O1g00WWS3XQ11!x:$Ff8Q1!{u$YQ1EO2!#4{&Kf8O1Q3YO3O2!#bn&EQ3Y!sH32DQ2CQ3YQ2GO2!#k%$3!y?$!t1/9!t1&Z!t129O1Q3Z!t12Z!sH3!t1&Z!t11!#iE$Q1LQ1FQ!#m/$:!uk'f9!zj%!#m+1!#ly&:!t]&[O2O3f!#eE$9Q3[!tl2:O1Q3[!tl+!u@$;!sa&\!sR2;O1Q3\O3!td6<O1Q2T!t]><!#nX'S3]f0!t8&=!t8&^!t82>O1Q1Ff>!sE&_O3Q1@!sB$Ff?!s;&`!#AY&!tX,f0Q2x!tS>@!sa&aO2S3b!#J|&S3c!t+'\!sz2f0!sr2S3dQ!s`,g00X1S3e!sV$!t3$3`O2S3f!t`'\!se4g!t0$!wU%!t6%Bf1f0O2S3hg00XMS3iO3Q19f1f2O2S3j!#3z$Q19f0f1!y%,Bf!#jT$3kQ3iO3!#4H&lQ3j!sI,3!sj%m!sI-g00Xm!tA%f0n20010!s#$12!s-%0i2J1y!uV$Ji2K1x!s1$K!u,&3lpB112J!s+$Kf0!uj$ag00YMS3n!w#&!#7y%@!s0'!w<&o!s4'FfB!s9&p!#9S0!#<s%3!vR$!#<\&3!{w$!#783BO2S3qO2S3r!sk3!#<5,33!#:>2!#;p63O2S3s!#:<0!#N{6GO2S3t!#N{,!ti-!uF$u!wM'v!s/'w!#N~0G!#;u4x!sH&3o!#;c0y!#Fl0!#7y-!#@90J!yx1z!v[/!sK+K!sK1{O!#@99L!sN1|O2S3}!w#>!s_+M!s_1~!w>G~O2S40!w>2!#@,$L!u<-!t&%!#@#,NO2S4!#X;'S42!tg5fO!tOEfOO2S43!xf3!#?y&N!tD+!sJ,S44!#?v/!ur%!sn$5!uu-46!v~;PO2S47!sQ/8O2S49!t/'!#L,+1zQ32Q3vQ3VQ2LfC!#@>$4:!tK,1?fTO2S4;!|/8UO2S4<!#@D+!}x$!#]\T!#o]Cg00Z>S4=!s7$_g00ZaS4>Q16O1O3S4?!#]n&4@!#Md'4@!#M:B!ss$9f0!#8f%9f1!#v;$4A!wr-5f0Q1FfW!}3$fIO!sh%4i2L!#Ad%!#eS$L!#>v$!#?0,!#@+}i2M!tK&!#gp$M!s+$Li2N!s=&!#h@$NO3i2O1!tc%OO4!#7Y%3gQ3fO3eQ1MQ3`!zd&>O2S4BO2g00[?Q3`Q4BQ3n!#;N&4CQ2}Q!#6[-A!s?&D!#I014E!#6^&CO2S4F!#6a,D!yX23GO!#^d24G!#6W0q!#4x34H!|q0!#7>/!sF$I!#6R/3tQ3wQ3xQ!#5@BfI!~j/J!~j2K!tx3!~d0L!~dFLO2!#416Q3{O2S4J!vE-|!~p,0!v=3K!#5m8NO2S4L!~N/M!vW5N!#5s54MO2S4O!vb3Pg00[bS4QfN!xU$g00\CS4R!#Ar&HQ1\O3S4SO1S4T!s<%fOQ2CQ2]!sD$MfO!#Bi%Q1F!s2&S4U!#\7%!#>_$\\S4V!sB$Q1bQ28g00]CO2Q3ueO3!#FD&\Q4U!v-%4U!sx&g00]ig00^EfP!t#&WeQ4Wf0!uT$|f5!#@R$i2P1!$%Y$!#P:$2!#6#5R!#9F/4XO2S4Y!v+$12Pf6Q2:O!tV+X!#6l:SO2S4Z!#O{74[f3!td&:!td%!t_8fU!sZ&12Pf;!tD-fU!zG2V!t',f6!t$&?!t$32t!sq%Q3VQ2qf9!sN&D!sN41!tA&E!tA&zf<!sR&I!sR33o!sR&J!sR%3vf?!sR&N!s~4O!sR&O!sR%2LfB!sR&S!u|>!vm&dO2S4\O2S4]!v2+T!wP0\!#:%7e!w@/!#_u&0!#xK$_mS4^Q1Qg00`MS4_g00a9S4`!sD%abS4a!s1%bKS4bQ!s%'g00bjS4c!$>1%4dO1S4eO2S4fQ!sc$Q!s^$Q4!u&$g!s4'cO2S4hO3O3g00cIS4iO2!#;\&O3!$6p,d5S4j!ts$gQ10f2O2f1!s2&3O2S4kO4!$+zY2aQ!$6$95O6O7!#bQ+!s|9!#<5,!#=IV4?Q1lQ!$7n%:!|m+l!#hc'!t&B!$9FVk!tA-4!tA+m!tA+!t~@mQ1^Q!$/u-4n!ts,!w$=!$0|D!uj+O7O8!s$%!#?z@i2Q4__x!|0%Qi2R4__x!sB%R!s+$6!{A/!#5}'f0O2S4of3O2Q4A!s:$Ef!#Ud,7f5!#@q$5!$1&%!s`,4!s?%4f5!#;'2!s+2!#gF&Q!s+$R!s+$6!#Sl'g!#72%p!#A_$f!#4_%fO2Q4pfGfYfcfdO!#Ac$!#Zi$!#Ai$Mi2S2z!$@,$S!#@m$!#@y,!s8%!#A3$G!s8-!#AQ$F!s8-!#Ao$=!s8-!#B5$>!s8-!#B_-S!#9Y+1FfQ!u4&q!#9c%q!u5&PO2S4rO2O2ei2T2H!wx%Ti2U2H!#o;$U!s+$O!t$-!#Ca_!s+$!#CV%!s+$N!#j7$Kf?O1f0O6i2V1E!xx$Vi2W2Hu!s2$W!#Ss$!#Sq'1012!s/$!#>>%Of!zd$!#[a'[O!#Z=1!#[a%[!#[a2!sX+\O!#ZC1!sX&\!sX/Q!#Ym$!sX%^O!#Yc1!sX&_!sX0!#Xc$!sA&`!sA,Q3cQ4Vf?Q1HQ4CQ4EQ4FQ4GQ4HQ!#Cj=!#k?IIO!#k?/!#B\,zO!#E{1{!#D%>Q3|!#D&?!#R4/!#Q-+K!tA-!#Q;$!#=y,M!#EB?N!t>@4!$&{07Q2;Q42!#P[+4!#RC1Q46O2S4!#W<'S4t!#er2!#P&&Q!#O{'4Z!sk3;!u%,!#Od4!$Ng$!#{,H1]Q1^Q!#OM&Q4>Q1=!#OH$u!#zoAQ3uf!}G%!#3c-!#NN~!#NN,!s+$!}k2!#3e+3`!vN%3`!#G:&4Q!{W'a!{W,S4v!#b7$!#H6'2xQ1\O3O1!s6'!sZ$4D!sZ/w!#HD%2{Q1MQ4w!$$e$4xO2Q1F!s6'!#HF+Q4V!s;'Q2~!#5Y-!t`'p!t+/y!zR&AO2S4zO2S4!#Zr%4{Q4z!xd,g00dSS4|Q4y!s>$!sI$zQ1\O!#fp&3N!t2,1FfC!t/&}!t</~Q3NO2S50O2Q12Q50!sg$!t2-e:S51Q!sN&!v3&3N!vC$!#3p&M!t2,D!s}%52!t2-53Q3QO2!sY$!s},`S54Q!sA+!s}%Q!s}0!u1-E!sp&5!s}/6!vG&DO2S57O2Q56!w9+1MQ56Q!s<$!sq2F!#5@$!#5J+!sk%E!#4B$0Q4QfG!s?%!#M|'H!#M|/H!yh'1F!s2+!xY-!s:&Q3u!#;3/I!u'&8!wo%5!#nv$!}x+4|!sH&!~C$H!x4/1HQ1FfJ!sf&9!wn&9!wn0Q51!sH&Q4S!w]+fK!sy&!w?+Q54!s;'!sN,FfL!s9$fL!v]-!s:&!sG&M!s3'f5!#PG$Q!$Oi%!v$%3ue!#;0$4o!#Z{%!v@&xQ1DQ4!#a%-Q4!#AK$!#4x,7!#8<?!#93$QO2S5:!#bYE5!$GA0!#fn2!#:VKfX!u'-fY!u&1fZ!#8~?[!#WBE[O!#WB8!#;u'ZO!#;u9!sH+[!sH3!#S/6\!sK/S5;!w2C!s\%]!s\1<!w?G<O2S5=!#;R4!sK%5!#cR+!sK,!#;k'!t?%!w#-^!{B-!#;cC!u&%bO!#}x8cO!#QZ9!s%,4^Q1QQ4_Q!#QT&fFS5>!s1&o!s-%gX!sS$!#LU$g00h9!s>%hZS5?!sA$!vN'Q15Q!s9&\O2O4O3S5@O2S5A!t-+i;S5BQ10Q5@!#Qw&b!s%7eO1S5CO1S5DO1S5EO1S5FO1S5GO1S5HO1S5IO2O3!#Rx/5GO2!s1'FO2S5JO3S5KO3S5L!sQ+!uU$Q5A!sO'DO2S5M!sE6f!s:1g00idS5N!uh'4Q!$k:5!s%k4!s%pv!$m^&!s$~!s$52S5O!vm&!xX25I!sI%S5PO2S5QQ5LO3!wH3!sb'5QQ5M!sE$!s?24f!wj$!s$/Q4iO2S5R!{>&!s/+!{G'!si'!x3+:!s%~!s%u>!w8B!s$4S5SO1S5T!sPE!s$CS5U!xA%V!|0-hO3O3S5W!v{1V!xc35P!~{$!x4&!wO8!tq$2S5X!xc-!}n$Y!sX;14Q5S!tj$2!sZ,4g!t15!t]+g!sy$!sE?!#4G$?!~K%jMS5Z!#8W'[!#35&CO2S5\!uo%]!ss>!tY&!sz-Q5Z!xaU!s%O!wi$!s$^S5^!vm%\!|d1!|f+_!|]:!um+!#72-HO2!ut'[Q5J!vP%`Q5`!wJ=5`!wi8!xa%D!xW,`Q5Q!sM/!z?+Y!s_1!yd-!tc&EO2S5a!tP>a!yZ2!x,1!{k%Q!xg$!tk03Q!vZ<!v\+b!#4D2!s/,!vw'5b!#f8+!sj2!#R@&!#fA$!s+/!#fA$6O2f4!#R^&O4f2!s>&5O2O4f1Q!#f]G!#{wV!$ZJ$_!#{Z&5c!#eGAg00jk!s?7O5S5d!$[gO!#eV$;O2S5e!$K0'O8!#fpC!s=9!u0DQ!tmQ!#VW/>O1O3S5f!tuO!#hg9!#k088O6!tcB!#j?'!#i#%1O2S5gQ1^Q!#X>'O7S5h!v]Z!tK@5eQ2XQ1]!y<+i!vhJ!u'%<O2S5jQ2X!$VM&Y!s{$gQ5fO3Q4uO3S5k!$Pz,!xnY!tbJ4l!uB0!t>\!#]2E!{=+!#m6B!zMF5j!#n\G5j!tG0!uV]g00kOS5l!w2:O6!w4I5k!$\:'g00l3S5m!yg&4lO3Q5j!$\+'!twE!{BF!#soD5gO!#s_I!uM@fQ2XQ!uB%1nQ5e!$^C,!s}_e!#4$3vO1!t&i!uu&e!srJ!#u'-!s}?!~0%1nQ37O3S5nQ2X!#tw,8!s$;!$\?EQ!#tw$i2X4__x4!s4$Xi2Y4__x!sH%Yi2Z4__x6!s4$Z!#uI6!s%+!#UN+f5!#VH42!$@v%Q11f8Q19f6!#[Q'IQ10f6!$-C$5o!s6&9!#_~$f8!#n]-!si'!sH$7!#aI$5!$A:%!#U6$f8O!#vK,!#VX$f;!$Lf$!sd09!sd$g00lVS5p!sA/!tG&;!#a?,2CQ2]f:f8O2f<!tW/1f=!t/$!uB+2Q1Ef<!uL'Q2GQ2]f9!s[%Q12f=Q2A!sN+>!tz%2`Q2d!sY,Df=!#V0+f>!t;'!s+n!#y16X!s+$Y!s+$Z!#yC+!ve$GO2fNfG!#Yw%dO2fdfOQ4]f:f>fFfPfQfSfTfUfWf_f`fafbO!#kc$!#lk~!#lkEi2[2H!$Y`$[i2\2r!#nQ$\i2]2q!s2%]i2^2H!$<O$^i2_2H!#{Z$_i2`2H!$<~$`!sh'a2H!$YC$ai2b1r!s1$bi2c1q!s1$ci2d2H!uj%di2e2H!$X9$ei2f2H!}5%!%>9$T!s+$U!z-,!#u4%C!#_C-Q1MQ!#nC%!$v&'!sQ,DO2S5q!sT/!$Q<&3d!$Pg&pO2S5rO!~Q%<!#x&&]!sf$EO2S5s!s\,!$Q4$2Df!$nA-5t!$Rv2!su-3n!$>u%Q3M!$?3+4!$Ip3!$;_$!|Z$!#w~'!#}o%1\Q!$MZ/!#bT234!#wv@5!#fNa4JQ4KQ4NQ4!$Nn%!$JU$eQ44!t\5fP!#x;@r!#cg9fO!uc+!sJ,S5u!#xV,8O!#b}35:!wN/v!#c{N4<O!#ct6VO2S5w!#5_-!$to]YQ10Q37!#=7%5nQ1_O3O3!#EX+!#=P%_Q1nO3!$trW!$jC'Q2]Q!zH&O2Q2D!{%%f0!zW/O!$u%'!#i]2WO2S5x!sP-2!$uI&!s+$!#z8~!#z8E!uc82DQ3E!~9/!up+5s!ui/!~s'!sc4J!yR/y!sf&S5z!#3'54}O2S5{!#3'11F!sy+1DO2S5|!#30-!#3&-Q!sb-!$]l$5rQ1LQ5|!tR/}Q1!$57'!tN%hQ1c!#;Y$!$]&$5!$}Q%Q12!$/c$!sO'k!sO$!|D&60Q5~!s@'m!s@-g00m3!$]9@g1m!tv$gi2h1n!s1$h!te&6!}j%g!s+$h!$]9$4}Q3n!#{`%!~#&CO2!#5?+55!#5?83!#5?/4!}A8EO2S61O2S6!#u6DFO2S6!$]%F63O!#u6J!$[l@3~!#5[%t!tc648!#5\@9!tQ2!#6U$O!v3-fP!v21fQO2S64!#5p'65!#6z5R!#v7ERO2S66!#7+:Q!tD+!sJ,Q2=Q4[!$Y6:!#6P+5x!x58X!#sF-Q1!$Xzs!$BW%!%7M'6!#Jr+67!$X]G2Q1E!|[%!s0$!%7S1!$XZ$Z!#}y&!$XZ%!#4M,!$1#~!$1#A!s-$UO!$X4&5}Q5rO3eQ1FQ5zQ1DO2g00mS!#4U'5y!zy$n!$gN%Q3S!}a-2!}a9q!zT%36!{N661!z0@6!$#1g!$Uu%!#34'~!y}+!$Tt/!}:46!}:As!}:8N!t9%5u!|m6Q!ucA4!|c565!#@N+5v!u-,YO!#@6K5w!|d25x!|]/!$9pA!#Y/9!#[/@_!#]006!$9v;!#=,$1D!#Pr%!#P/%!$:2~!$:2S4O6!#AC'Q3!$l@/f0O!#Le$UQ5qf:O6Q4x!s:,!s+$O!$E[,!xa$V!s+$!$EP+110!$EP:n21!sD'2!s/$!s'$i2i1o!t&$ii2j2P!vo%ji2k2E!vu%ki2l3E!%L<%li2m3P6!~G%mi2n3P3!sY%nQ1J!%h^%f!$[h$n4!s6+Q2bQ2cQ!%_u'3O6Q1Jf3Q17!sQ%Yf3O1O6i2o2Hi!u&$oi2p<CEIL_RANGE__!sa$pi2q1!sG%qi2r1v!s1$ro").
Qed.

Lemma sxv_testbit_high v i : 64 <= i -> Z.testbit (sxv v) i = false.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros. pose proof (sxv_range v). destruct (Z.eq_dec (sxv v) 0) as [->|]. apply Z.bits_0.
  apply Z.bits_above_log2; [lia|]. apply (Z.lt_le_trans _ 64); [apply Z.log2_lt_pow2; lia | lia].
Qed.

Lemma sxv_land a b : Z.land (sxv a) (sxv b) = sxv (Z.land a b).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec.
  destruct (Z.lt_ge_cases i 32); [| destruct (Z.lt_ge_cases i 64)].
  - rewrite !sxv_testbit_lo' by lia. symmetry. apply Z.land_spec.
  - rewrite !sxv_testbit_hi by lia. rewrite Z.land_spec. reflexivity.
  - rewrite !sxv_testbit_high by lia. reflexivity.
Qed.

Lemma sxv_idem v : sxv (sxv v) = sxv v.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). apply sxv_congr. apply sxv_mod32. Qed.

(* [comment removed for export] *)
Lemma land_opp_odd a : Z.land (2 * a + 1) (- (2 * a + 1)) = 1.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec.
  rewrite Z.bits_opp by lia. replace (Z.pred (2 * a + 1)) with (2 * a) by lia.
  destruct (Z.eq_dec n 0) as [->|].
  - rewrite Z.testbit_odd_0, Z.testbit_even_0. reflexivity.
  - replace n with (Z.succ (n - 1)) by lia. rewrite Z.testbit_odd_succ, Z.testbit_even_succ by lia.
    rewrite andb_negb_r. change 1 with (2^0). rewrite Z.pow2_bits_eqb by lia. symmetry. apply Z.eqb_neq. lia.
Qed.

Lemma land_opp_even a : Z.land (2 * a) (- (2 * a)) = 2 * Z.land a (- a).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec. replace (- (2 * a)) with (2 * (- a)) by lia.
  destruct (Z.eq_dec n 0) as [->|].
  - rewrite !Z.testbit_even_0. reflexivity.
  - replace n with (Z.succ (n - 1)) by lia. rewrite !Z.testbit_even_succ by lia. symmetry. apply Z.land_spec.
Qed.

Lemma lowbit_pow2 : forall m, 0 < m -> exists k, 0 <= k /\ Z.land m (- m) = 2 ^ k /\ 2 ^ k <= m.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros m Hm.
  pose proof (Wf_Z.Zlt_0_ind (fun x => 0 < x -> exists k, 0 <= k /\ Z.land x (- x) = 2 ^ k /\ 2 ^ k <= x)) as G.
  cbv beta in G. apply G; [|lia|lia]. clear G m Hm.
  intros x IH Hx0 Hx.
  destruct (Z.Even_or_Odd x) as [[a ->]|[a ->]].
  - destruct (IH a ltac:(lia) ltac:(lia)) as (k & Hk & E & L).
    exists (k + 1). rewrite land_opp_even, E, Z.pow_add_r by lia. change (2^1) with 2. lia.
  - exists 0. rewrite land_opp_odd. change (2^0) with 1. lia.
Qed.

Lemma land_opp_pow2 k : 0 <= k -> Z.land (2 ^ k) (- 2 ^ k) = 2 ^ k.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hk. apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.bits_opp, Z.pow2_bits_eqb by lia.
  rewrite <- Z.ones_equiv, Z.testbit_ones by lia.
  destruct (Z.eqb_spec k n); cbn [andb]; [|reflexivity].
  subst. replace (n <? n) with false by (symmetry; apply Z.ltb_irrefl). destruct (0 <=? n); reflexivity.
Qed.

(* [comment removed for export] *)
Lemma lowbit_nonzero m : 0 < m -> exists k, 0 <= k /\ lowbit m = 2 ^ k /\ 2 ^ k <= m.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros. unfold lowbit. apply lowbit_pow2. assumption. Qed.

Lemma lowbit_0 : lowbit 0 = 0.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). reflexivity. Qed.

Lemma ctz32_pow2 k : 0 <= k -> ctz32 (2 ^ k) = k.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros. unfold ctz32, lowbit. rewrite land_opp_pow2 by lia. apply Z.log2_pow2. lia. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma negw_and_lowbit v : 0 <= v < 2^32 ->
  Z_to_bv 64 (Z.land (bv_unsigned (Z_to_bv 64 (bv_swrap 32 (0 - bv_unsigned (wz (sxv v)))))) (bv_unsigned (wz (sxv v))))
  = wz (sxv (lowbit v)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hv. rewrite swrap_word. rewrite !wz_unsigned by apply sxv_range.
  rewrite sxv_land. unfold lowbit, wz. f_equal.
  rewrite (Z.land_comm v (- v)).
  transitivity (sxv (Z.land (sxv (0 - sxv v)) (sxv v))); [rewrite sxv_land, sxv_idem; reflexivity|].
  transitivity (sxv (Z.land (sxv (- v)) (sxv v))); [| rewrite sxv_land, sxv_idem; reflexivity].
  f_equal. f_equal. apply sxv_congr.
  rewrite <- Zminus_mod_idemp_r, sxv_mod32, Zminus_mod_idemp_r. replace (0 - v) with (- v) by lia. reflexivity.
Qed.

Lemma le4_avail_sub a b : 0 <= b <= a -> a < 2^32 ->
  le4 (wz (sxv (sxv a - sxv b))) = le4 (wz (a - b)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros. apply le4_congr. rewrite !wz_unsigned by (first [apply sxv_range | lia]).
  rewrite sxv_mod32, <- Zminus_mod_idemp_r, sxv_mod32, <- Zminus_mod_idemp_l, sxv_mod32, Zminus_mod_idemp_l, Zminus_mod_idemp_r.
  reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
End WithCeiling0.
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

(* [comment removed for export] *)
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
