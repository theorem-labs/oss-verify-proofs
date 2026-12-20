(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs *)
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.Contracts.Adler Require ShortUbsanWindow.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Lib Require Import Tac Image. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge Arr.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U Require Import Z_ikit Z_infl_defs Zg_infl_defs Z_infl_pure Zg_infl_a_type Z_ukit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface AdlerModel InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefInflateArmLib.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Zg_infl_a_dict () := KReplay.lz_vm "##KSI47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only3Lib7ZBridge;Z_to_bv_eqmC56Stdlib6ZArith6BinInt1Z3add!sC<4landC45stdpp9bitvector;definitions8bv_swrapK!u^=N02!sD=8positive!sKI3!u@=sub!tS>Z!t-I1!wXs1Z6ZIface6wrap64!t-~rap32C!u[+4Init5Logic8eq_ind_r!v\<6modulo!v|=powI!t%72eq00!yX=ones!sD<7div_mod!u&83not!x>@1!t{=mul!sC=div!sC<=mod_pos_boun!|#=2lt!v'83and!v+>2le!tHAneg!tH25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!tx19Datatypes4list02I4!sl&9micr!sp$:ZM!s1';!tv%!zh$00K!sRM3!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!t5K4!sO67EnvRing3Pol01!zU@!unL5!sOK7!w<N2!sRN1!sRN!v3D2!sGC3!zFB1I!sFA!z:76VarMap1t!w<8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!x9C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!xB8!t|37!sJF4K!uHL1!xh>5PExpr!}2F3Op2!|g/!us8!sF=6option!zD@!tZ&!sIF3!sIE5!uHI5!w1F!sqJ!tcF4!yr<8B!t<&!sH6!~Q-CZ!sT$Checker_soundK!#>4:!}g>bool00K!sFA1!tZA=!tZ0!sR6!}Y&4f!|D5!ts%5False!#@+?f_N!sD<9land_ones!#C:{:!#C:$_mod!t2~rap64_mod".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Lemma arm_DICT_eq : forall flush s c r,
  arm_DICT ivar_ref flush (mkW s c r)
  = if is_havedict s =? 0 then
      ARet Z_NEED_DICT (let w := RESTORE (mkW s c r) in
                        mkW (w_s w) (icset_total_in (w_c w) (wrap64 (ic_total_in (w_c w) + wrap32 (ir_in r - ic_avail_in (w_c w))))) (w_r w))
    else arm_TYPE ivar_ref flush (mkW (iset_mode (iset_check s iadler32_init) TYPE) (icset_adler c iadler32_init) r).
Proof.
  intros flush s c r. unfold arm_DICT, abind, gs. cbn [w_s]. destruct (is_havedict s =? 0); reflexivity.
Qed.

Lemma dict_total_in_eq : forall t X h,
  wz (t + Z.land (Z.land (bv_swrap 32 (Z.land X 18446744073709551615 - h)) 18446744073709551615) 4294967295)
  = wz (wrap64 (t + wrap32 (X - h))).
Proof.
  ltac2:(KReplay.run1z (kr_t_Zg_infl_a_dict ()) [] "#%:ap%1p%2p%3p%4p%5p'2p'3g0000S10Q!s%$g000Ng0026S11f2g002SS12Q12g0031S13g003Xg0046S14Q!s%-g004[S15O1O1S16O1S17O1S18O1S19O1S1:g005@S1;Q12f1g005]S1<g006;S1=Q!s%~!s%~!s%$!uk&>O1S1?O1!s$US1@!s,%AO1S1BO1!s$aS1CO2f0O2O2Q1CO2Q1<Q!t%%DO2O2g006`Q!xO&8@Q1;f1f0O2S1EO1S1FO2S1GO1S1Hg009`S1I!y1%:>S1JQ1Gg00:^S1K!s}$4!uu+L!s6'!x\$MO1S1NO2S1OO2!sf%;;S1P!z#$JQ11f3Q!yp$Q13Q1:Q!y,%!t~%f1!u1-!u%$Q1OO2S1QQ1Jf0!s3$O3i201zpB0120Q!tq$!s~$EQ1KQ!tZ&!tW$RO2S1SO2S1T!sJ$!tP%Q!sS$!tV%f0!t/+U!t&&!s}4!tu11g00;US1VQ1NO1S1WO2S1X!w8%S1YQ!s7%ZQ1S!ur$!tC'U!tC-!s-$;f!ub$!sN$!tR&!tW&[!tR6Y!sG&!sv+!sp+f0!si1!sd5f1!t#&\!sf7!s%$!uV&f0!wE'O!th3!s}+g00<3S1]!x`'!s%nMO1!s$OS1^!s,%_O1S1`O1S1aQ1L!{K$<TS1b!ub'Lg00<mS1cO3S1dO1!s>'aQ11g00=KS1e!sL%=hS1fQ!sm&S1gO2!v=$!s6'h!y6%1000g00>ES1iQ!tB,>lS1jQ1c!sS&kg00?HS1lg00?cS1m!sA$hO2Q1jQ1h!sL$O2!st+@?S1n!st'!sI$LQ1cO2Q1l!s4'!sb$m!sb$c!sb1fS1o!sb,d!uW'gQ1c!u#-ALS1p!sM6hQ1a!sM'!s[$!s:%0Q1]Q11f9!y<';!yM%!s/%f8!xpv!s%5!xE$qO1!s$]S1r!s,%sO2f7!#3h$Q1a!s/'s!s4&!s2+!yM+s!v\$S1tO1S1u!s<'1f:!v-99!sf$f8O2f2!t0'2!t01S1v!sV$e!t'$fQ1v!sD$!y|&!s3'!wQ,i!s;'Q!yo&sO2S1w!y%$!ye%!}}$;!t_9:!t_%9O2f3!t_'3!t_3x!s{&y!t3&y!tS&!tQ'nQ!sI&!sD$!v1$2S1z!zT's!tQ&<!tQ9;!tQ%:O2f4!tQ'4!tQ3{!tQ&|O!{E%|!{E0Q1oQ!sI&Q1t!wL'fQ11f=!tC9<!tC%;O2f5!tC'5!tC3}!s5&!|-+Q1pQ!s<+t!#5}/>!t69=!t6%<O2f6!t6'6!t63~!s5&~!t6,fQ!s<+!t0'?!t09>!t0%=!zw%!t0%7O!zs7!}b%!sr$@!so%f?f>!sL3!s'$u!uR0A!sT&@f?!sT1S20!zj020!s=$O!zj$!s3+!zj/!s;&Q!z_3!t6$B!t6&Af@!t631!s-&!s8$jQ2!s>%!zA/!sI&Q!z63!t$$C!t$&BfA!t$33!s-&!z1$mQ24!yp4!sI&!yp1!s}$D!s}&CfB!s}35!sZ&!yR0!s<+!yR/!sp$E!sp&DfC!sp36!sZ%26!y4/!s<'!sj/F!sj&EfDO!xC7!#7R&G!sN&FfE!sN3!#4p,H!sL&GfF!sL+S27!x^17!wM&Q1J!s3,!x^0!s;%!x^41fI!t-&HfG!t--8!uk&9O!xV%!#6/$!xV0!sI%!xV41f!|+&fIfH!sx-!#58$S2;O!xN%;!xN5:!w\3fQ11fK!su&JfI!su-<!xF8<!xF61fL!sh&KfJ!sh-!~q%Q2=!x>0=!x>01fM!sb&LfKO!}~8;fMfL!sA&!#:/,a!#:/$2>O1S2?!s<';fNfMO2S2@!x-'a!tD$@!t$+J!s3,!x-0!s;%!#9R&aO2S2A!x91;fOfNO2S2B!sF&!{$$jQ2C!sv&!x&-B!st,!tw$2S2D!x5'a!st&PfOO2S2E!st&F!w~&F!w~5!sI%Q2>!w~-;fQfPO2S2G!t9&!wo1G!sY3!tA$RfQO2S2H!sC&H!w`0!s<&!sS+SfR!w=+!#6Q'!#7:0T!wp$fSO2fM!sR&!s/%s!s`'!wa,!sc4U!sc%TO2fN!sc'N!sc&S2I!x/1I!w&&!x/$!s3'!x/0!s;%Q!w|3!tE4V!tE%UO2fO!tE'O!tE+J!wT&K!xJ&K!t9&!xJ-!sI%Q!x?3!t74W!t7%VO2fP!t7'P!t7+L!t7&M!xe&M!xe5L!x23f!t46X!t4%WO2fQ!t4'Q!t4+N!x-&!y31N!t#3!u57Y!t#%XO2!xv+!s/%!t#$O!si&O!yY0!s<&!sy;Z!sy%Y!yI%!sy%SO!yE/!~R'!s]0[!s]%Z!yC%!s]%TO!#7q3!s[1\!s[%[!xY%!s[%UO2S2P!#8$0P!sN$O!yo%!s3'!yo0!s;%!#8$3!t=1]!t=%\!x_%!t=%VO2S2Q!vO&!vY$jQ2R!t1&!yg-!sI%!#873!t/1^!t/%]!xZ%!t/%WO2S2S!t/&!v0$mQ2T!y_5!sI%!#8F0!t+1_!t+%^!x_%!t+%XO2S2!}[%!yW3U!sw3!t}4`!sw%_!x]%!sw%YO2S2!}5%Q2V!yO0!s<&!sq8a!sq%`!xq%!sq%!s/$!#8s,!sR'b!sR%a!xh%!zb&!#41'!sL'!#J[$fb!ww%S2W!#3r0W!s^$O!y%%!s3'!y%0!s;%!#3r3!t-'d!t-%c!wv%S2X!sU$S2Y!xr&Y!sz&!xr-!sI%!#3[3!sx'e!sx%d!wj%S2Z!sx&[!xc&[!xc5!sI%!#3D0!su'f!su%e!wh%S2\!sR%!xT2\!sh3!t_-g!sh%f!w_%S2]!sR&]!xE0!s<&!sb2h!sb%g!wo%!sI,]fi!xC&!~2&fj!}b/fj!sD$!w^$!s2+!w]-!s:&!}_2fk!s<$S2^!wC&!|W%!wC-!sH&!}62fl!s^&_!w%&_!w%3!sH&!|e/fm!s9&!vg/!s;+!|<,fn!uy%n!vL-!s:&!sG&o!s3,!s%`g00B2S2`g00BRS2ag00C>S2bg00CjS2c!sI%DSS2d!s1%E<S2eQ!s%jg00E[S2fO1O1S2gO1S2hO1S2iO1S2jO1S2kO1S2lO1S2mO1S2nO1S2oO1S2pO1S2qO1S2rO1S2sO1S2tO1S2uO1S2vO1S2wO1S2xO1S2yO1S2zO1S2{O1S2|O1S2}O1S2~O2S30Q!u^$Q!uY$Q2{O2S31!s:1xO2S32!s:1uO2S33Q!vB'F:S34!s1&cS35!s1%GDS36!#fy$2S37!sb'rO2S38O3!sx1qO2S39!s:&!ss$Q!sY,oO2S3:O3S3;!s\1jO2S3<!s4'iO2S3=O3S3>O3!s$/Q2b!tz+GbS3?!s1%HKS3@!xz$aO2S3A!sn'fO2S3BO3S3C!t_15!s+$6Q1B!uJ%D!sX'eQ2~O1S3EO2S3F!uR+!s]&!sM+|O2S3G!sE<yO2S3H!v83wO2S3I!s:1vO2S3J!sm'?!s+$!u@%<!tk+K!sS'tO2S3LO3!sO'!s?+sO2S3M!vI1!vK%3B!vQ+Q3M!s/'9Q3;!sH7!u{,!s%'3EO1S3NO1S3OO1S3PO1S3QO2S3R!sZ03NO2S3S!sn1}O2S3T!s:1zO2S3U!y533IO3S3V!s='J!sF4LO3S3W!s=':!st'nO2S3X!uo7!sP&B!tL1hO2S3Y!sC'T!t/-1!vT;!v223QO1S3ZO1S3[O1S3\O2S3]!sx'!v3'!v$+!uu+!t8,UO3S3^!s='H!s/'!us+8Q39!uHA!t`+f!y7%_!u+E\O1S3`O1S3aO1S3bO2S3c!sy'!u54!xB&OO2S3d!uI4F!uC-T!tv5!z10!~^2!t[%bO1S3eO1S3fO2O3S3g!sU93!~+$hO3S3i!sH:[O2S3jO3S3k!sH:PO2S3lO3S3m!u7,!s/&G!wL4!uO+JO3S3nQ38!wQ>!}e24!s%~14!#zHT!s%M!#w~'3oO1S3pO1!s$YS3!#l#_!s$&2Q3B!#6Y2!#7W'=Q1^O1S3r!{a%s!yp,3fO1S3tO2S3u!se3sQ3c!s:6]!s:,!x:1!t,'vQ3j!s^6R!s^3vQ3d!#7>+vQ3S!yM7!|$0BQ3YO3S3w!#7'EtO1S3x!v=+!sN/3xO2S3y!s:1eO2S3z!s:1`O2S3{!{N3!sC&ZO2!uI,R!{s4d!sC,G!#6%,!s$'g00I4S3|!{~:=!{#-!s/b6O1S3}O1S3~!y[B!s$2S40!yp4!}u~!}u-!u5'!tO$!s$c2S41Q!#8>$!yB/mO2S42!uH&41Q!#>J+g00I`S43O2!s$IQ2`Q2a!ze-!#5p'I!x~-!t%$S44!{='g00JLS45g00K8S46!vq$=Q17O1S47g00KYS48!sd$!~#$!#Im$5!s4'!y:$!#3A%2O4!#6b/!~]2!#4X&O2S49!zI$S4:Q3>O!#>363l!s/'!#:Z,!{-+!s/&2Q3nO3S4;!}b>!y@/LO2S4<Q3lO3S4=!sH04<Q30!yv24<Q3T!s:+4:!sC'X!#;b3lO2S4!#Fn/!tV4!#?NF!#?@'!#?7'!#Am'9Q42O!}r2!t+-!s{+F!u=$!sB0_!s/'BQ3=!tj-45Q!x]&?Q!xP0<Q1_O1S4?!xX/36Q1@!xS;49!#6k/L!{+&Q!#3^+!xF+!wV-!t/$!{x5kO2S4@!~B4r!#6>$!sJ%pO2S4A!v#+!|3%!td-!#?|'!#?c'!#?J'!#?1=!#FZ'HQ!yj/O!x@9!|a+yO3!s:4z!s:,c!sC4{!sC,lQ3dO!x@7!vO+Y!w|1!sH,u!s/'h!sx$!w5?A!w,/3!{`+8!w'4q!}U%B!#3-%O!v}/!s$-!#4B5!tg-!#EM'!#R7&!#R+'!#4A+2Q44!vzC49!#=E-!}g,!sC+SO!}g52!s:6I!sk,2!wM,4@O!xOAj!s/'!#4:'!yI5!xB+!#PA+3n!sC4MO3S4!#Q~&4AQ!#320!tK+!#?63!z}?!t'+!#RI,!#G;4!#Qj&!#NV+3Q4C!tL3!us5!|v&gO2S4D!sa'<Q3:!sS-!z,,!uQ+!sQ+X!wE'BQ!}^4!s$8!s@$g00L:S4EQ2aO1O!#;J$LZS4F!s7$g00M:S4G!s~$!s+3g00MXS4HQ10f@O2f8g00N6S4IQ10O1O4f4!sT'!sI$DO2f<Q!sD+O4f2!sz1!sL$BO2f:!sL,f6!s>&>O2!sZ$1!tV5!sH&AO2f9!s`-5!sD0EO2f=!tL03!sj6CO2f;!sj-7!s>&?!tL%O4g00NTS4J!sG$g00O2S4Kg00OVS4L!s;'PAS4Mg00P`S4NQ4Ng00Q@S4OQ4KQ!sL&Q4MQ!sB$Q4Og00Q`S4P!sB:RDS4Q!sB;hS4R!wQ%SSS4SQ!#>m%S4Tg00T6S4UQ!s<&cO2S4V!u8$T]S4WO7O6S4Xg00U=S4YQ4NO1Q!t79Q!t2'U_S4Z!st$!#C4'!#Lx$4[!#4t$\Q4Ug00VBS4]!sY%VeS4^!w#$TQ!sb&=Q14Q3oO1S4_O1O2O3!s@,3}!so%`O3O4Q!tt$8Q!tl+!v]8!s=<!uB>Q4Vg00WHS4a!v>'aO2S4b!tC&S4c!tD'g00WoS4d!t2ZXSS4e!uV&47O2S4f!t2&!scBfQ4aQ!t_+!u~_P!u1VbQ4UQ4V!tL'6S4gQ!y;GQ!xf'Y:S4h!s7$`!xL,!y='i!xa/!#dX%4jO3!tC$]!s\$^!tU'!z-'!yB,f!y2~!y2%!wA$T!xz+k!t4,!xuXQ!xp+1?O2S4l!xpIl!tU0!ud_X!x&Jh!z8'!wR7!}v'3~!wM%l!wMfc!vxl4[O2S4m!vxIm!|jl!{|Kl!{A=8!vm%m!vm~!vmV_O2S4n!vmIn!vm~!vm9!zg%\Q!#3P$!#3;<1>!#3;&n!v}f!~fn7O2S4o!v}Io!~f~!~f9!vl%!~L%oO2S4p!v_$!~q=p!w'%o!w'~!w'V4!#9R'q!w0Iq!w0~!w09o!vr=}!vr%q!vr~!vrV5O2S4r!vmIr!zw~!zw?pQ4m!zl>1>!vx%r!#?-~!#?-+!#E5$LO2S4s!vV+!wUk6O2S4t!wUIt!t]$s!wUf!#E$Vs!#E$1!x@Jb!x54s!#@,%t!x,8!zOCUQ!~k+O8!s$Cg00Y]!sw,OO2S4ug00Z?f0f2g00[1g00[KS4vg00[kS4wO2Q1PQ!s6$\Kf0f2O2Q4wO3dg00]7!wz$cf1O3O4S4xi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x!$gl$6i274__x4!s4$7i284__x5!s4$8i294__x6!s4$9i2:4__x7!s4$:i2;4__x8!s4$;i2<4__x9!s4$<i2=5__x10!s5$=i2>!s5$!t\%>i2?!s5$!t]%?i2@!s5$!t^%@i2A!s5$!t_%Ai2B!s5$!t`%Bi2C!s5$!ta%Ci2D!s5$!tb%Di2E!s5$!tc%Ei2F!s5$!td%Fi2G5__x2!td%Gi2H!s5$!td%H!w6$!s%_tg00]VS4y!$6S$S4z!$9>%<!$9>'fEO2S4{fC!$91,!$=],fBO2S4|Q1jfB!$=;02>Q!s~,}!$?8-fEf?!$_<&!$?,%fFO2S4~!t40!$:5$!t&+!$9z-!tv'!ss%7!so,sfFO2!tz<;O2Q1jf;!tw1!tk'fEQ11Q4~f<!se:AO2S50Q1jfA!sh9Q1;fD!$Y2$!so$B!uD4!se+!uD91f?!$ZA$1Q4{!se6!tV%=!u=%=!sl9fD!se&>!se:>!se%>!tS=C!tS-?!sl/k!sl,!$Tz$fC!$nH/Q1d!xc+!su'a!wb'LfCO2fD!sv/!t~$AfB!s8'!s+~!s+'124!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$Hf0f2f9f1f@f8fGf?fNfpfqfUfMf\fTfcfFfrfifjf[fbf7f=f>fDfEfKfLfRfSfYfZf`fafgfhfnfoOVi2I7__arithpB212Ii2J2r7!s2$Ji2K2q!s2%Ki2L3H43!s3$Li2M3H42!s3$Mi2N3H41!s3$Ni2O3H40!s3$Oi2P3H39!s3$Pi2Q2r6!s2$Qi2R2q!s2%Ri2S3H38!s3$Si2T3H3!tA%Ti2U3H3!sM%Ui2V3H35!s3$Vi2W3H34!s3$Wi2X2r!s?%Xi2Y2q!s2%Yi2Z3H3!u$%Zi2[3H3!u$%[i2\3H3!u$%\i2]3H3!u$%]i2^3H2!u$%^i2_2r!t3%_i2`2q!s2%`i2a3H2!u$%ai2b3H2!u$%bi2c3H2!u$%ci2d3H2!t[%di2e3H2!sg%ei2f2r!tg%fi2g2q!s2%gi2h3H2!s3%hi2i3H2!u$%ii2j3H2!u$%ji2k3H2!u$%ki2l3H1!u$%li2m2r!sY%mi2n2q!s2%ni2o3H1!u$%oi2p3H1!u$%pi2q3H1!u$%qi2r3H1!u$%ri2s3H1!u$%si2t2r!tM%ti2u2q!s2%ui2v3H1!u$%vi2w3H1!tA%wi2x3H1!sM%xi2y3H1!u$%yi2z2H!u#%zi2{2r!s>%{i2|2q!s2%|i2}2H!t~%}i2~2H!t}%~i302H!t|$30i312H!t{$31i322H!tz$32i331r!s1$3i341q!s1$4i352H!tw$35i362H!tv$36i372H!tu$37i382H!tP$38i391H!s1$9!$NH-f!$v$$!$S61\f0O2S51Q1f!%+0$g00^3Q1:O1O2S52!#F[$53O2Q52O2Q!s0$!%$q4J!t2,TO!%&p-54O3e!tU93Q1:Q51!sv7!s\&Xg00^QS55f1Q1NQ!#o/%Q!#n~%!#l9&Q!#kx%!#H$G!#I#$NO2!#G}'uQ4x!wi$!x`%!xs%3!$Ow&NO2f!xH%IS56O3O6Q1ZQ55Q1YQ1NQ!s9'2Q1ZQ1VQ1RO1O2!sF$ZQ1R!u%nR!u%LR!u%,!tk%Fg00_4Q1EO1O6Q1Hg00`XQ1GO1O6O3i3:1hpB013:i3;1X!s1$;i3<1t!s1$<o").
Qed.
(* the UBSan build zero-extends with sll 32 / srl 32 *)

Lemma dict_total_in_eq_u : forall t X h,
  wz (t + Z.land (Z.land (bv_swrap 32 (Z.land X 18446744073709551615 - h)) 18446744073709551615 ≪ 32) 18446744073709551615 ≫ 32)
  = wz (wrap64 (t + wrap32 (X - h))).
Proof.
  intros t X h. rewrite <- dict_total_in_eq. f_equal. f_equal.
  change 18446744073709551615 with (Z.ones 64). change 4294967295 with (Z.ones 32).
  set (y := Z.land (bv_swrap 32 (Z.land X (Z.ones 64) - h)) (Z.ones 64)).
  assert (Ry : 0 <= y < 2 ^ 64) by (subst y; rewrite Z.land_ones by lia; apply Z.mod_pos_bound; lia).
  rewrite Z.land_ones by lia. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. rewrite Z.land_ones by lia.
  change (2 ^ 64) with 18446744073709551616 in *. change (2 ^ 32) with 4294967296.
  Z.div_mod_to_equations. nia.
Qed.
Definition DQ (X : ictx) (r : iregs) (q : iscrh) : Prop :=
  h9 q = wz (il_NO (ix_L X) + ir_put r) /\ h13 q = wz (il_S (ix_L X)) /\ h18 q = wz (ir_bits r) /\ h22 q = wz (ir_hold r)
  /\ h24 q = wz (ir_have r) /\ h25 q = wz (il_NI (ix_L X) + ir_next r).
Lemma dict_core11 : forall flush X w q ms,
  ix_flush X = flush -> 0 <= flush <= 4 -> ILOOPh X w PC_DICT q ms -> DQ X (w_r w) q ->
  ix_ok X -> WINV w -> PATG X w -> is_mode (w_s w) = DICT ->
  evt usegs (fun ms' => IPOST X (arm_DICT ivar_ref flush w) ms' /\ PATG X (wof (arm_DICT ivar_ref flush w))) ms.
Proof.
  intros flush X [s c r] [x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31] ms EF RF HL HQ XO HW HP HM.
  unfold DQ in HQ. hred_in HQ. cbn [w_r] in HQ. destruct HQ as (-> & -> & -> & -> & -> & ->).
  rewrite arm_DICT_eq.
  pose proof HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB & PBK). cbn [w_s w_c w_r] in *.
  assert (Pf0 : is_flags s = 0) by (destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM in E; discriminate E).
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  assert (HAV : ir_have r < 2^31 /\ ir_left r < 2^31) by (rewrite Pin in Rnh; lia).
  assert (HISR : ISR s) by (split; assumption).
  destruct (Z.eq_dec (is_havedict s) 0) as [D0|D1].
  -
    replace (is_havedict s =? 0) with true by (symmetry; apply Z.eqb_eq; exact D0). cbv zeta. rewrite RESTORE_eq. cbn [w_s w_c w_r].
    assert (HPUT0 : ir_put r = 0) by (apply (NOPUTb_false _ _ (PATG_noput _ _ _ _ HP)); right; left; exact HM).
    clear RH HCORE HMF HWF HWB Rin Pfl PL PHD HREGS HW.
    iarm_openh HL. ix_open XO.
    pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
    pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
    open_IST ST. open_isA GA. open_izs ZS. ifineS m.
    unfold PC_DICT. zs. rewrite D0. zs. br_false.
    do 17 zs.
    itr_groups MUf WMf.
    apply evt_done. split; [| cbn [wof]; eapply PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| exact Pf0| exact Pgz| first [reflexivity | exact (PATG_noput _ _ _ _ HP)]..| | bk_keep]; exact HISR].
    cbn [IPOST]. eapply IRET_intro; inorm; [ireg .. | | intros _; unfold RST; cbn [w_c w_r]; ired; repeat split; exact HPUT0].
    apply IMEML_intro; inorm.
    + exists (wz (ir_ret r)), j0, jf. exact FRM.
    + exact STK.
    + eexists _, _, _, _, _. unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE. cbn [app]. inorm. close_cells ZS.
      all: first [apply dict_total_in_eq_u | apply dict_total_in_eq].
    + constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY].
    + exact IN.
    + unfold iout. exact OUT.
    + eassumption.
    + exact MU.
    + exact WM.
  -
    replace (is_havedict s =? 0) with false by (symmetry; apply Z.eqb_neq; exact D1).
    assert (D1' : is_havedict s = 1) by (destruct PHD; [contradiction| assumption]).
    set (w1 := mkW (iset_mode (iset_check s iadler32_init) TYPE) (icset_adler c iadler32_init) r).
    assert (HW1 : WINV w1).
    { unfold WINV, w1. cbn [w_s w_c w_r]. split; [exact HCORE|]. split; [exact HREGS|].
      rewrite HM in HMF, HWF. unfold MF, WF in *. cbn in HMF, HWF |- *. destruct HMF as [HMF1 HMF2].
      split; [split; [split; [exact HMF1| intros _; exact adler_canon_1]| exact HMF2]|]. split; [exact HWF| exact HWB]. }
    assert (HP1 : PATG X w1).
    { unfold w1. eapply PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| exact Pf0| unfold TYPE, FLAGS, HCRC; cbn; lia| reflexivity..| | bk_keep]. exact HISR. }
    eapply (evt_cut usegs (fun ms' => exists x26' x12', ILOOP X w1 PC_TYPE x26' x12' ms')).
    2:{ intros ms1 (x26' & x12' & H1). exact (type_core flush X w1 x26' x12' ms1 EF RF H1 XO HW1 HP1 eq_refl). }
    clear RH HCORE HMF HWF HWB Rin Pfl PL PHD HREGS HW HW1 HP1. subst w1.
    iarm_openh HL. ix_open XO.
    pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
    pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
    open_IST ST. open_isA GA. open_izs ZS. ifineS m.
    unfold PC_DICT. zs. rewrite D1'. zs. br_true.
    do 4 zs.
    remember (wz (bv_unsigned (ix_sp X) + -256)) as spw eqn:Espw.
    assert (ESP : bv_unsigned spw = bv_unsigned (ix_sp X) + -256) by (rewrite Espw; apply unsigned_lit; lia).
    call (ShortUbsanWindow.adler32_null_spec (ix_lo X)).
    1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ eassumption. }
    1:{ rewrite ESP. exact STK. } 1:{ rewrite ESP. unfold ShortUbsanWindow.ADLER32_FRAME. lia. }
    lazymatch goal with H : stk usegs _ _ (bv_unsigned spw) |- _ => rewrite ESP in H; rename H into STK end.
    subst spw.
    do 8 zs.
    itr_groups MUf WMf.
    apply evt_done. eexists _, _. eapply ILOOP_intro; inorm; [ireg .. |].
    apply IMEM_intro; inorm.
    + exists j0, jf. exact FRM.
    + exact STK.
    + eexists _, _, _, _, _. unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE, iadler32_init. cbn [app]. inorm. close_cells ZS.
    + constructor; inorm; [unfold isA, isA_cells, iadler32_init; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY].
    + exact IN.
    + unfold iout. exact OUT.
    + eassumption.
    + exact MU.
    + exact WM.
Qed.
Lemma arm_DICT_ok : forall flush, 0 <= flush <= 4 -> arm_stmtg flush DICT PC_DICT (arm_DICT ivar_ref flush).
Proof.
  intros flush RF X w x12 ms EF HL XO HW _ HP HM.
  destruct (ILOOPh_of_ILOOP _ _ _ _ _ _ HL) as (q & HL' & _ & _ & HH).
  apply (dict_core11 flush X w q ms EF RF HL'); [|assumption ..].
  unfold hhome in HH. unfold DQ. destruct HH as (E9 & _ & _ & E13 & E18 & E22 & E24 & E25). repeat split; assumption.
Qed.
