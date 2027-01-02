(** * EnoughFitsA12 — A1 (regime_split) + A2 (regime_b), proved AS FROZEN
    (a5 fit-check pass at EnoughFitsDesign.v ; Tier-A statements
    consumed verbatim from that file — no respells).

    Shared work-integrity lemmas (A3's future diet) are factored
    standalone: [it_pre_go_fields], [it_findmax_le/zero_above/hit],
    [it_findmin_spec], [it_count_ge/nonneg/hit/sum_le],
    [it_sort_range], [codes_pos], [work_lens_le_max],
    [it_mass_drop_zeros], [it_mass_le_sum2], [complete_min_small].

    f1 COMPLIANCE: no it_subsz fact enters any context (A1/A2 never
    reach the opening's sizing); every lia is need-set clear-guarded;
    no backtracking fallbacks.

    A2 took NO band2 narrowing: [codes >= 1] comes from PreGo itself
    (findmax <> 0 forces a nonzero count, impossible at codes = 0), so
    the frozen premise set sufficed. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import
  Base Inftrees ItGTblGeom.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import Gap7Strict.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import EnoughFitsDesign.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_EnoughFitsA12 () := KReplay.lz_vm "##cfI47Corelib7Numbers7BinNums1Z00!sD,4Init9Datatypes4list!sF>3nat00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit4Spec8PngModel8Inftrees5ItCtx!t-}4ItS!uT55Logic2eq!uO~ItPre00C!t-z6it_preC8!t,b:Gap7Strict<lens_of_listC56Stdlib6ZArith6BinInt1Z6of_natC!yF;6length!unr4Base5tnoneK!wx~re04!up<3eqb!x={:it_findmaxK!}@@2!sEA1!to{7MAXBITS!t-{8it_coun!z7>to_natK!#5=>1!z5xzzero!#6?<bool00K!#3i:1!zo~Pre02!ujw4tset!t#w7mkCodeT!x5@2!sD=8positive!sKI3!w}<6option!#7H|8it_kraft!t/{=it_incomplet!#5m~Pre!#3_|9it_enough!~X=shiftl!#7?<lt!#7?~!#7?$in!w$~Pre03!t-~Ctx01!v^=sub!#=f;3snd!#3hwzarr!#:L{it_sort!t-~_offs!v7y!#6yt!u/,CT_LEN!#=]{5lbase!#6Q{CT_DIS!#?l|5d!u5~s4lex!xH|4dext!#;YF!#?v{!#N&$1!#N&73and!#L{}x_type!t,~root!#N&c=EnoughFitsA125pre_!#5X{5x_max!u%r6pre_mx!w-~lens!t,~work!v2r8pre!s~%!x8{s_len!x8xn!#9]{s!#O3%!u+q7pre_cn!#V{2!#3i%not!#[-9x!#N]3!#I~41K!#OG@2!sFB1!tc86eq_ind!tf85False!#]394True!#Pd9!sB%!t?99!s{$_ind!sE87f_equa!#Gr=geb!sC=addK!#8,;!#E7<7eqb_neq!#S&9x!wC>!we'2".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(* ==========================================================================
   0.  Abbreviations for it_pre's internal terms (proof-side names; the
       frozen statements are untouched).
   ========================================================================== *)

Definition pre_cnt (l : list nat) : zarr :=
  it_count (Z.to_nat (Z.of_nat (length l))) 0 (lens_of_list l) zzero.
Definition pre_mx (l : list nat) : Z :=
  it_findmax 15%nat MAXBITS (pre_cnt l).
Definition pre_mn (l : list nat) : Z :=
  it_findmin 16%nat 1 (pre_mx l) (pre_cnt l).
Definition pre_r (l : list nat) (root0 : Z) : Z :=
  let r1 := if pre_mx l <? root0 then pre_mx l else root0 in
  if r1 <? pre_mn l then pre_mn l else r1.
Definition pre_work (l : list nat) : zarr :=
  snd (it_sort (Z.to_nat (Z.of_nat (length l))) 0 (lens_of_list l)
        (it_offs 14%nat 1 (pre_cnt l) (zset zzero 1 0)) zzero).

(* ==========================================================================
   1.  it_pre inversion (PreGo fields).
   ========================================================================== *)

Lemma it_pre_go_fields : forall ty (l : list nat) root0 c st,
  it_pre ty (lens_of_list l) (Z.of_nat (length l)) root0 tnone
    = PreGo c st ->
  x_type c = ty
  /\ x_root c = pre_r l root0
  /\ x_max c = pre_mx l
  /\ x_lens c = lens_of_list l
  /\ x_work c = pre_work l
  /\ s_len st = pre_mn l
  /\ s_count st = pre_cnt l
  /\ pre_mx l <> 0
  /\ (exists lft, it_kraft 15%nat 1 1 (pre_cnt l) = Some lft
        /\ it_incomplete ty lft (pre_mx l) = false).
Proof.
  ltac2:(KReplay.run1z (kr_t_EnoughFitsA12 ()) [] "#&WQp%1p%2p%3p%4p%5p%6p%7p%8p'2g0000S10g000Ng000nS11O1Q!s8$1MS12g002mS13g004LS14g004fS15g006Ff4g007eS16f3O1g009>S17g009^S18Q11f3O2O1f2g00:>S19O5g00;XS1:f1f0O2O3g00=8S1;g00=US1<g00?8S1=Q!s%Lg00?WO1!s$=S1>O1S1?g00@6S1@g00AVS1Ag00C7S1BQ17Q!t|%4O2O1!u?$CWS1CQ16f4!s5$D5S1DO4O3Q1CO2g00EOS1Eg00EoS1FQ1Ef0O2S1GQ14Q1EQ1;Q1<Q1?Q1@Q1AQ!t1/5!t1%Q!t+%5O1Q!t#-f0O3!sf$!slC7!sl07!sl&S1H!so04Q15!so$5f1g00FIg00GiS1IQ1IQ19Q1Cg00IBg00J^S1Jg00K<S1KQ!s%1g00KaS1L!vi%MO1S1NO1S1O!s7%PO1Q1JQ1L!t]$O3S1QO3!s8,QO3O1S1Rg00LFS1SQ10Q!yT$LhS1T!uT$!sQ'!s-'!ua18O2O1S1UO1S1V!ug&8!ug+WO4S1X!u[%g00NIS1Yf:f0!vX<9!su%ZO1S1[!su&9!su+\O3S1]!zT$OoS1^!t#+QOS1_f:g00S1S1`!t{,E!|:%SQS1a!s4%Q1aQ1]f8O2!s,$n010!s#$2!|z%bg00SnS1c!z|$?O1S1d!su,]Q1\O4S1eO2Q1eQ1b!se-101S1fO2S1g!zB$UQS1hQ1:g00W1S1if:Q1Z!uF+fQ1]g00XQS1jQ1g!t1'!s`$XnS1kg00YKS1lQ1lg00ZdS1mQ!v1/g00\DS1nQ1>!tn,\g00]dS1oQ1D!xe2pO4Q1DO5O3S1q!v%$lQ1;!vR$_=S1rO2S1sg00`]S1t!sF1b;S1uO2S1vg00c\S1wQ1q!vW01!s41!se'sg00e:S1x!s7'vg00fWS1y!sgG0Q1sQ!{^$h4S1z!{U$P!#3:&{!sI'v!v1$J!{v'!sM%!{t&|O1S1}!s2%~!xX1!s41O:g00hYS20!st$C!xK$C!wl$!t'%z!s%~!t|&2!s'$2O1!s$[S23!y`$eQ1\Q19O;O2!w&A^i201xi213lftn1011!v'$211121!vA21Q1:f6f5O2S24!}8$j8S25Q14!|p%jSS26f7O1f:O3Q!s?-l2S27f7!zo$mQS28f9f8O2!sK1nfS29!sK%10DS2:f9O1!sI,lg011ZS2;!#6J$6!sD539S2<!sg&4XS2=!sI10g0160S2>f6!sI$7NS2?!sl58dS2@!sI&:DS2A!sI+g01;[S2B!st%Q!to%!|h$!sS$<4S2C!zM$0!sv'SQ10O1Q!#6C82Af:O1O4g01<NS2DQ10f0O2S2E!#8g%EQ1Yf;f!t8$:O1O3g01=0S2FO3O2pB0121O2!s$3S2Gi221HpB1122i233Emx!s3$3f1!#:TD6!#:T/6O!#;B/S2Hg01=PS2I!#:Z+RQ1:f5f4O2S2J!tr$>0S2K!sB'5Q15p-0f0g01>LS2Lg01>iS2MQ2LQ2Li241ii251ti261ci272stn01124000400101250020126127i281e!ur$8g01?ES2NQ24f0O6Q!t%$?aS2OQ2Gf0O2i292H0pB2129!sY$!vS%!v{'2HQ2F!u>,!#;=%!ws:1HO!vY%5Q1Yf9!#:\/WO3S2PO3Q!#:'&Q1_f9Q!#9y2Q!#9t-2Pf7O2!s,$!#9t12QQ1cQ!#9g,2PQ1WO4S2RO2Q2RQ2Q!#9g12SO2S2TO2Q1hQ1:Q1if9Q1U!#<t&2S!si$jQ2T!#9X+Q1kQ1l!s%$mQ!#=K0!#9D0WQ!#9+-2U!#8d+9Q1rO2S2VQ!#8z-9Q1uO2S2WQ1wQ2U!#8pE2VQ!#8k'2WQ1y!s]G0!s]$!#8O&2W!u7$!#8,AQ!#8$'2R!s+$S!s+$3Q2T!s8$W!#6/H!#5{4Q2JO3Q1X!~O,F!s1'f0O2!~iE1\O4!#D>$!zD%!sVD!}k1;!}k0;!}k'4!#E9-!{E&f1!{+,>!#Bb==O2O1S2XO1S2Y!t#&=!t#&S2ZO3S2[!{X2>!{XB[f<O2!s,$!{X3\!{X3[Q2ZO4S2]O2Q2]Q2\!{X3^O2S2_!{X/>Q2X!ts'2^Q2[!{X$_!{X:!uJ1!{X02Z!{X1`!{B,>!{X&a!{X0>!{X&b!{X$`!{XGa!{X-b!{X$`!{XGa!{X-b!{XR]!s+$^!{X'_!vv$Z!{X8S2c!{[G1:f:f9O2S2d!#<S,Q2!z@$f>!s:07!zT$28f=f<!#>6/Q29!sA%:f=!#<x/Q2;!{0%6!s?4<!sX%=!s?10Q2>f:O1Q2?!sX4@!s?%A!s?,!#=\-!xr$CO3O1Q!#=WR>O1O4Q!#=H0?!#=H$>!t9%!#=CAe!#=>&:2Ek!s2$:f1!~bW<!~b0<!~b+!tk,5!~X/1Q!}v'!x[5:f;f:!wl$!uD$2!#3';>!tB0>!tB'3O!#S$$!#Sq'Yf@f3!sl<?!sl0?!sl-!#Sr1YfBf5!sm<A!#4`$fO1S2g!ss&A!#4`'hO3S2i!sy'!#S|-!#4r/C!#4r@!tJ;B!tJ%jO1S2k!tJ&B!tJ+lO3S2mfAO2Q2mfA!#5T2n!#5T2mQ2lO4S2oO2Q2oQ2n!#5T2pO2S2qO2S2r!#5W+CQ2j!tF'2pQ2mQ1jQ2q!#5W:!tu0!#5W0l!#5W0s!#5A+C!#5W%t!#5W/C!#5W%uQ1wQ2s!#5WFt!#5W,uQ1y!s]G0!s]$!#5W'u!#5WQo!s+$p!#5W&q!vy$l!#>1G:f@f?O2S2v!#5?1AO1fD!#5?1A!#5?$C!y'$!#5?0!sA$:fC!#5?3!zf$6!s?4<!sX%=!s?10Q2>f@!#5?$!sX3@!s?%A!s?,!#5?-CO!#5?[D!#5?5E!#5?$D!#5?Gw!#5?&;4Einc!s4$;!#KX+YfAf4!|n<@!#3%/@!#3%,S2xQ!#KT-^Q1:f?f>O2S2yO3Q!#KO%^!#KO,Q!#KB&Q2L!#K0=!#K'$S2zQ2NQ2v!#K%%Q2OQ2wf0O2!#Jv3;!uB&2x!#Jv/!#3a&B!#AUAif@O2!s,$!#3#2{!#3#2iQ2hO4S2|O2Q2|Q2{!#3#2}O2S2~!#AU-BQ2f!#5h&2}Q2i!~|$~!~|;!#6?/!~|1h!~|030!~f,B!~|%31!~|0B!~|%32Q1wQ30!~|F31!~|,32Q1y!s]G0!s]$!~|'32!~|R|!s+$}!~|'~!vv$h!~|8Q!yo%r!t9$!#;&'_fD!#92XC!{B0C!#9+&33O3S34fBO2Q34fB!y'235!y'234Q33O4S36O2Q36Q35!y'1O2!#i23_fF!u%YEO2O1S37O1S38!u/&E!u/+9O3S3:fDO2Q3:fD!u/3;!u/3:Q39O4S3<O2Q3<Q3;!{423=O2S3>!#jP6!{F,G!tl,F!tl%?Q16fF!uNG3?O1S3@!u?&F!u?+AO3S3BfEO2Q3BfE!u?3C!u?3BQ3AO4S3!up$DQ3C!u?3EQ3BQ1j!w;/3EO2S3F!}>:!tc1!}>03A!}>1G!}$,G!}>&H!}>0G!}>&I!}>$G!}>GH!}>-I!}>$G!}>GH!}>-I!}>Q3D!s+$E!}>&3F!vg$A!}>&S3J!t@3:fDfCO2S3K!#=11EO1fH!#=11E!#=1$G!y9$!#=10!sA$:fG!#=13!{>$6!s?4<!sX%=!s?10Q2>fD!#=1$!sX3@!s?%A!s?,!#=1-G!#=1\H!#=15I!#=1$H!#=1F3L!#=1&<3Een!s3$<!#=0+_fE!#3+XD!#5//D!|e+MO3S3NfCO2Q3NfC!|e3O!|e3NQ3MO4S3PO2Q3PQ3O!#5/4S3Q!#>D/hQ1:!#B`$S3R!#>D+h!#>D/!#>A$M!#>DFQ2NQ3K!#>A,3L!#>A7<!vS&3Q!#>A/:Q1ifFQ37!#6#&3=Q3:Q1jQ3>!~X;!#6V/!~X19!~X1S!~B,F!~X&T!~X0F!~X&U!~X$S!~XGT!~X-U!~X$S!~XGT!~X-U!~XR<!s+$=!~X'>Q3<!ua$!~X$Q3RO3g01@@S3V!vr$3!x:%Q13f0!sl,!yQ1!zX;G!#8p$WO1S3X!w-&G!z^+YO3S3ZQ3YO4S3!#vk$!{Z43ZfFO2!s,$!z~3\Q3[O2Q3[Q3!#]M23!#Y{$3!#8O/]O2S3^!sV$Y!ud$S3_!uGSH!uG%`O1S3a!uG&H!uG+bO3S3cQ3bO4S3d!uG:cfGO2!s,$!uG3eQ3dO2Q3dQ3e!uG3f!uG6fO2S3g!sV$b!uG$Q3_f0!|r-11112501!|r23J!|r'14Q13!uz-E!#qs$@]S3h!#472;Q1A!#;n1DQ1@O5Q1CO2!sLAJQ1KQ2!#v6$3i!sY&S3j!s\Dz!#y]&!#w\$3k!s,%l!si+m!tGF!s\'n!s\+o!tGG|!s\%p!s\+q!s\D}O1S3r!sW+s!t5GM!t5%t!s\+u!s\DNO1S3v!sW+w!sWC2!t0$x!sW+y!sWC3kO1S3z!sW+{!taD|O1S3|!sW+}!sWDMO1S3~!sW'40!vIG!xs%41!s\+!z5G!s\'3!s\+4!s\DLO!t2,5!sE$!s;%!}h1Q43!s73!sH33!#7=-100Q3|!s73z!s73x!s73v!s73t!s73r!s73p!s73n!s73l!s73i!s721@!s71S46O2Q46!v[&4!#J:$0Q3hQ43Q!sC24!sC-1!sC32!sC,3~!sC30!sC-|!sC2!ym+3hQ3z!sC3{!sC-x!sC3y!sC-v!sC3w!sC-t!sC3u!sC-r!sC3s!sC-p!sC3q!sC-n!sC3o!sC-l!sC3m!sC-i!sC3j!sC,1JQ22O1S47!sK2!{A947!#7T0!#83%OO1S48!shI8!sh'46Q48!y81!s401Q47!sE@!z/3!sE3l!sEAn!sEAp!sEAr!sEAt!sEAv!sEAx!sEAz!sEA|!sEA~!sE@!#4//!sE63!sE@!#5<4!sJ4S49!y$$!y:%!#@f,46fE!y,$!#Tn/100S4:Q49O2Q49Q4:!st3;Q!#@f34;!sS%!#QD%fCO3Q!#Eb%2!#Eb&2f0Q1ifIQ3`Q!#Ba%3fQ3cQ1jQ3!$=6,!#Ia0!#C8/!#Ia0b!#Ia/4<!uO$lQ1;fI!#Ia$4=!#Ia/I!#Ia$4>Q1wQ4!#|W0!#Ia84=!#Ia+4>Q1y!s]G0!s]$!#50&4>!u7$!#Ia?S4?O:S4@Q1ifJ!#F7+IO2O1S4AQ16fIO!#PlE4AO1S4B!vP&!sY$DO4S4CO3S4DfHO2Q4DfH!tK3E!#Go14DQ4CO4S4FO2Q4FQ4E!xp3GQ4D!#ZJ14GO2!x2:!t`1!x204C!x21H!wt,J!x2&I!x20J!x2&J!x2$H!x2GI!x2-J!x2$H!x2GI!x2-J!x2EO:Q4@f1!#I@D!#RO$HQ3WQ!#Mp%3]Q3Z!{l$^!{l;!#NG/!{l1Y!v`1K!vJ,H!v`&L!v`0H!v`&M!v`$K!v`GL!v`-M!v`$K!v`GL!v`-M!{lGNO:Q3_O2Q1:fEfDO2f1!#L_%2!vR3!{r6!#;I-!#Qo0!#La:!sL23iO5S4O!#Dr%P!sRAlO5S4Q!sR&R!sRAnO5S4S!sR&T!sRApO5S4U!sR&V!sRArO5S4W!sR&X!sRAtO5S4Y!sR&Z!sRAvO5S4[!sR&\!sRAxO5S4]!sR&^!sRAzO5S4_!sR&`!sRA|O5S4a!sR&b!sRA~O5S4c!sR&d!sR@41O5S4e!sR&f!sRA3O5S4g!sR&h!yxA!#KH&S4i!sW&j!sH$!#KK~!#KK~!#KKnkfFO2Q4k!#[V/!s@$l!vs&!#Wa,4k!sR$!s?&4!#G`,43!sC3h!sC-!s`4f!sC,3~!sC3d!sC-|!sC3b!sC-z!sC3`!sC-x!sC3^!sC-v!sC3\!sC-t!sC3Z!sC-r!sC3X!sC-p!sC3V!sC-n!sC3T!sC-l!sC3R!sC-i!sC3P!sC,47!sC2!|>:!#Kq448!s`I!#Ki+k!#Ki~!#Ki~!#Ki~!#Ki~!#Ki~!#KiMmO2Q4mQ4l!s?3n!yS$!#EB0n!#EB;!yp1o!s%LpQ43Q4iO3S4oQ41g01A:S4p!sB/Q43O4Q4gO2S4qO3S4rQ3~Q!sJ%!s[$Q4qQ41O4Q4eO2S4sO3S4tQ3|!sJ'!sV%sQ3~O4Q4cO2S4uO3S4vQ3z!sJ'!sV%uQ3|O4Q4aO2S4wO3S4xQ3x!sJ'!sV%wQ3zO4Q4_O2S4yO3S4zQ3v!sJ'!sV%yQ3xO4Q4]O2S4{O3S4|Q3t!sJ'!sV%{Q3vO4Q4[O2S4}O3S4~Q3r!sJ'!sV%}Q3tO4Q4YO2S50O3S51Q3p!sJ'!sV$50Q3rO4Q4WO2S52O3S53Q3n!sJ&!sV%52Q3pO4Q4UO2S54O3S55Q3l!sJ'!sV$54Q3nO4Q4SO2S56O3S57Q3i!sJ'!sV$56Q3lO4Q4QO2S58O3Q47!sG'!sS$58Q3iO4Q4O!$BH$!#GB$59Q1!#FO'!#G8&!#G-$59!z5-!#G-L!s]B4NO:f!#yq&2!#R[2!#5g%!#FA:!#ni0!#FA:!sL23iO5S5:!#?h$5;!sRAlO5S5<!sR&=!sRAnO5S5>!sR&?!sRApO5S5@!sR&A!sRArO5S5B!sR&C!sRAtO5S5D!sR&E!sRAvO5S5F!sR&G!sRAxO5S5H!sR&I!sRAzO5S5J!sR&K!sRA|O5S5L!sR&M!sRA~O5S5N!sR&O!sR@41O5S5P!sR&Q!sRA3O5S5R!sR&S!yxA!#FA'5T!sW&!#zE$!#FA~!#FA~!#FAm5VfGO2Q5V!#xP/!s@$W!vs&!#FA,5V!sR$!s?&5U!sH,43!sC3S!sC-!s`4Q!sC,3~!sC3O!sC-|!sC3M!sC-z!sC3K!sC-x!sC3I!sC-v!sC3G!sC-t!sC3E!sC-r!sC3C!sC-p!sC3A!sC-n!sC3?!sC-l!sC3=!sC-i!sC3;!sC,47!sC2!|>:!#FA7!s`H!#FA'5V!#FA~!#FA~!#FA~!#FA~!#FA~!#FAL5XO2Q5XQ5W!s?3Y!yS$!#FA/5Y!#FA<!yp0!#FAQ5TO3S5ZQ41Q!#F<-5T!#F<$5RO2S5[O3S5\!#F<+!sV%5[!#F<$5PO2S5]O3S5^!#F<+!sV%5]!#F<$5NO2S5_O3S5`!#F<+!sV%5_!#F<$5LO2S5aO3S5b!#F<+!sV%5a!#F<$5JO2S5cO3S5d!#F<+!sV%5c!#F<$5HO2S5eO3S5f!#F<+!sV%5e!#F<$5FO2S5gO3S5h!#F<+!sV%5g!#F<$5DO2S5iO3S5j!#F<+!sV%5i!#F<$5BO2S5kO3S5l!#F<,!sV$5k!#F<$5@O2S5mO3S5n!#F<,!sV$5m!#F<$5>O2S5oO3S5p!#F<,!sV$5o!#F<$5<O2S5q!#F</!sS$5q!#F<$5:!#F</!$M&$!#nS$!#F<'>Q1wQ5!}k/!#o2L!s]B4?O:f!$<W&!$382Q!$339!#n<1!#F59!sL3!$2~+5s!sOA!$2d'5t!sOA!$2W'5u!sOA!$2J'5v!sOA!$2B'5w!sOA!$25'5x!sOA!$2,'5y!sOA!$1}'5z!sOA!$1u'5{!sOA!$1m'5|!sOA!$1e'5}!sO@!$1X+5~!sOA!$1K'60!yQA!#Ef&!sT&!$Fk$!#Ec~!#Ec~!#Ecm62O2Q6!|`'6!$DO'hQ43Q!sC2!$0i,41!sC2!wo+!#E5$!sC2!$1--|!sC3|!sC-z!sC3!$1K0!sC2z!sC-v!sC3!$1h-t!sC3x!sC-r!sC3!$2,-p!sC3v!sC-n!sC3!$2J-l!sC3t!sC-i!sC3!$2g,47!sC2!{b:!#E57!s`H!#E5'62!#E5~!#E5~!#E5~!#E5~!#E5~!#E5L63!y$$!y:%!#[{,62fH!y,$!$'_/100S64Q63O2Q63Q64!st35Q!$1;365!sS%4C!$1;$F!$U3%2Q1ifK!$,n+JO2O1S66Q16fJO!#]_B1BQ66O1S67!{8&J!#8,%!#>X7!sL33iO5S68!#8Q%9!sRAlO5S6!#^;%6;!sRAnO5S6!#^;%6=!sRApO5S6!#^;%6?!sRArO5S6!#^;%6A!sRAtO5S6B!sR&C!sRAvO5S6!#^;%6E!sRAxO5S6!#^;%6G!sRAzO5S6!#^;%6I!sRA|O5S6!#^;%6K!sRA~O5S6!#^;%6M!sR@41O5S6!#^;%6O!sRA3O5S6!#^;%6Q!sR@!#]g+6!#^@%6S!sH$!#?&~!#?&~!#?&nTfIO2Q6TfI!s@3!#]E,!~x+T!sR$!s?&6!#]J-3!sC3!#]J,4!s`4!#]J-~!sC3!#]J-|!sC3!#]J-z!sC3!#]J-x!sC3!#]J-v!sC3!#]J-t!sC3!#]J-r!sC3!#]J-p!sC3!#]J-n!sC3!#]J-l!sC3!#]J,3i!sC39!sC,47!sC2!|>:!#?X8!s`G!#?X+T!#?X~!#?X~!#?X~!#?X~!#?X~!#?XMVO2Q6VQ6U!s?3W!yS$!#]g/6WO2S6X!#]j9!ys1!#]jQ6RO3S6Y!#]j26R!#]j$6PO2S6ZO3S6[!#]j+!sV%6Z!#]j$6NO2S6\O3S6]!#]j+!sV%6\!#]j$6LO2S6^O3S6_!#]j+!sV%6^!#]j$6JO2S6`O3S6a!#]j+!sV%6`!#]j$6HO2S6bO3S6c!#]j+!sV%6b!#]j$6FO2S6dO3S6e!#]j+!sV%6d!#]j$6DO2S6fO3S6g!#]j+!sV%6f!#]j$6BO2S6hO3S6i!#]j+!sV%6h!#]j$6@O2S6jO3S6k!#]j+!sV%6j!#]j$6>O2S6lO3S6m!#]j+!sV%6l!#]j$6<O2S6nO3S6o!#]j+!sV%6n!#]j$6:O2S6p!#]j-!sS%6p!#]j$68!#]j-6!%cn,K!$ED$6r!$ED/K!$ED$6sQ1wQ6!%cZF6r!#]~+6sQ1y!s]G0!s]$!#Qo&6s!zl$!$H~AS6tQ12!${^/0O1fL!${^10!${^$Kf!yQ$u!${a1!sD$:fK!${a30O1Q16!s?4<!sX%=!s?10Q2>fH!${a$!sX3@!s?%A!s?,!${a-KO!${a[L!${a5M!${a$L!${a7S6v!${d0!sA$6Q2K!#b>/6V!s+$WQ!#Kg$6X!s8$!#:?3O4S6w!$r2$6x!sg$!wO,Q1ifL!#Kw+K!#Kw$y!vo&!#;=&!#Kw=yO1S6z!t>&K!#D}%!#Kw8!sL2!#Kw${!#EF%|!sRAlO5S6}!sR&~!sRAnO5S70!sR%71!sRApO5S72!sR&3!sRArO5S74!sR&5!sRAtO5S76!sR&7!sRAvO5S7!#Nw%79!sRAxO5S7!#Nw%7;!sRAzO5S7!#Nw%7=!sRA|O5S7!#Nw%7?!sRA~O5S7!#Nw%7A!sR@41O5S7!#Nw%7C!sRA3O5S7!#Nw%7E!sR@!#Kw+7!#N|%7G!sH$!#Kw~!#Kw~!#Kwm7HfJO2Q7HfJ!s@3!#It,!#4M&7H!sR$!s?&7!#Iy,43!sC3!#Iy,4!s`4!#Iy-~!sC3!#Iy-|!sC3!#Iy-z!sC3!#Iy-x!sC3!#Iy-v!sC3!#Iy,3t!sC37!sC-r!sC3!$qs,3p!sC33!sC-n!sC3!#h0,3l!sC26!#gk-i!sC3!#gN,47!sC2!|>:!#Kw7!s`H!#Kw'7H!#Kw~!#Kw~!#Kw~!#Kw~!#Kw~!#KwL7JO2Q7JQ7I!s?3K!yS$!#Kw/7K!$&`;!yp1!#KtQ7FO3S7L!#Kt27F!#Kt$7DO2S7MO3S7N!#Kt+!sV%7M!#Kt$7BO2S7OO3S7P!#Kt+!sV%7O!#Kt$7@O2S7QO3S7R!#Kt+!sV%7Q!#Kt$7>O2S7SO3S7T!#Kt+!sV%7S!#Kt$7<O2S7UO3S7V!#Kt+!sV%7U!#Kt$7:O2S7WO3S7X!#Kt+!sV%7W!#Kt$78O2S7YO3S7Z!#Kt+!sV%7Y!#Kt$76O2S7[O3S7\!#Kt+!sV%7[!#Kt$74O2S7]O3S7^!#Kt+!sV%7]!#Kt$72O2S7_O3S7`!#Kt+!sV%7_!#Kt$70O2S7aO3S7b!#Kt+!sV%7a!#Kt%}O2S7c!#Kt-!sS%7c!#Kt%{!#Kt-7!$[;$lQ1;fL!#Kt$7e!#Kt/L!#Kt$7fQ1wQ7d!zD-!#Kt:7e!#Kt+7fQ1y!s]G0!s]$!#Kt&7!&/&$!#KtB7g!#Kc4Q7gO1Q!#K[2!s<%!#K\6!s@%!|#%!#K]0!sZ&!#K^60!#K^:0!#K^-!#J:77g01AWS7h!st%fKf!%Jh/6!$Ar&!$u&76wO3S7ifIO2Q7i!#cn/000S7j!$te17iQ6wO4S7kO2Q7kQ7j!#3L2lO3S7m!tN-TQ7iO3S7n!uN,!#Kf&!s,$O3S7o!sB,6q!#Xc=!%Zg0A!s;%!$qP,7pO3S7q!tL-VQ7kO3S7r!t0-w!um&s!#OO/7iQ!#OK$S7t!#ONP!#<V4O4S7u!#O_3L!%zM-7uO3S7v!#Oi1S7wO2S7xO2S7yO2S7zO2S7{O2S7|O2S7!}C$~O2Q1F!xZ$O2Q7hQ7mQ7~!s9%Q7l!s:&nQ7}!s:'i!s:&oQ7|!s:$!wJ'!s>&qQ7{!s>&7p!s:&rQ7z!sf'k!s:&sQ7y!sN&6w!s:&tQ7x!vK1EQ1;!&Ga$!%Jc$!w%'f2f1O3O1pB1000S80!s@,1f0O3O!&1U+!sQ$!se%S8!sW&Q81!sW,3f2!sq,g01B2!t@%f1n20!zQ'!%x>$000i2=1y!w$$=!s+$0!u#&80pB1!s;$1120f0Q7vQ1CfDO3pB2122g01BS!ux$wf>Q!|q&!xz@6wO4Q!&4y$>!#5n$!xl'Kf>!{p$!uK$f=f9O4!s$5!#TO/6tO1fKO3S8!#Y8-7!s>$S83Q7l!#4B1!s?%4!t5&!#4A,6t!|}/85!#4D/!s\%6Q7p!#4C0Q6xO1S87!|P$!#4C-!s?&8!|U$Q7y!#4C0eQ25Q!u$/83Q28fJfI!%WZ084Q2:!t`%!sX$!tc-86Q2=!sA,!sV&7Q2?!s;1lQ88!~e&!s;%!#ZT-!~z$!#ZTXK!#ZT5Lf0!#8=,!%W7?efGf0O6fHf1O6i2>3Hst!sR$>i2?2Hc!s2$?f0O1!%T-$!s0,!%T8-i2@1bn0112@01!#6\$f0f2!%Tc%<!s+$@!sW-;!sR<;!sR4:!u1%!#_#$!%}>Q:!%Xd/:!#5F%O4g01Bm!sn$O!%o30!&@x'!%o0&!%nP%d!%nP-e!%W57:i2A1oi2B1z!&'F$A01!&'F$B!uX0:!s+$A!s`-3!v+<3!v+4!%+d$6i2C5root0!s5$Ci2D1l!s1$Di2E2t!#3F$Eo").
Qed.

(* ==========================================================================
   2.  it_findmax / it_findmin characterizations.
   ========================================================================== *)

Lemma it_findmax_le : forall n m cnt,
  0 <= m -> Z.of_nat n <= m + 1 -> 0 <= it_findmax n m cnt <= m.
Proof.
  induction n as [|k IH]; intros m cnt Hm Hw; cbn [it_findmax].
  - clear -Hm; lia.
  - destruct (Z.eqb_spec (cnt m) 0) as [Hz|Hz].
    + destruct k as [|k'].
      * cbn [it_findmax]. clear -Hm; lia.
      * assert (Hm1 : 0 <= m - 1)
          by (rewrite !Nat2Z.inj_succ in Hw; clear -Hw; lia).
        assert (Hw1 : Z.of_nat (S k') <= (m - 1) + 1)
          by (rewrite !Nat2Z.inj_succ in *; clear -Hw; lia).
        pose proof (IH (m - 1) cnt Hm1 Hw1) as HI. clear -HI; lia.
    + clear -Hm; lia.
Qed.

Lemma it_findmax_zero_above : forall n m cnt j,
  m - Z.of_nat n < j <= m ->
  it_findmax n m cnt < j ->
  cnt j = 0.
Proof.
  induction n as [|k IH]; intros m cnt j Hw Hr.
  - cbn [it_findmax] in *. clear -Hw; lia.
  - cbn [it_findmax] in Hr.
    destruct (Z.eqb_spec (cnt m) 0) as [Hz|Hz].
    + destruct (Z.eqb_spec j m) as [He|He].
      * subst j. exact Hz.
      * apply (IH (m - 1) cnt j).
        { rewrite Nat2Z.inj_succ in Hw. clear -Hw He; lia. }
        { exact Hr. }
    + (* returned m; j <= m and m < j contradict *)
      clear -Hw Hr; lia.
Qed.

Lemma it_findmax_hit : forall n m cnt,
  it_findmax n m cnt <> 0 -> cnt (it_findmax n m cnt) <> 0.
Proof.
  induction n as [|k IH]; intros m cnt Hne; cbn [it_findmax] in *.
  - exfalso; apply Hne; reflexivity.
  - destruct (Z.eqb_spec (cnt m) 0) as [Hz|Hz].
    + apply IH. exact Hne.
    + exact Hz.
Qed.

(** Any present length in the scan window is <= the findmax result. *)
Lemma it_findmax_present_le : forall n m cnt j,
  m - Z.of_nat n < j <= m ->
  cnt j <> 0 ->
  j <= it_findmax n m cnt.
Proof.
  intros n m cnt j Hw Hne.
  destruct (Z.le_gt_cases j (it_findmax n m cnt)) as [Hle|Hgt];
    [exact Hle|].
  exfalso. apply Hne. exact (it_findmax_zero_above n m cnt j Hw Hgt).
Qed.

Lemma it_findmin_spec : forall n m mx cnt,
  0 <= m <= mx -> mx <= m + Z.of_nat n ->
  m <= it_findmin n m mx cnt <= mx
  /\ (forall j, m <= j < it_findmin n m mx cnt -> cnt j = 0).
Proof.
  induction n as [|k IH]; intros m mx cnt Hm Hfuel; cbn [it_findmin].
  - assert (He : m = mx) by (clear -Hm Hfuel; lia). subst mx.
    split; [clear -Hm; lia | intros j Hj; exfalso; clear -Hj; lia].
  - destruct (Z.geb_spec m mx) as [Hge|Hlt].
    + assert (He : m = mx) by (clear -Hm Hge; lia). subst mx.
      split; [clear -Hm; lia | intros j Hj; exfalso; clear -Hj; lia].
    + destruct (Z.eqb_spec (cnt m) 0) as [Hz|Hz].
      * destruct (IH (m + 1) mx cnt
                    ltac:(clear -Hm Hlt; lia)
                    ltac:(rewrite Nat2Z.inj_succ in Hfuel;
                          clear -Hfuel; lia)) as [HB HZ].
        split; [clear -HB; lia|].
        intros j Hj.
        destruct (Z.eqb_spec j m) as [He|He].
        -- subst j. exact Hz.
        -- apply HZ. clear -Hj He; lia.
      * split; [clear -Hm; lia | intros j Hj; exfalso; clear -Hj; lia].
Qed.

(* ==========================================================================
   3.  it_count characterizations.
   ========================================================================== *)

Lemma it_count_ge : forall k i lens cnt cell,
  cnt cell <= it_count k i lens cnt cell.
Proof.
  induction k as [|k IH]; intros i lens cnt cell; cbn [it_count].
  - clear; lia.
  - eapply Z.le_trans; [|apply IH].
    unfold zset. destruct (Z.eqb_spec cell (lens i)) as [He|He].
    + subst cell. clear; lia.
    + clear; lia.
Qed.

Lemma it_count_nonneg : forall k i lens cnt,
  (forall c0, 0 <= cnt c0) ->
  forall cell, 0 <= it_count k i lens cnt cell.
Proof.
  induction k as [|k IH]; intros i lens cnt Hnn cell; cbn [it_count].
  - apply Hnn.
  - apply IH. intros c0. unfold zset.
    destruct (Z.eqb_spec c0 (lens i)) as [He|He].
    + pose proof (Hnn (lens i)). clear -H; lia.
    + apply Hnn.
Qed.

Lemma it_count_hit : forall k i lens cnt j,
  0 <= j < Z.of_nat k ->
  (forall c0, 0 <= cnt c0) ->
  1 <= it_count k i lens cnt (lens (i + j)).
Proof.
  induction k as [|k IH]; intros i lens cnt j Hj Hnn.
  - exfalso. clear -Hj; lia.
  - cbn [it_count].
    destruct (Z.eqb_spec j 0) as [He|He].
    + subst j. rewrite Z.add_0_r.
      eapply Z.le_trans; [|apply it_count_ge].
      rewrite zset_same. pose proof (Hnn (lens i)). clear -H; lia.
    + replace (i + j) with ((i + 1) + (j - 1)) by (clear; lia).
      apply IH.
      * rewrite Nat2Z.inj_succ in Hj. clear -Hj He; lia.
      * intros c0. unfold zset.
        destruct (Z.eqb_spec c0 (lens i)) as [Hc|Hc].
        -- pose proof (Hnn (lens i)). clear -H; lia.
        -- apply Hnn.
Qed.

(** Range-sum bookkeeping over [rem_syms_aux] (EnoughFitsDesign). *)

Lemma rem_syms_aux_ext : forall n a b l,
  (forall j, l <= j < l + Z.of_nat n -> a j = b j) ->
  rem_syms_aux n a l = rem_syms_aux n b l.
Proof.
  induction n as [|k IH]; intros a b l H; cbn [rem_syms_aux];
    [reflexivity|].
  rewrite (H l) by (clear; lia).
  f_equal. apply IH. intros j Hj. apply H.
  rewrite Nat2Z.inj_succ. clear -Hj; lia.
Qed.

Lemma rem_syms_aux_zero : forall n l, rem_syms_aux n zzero l = 0.
Proof.
  induction n as [|k IH]; intros l; cbn [rem_syms_aux]; [reflexivity|].
  rewrite IH. reflexivity.
Qed.

Lemma rem_syms_aux_nonneg : forall n cnt l,
  (forall c0, 0 <= cnt c0) -> 0 <= rem_syms_aux n cnt l.
Proof.
  induction n as [|k IH]; intros cnt l Hnn; cbn [rem_syms_aux];
    [clear; lia|].
  pose proof (Hnn l). pose proof (IH cnt (l + 1) Hnn). clear -H H0; lia.
Qed.

Lemma rem_syms_aux_zset_le : forall n cnt x v l,
  cnt x <= v ->
  rem_syms_aux n (zset cnt x v) l <= rem_syms_aux n cnt l + (v - cnt x).
Proof.
  induction n as [|k IH]; intros cnt x v l Hle; cbn [rem_syms_aux].
  - clear -Hle; lia.
  - unfold zset at 1. destruct (Z.eqb_spec l x) as [He|He].
    + subst l.
      rewrite (rem_syms_aux_ext k (zset cnt x v) cnt (x + 1));
        [clear -Hle; lia|].
      intros j Hj. unfold zset.
      destruct (Z.eqb_spec j x) as [Hjx|Hjx];
        [exfalso; clear -Hj Hjx; lia | reflexivity].
    + pose proof (IH cnt x v (l + 1) Hle) as HI. clear -HI; lia.
Qed.

Lemma it_count_sum_le : forall k i lens cnt n l,
  rem_syms_aux n (it_count k i lens cnt) l
    <= rem_syms_aux n cnt l + Z.of_nat k.
Proof.
  induction k as [|k IH]; intros i lens cnt n l; cbn [it_count].
  - clear; lia.
  - eapply Z.le_trans; [apply IH|].
    pose proof (rem_syms_aux_zset_le n cnt (lens i)
                  (cnt (lens i) + 1) l ltac:(clear; lia)) as HZ.
    rewrite Nat2Z.inj_succ. clear -HZ; lia.
Qed.

(* ==========================================================================
   4.  it_sort range integrity + codes positivity.
   ========================================================================== *)

Lemma it_sort_range : forall k i lens offs work cmax,
  0 <= i -> i + Z.of_nat k <= cmax ->
  (forall s, 0 <= work s < cmax) ->
  forall s, 0 <= snd (it_sort k i lens offs work) s < cmax.
Proof.
  induction k as [|k IH]; intros i lens offs work cmax Hi Hk Hw s;
    cbn [it_sort].
  - apply Hw.
  - rewrite Nat2Z.inj_succ in Hk.
    destruct (Z.eqb_spec (lens i) 0) as [Hz|Hz].
    + apply (IH (i + 1) lens offs work cmax
               ltac:(clear -Hi; lia) ltac:(clear -Hk; lia) Hw).
    + apply (IH (i + 1) lens _ _ cmax
               ltac:(clear -Hi; lia) ltac:(clear -Hk; lia)).
      intros s0. unfold zset.
      destruct (Z.eqb_spec s0 (offs (lens i))) as [He|He].
      * split; [clear -Hi; lia | clear -Hi Hk; lia].
      * apply Hw.
Qed.

Lemma codes_pos : forall (l : list nat),
  pre_mx l <> 0 -> (1 <= length l)%nat.
Proof.
  intros l Hmx.
  destruct l as [|x l']; [|cbn [length]; clear; lia].
  exfalso. apply Hmx.
  reflexivity.
Qed.

(* ==========================================================================
   5.  W1' — every work-slot's length is <= the findmax result.
   ========================================================================== *)

Lemma work_lens_le_max : forall (l : list nat),
  lens_capped l ->
  pre_mx l <> 0 ->
  forall s, lens_of_list l (pre_work l s) <= pre_mx l.
Proof.
  intros l CAP Hmx s.
  assert (Hmx1 : 1 <= pre_mx l <= 15).
  { pose proof (it_findmax_le 15%nat MAXBITS (pre_cnt l)
                  ltac:(unfold MAXBITS; clear; lia)
                  ltac:(unfold MAXBITS; clear; lia)) as HB.
    unfold pre_mx, MAXBITS in *. clear -HB Hmx; lia. }
  assert (Hcodes : (1 <= length l)%nat) by (apply codes_pos; exact Hmx).
  (* the slot value is a symbol index in [0, codes) *)
  assert (Hw : 0 <= pre_work l s < Z.of_nat (length l)).
  { unfold pre_work.
    rewrite Nat2Z.id.
    apply it_sort_range.
    - clear; lia.
    - clear; lia.
    - intros s0. unfold zzero, zconst. clear -Hcodes; lia. }
  set (w := pre_work l s) in *.
  (* its length entry *)
  unfold lens_of_list, zlens.
  destruct (Nat.eq_dec (nth (Z.to_nat w) l 0%nat) 0%nat) as [He|He].
  - rewrite He. change (Z.of_nat 0%nat) with 0. clear -Hmx1; lia.
  - assert (Hin : In (nth (Z.to_nat w) l 0%nat) l).
    { apply nth_In. clear -Hw; lia. }
    pose proof (CAP _ Hin) as Hcap.
    set (L := Z.of_nat (nth (Z.to_nat w) l 0%nat)) in *.
    assert (HL : 1 <= L <= 15) by (unfold L; clear -He Hcap; lia).
    (* the counted cell at L is >= 1 *)
    assert (Hcnt : 1 <= pre_cnt l L).
    { unfold pre_cnt. rewrite Nat2Z.id.
      replace L with (lens_of_list l (0 + w)).
      2:{ rewrite Z.add_0_l. unfold lens_of_list, zlens, L. reflexivity. }
      apply it_count_hit.
      - clear -Hw; lia.
      - intros c0. unfold zzero, zconst. clear; lia. }
    (* present lengths are <= findmax *)
    apply (it_findmax_present_le 15%nat MAXBITS (pre_cnt l) L).
    + unfold MAXBITS. clear -HL; lia.
    + clear -Hcnt; lia.
Qed.

(* ==========================================================================
   6.  Kraft-mass corollary: complete codes have small min length.
   ========================================================================== *)

Lemma it_mass_drop_zeros : forall a n l cnt,
  (forall j, l <= j < l + Z.of_nat a -> cnt j = 0) ->
  it_mass (a + n) l cnt = it_mass n (l + Z.of_nat a) cnt.
Proof.
  induction a as [|a IH]; intros n l cnt Hz.
  - cbn [Nat.add]. rewrite Z.add_0_r. reflexivity.
  - cbn [Nat.add it_mass].
    rewrite (Hz l) by (rewrite Nat2Z.inj_succ; clear; lia).
    rewrite (IH n (l + 1)).
    2:{ intros j Hj. apply Hz. rewrite Nat2Z.inj_succ in *.
        clear -Hj; lia. }
    rewrite Nat2Z.inj_succ.
    replace (l + 1 + Z.of_nat a) with (l + Z.succ (Z.of_nat a))
      by (clear; lia).
    clear; lia.
Qed.

Lemma it_mass_le_sum2 : forall n l cnt,
  (forall c0, 0 <= cnt c0) ->
  2 * it_mass n l cnt <= 2 ^ Z.of_nat n * rem_syms_aux n cnt l.
Proof.
  induction n as [|k IH]; intros l cnt Hnn; cbn [it_mass rem_syms_aux].
  - clear; lia.
  - pose proof (IH (l + 1) cnt Hnn) as HI.
    pose proof (rem_syms_aux_nonneg k cnt (l + 1) Hnn) as HS.
    pose proof (Hnn l) as Hc.
    assert (Hp : 0 < 2 ^ Z.of_nat k)
      by (apply Z.pow_pos_nonneg; clear; lia).
    rewrite Nat2Z.inj_succ, Z.pow_succ_r by (clear; lia).
    clear -HI HS Hc Hp. nia.
Qed.

(** PreGo + complete (kraft residual 0) at symbol budget N forces
    2 ^ min <= N — the mass argument. *)
Lemma complete_min_small : forall (l : list nat),
  pre_mx l <> 0 ->
  it_kraft 15%nat 1 1 (pre_cnt l) = Some 0 ->
  2 ^ pre_mn l <= Z.of_nat (length l).
Proof.
  intros l Hmx Hk.
  assert (Hnn : forall c0, 0 <= pre_cnt l c0).
  { intros c0. unfold pre_cnt. apply it_count_nonneg.
    intros c1. unfold zzero, zconst. clear; lia. }
  assert (Hmx15 : 1 <= pre_mx l <= 15).
  { pose proof (it_findmax_le 15%nat MAXBITS (pre_cnt l)
                  ltac:(unfold MAXBITS; clear; lia)
                  ltac:(unfold MAXBITS; clear; lia)) as HB.
    unfold pre_mx, MAXBITS in *. clear -HB Hmx; lia. }
  destruct (it_findmin_spec 16%nat 1 (pre_mx l) (pre_cnt l)
              ltac:(clear -Hmx15; lia) ltac:(clear -Hmx15; lia))
    as [Hmn Hzb].
  fold (pre_mn l) in Hmn, Hzb.
  (* mass = 2^15 *)
  pose proof (it_kraft_mass 15%nat 1 1 (pre_cnt l) 0 Hk) as Hm.
  cbn [Z.of_nat] in Hm.
  assert (Hmass : it_mass 15 1 (pre_cnt l) = 2 ^ 15)
    by (clear -Hm; lia).
  (* drop the zero prefix below mn *)
  set (mn := pre_mn l) in *.
  assert (Hsplit : (15 = Z.to_nat (mn - 1) + Z.to_nat (16 - mn))%nat)
    by (clear -Hmn Hmx15; lia).
  rewrite Hsplit in Hmass.
  rewrite (it_mass_drop_zeros (Z.to_nat (mn - 1)) (Z.to_nat (16 - mn))
             1 (pre_cnt l)) in Hmass.
  2:{ intros j Hj. apply Hzb.
      rewrite Z2Nat.id in Hj by (clear -Hmn Hmx15; lia).
      clear -Hj; lia. }
  rewrite Z2Nat.id in Hmass by (clear -Hmn Hmx15; lia).
  replace (1 + (mn - 1)) with mn in Hmass by (clear; lia).
  (* bound the tail mass by the tail sum *)
  pose proof (it_mass_le_sum2 (Z.to_nat (16 - mn)) mn (pre_cnt l) Hnn)
    as Hle.
  rewrite Hmass in Hle.
  rewrite Z2Nat.id in Hle by (clear -Hmn Hmx15; lia).
  (* tail sum <= codes *)
  assert (Hsum : rem_syms_aux (Z.to_nat (16 - mn)) (pre_cnt l) mn
                   <= Z.of_nat (length l)).
  { unfold pre_cnt. rewrite Nat2Z.id.
    eapply Z.le_trans;
      [apply (it_count_sum_le (length l) 0 (lens_of_list l) zzero)|].
    rewrite rem_syms_aux_zero. clear; lia. }
  (* 2^16 <= 2^(16-mn) * N  ==>  2^mn <= N *)
  assert (Hpos : 0 < 2 ^ (16 - mn))
    by (apply Z.pow_pos_nonneg; clear -Hmn Hmx15; lia).
  assert (H16 : 2 ^ 16 <= 2 ^ (16 - mn) * Z.of_nat (length l)).
  { assert (HsumNN : 0 <= rem_syms_aux (Z.to_nat (16 - mn))
                            (pre_cnt l) mn)
      by (apply rem_syms_aux_nonneg; exact Hnn).
    clear -Hle Hsum Hpos HsumNN. nia. }
  assert (Hsplitp : 2 ^ (16 - mn) * 2 ^ mn = 2 ^ 16).
  { rewrite <- Z.pow_add_r by (clear -Hmn Hmx15; lia).
    f_equal. clear; lia. }
  clear -H16 Hsplitp Hpos. nia.
Qed.

(* ==========================================================================
   7.  A1 — regime_split (frozen statement, EnoughFitsDesign).
   ========================================================================== *)

Theorem regime_split : regime_split_STMT.
Proof.
  unfold regime_split_STMT.
  intros ty l root0 c st BAND CAP HP.
  destruct (it_pre_go_fields ty l root0 c st HP)
    as (Hty & Hroot & Hmax & _ & _ & _ & _ & Hmx & (lft & Hk & Hinc)).
  assert (Hmx15 : 1 <= pre_mx l <= 15).
  { pose proof (it_findmax_le 15%nat MAXBITS (pre_cnt l)
                  ltac:(unfold MAXBITS; clear; lia)
                  ltac:(unfold MAXBITS; clear; lia)) as HB.
    unfold pre_mx, MAXBITS in *. clear -HB Hmx; lia. }
  destruct (it_findmin_spec 16%nat 1 (pre_mx l) (pre_cnt l)
              ltac:(clear -Hmx15; lia) ltac:(clear -Hmx15; lia))
    as [Hmn _].
  fold (pre_mn l) in Hmn.
  (* the band's root0 and symbol budget *)
  assert (HB : (root0 = 9 /\ Z.of_nat (length l) <= 286 /\ ty = CT_LENS)
            \/ (root0 = 6 /\ Z.of_nat (length l) <= 30 /\ ty = CT_DISTS)).
  { unfold band2 in BAND.
    destruct BAND as [(H1 & H2 & H3) | (H1 & H2 & H3)];
      [left | right]; (split; [exact H3|]);
      (split; [clear -H2; lia | exact H1]). }
  unfold pre_r in Hroot.
  destruct (Z.ltb_spec (pre_mx l) root0) as [Hlt|Hge].
  - (* r1 = mx; mn <= mx forces r = mx *)
    right.
    rewrite Hroot, Hmax.
    destruct (Z.ltb_spec (pre_mx l) (pre_mn l)) as [Hc2|Hc2];
      [exfalso; clear -Hmn Hc2; lia | reflexivity].
  - (* r1 = root0; completeness forces mn <= root0 *)
    left.
    (* incomplete = false and mx >= root0 >= 6 > 1 force lft = 0 *)
    assert (Hroot06 : root0 = 9 \/ root0 = 6)
      by (destruct HB as [(H1 & _)|(H1 & _)]; [left|right]; exact H1).
    assert (Hlft0 : lft = 0).
    { unfold it_incomplete in Hinc.
      apply andb_false_iff in Hinc.
      destruct Hinc as [Hl|Hr].
      - pose proof (it_kraft_nonneg 15%nat 1 1 (pre_cnt l) lft
                      ltac:(clear; lia) Hk) as Hnn.
        apply Z.ltb_ge in Hl. clear -Hl Hnn; lia.
      - exfalso.
        apply orb_false_iff in Hr. destruct Hr as [_ Hr2].
        apply negb_false_iff, Z.eqb_eq in Hr2.
        clear -Hr2 Hge Hroot06; lia. }
    subst lft.
    pose proof (complete_min_small l Hmx Hk) as Hpow.
    assert (Hmn_small : pre_mn l <= root0).
    { destruct (Z.le_gt_cases (pre_mn l) root0) as [Hok|Hbad];
        [exact Hok|exfalso].
      assert (Hstep : 2 ^ (root0 + 1) <= 2 ^ pre_mn l)
        by (apply Z.pow_le_mono_r; clear -Hbad Hroot06; lia).
      destruct HB as [(H1 & H2 & _)|(H1 & H2 & _)]; subst root0.
      - change (2 ^ (9 + 1)) with 1024 in Hstep.
        clear -Hstep Hpow H2; lia.
      - change (2 ^ (6 + 1)) with 128 in Hstep.
        clear -Hstep Hpow H2; lia. }
    rewrite Hroot.
    destruct (Z.ltb_spec root0 (pre_mn l)) as [Hc2|Hc2];
      [exfalso; clear -Hmn_small Hc2; lia | reflexivity].
Qed.

(* ==========================================================================
   8.  A2 — regime_b (frozen statement; NO band2 narrowing needed).
   ========================================================================== *)

Lemma no_open_step : forall c st,
  (forall s, x_lens c (x_work c s) <= x_max c) ->
  x_root c = x_max c ->
  s_len st <= x_max c ->
  (exists st', it_step c st = ItCont st' /\ s_len st' <= x_max c)
  \/ (exists st', it_step c st = ItBreak st').
Proof.
  intros c st HW HR HL.
  unfold it_step. cbv zeta.
  destruct ((zset (s_count st) (s_len st) (s_count st (s_len st) - 1)
               (s_len st) =? 0)%Z) eqn:Hhit.
  - (* count for this length exhausted *)
    destruct ((s_len st =? x_max c)%Z) eqn:Hbrk; cbn [andb].
    + right. eexists. reflexivity.
    + (* len1 = lens (work (sym+1)) <= max = root: no opening *)
      pose proof (HW (s_sym st + 1)) as HL1.
      destruct (Z.ltb_spec (x_root c)
                  (x_lens c (x_work c (s_sym st + 1)))) as [Hop|Hop].
      * exfalso. clear -Hop HL1 HR; lia.
      * cbn [andb].
        left. eexists. split; [reflexivity|]. cbn [s_len].
        exact HL1.
  - (* same length continues *)
    cbn [andb].
    destruct (Z.ltb_spec (x_root c) (s_len st)) as [Hop|Hop].
    + exfalso. clear -Hop HL HR; lia.
    + cbn [andb].
      left. eexists. split; [reflexivity|]. cbn [s_len].
      exact HL.
Qed.

Lemma no_open_loop : forall c,
  (forall s, x_lens c (x_work c s) <= x_max c) ->
  x_root c = x_max c ->
  forall n st t,
    s_len st <= x_max c ->
    it_loop n c st <> Some (ItOverflow t).
Proof.
  intros c HW HR.
  induction n as [|k IH]; intros st t HL; cbn [it_loop];
    [discriminate|].
  destruct (no_open_step c st HW HR HL)
    as [(st' & HS & HL') | (st' & HS)]; rewrite HS.
  - apply IH. exact HL'.
  - discriminate.
Qed.

Theorem regime_b : regime_b_STMT.
Proof.
  unfold regime_b_STMT.
  intros ty l root0 c st CAP HP HRM n t.
  destruct (it_pre_go_fields ty l root0 c st HP)
    as (_ & _ & Hmax & Hlens & Hwork & Hslen & _ & Hmx & _).
  assert (Hmx15 : 1 <= pre_mx l <= 15).
  { pose proof (it_findmax_le 15%nat MAXBITS (pre_cnt l)
                  ltac:(unfold MAXBITS; clear; lia)
                  ltac:(unfold MAXBITS; clear; lia)) as HB.
    unfold pre_mx, MAXBITS in *. clear -HB Hmx; lia. }
  destruct (it_findmin_spec 16%nat 1 (pre_mx l) (pre_cnt l)
              ltac:(clear -Hmx15; lia) ltac:(clear -Hmx15; lia))
    as [Hmn _].
  fold (pre_mn l) in Hmn.
  apply no_open_loop.
  - intros s. rewrite Hlens, Hwork, Hmax.
    apply work_lens_le_max; [exact CAP | exact Hmx].
  - exact HRM.
  - rewrite Hslen, Hmax. clear -Hmn; lia.
Qed.

(* ==========================================================================
   9.  The assembly instantiation check: with A1/A2 proven, the capped
       target reduces to the ONE remaining hypothesis (A3, the
       B-cluster's theorem).  Kept as the honest Section form.
   ========================================================================== *)

Section AssemblyCheck.
  Hypothesis A3 : main_arm_STMT.

  Theorem enough_fits_capped_mod_A3 : EnoughFits_STMT.
  Proof.
    exact (enough_fits_capped regime_split regime_b A3).
  Qed.
End AssemblyCheck.
