(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import MState ITree Decode Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad MSafe Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzW Require Import DInstance DInit2c.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzDP Require Import DP_Model DP_Bridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzDA Require Import Br_qzd Br_qz Br_dpq DA_ParamsBr E_Pot E_Core E_Inst E_Init.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzW Require DSpecsI.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzM Require Import MOwn MHandle MStream.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzMW Require Import MWFrame MWComp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_MWInst () := KReplay.lz_vm "#$&#I99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3GzW9DInstance6dstate00C!t+i6GzInst4GzSt4gptrI47Corelib4Init9Datatypes4list00!sF,7Numbers7BinNums1Z!tdl4GzMW6MWInst8mi_dsinv!th25Logic2or!tb/!s@/eq!s@4!uD-bool!t~}liveK!tJA1!tJj2Gz6GzDefs8Z_FINISH!v-83and00C56Stdlib6ZArith6BinInt1Z2l!u#-!xI6!t}u7Z_BLOCK!ta>t!tCt4zlen!t@<3pow!u|@2!sD=8positive!sKI3!sKG1!z^mDA6E_!z^$dcall_ok!t&j1Z<DeflateState7ds_strmC!#5Tv4dd_x!v2pBr_dpq9dinvq_zok!y1<>pow_pos_nonneg!|q84True!|r>:pow!sf&K!#6e@1I4!sj&9micromega:ZM!s1';!t#%!us$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#75<uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!tg8!sp22K!v>A!t[F7!#4m=N!t/>6option02!uCI3!xW<8B!vY&C!{$@CZ!sT$Checker_soundK!#=]:1!srA=!sr0C!{V<4find!#5Lk;!#5L&afe!#6R%wf!#5Lw5!t+$!#8Yu9!u,%len!v4l6ZIface7zlength!s~s8zc_inputC!yB75proj2!tBs<zc_avail_out!vGt!#A;&!xLu5gd_E1!#6q<prod!#G$k!zp1=gd_d!|,%_of!#BM<add!sC<6of_na!xW3!#4`,!yxp!vW$5E_Pot4ebu!te=3mu!}AsCore7echarge!#@ku:!#@k$core!vk<3fstI!#D>w=!xv'!#Qnp1Z7!t4&<!t/'!uW$!u:x8set!#FSn!vA3cstrm_of_call!wj=s!#:\k!y5+qzd5!y5$!uPy:cs_next_in!t/y;cs!#7B%!t0{:cs_out_rev!t/y<!u9+out!#3}<opp!#7Qm7DSpecsI!~z&live!#<@73not!umy9ds!~q$us!vuz!#XY$_STATE!vXv@!vX%fin_al!z=n!t2/;!t2%no_s!#50j!#XX+>Z_STREAM_ERROR!u5v!#S\%rc4!u3t;Z_BUF!u0p!#[j,Z_OK!s|t<!w6,ND!w4v<!w4%!zK|?!t-%buf_errorK!#E/@1!tQn!#iu,set_dx!#OJ'5Lists4List3!#7Hl!#fM&Comp9defl_post!uGx7dblocks!u0rInst7mi_dbu!#>rkSpec4Prog4bptr!v+mM7MHandle4dblk!#A5;4negb!#;f<eqb!xlv5fcost!#l8A2!#<%76eq_!#^1>3nat00!sa,!{1%7ListDef3map!#M1<modulo!{l7:!#M+$_map!td88!td%_r!sc?rev!#Z&8or!#han!zh+;!#pA&_!w24!tG,!#U-s!#;G1!tG83and!#\m,4Bool!s'$=negb_true_if!#R@<7eqb_neq!sG34Znat5Nat2Z9i!#gz&!#fF?3!sD@1!#gvA!#`e6!#gv:!#a9D5Psatz06!sOK!#bU<!{k$!sEB1!u2N!#gHF6!sJF3!#d5H!t=G7!#f3D3!#md75False!#j37!w+84!t7>3Pol!y;/!#u153!#_9<1!|&8!#oT$1!s]89!u2$_ind!|J6>!|J$f!sH%!|K>6eqb_eq".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition mi_dsinv (d : dstate gptr) : Prop := dinvq (dd_x d).
Definition mi_dlive (d : dstate gptr) : bool := negb (ds_status (dd_x d) =? FINISH_STATE).
Definition mi_dbud (d : dstate gptr) : Z := ebud (dd_x d).

Lemma mi_dlive_st : forall d, mi_dlive d = true -> ds_status (dd_x d) <> FINISH_STATE.
Proof. intros d E. unfold mi_dlive in E. apply negb_true_iff, Z.eqb_neq in E. exact E. Qed.

(** HDEF *)
Theorem mi_HDEF : forall d inb ao fl,
  mi_dsinv d -> (mi_dlive d = true \/ fl = Z_FINISH) -> 0 <= fl <= Z_BLOCK ->
  zlen inb < 2 ^ 31 -> 0 < ao < 2 ^ 31 ->
  defl_post (@dblocks gptr) mi_dsinv mi_dlive mi_dbud 12 5 d inb ao fl (gd_deflate_of d inb ao fl).
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_MWInst ()) [] "#&2_p%1p%2p%3p%4p%5p%6p'2g0000S10g001NS11O1g002fS12g003FS13O1Q13Q13g003dS14f3!sJ$5@S15g005ZS16g0064S17g006TS18f4!sJ$80S19O3Q16Q13f!s8$PS1:O3O2g009jS1;g00:ES1<g00:aS1=f2O2Q1<f2g00;?O2!sP$<XS1>g00=4S1?Q13f5!s=$>Jg00>gS1@g00?ES1Ag00?jS1BO1O1S1CQ!s@$@OS1DQ!s%,!sD$!sH%EO1S1FO2S1GO2Q1;Q1>Q1=f5O2Q1>f5Q1G!tP&A4g00BPS1Hg00CnS1IQ11f8O2S1JO1S1Kf7f6g00EHQ1Jf4!sZ$FeQ1CQ!t,%L!t$%Q1C!uU$!s1$F!t4$!s1$GO2pB1000!s+%S1M!sK'CO2S1Ng00GMS1Og00Gi!s|%f1O3pB0000i202HapB0120S1PQ1NQ1O!sf'!t$/!sF$Q!x9%HMS1Rg00HmS1SO1Q12Q1S!w{$IYS1T!wv$O2S1Ug00J7S1VQ1!xf%JUS1Wg00K9S1X!s;'KdS1Yg00LCS1ZQ1Zg00LcS1[g00MCS1\Q!sQ&Q1YQ!sG$Q!sB%gS1]!sB:NKS1^!tz%O6S1_!zC$=O2S1`g00OYS1ag00P@S1b!sA$BO2S1cO4g00PcS1dO7Q!t&9Q!s}$Q1cQ!sh$QC!s4$!t-%C!x#$QfQ1EO1O3O4Q1dO7S1eO7g00RDS1fQ1ZO1Q!uI9!t@B`g00RfS1gQ1c!t%+hQ1eO7O8g00SM!sd,[O2S1ig00Sof0!{t$TaS1jQ17Q19O2!|a$7g00U;f0!|B%9O3dg00Ug!vH%f!u6$S1ki214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!yf$4S1l!su$!|$'0!|$%0!yo$S1m!|D&<!t?%2S1nQ1>f1!|G&!z8-4S1of0f9f3O2i257__arith!tB$5i266__sat0!s6$6i27!s6%1!s6$7f1O6g00VFS1pg00WdS1qQ!}&%O!z?%Y?Q1HQ!}L%9O2O1S1rf8f7f2O4Q1>g00Z\S1s!yf%\4S1tQ1qQ!sJ%O3O1O2!u%$g00]M!ua&8!ua%8!ua&uf2O3!sq%]hS1v!sf$!tA':O2O1f9f8O!x'$GO2f5!v7,!sp$<f8g00_E!#3W%`]Q11f<f;f:f9f8f0f5Q1LQ1MQ1PQ1QQ1lQ!vO$=f7O2!vD%!v:%!v0%O9g00b6S1wQ!s%&0Q11O1Q13O2S1x!~-$!uN$S1yQ13p-0g00bVS1z!tF-O5!sa$!sT+p-0f1!st1!s9&;Q1<g00d9S1{g00dVS1|g00e6S1}Q13f2O2!wN$eVS1~!v3&1!wN$20O2S21Q1{!s%$!sC'BO2S2!sZ%fmS23Q1@Q1A!s%$!#7I/24f!sg$!#8@$gJS26f?O1O2!#6F'!t/%7O2i282p0i292d'i2:4usedn200112800012012912:i2;1pi2<4outb!sG&;!sG'812<i2=1xi2>2rc!sE&=!sE$112;12>g00he!u=&=O2S28!xz&28O!vy$O3S29!xF$4f1f3f2!~<$jCS2:g00j`S2;!zG%lFS2<g00mdS2=Q28g00oCS2>Q29O1O2!ym$3Q2;g010gS2?Q!s_$Q2<Q2=!tO&>O2S2@Q2>!tR'@O1f=f<O3S2A!sk$;!sk$!}{$g011DS2Bf!xJ$;!z`+g012]S2CQ1Hf!w=&D!v~%2DQ!|D$Q!|?&!{W'?O2S2EO1f>f=O3S2F!z%$2!~T$!s}$6!s[${Q2Dg014>S2H!t'+O2Q2GO3!sM01|Q!y_$g015`S2I!tX-J!yq%17AS2K!s>-LO2Q1vQ!tI$3!uA+Q!s>%!zn%18dQ1GO1S2M!#4h$mO2!s$,!|X$>i2?2x!#3n$?g019AQ2@Q2A!|/$5f2f4f3O8g01:_S2N!u#%g01;8S2O!w3$g01<XS2P!~X$!sH'f<Q1:!s80Q2OQ2:!x/6@O2S2Q!x/-QO1f?f>O3S2R!x/$=O2!sq%!t2$!#>f-g01>;Q2EQ2F!~1$6f3f5f4O8!tB<2EQ2>!vR%2f<!t#-Q15!tz1Q!t@+S2S!s>$!#3&$Q1tQ2RO1Q1R!#3h$3!#:+%3Q!yW$!u\9AO2S2T!u\-TO1f@f?O3S2U!t[$!{/$VO3O!zZ$!z2'!sC%O3!ul2?_Q2QQ2Rf=f<f7f4f6f5O8!u:$!tz%3f=!wH%2!uL-!|N+VO3S2Wg01A>S2X!vt,g01B^Q2TQ2Uf>f=f8f5f7f6O8Q2W!t_$5!t'&0g01D;S2YO!s;/Q2XO!sK2EXS2Z!#G$'0g01FnS2[O3O2S2\!zD,g01HLQ22!v='2O1fAf@O3S2]f?f>f9f6f8f7O8!x@42!x@$]!vc$?!#37%Q!#327CO2S2^!wK-^O1fBfAO3S2_!sf$@O2O3S2`!s`$\Q1>!}O+Q!}J%2!}w%O1Q!#;H1EO2O1fDfC!yH%a!y'1f!xE2!s`/F!s`$EfD!s`%b!x]3!v?%!}W+IlQ2^Q2_f@f?f:f7f9f8!{W,`Q!wZ$!{0/!t4%DO2S2c!{:+!#HG%!tv+!{B&2b!{=,!tR11000!w8'c!va-cO1fCfB!#?&$!{M%dQ1w!wD%O2!s1+Q1wQ!#<x&!s;5O2S2e!y5$KOS2f!s;%Q2f!#=2,!s4$!#=,'g01KoS2gQ11fHf1O3Q2DO4g01MKS2h!sc$JO2S2iO4f0O4!#:e/012?12>!#>9NQ!#=W4L!xt$25O2Q26fI!#=%%27O2!#<b6!#<U6!#<J6Q1;Q2B!{J+f1O3S2j!#:L0!#3n&jO1S2kO1S2l!#:K%l!yx9G!yx$FfEO3S2m!#:H$n!#:H4lQ2HQ2k!#:?$n!#:?9Q2I!sJ&O1Q2K!s2$S2o!#:&%m!#:&1o!#:&&Q2M!}J+!uK%pO2Q1>Q2p!#GR%!s$,!z|6H!t=%!#9[1F!#9[>f4!#9'9!sQ63!#8U;!tM%!ya$q!#8_,r!|C/!w4+2qO1fIfHO3S2sO1S2t!#8sCf5O!~y>KO2S2uO1fJfI!|p%!}M1!t|$!tZ%3fG!#8?;f5O3S2vQ2XO3S2w!v,'!#7P'Q2vQ!#7q&2w!s=1!#7c'!s4$[O3!wj&!sK,!t3'6O3S2x!sX0x!sX&!#6G4!uw,!#KE$!#6R7MO2S2yO1fLfKO3S2z!zY$!ve88!ve?NO2S2{O1fMfL!ve%S2|!vh3!uC17O3!#6H42{!#6>2!u#2O!|w$NfM!t4%!y;8!sP%P!sP$OfNO3S2}!#?4-!#6u4g01McS2~!#4I&g01O@S3!#4V&4Q18g01P]S31Q24Q1@Q1DQ1A!#Jd%S32O1S33fNfMfLfK!#6{+2ef8Q!#6kFQ!#6f$P!#6f'Q!#6V>O<i2@2BEpB112@i2A2AI!s2$Ai2B2R4!s2$Bi2C2NS!s2$Ci2D2FA!s2$Di2E2LV!s2$Ei2F1C!s1$Fi2G2E1!s2$Gf0!#94&!#3n$!#4K-i!y^%!#7K%!u/&If!}7$O1S34O2!#7o2I!#3b$3Q24Q2D!#4/$6fFO!#Mz-34!#6,&!#7C,Q2f!yD&2f1O4S35O3S36!#7S736O1S37O1S3!#Rl$Q38!zk&2tO2S39!#76338Q2HQ37!y`$39!#76=!sJ%!#76$!t2%:!#76%s!#760!s>%!#762Q!u/%;!}^%3;!#77@2u!#705I!#Ie@!vF'5f4O!#7=L!s^,4f3!s^-!#Hy3y!#7@+3<!}'22zO!#HyF!t8'6f5O4S3=!#3U%!#3,45Q!t1&3fJ!#H0<3=O3S3>!#6p$3?!#6p43>!#6p'3?!s=1!#6>+3>!#6p?!u+,7f6O4O3S3@!se0@!#6}D!sj,8f7O4S3A!#7502}!#6r;!sa,9f8!we%!#7#:QO2S3BO1fPfOO3S3CO1O2S3D!#7&?Q3A!#7'63B!#7'ARO2S3EO1fQfP!#7-CSO2S3FO1fRfQ!sy%!#F}=!~]$f9!~?7f9!#6j$GO2S3H!~>$GQ3D!~35GQ!#U`$9!#U`%3D!~7>!s~,!#4S%K!s9-J!~B%!vk$!~B/J!~B-!#_a$u!~%-!u:%:!u:&6Q12g01R8S3KO1g01SNS3L!#8I'!#9Z&!#6E$Rf:O3O3Q!sG5fR!s?$1;!~p,O!~p'1!#f#$1TfS3Mg01UDS3N!x7$F!x7%!z$$9O3S3O!sS%Q3MQ!sI$f<!sH1!wS3!wI2:!v6%P!#6^%PQ!#p:$Q!up,1<!s:%Q!#JA%I!s]+O2O2S3QfP!sO,=Q1~!sC$!s8+{Q3Q!s;-!#9=&3E!#96'3PO2O2g01UaS3RQ33fO!tL-!#Rw&9!}\$S3S!s90[O3S3T!s6,YO3S3U!sc-3SQ3T!~+&!u<4;!u<'fQ!}f1f<!v5%V!v,&SO2O3S3W!vk33UQ!wG&!|8%fS!{r9!wj3:!wj+g01W:S3!#UZ%!ss1R!ss,S3YO2Q!tO1O2!s$5f6Q2Bf;!||23V!xM&V!#3q8TO2O1fSfRO3S3Z!#3n$[O!}=4V!}=&<!}='[!}=A<!#5k'!}:%!vs&\!}:&Z!}:2\!}:/!#<G$f!#<F2!{$6=!s|%]!uY&]!uY9U!uY$TfSO3S3^!uY%_!uY5]!uY&=!uY'_!uYA=!uY2!t[&`!uY&^!uY2`!uY/<!uY%<!uY0Q!#3r$>!#3r,Q3KO1Q!#3h;Vf>!#3h:V!#3h3S!#3h/!zO+!vC&WO2S3a!#3h2b!z|3@!#3hO>!v1%c!wf&c!|a&U!x?-!#3h6>!#3h+dfTO!#3h0>!#3h1d!s;-!#F#0V!#F#,3c!t@$!#3j$S!tN-!#3W&=!#3j%e!s90[O3S3f!s6,YO3S3g!sc-3eQ3fO!#3j9?!#3j'UO!#3j0@!v7%h!v/&W!#3j$i!#3j3gQ!wI&!~u&W!#3jH>!wl,!#3e'!sn0V!#Ci/!tG1O!#3`3O2f0!xI3!uR$S3j!xI&j!}133aO1fVfU!#?8$O!||4h!||&@!||&!}p8X!}p$WfVO3S3!#Y;$!}I@@!}I2!w,&l!}I&k!}I2l!}I/?!}I%?!}I4!t;+!uo%AO!}6$H!s2+!u3;Y!u3$XfWO3S3m!u3EA!u32!s6$S3n!u3&!#[q1!s>%!u3'@!u3%@!u3-Q!#3T$B!#3TLZfB!#3T:Z!#3T3W!#3T?[O2S3o!#3T2p!zf3D!#3TO!#TM%q!z1&q!|K&YO!#3T@B!#3T+rfXO!#3T0B!#3T1r!s;-!#3T0Z!#3T-qO!#3T+WO!#3T4A!#3T%s!s90[O3S3t!s6,YO3S3u!sc-3sQ3tO!#3T9C!#3T'YO!#3T0D!zQ$!v+%[!#3Q$v!#3Q3uQ!wF&!~a&[!#3QHB!#3Q5!sn0Z!#3Q0v!#3QF!|`1C!|`-C!|`93oO1fZfY!#3T%!|V@D!|V2!s6$S3w!|V%!}X/\!}X$[!{D$!|k1w!|k/C!|k%C!|k2!tN;E!tN2!s6$S3x!tN5]!tN$\f[!tN4x!tN/D!tN%D!tN+!}?$BfF!~9M^fF!~9;^!~94[!~9@_O2S3y!~93z!yN3H!~9PF!vB%{O!~9%{!{3&]O!~9AF!~9,|f!#Dr+!~9%F!~92|!s;-!~91^!~9/{O!~9,[O!~95E!~9&}!s90!~9$~!s6,YO3S40!sc-3}Q3~O!~9:G!uu$4!~<%]O!~<1H!~<-_!~<$42!vm340Q!wI&!}L&_!~<IF!~<6!sn0^!~<0!tG1O!~<B!{~+4!{u/G!~@'!{r'3yO1f^f]!{k3!sU%H!sU'!{t'G!{t%G!{t0!sX/I!sX3H!sX%H!sX&!|L&J!|LMbfJ!|L;b!|L4_!|L@c!v$%!|I-43!w[3L!|IPJ!yR%4!|I%44!y@&aO!|IAJ!|I+45f`!|I2J!|I145!s;-!|I1b!|I-4!#fs$!|I%_O!|I5I!|I%46!s90[O3S47!s6,!|I$8!sc-46Q47!|I;K!u>'f!$#%2L!|F-c!|F%9!|F48Q!wF&!{V&c!|FIJ!|F5!sn1b!|F19!|FG!{&-K!{&3K!{&%K!{&&g01WZS4:g01X6S4;!$4{'XUS4<!}6$!$MY$1Y1f0!$;2,!s%5!#B4$4!#Qt$4!#N9$!s$%2i2H1vpB012HS4?fdO4O2Q4!z@4N!sa%@!z@&@Q1|f0!w[%i2I1n!sh$If=!ts%fdO2S4Ag01YQS4B!tz&!t,&6!t&3M!t&%!$L4%4CQ1|Q4A!t'%Q4:Q!uq'Q!ul+4?fe!tw+!#?O0OO!#?O+O!w$'!tz%3!ts&:!ts&eO2S4DQ!tn/e!tn%!sy'4@!sp&N!sp+Q4DO1O3!tf<f!tf12OfP!y^%!#|59iO2S4E!sI&!#3X%!#em24EO1fhfgO3S4FO!#l%;fR!vg%GQ1|f2!{E3!us&J!us&fO2!up0f!up-2OfO!u'@hO2S4H!u'BHO1fgff!#gh0!u$2Q!u$%I!#9>'fhO!u04!w2<g!w2+!#3q&P!#4+%J!s6,[O3S4KO2S4L!$4&5!vQ&MO2O1S4N!#CD2jO2S4OO1fifh!#jV,!u5'S!sd%P!w7?H!uO&g!w72g!w7%!u0'O!#nd,fO!#nc;!vP'QO2S4RO1S4SQ1vQ4F!tj-!xo$!tD&i!uO%T!ti1g01Z0S4UQ4;Q4R!~M&2BfR!#;vLj!#iV%!#;v5j!#;v3g!#;v?kO2S4V!#;y2W!sS2fT!#;yI4G!#3O%GQ4TO!#;f,!~d$fhO!#;N0RO1O2S4X!#;Q+!sO%!sB+!#;U+4O!#;N+!#?M$26fg!sf%YO2S4Z!#;Q/Q!zK&[!s90!zN$\!s6,YO3S4]!#;Q-[Q4\!xj'f1O1fi!z52T!xr%^!xU,k!|D%S4_!#;D3]Q!vi&!#:T%k!#hD,4`!#;G>R!#;G5!sq0j!sq/aO2Q!tM1!#;J6!{{%!~00!#>$$!{8%bO2S4c!zO&4ZQ4X!sY'fOQ4Rg01ZN!sT,d!#9B+{Q4SQ1~!|,$!wx/!#nE+4I!wx'f!wx%eO2!xt,!s^$S4fO!#AI-N!xr,4YO2Q!y;%2BfS!|6MkfS!|6;k!|64h!|6@lO2S4g!|63h!w}3U!|6K!#rs%4P!y^,j!y^$!|B/!#4'/S!#;M$O1S4i!zT%!|W-SO!#E#0i!s;-!wV+V!wV,P!wV'h!tA-!|7'R!|J&j!s90!|J$k!s6,!|J$l!|J/jQ4kO!#666T!u1,mfj!|_2UO1O1!u|,l!|\'n!|\4lQ!w7&!{i&l!#DzHS!wZ+S4o!|\,hQ4`O2Q!t61O!#Di<{Q4mQ1~!uC$!vt/g!vt,^!vt'i!vt'!wf'!$M%$P!vo'7Q18fn!y;&!vq&k!z>$!#>28oO2S4p!#>203fl!sX$S4qO2fi!s~,o!s~&g01ZmS4r!sv6p!v+%s!sv&S4!#^s&m!sy&ug01[GS4vfpf0O2O3i2J2HL!~m$Jf0O1Q4qg01\fS4wQ4tQ4uf0!#Cj%!sE$n20010!s#$2!s-$!s'$O!$0p,Ug01]@O3O1g01^_S4xQ2BfW!~;MofW!~;;oO3S4yO3S4z!~A&4qO1S4{!y10!uu%!~',|!yO3Y!~'=S4}!~-0!{1%W!#8j$~!~:&~!{<,n!~:'S50!~=9!sb$O2S51O1S52fmO2S53!~C0W!sG%4!~F,52!s>+!zP-p!zP,~!zP'l!tM'5!~I0V!~I%56!s90[O3S57!s6,YO3S58!sf%9!sf&56Q57O2S5:!~O6X!~O'fnO2S5!#H_'!vD$Y!~O1p!~O&5<!w#05=Q1;Q58Q!w^&!~R&p!#;=,5>!sX1?!x/3W!#<30S5@!~X$!sw0o!#GF-S5AQ!tV3BO2S5CO2S5DO2S5EO2S5FO2S5GO2S5HO2S5IO2S5JO2fKQ4xQ4zQ5JQ1j!{%+4yO2!s?$}Q5IQ4{!tP$7!{N'7Q3M!#A&$!~j'7f!t~'K!#5$-f0!#4k%!s['1!zW0S5LQ5K!sD,!zu1g01_:f0O1f0!}R-12!s-%0i2K1b!}u$KQ17Q5LpB112Kf0!vh&Z!vh&S5M!#Gl%!u4,Nf1f0O2S5N!tn%!~A+2f!wl$OO1S5P!u@&!sC+1f0O3S5Q!#<_+N!sW$2S5R!sn$!uL'SQ5P!sI,3f2O2!sF-g01_[!tO%!uP;L1y!uP$!#4l$=!u6&5!$C2$!u_%=f0Q2Of[!u\$fWQ4vfsf2O2f3!#5R$M1HpB212M!$Z}%Mi2N2Hl!sw$Ni2O3Hnf!s3$OQ4xQ50Q5Hg01`<S5TQ!~/%U!}}&5!|S$VQ5T!{e&oO2S5WO1S5X!~H'|Q5!~I&Y!$mY0!w?%RQ!$x/01`aS5Z!sA$T!w=$O2f1g01a?S5[!{A%4Q!$x>%Q1W!$u#8!$uU9h!$vrDgQ!$wW%!#X:%2S5\!$uc&5]O7S5^Q!$vd&5^O8Q1iQ1k!$tk$!$t_$!$tV$!$tN$i2P4__x!#EO$P!z&-<!$t\'<f0f!#@C+nQ1<f1f!#F_%!}o&12!$Hd$Pf0!#3o+s!~g$!#42$\O1O1f>O3!$t^&Q!$tN$!$qD$Qi2R!s6%7!s6$Ri2S5cstr!$]R$Si2T4cstr!s4$T!xa$3Q5GQ5UQ5VQ5XQ!x#1p-0!u?'!s%0g01a]S5_Q1Sg01b=S5`g01biS5a!sD%cRS5b!s1%d;S5cQ5cg01dZS5dO!yl$eO2S5fQ!sV$Q!sQ$Q5cQ!sD$2!s6'dO2S5gO3O3g01e9S5hO2S5iQ!tF$Q!s/8!yy&O3!s$%!z%'Q!y|%!s+5!z6%5O2f7Q!z1+f4!sD06!sD1O4f2!sR-!t&2!s>%f7!sh07!sh43!s4/!{ID!s=8g01eeS5j!sB:fI!s?7f9O6!|#B!{y%!$uP%2g01fmS5k!s>&4=O2!|1&O7!|''g01gTS5l!%#nU!}6+AQ32O1S5m!xo%k!tV,!s9%!tC'6O8!}J+!vM;!%%0@!~V,4>O2S5n!t%&!s}_g01h8!t,$cQ5nO3Q5kQ!#3R'!#3J+]O8O8!#3NB!#3F$i2U4__x!s:%Ui2V4__x!sB%Vi2W4__x5!s4$Wi2X4__x6!s4$Xi2Y4__x7!s4$Yi2Z4__p!%%x$Z!~+;Q15f!#Aj&2f3!#_U+f6f7!}3$h[S5o!#?C-!#5+%5!#M$'1{f2!|8$!}+$<f3f4!%2g0!#584!s+$U!s+$!$Vd$W!s+$X!s+$Y!s+$Zf0!#Iz5tO2S5!#Jr,2Xf[!#j<%\!#C$$:fqfr!#Ca2\!#Ca'Vf@fDO;!#6@$!#66$!#6+$!#5{$!#5s,4Q5Ff1!s1$5Q5Ef2!s1$9Q5D!#61:Q13!#4=&`Q!#5e&i8!s-&!s6&jBS5q!|p&!#5T,eO1S5rO2O3S5sQ5fO3Q!#5J$t!sy't!t&2Q5sQ5g!sN&!sK4!s/>`!#6y3r!t[%s!tC+u!sR'u!#6U2!s$,!#6_'1U!#4tB!~~Xc!~i$_!tr$q!#nS,5v!~q+S5wO6!}sC!#5}8!tKP!#4N$x!tF-y!s};5w!t?_`!t/+z!toM1@!ye&!sc+{O7!#7K-!tz<z!s@<{Q5y!sk$!#4bC!tP$6Q13f0Q5vO3Q!#34&!#N[+1Q5xO3!s60v!s611=!#VP'1!uF+!$Yi2f2!sN&!s6-!sQ'!s8+5x!s^%!#4$4f0f[f5fU!#Au&!~[<59e!~I$=Q5CQ5:Q5;f8!#H{$i2[3Hlt!uo$[i2\3Hrc!s3$\!sW$?Q5B!#Oc$fPf1Q4vfqf0O2g01j`!$Xt$foO2Q1>fo!%6\$i!|V%!#or+!#nj-pO4!#OL+!sH%!#{3'!#E&$GO2S5|Q1p!#n@%5pO1S5}f1fr!#Yg$>!$?&8uO!{6$~f2fs!#nb&!$%w$!#o42v!sP$60f3ft!sy%!%E8&!#V?,_!}M$61O2S62Q1<Q6!#S/,4!sh%!wZ$!#8~'!s_&`!s_%4!#v1%`!#VK%65!se,5!se%6!xP'Q2Of!$Jn%3S67!#\g8z!#GZ$!#[l$68!w#;7!w#/S69!#`q1c!tl%:!t[,8!t[%;!#`H2!zN'a!#qH-a!#qH%S6<!#Vj5c!#:/'yO2S6=!tH0!#GN$6!s[,!%>K%6?!#aj53fb!#X:$6@!v%6|!v%0A!zD&{O2S6B!v6;;!v61C!#=a4!s`;9!s`1D!sN-f:!s@,i2]2Hm!}L$]!s+$@!s+$!$n:'^2C3!s2$^i2_2C2!s2$_i2`3HA'!s3$`i2a3HL!s3%ai2b2HZ!s2$bi2c4Hlen!s4$cfq!$+N+!tM'!|G&6E!|G,!vJ%sO2S6!#{t,fq!|T75}!sF+rO3S6G!|N65~!sJ+sO3S6H!|H:^!xW%IO!|E%!#zs+!t{,O1S6J!|K16!$$<&!}/$O2Q6J!|,/`!x_&!|&9!z,$K!#ek0!x85!tN+!x>0L!|02b!u5%M!tO$!{y9`!{y/`!#zC<b!{v+x!t3+6:!t#$S6N!{[6a!%01:{!{X0O!{X&zO2Q6L!{066L!#^3%!uy$!w=+S6PpB0!z^$0!z^$0!z^$012D!s+$^!s+$_!s+$`!s+$!%Qq$!#\}$c!vg$!sz'!z?'5_Q!#\1&!yH+!z@1w!x^%Q!sQ&2f1O3fu!#7r?x!ue$!sV%3f2O3fv!#7y:!xe$!sP%4f3O3fw!#7y56M!zK&M!wi,!sZ%5f4O3O!#rL'!zL+:!zL&!#5%%!s]36f5!s]&!zb-d!zb@}!x10R!zb;!t-%!%Li$!zf-!zc2fO!#f7-!s[&!%LR$!$+f4!zv+d!zv/d!zv=f!zv+|!tF2g!tF7:f9O3S6S!tI7!t9$e!{=:p+01@!v5-!{=&~!tC&!v<<!%I>$6T!v?/!#7vKQ6S!#?j/4:!t8>;f:!wN%!{]'2!%6{%0Q5oQ1Oi2d1ln10112d0002!s%$!#cs%e1e!|F$eg01k;!#6:'0O6Q5og01k!$#'-Q6T!tb,f0!#cc&!}e_i2f4inb'!s4$!#dB$H!#Cx&g1z!u+'102!%82$g12dfkfifhfg!%R\'Qf0O:!tZ$!tT%N!s+$\Q5@Q5Af9!#j[6!#j8+f!#j3/6U!s<&0!#j~,!#j[&3XO3S6V!#4n&V!sQ&2!#jV0l6f0O1f1!#h+6!tg$KQ17Q6!#T2$Kf0Q5Mf!~6'7Q5M!tG&!s%%!u,'5N!s=%5O!tw'WQ5Q!sC'R!#tA$6X!ti'X!{;&3f2!th/X!#ip%!tj8i2h1m!to$h!s+$I!tR&6!#Ux$h!s+$I!#ip$\!#ip$!#3`/!s:%O3f0i2i2Hd!wW$i!y9'!s2,!~I'!$%j3q!|t'!#nI&Q5>!#4U8r!#7T$Y!#<9@fq!#4K0f!#~%0!se%!t:+!#{?16F!#5_,Z!t0;r!#==0[!#lx$0!%9^$012N!#q`$!#Bj+q!~3/wQ6ZQ6[Q4U!#;M2!s6+!#K''5~f1!#JR$!#:/260f2!#JB$!#9q36Qf!#:d'!#9b0!$J}%64Q!#J?8aO1O!#@{&a!#@{&!#J&/b!#9?,6OQ!#I;,6>Q!#Hx<b!#8,-b!#8,<d!#8,'z!#8,1e!ti$!#H`9c!#7l$6R!#7M%|O2Q!#Gn76D!#F~4!#Fx$!#Fr$!#Fk$!#Fd$!#F^$!#FV$i2j3in!#4l$jQ!#FI$6G!w\26H!wS70!#6]'!#O80!#Ny'!#EE/65!#E4$!#N%$68Q6LO2Q!#Bp16<Q!#L0'6>!#D<46@Q6AQ6B!#B`9!#BH$!#7[Sfrf0flfjfifhf=!#7,%RO?O3i2k1E!sK$k!$']31000!s'$O2i2l3Hor!sO$!#ul$iO4!s$5i2m3NSxpB212mi2n3E!#yk%ni2o3E1!tc%o!#5'$!t:+101!$+r$0!#q5$GQ4cQ!$96&2BfQO!$+bKifQ!$+b:i!$7w3f!$7w9!$?0$!$+h,6!$>P$7Q4o!$+W3!th$!$7\'!#Ke%4I!#Vz%h!#Z6&!sH%?Q13Q4bO2S6]fg!s>%4f!sD'{Q6]!$;m+!$;I$!$67$J!s+$!#~:$3fP!#Q{%^!t%'!$Gc%!$TI,4MO2O2!$B,$!z&$4!%,3&jO2O3S6!$?q36^Q6\Q4a!}Y4!$&M,Q!v6,!$5|&!v9&!#6'%i!#E1/6!$?WCe!x^$A!s+$D!s+$^!s+$_i2p2_H!yD$pi2q2C!#l4$q!yP?012Mi2r2C!#ln$r!sRC!|G%!sL+1!sL>_!sLCi2s2C!#mV$s!sR=!{6%!#;Y$!zo&Q!#Fd$`O2S6a!{NG6`!{E9Q!{E4N!{E:!%1t$!{E/!%#K2!tp0Sf;!#Iv$Q!$@F@!%8S'!y~%P!{`6!zZ%3IO2S6cO2S6dfOO!$@6/Q6aO1S6e!s<,{Q6dQ!s7%!%4,'BO!$gS'!$I`$!$^0$N!tA-!#:\&8!$4n$6f!s90[O3S6g!s6,!|]$h!sc-6fQ6!}V$>Q!%5z&!#:o,;!#Kv$!u^$R!|^%!$~x36hQ6bQ3Y!|^>!uc$!|_4!$~e/Q!|_1!$~eCS6jeQ6jeQ!%MS+!yP+14Q18Q!%MI$33fQfPfOfN!%L~H6`Q3GO4Q6cO4f8O4O<!#KL$!#:$-B!s+$C!s+$!#:4$!#9O$F!s+$G!s+$>!s+$?!#JO&t1!%qf&;!|6%12t12gf8f7f6f5f4f!#U0$8!~t$;!uLFDfCfBfA!%OZ-Q2d!%O[NF!%O[Je!t]OzQ11!s4'O5!v]$2!v]$!#5V'B!s+$C!#5b,E!s+$F!#;Z$i2u3HF'!s3$u!s+$`!s+$a!s+$bi2v2H!wN%!$ag$ci2w2H!wB%w!s+$Ji2x2HI!s2$xi2y2f!#=`$yi2z2ao!s2$z!s+$j!s+$to").
Qed.

(** HQUIET *)
Theorem mi_HQUIET : forall d inb ao fl,
  mi_dsinv d -> (mi_dlive d = true \/ fl = Z_FINISH) -> 0 <= fl <= Z_BLOCK ->
  zlen inb < 2 ^ 31 -> 0 < ao < 2 ^ 31 -> (fl = 1 \/ fl = 2 \/ fl = 3) ->
  let '(d1, used, outb, rc) := gd_deflate_of d inb ao fl in 0 < zlen outb < ao -> quiet gd_deflate_of d1 fl.
Proof.
  intros d inb ao fl HI _ _ Hlen HA Hf.
  pose proof (gd_quiet gptr d inb ao fl HI Hlen ltac:(lia) Hf) as Q.
  destruct (gd_deflate_of d inb ao fl) as [[[d1 used] outb] rc]. exact Q.
Qed.

(** HPARAMS *)
Theorem mi_HPARAMS : forall d ao lv st,
  mi_dsinv d -> 0 <= ao < 2 ^ 31 ->
  let '(d', outb, rc) := gd_params_of d ao lv st in
  mi_dsinv d' /\ dblk (@dblocks gptr) d' = dblk (@dblocks gptr) d /\ zlen outb <= ao
  /\ 0 <= mi_dbud d' /\ zlen outb + mi_dbud d' <= mi_dbud d
  /\ (mi_dlive d = true -> mi_dlive d' = true).
Proof.
  intros d ao lv st HI HA.
  pose proof (gd_params_E gptr d ao lv st HI HA) as P.
  pose proof (dparams_dinvq (dd_x d) lv st ao HI HA) as Q.
  pose proof (DA_ParamsBr.dparams_strm (dd_x d) lv st ao) as S.
  pose proof (DA_ParamsBr.dparams_live (dd_x d) lv st ao) as L.
  repeat match type of S with
         | ?A -> _ => let A' := fresh "A" in assert (A' : A) by first [exact (proj1 HI) | exact HA];
                      specialize (S A'); clear A'
         end.
  repeat match type of L with
         | ?A -> _ => let A' := fresh "A" in assert (A' : A) by first [exact (proj1 HI) | exact HA];
                      specialize (L A'); clear A'
         end.
  unfold gd_params_of, call_strm in P |- *. cbv zeta in P, S |- *.
  change (DeflateState.set_strm (dd_x d) (cstrm_of_call (dcall (ds_strm (dd_x d)) [] ao))) with (dp_x0 (dd_x d) ao)
    in P |- *.
  destruct (deflateParams_core (dp_x0 (dd_x d) ao) lv st) as [x1 rc].
  cbn [fst snd] in P, Q, S, L. cbv beta iota in P |- *. cbn [dd_x set_dx] in P.
  unfold mi_dsinv, mi_dlive, mi_dbud. cbn [dd_x set_dx].
  destruct S as (_ & _ & S3 & _). unfold zlen. rewrite length_rev in P |- *. destruct P as [P1 P2].
  split; [exact Q|].
  split; [reflexivity|].
  split; [lia|].
  split; [exact P2|].
  split; [exact P1|].
  intros Hl. apply negb_true_iff, Z.eqb_neq. apply negb_true_iff, Z.eqb_neq in Hl. exact (L Hl).
Qed.

(** HRESET *)
Theorem mi_HRESET : forall d, mi_dsinv d ->
  mi_dsinv (gd_reset_of d) /\ mi_dlive (gd_reset_of d) = true /\ 0 <= mi_dbud (gd_reset_of d) <= 23
  /\ dblk (@dblocks gptr) (gd_reset_of d) = dblk (@dblocks gptr) d.
Proof.
  intros d HI. split; [exact (dinvq_reset_q _ HI)|].
  split; [unfold mi_dlive; apply negb_true_iff, Z.eqb_neq; exact (DSpecsI.dinvq_reset_live _ HI)|].
  split; [unfold mi_dbud; rewrite (gd_reset_E gptr d HI); lia | reflexivity].
Qed.

(** DINIT *)
Section Init.
Context {CE__ : Ceiling}.

Lemma g_malloc_spec_oR : forall X n (R : GSt -> Prop), ghost_only R -> 0 <= n ->
  mspec (fun s mo => own_g X s mo /\ R s) (g_malloc n) (fun r s mo => own_g (oblk r ++ X) s mo /\ R s).
Proof.
  intros X n R HR Hn. eapply mspec_post; [exact (g_malloc_spec_R X n R HR Hn)|].
  intros [p|] s mo [H Hr]; [exact (conj (proj1 H) Hr) | exact (conj H Hr)].
Qed.

Lemma ofree_spec_R : forall X r (R : GSt -> Prop), ghost_only R ->
  mspec (fun s mo => own_g (oblk r ++ X) s mo /\ R s) (ofree g_free r) (fun _ s mo => own_g X s mo /\ R s).
Proof.
  intros X [p|] R HR; unfold ofree.
  - exact (g_free_spec_R X p R HR).
  - apply mspec_ret. intros s mo H. exact H.
Qed.

Theorem mi_DINIT : forall X lv st (R : GSt -> Prop), ghost_only R ->
  mspec (fun s mo => own_g X s mo /\ R s) (gd_init2_of g_malloc g_free g_fresh lv st)
  (fun r s mo => (match r with
                  | inl d => own_g (dblk (@dblocks gptr) d ++ X) s mo
                             /\ (mi_dsinv d /\ mi_dlive d = true /\ 0 <= mi_dbud d <= 23)
                  | inr _ => own_g X s mo
                  end) /\ R s).
Proof.
  intros X lv st R HR. unfold gd_init2_of. cbv zeta.
  match goal with |- context [if lv =? ?c then 6 else lv] => generalize (if lv =? c then 6 else lv) as lv' end.
  intros lv'.
  apply mspec_if; intros Hc; [apply mspec_ret; intros s mo H; exact H|].
  assert (Hlv : 0 <= lv' <= 9 /\ 0 <= st <= 4).
  { apply orb_false_iff in Hc as [Hc H4]. apply orb_false_iff in Hc as [Hc H3]. apply orb_false_iff in Hc as [H1 H2].
    apply Z.ltb_ge in H1, H2, H3, H4. unfold GzDefs.Z_FIXED, ZIface.Z_FIXED in *. lia. }
  eapply mspec_bind; [apply g_malloc_spec_oR; [exact HR | lia]|]. intros [p0|]; cbn beta iota;
    [| apply mspec_ret; intros s mo H; exact H].
  eapply mspec_seq with (R := fun s mo => own_g (oblk (Some p0) ++ X) s mo /\ R s).
  { eapply mspec_post; [apply g_fresh_spec|]. intros a s mo H. exact (proj1 H). }
  intros j0.
  eapply mspec_bind; [apply g_malloc_spec_oR; [exact HR | lia]|]. intros rw.
  eapply mspec_seq; [apply ms_ofresh_spec|]. intros jw.
  eapply mspec_bind; [apply g_malloc_spec_oR; [exact HR | lia]|]. intros rp.
  eapply mspec_seq; [apply ms_ofresh_spec|]. intros jp.
  eapply mspec_bind; [apply g_malloc_spec_oR; [exact HR | lia]|]. intros rh.
  eapply mspec_seq; [apply ms_ofresh_spec|]. intros jh.
  eapply mspec_bind; [apply g_malloc_spec_oR; [exact HR | lia]|]. intros rb.
  eapply mspec_seq; [apply ms_ofresh_spec|]. intros jb.
  destruct rw as [pw|], rp as [pp|], rh as [ph|], rb as [pb|]; cbn beta iota.
  1: { apply mspec_ret. intros s mo [H Hr]. split; [| exact Hr]. split.
       - eapply own_g_perm; [| exact H]. unfold dblk, ablk, dblocks, oblk.
         cbn [map app fst dd_s dd_w dd_p dd_h dd_b]. apply ms_perm5.
       - unfold mi_dsinv, mi_dlive, mi_dbud. cbn [dd_x].
         split; [unfold dinitG2_of; exact (dinvq_init _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Hlv) (proj2 Hlv))|].
         split; [reflexivity|]. rewrite dinit_E. lia. }
  all: eapply mspec_seq; [apply ofree_spec_R; exact HR|]; intros _;
       eapply mspec_seq; [apply ofree_spec_R; exact HR|]; intros _;
       eapply mspec_seq; [apply ofree_spec_R; exact HR|]; intros _;
       eapply mspec_seq; [apply ofree_spec_R; exact HR|]; intros _;
       eapply mspec_seq; [apply (g_free_spec_R X p0 R HR)|]; intros _;
       apply mspec_ret; intros s mo H; exact H.
Qed.

(** DEND: deflateEnd frees the five blocks, keeping any ghost-only fact *)
Theorem mi_DEND : forall X (d : dstate gptr) (R : GSt -> Prop), ghost_only R ->
  mspec (fun s mo => own_g (dblk (@dblocks gptr) d ++ X) s mo /\ R s) (gd_end_of g_free d)
        (fun _ s mo => own_g X s mo /\ R s).
Proof.
  intros X d R HR. unfold gd_end_of.
  apply (mspec_pre _ (fun s mo => own_g (fst (dd_b d) :: fst (dd_h d) :: fst (dd_p d) :: fst (dd_w d)
                                        :: fst (dd_s d) :: X) s mo /\ R s)).
  2: { intros s mo [H Hr]. split; [| exact Hr]. eapply own_g_perm; [| exact H].
       unfold dblk, ablk, dblocks. cbn [map app fst]. apply Permutation_sym, ms_perm5. }
  eapply mspec_seq; [apply (g_free_spec_R _ (dd_b d) R HR)|]; intros _.
  eapply mspec_seq; [apply (g_free_spec_R _ (dd_h d) R HR)|]; intros _.
  eapply mspec_seq; [apply (g_free_spec_R _ (dd_p d) R HR)|]; intros _.
  eapply mspec_seq; [apply (g_free_spec_R _ (dd_w d) R HR)|]; intros _.
  eapply mspec_seq; [apply (g_free_spec_R _ (dd_s d) R HR)|]; intros _.
  apply mspec_ret. intros s mo H. exact H.
Qed.

End Init.
