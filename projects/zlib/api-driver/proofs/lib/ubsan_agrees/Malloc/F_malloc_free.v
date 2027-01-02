(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocRep.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import STree Malloc MallocCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_F_malloc_free () := KReplay.lz_vm "##R-I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2leK!s`?1C!sD+4Init5Logic8eq_ind_r!s~<6moduloC45stdpp9bitvector;definitions8bv_swrap!tQ>N02!sD=8positive!sKI3!t}=shiftl!v%@2!sd<3powI!vF72eq00I!uz@2bv00!vEA7Z_to_bv!tN=add!u1@3C99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees6Malloc9!s,%Rep2wz!sn^=F_m!s/$_free3sx!uF>sub!sC=mu!wn-!w3$9Datatypes4list01I4!sc&9micromega:ZM!s1';!sx%!u5$00I!srA0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr05!sIE2!sIE7!sIE!u,E3Op201K!v<A1!v{<8B!um&C!yl@CZ!sT$Checker_soundK!~s;1!wr=bool00K!sFA1!tZA=!tZ0C!zb<4find!|x<9pow_ad!#85>2lt!#5O73and!#9l==mod_pos_b!vD%!tn;1t!xMK5!sMI3!#:m76!#:m$C3!#7+$7tactics<f_equal_help!#9VF1!ug<7div_mod!tM83not!#5E<div!vfAneg!vf%!sM+5!ug$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!z^<:comparison!xO>7!sL%e!sG<>pow!xp$nonneg!y[84True!t3>:pow!sf&!{I69SatDivModCZ_!vF$!sP$!s,&K!t?=1!#;'V3Lib9LiaTuning9zify_done!#:HA!#5Y6!#:H:3!{ID5Psatz06!sOK4!#6\=3Pol!}3F!sp&2!u^<3nat!sEC1!u|N2!taK5!sOK7!tLN!txO!v|D2!sGC3!#5p?!sD7!#?D28!w?<6option!tS8!sl35!sJF!#=@E3!sIE4!~g85False00!#ETk;swrap32_eq'!~L[7ZBridge=!#Hl%_mod64!#4[;?!#K$$_mul_pow2!#Ii@;bv_unsigned!to[6MStateA!sn'_lit_wrap!#J'g;wz!tp`!w^89sxv_range".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.

Section CANSEC1. Context {rc : runConstT}.
Definition AGP : Z := 0x1a800.   (* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition sxv (v : Z) : Z := (bv_swrap 32 v) mod 2^64.

Lemma sxv_range v : 0 <= sxv v < 2^64.
Proof. unfold sxv. apply Z.mod_pos_bound. lia. Qed.

Lemma swrap32_eq' z : bv_swrap 32 z = (z + 2^31) mod 2^32 - 2^31.
Proof. reflexivity. Qed.

End CANSEC1.
Ltac pow_lits :=
  change (2^64)%Z with 18446744073709551616%Z in *;
  change (2^63)%Z with 9223372036854775808%Z in *;
  change (2^33)%Z with 8589934592%Z in *;
  change (2^32)%Z with 4294967296%Z in *;
  change (2^31)%Z with 2147483648%Z in *.
Ltac mlia := pow_lits; Z.div_mod_to_equations; lia.

Section CANSEC2. Context {rc : runConstT}.
Lemma sxv_small v : 0 <= v < 2^31 -> sxv v = v.
Proof. intros. unfold sxv. rewrite swrap32_eq'. rewrite (Z.mod_small (v + 2^31)) by lia. rewrite Z.mod_small by lia. lia. Qed.

Lemma mod64_mod32 z : (z mod 2^64) mod 2^32 = z mod 2^32.
Proof. apply mod_mod_pow2. lia. Qed.

Lemma sxv_mod32 v : (sxv v) mod 2^32 = v mod 2^32.
Proof. unfold sxv. rewrite mod64_mod32, swrap32_eq'. mlia. Qed.

Lemma sx32_wz_sxv v : 0 <= v < 2^64 -> sx32 (wz v) = wz (sxv v).
Proof. intros. unfold sx32, sxv. rewrite wz_unsigned by lia. unfold wz. rewrite Z_to_bv_mod64. reflexivity. Qed.

(* [comment removed for export] *)
Lemma sextw_sxv v : Z_to_bv 64 (bv_swrap 32 (bv_unsigned (wz (sxv v)) + 0)) = wz (sxv v).
Proof.
  rewrite wz_unsigned by (apply sxv_range). rewrite Z.add_0_r. unfold wz, sxv.
  rewrite <- (Z_to_bv_mod64 (bv_swrap 32 (bv_swrap 32 v mod 2^64))). f_equal.
  rewrite !swrap32_eq'. mlia.
Qed.
Lemma sextw_sxv' v : Z_to_bv 64 (bv_swrap 32 (bv_unsigned (wz (sxv v)))) = wz (sxv v).
Proof. rewrite <- (Z.add_0_r (bv_unsigned _)). apply sextw_sxv. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma all_word mword : 0 <= mword ->
  Z_to_bv 64 (bv_swrap 32 (bv_unsigned (Z_to_bv 64 (bv_swrap 32 (Z.shiftl 2 (mword mod 32)))) + -1))
  = wz (sxv (2 ^ (mword mod 32 + 1) - 1)).
Proof.
  ltac2:(KReplay.run1z (kr_t_F_malloc_free ()) [] "#$tsp%1p%2p%3p%4p'2g0000S10g000NS11g000jS12f0O2S13g001HS14Q!sH$1fS15g002FS16g002mS17g003KS18Q!s%-g0040S19O1O1S1:O1S1;O1S1<O1S1=O1S1>g004Ug0055S1?!s\$!sT&@Q15f1Q1?Q!sP%AO2S1BO2S1CO2S1Dg005SS1EQ1@Q!s`&!sN$FO1O2S1GO2!t{%60S1Hg006JQ17Q1FO1S1IO1S1Jg006mS1KQ1IQ16Q!tZ$7SS1Lf0g0080S1M!t\%2O2O2g008NS1Ng009VS1Og00:cS1PQ!tQ&LQ15f2Q!tv%Q!ta$!sb&S1R!s5,S1S!uV%TO3i201zpB0120Q!vz';@S1U!sw$!s}%!uh$VO2S1WQ10Q1HQ1JQ!u&-!tG%!s2%!ws%XQ!us%!u3'S1YO2S1ZO2S1[Q1TO3!tA/Q1UQ1VQ!vf,!sZ&\!v^$!t>$0f!sL%!tb+QO2S1]O2S1^!ss,!u3$]S1_g00<=S1`O1g00<iS1aQ!s3&=IS1bQ10f1!vm$=gS1cQ10!sB$>ES1dg00>iS1e!s;'?TS1fg00@3S1gQ1gg00@SS1hg00A3S1i!tD%A^S1j!s1%BAS1k!u-$9O2S1lg00Bd!sA%CGS1m!sA$@O2S1n!x|$9O1O3O3g00CjS1oQ!sn$Q1nQ1lO3O4g00DQS1pO7g00E1Q!th&Q1hO2S1qg00ESf0f2g00FES1rg00F_S1sg00G?S1tO2!v_$!s6$_f0f2O2Q1tO3dg00HK!t9$2f1O3O4S1ui214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!wF$4!wr+Q1Uf0Q!x,%UQ1@f0O2O3pB1124f0Q1]O1i257__arith!sq$5!{%-B!zw1vg00Hj!zG%!s@'!t3$0g00IMS1wQ!#3&&xg00IiS1yQ11Q12!{t$f!ya$zO2S1{Q1wQ1zf1O2!sG,3f!|i'JDS1|f2f1f0O3f1n20010!s#$12!s-%0pB0000i261b!uj$6i271a!s1$7!tb%Q1xQ1{pB1!sT$1126!s+$7f0!}O$Q1_!zH$Q!zP,JkS1}!xB&!zI%Q1d!xU,fQ!z5$Q1hQ!z'$Q!yX&!v:$~g00KIS2!s<+AO2S21O4Q1pO7Q1qQ1u!x:%!x-%!w}%!u}$!#3,%22f0!wH%O3i282H!s4%8S23!tz3Q!tuQ~g00L0S24!tj'!~7+25!toD!wd%!sX'!tq+5O6!yy'vQ1W!|D$LWS26!s9$R!z@'JQ1[Q1NQ1OQ!#5s13!ul$!yw/!tf/7O1O1!#3U'26!#5>,5!#5A4Q1RO2!#5?1O2S28!s:$S29O2!sg$HQ1Jf0!so327!sc&!|&%0126g00M3!u:$!tE&O1S2:Q2:Q29!tD-S!tD+r!sS%!z+%Q2:O2!u{'!}C%P!s\$LQ1Y!#6['g00MPS2;Q!s%+!#;3%2<O1S2=O1S2>!v+%?O2!s]'!y@$@O2Q!s;%!~F+5f0!uc&A!to-P!#;z%!w$+!sH$B!#8C2!tl&f0!s|%!t-8!u:-LQ2A!w/,!sZ4GO2Q!t2<Q1Pf!z@0C!tBK!s5-f1!tC8!taBA!ta'g00N5S2D!t,<0!#?&&!s%kF!{5$!s$PS2EO1S2FO!{~%8Q!s6%GO1S2HO2Q!s@-!s%~8Q2G!tzE!s$CS2I!we1FO2Q!u<,2IO2g00NVS2!}[%0Q2IQ12O3S2KO1S2L!y$'!x}=!sx5!t><S2M!sg$UQ2Ig00NoS2NQ2M!s[$O2Q15!s3,O3!~0&1|!s;'!#7Y%2IO2S2OQ!#;$,!tm<2!tmRP!t+&Q!t<%2Q!t\&!tZ%g00OLS2RQ!sN&!sI$!vM$2S2S!t_$!s7%!t_=3!t_RT!t_&UO2Q11Q2U!t<$!t_-P3S2VQ!sN&Q2K!x4'N!tQ<4!tQRW!sG&!wY+g00PYS2XQ!sA'!tD+!uo>5!tDRY!t%&Y!xw+2NQ!s<'!t9A6!t9P!sx+!#4D/Pf7!#6%+!sX8!|%6Pf8!s[<S2Z!{a+!uA$Z!yq&Q15!s3,!{\0!s;%Q!{Q<Pf9!t=>[!yP&\!zf&\!t1&!vl'RQ!sI&Q!zy<Pf:!t/>]!t/&^!zY&^!zY0Q2VQ!sI&!zT:Pf;!t+>_!z43Q2XQ!s<'!z/9Pf<!sw>`!sa&`!yg0`!yg9Pf=!xmB!yG&!sR$>!sR9!#6P'H!#6P%aO1S2b!u1'!sa$?!sa2S2c!y='H!to$c!ss$!y=&!s3'!y=0!s;%!#5s&HO2S2d!yH1!t8$@!t84e!sT&f!y8&f!t+&!y8-e!t&+!u;%2S2g!yC'H!t&,A!t&4h!t&&i!y3&i!y35!sI%Q2a!y3-!st$B!st4j!tU&!x{1j!sg2!t]+C!sg4k!sQ&k!xk0!s<&!sa/D!x98!x[,!#3p0E!y19!#3p6!xe/!sk1F!skFS2l!y,1l!wr&!y,$!s3'!y,0!s;%Q!xz6!tM1G!tMHm!x>&n!x|&n!tA&!yB-!sI%Q!y76!t?1H!t?Ho!t?&p!yW&p!yW5o!xn2!yW&!t<1I!t<Hq!xV&!yw1q!t/2!uE8J!t/Hr!sG&r!z?0!s<&!t%;K!t%F!sh+!#:],fL!s_8!#:P3fM!sN2S2s!y}'!#:C$s!s`$!y}&!s3'!y}0!s;%!#:C:fN!t04t!sW$S2u!y`&u!s|&!y`-!sI%!#:6:fO!sz4v!sz&w!yC&w!yC5!sI%!#:%7fP!sw4x!w1&!x~1x!sj2!tc/Q!sj4y!sT&y!xa0!s<&!sd2R!xX9!#3}%fS!sE/!#3P+fT!t9&z!~{1z!sP$!w|&!s3'!w|0!s;%!~{5fU!sx&{!sG$S2|!wl&|!sl&!wl-!sI%!~N5fV!sj&}!sj&~!w\&~!w\5!sI%!}y2fW!sg%30!sD%!wL1!s<'!}L1fX!sZ&1!sD%31!w</!s<'!sT+Y!vo-10f5Q1rg00Q?S32g00QeS33!#<<&!vE$eS34O1!u_$3Q1wf!tR%O2f=Q1rQ32Q!sV&!|;%2OeS35!sV&1Q12f8!ve$f8!sH&fEQ!sv+!sF$@!sF%@!s}'M!sF2!tv$wfH!sF'UQ!t-1P!sF%P!t-']!sF2X!sF%X!~,+!#Y+$!#[[,c!#[[3S36O!#df$0f`Q36O3S37eQ37g00RF!s`,d!#\=5!#_B$@O2S38!yv'!sS$e!sS<!tZ-f!sK4!yK'!{%'1!t-,9g00RnS3:g00SJ!sk,g!#ZP$3!#E;,S3<f!#]q$000i292H!#c=$9Q39Q3:!s}'!tX$3<!tD0129g00Sn!tj$feO!#`,'!t2$=!s4&3;!{D,D!tP&!#D6+1A!#D6$3>O1!vv&h!}o&1AQ2Nfh!sW$O2Q15!s2+!}m-!s:&Q22!}l/fi!tS&?!vj%3?!s`&!}a+!sH&!w/$!tQ$!sf%!s4%5fj!sf&!zB$1Q3@!}]3!sH&Q3>!}\+fk!sy&!}Q/!s;'!sN+15fl!s9$fl!sM'g00T_g00U;!sA&S3AeQ3Af4!|W0!u~&22e!{+-Q15fm!s[&B!uc&B!sQ&f1Q3:Q39f:f0f1O2!#h]%39!xC0!y0%p!u2&!y,,C!uf&127f;!tW1@!tW$38!tW$!xS%C!zs8q!s|2!va-1!s%Ng00VGS3DQ1`g00VgS3Eg00WSS3F!sD%X<S3G!s1&eS3!w/%!#>Q&S3Ig00YFS3J!sI%YoS3KQ!s%Ig00ZNS3LO1O1S3MO1S3NO1S3OO1S3PO1S3QO1S3RO1S3SO1S3TO1S3UO1S3VO1S3WO1S3XO1S3YO2S3ZO3S3[Q!u-$Q!u%$Q3IQ!tg$Q3XO2S3\O3!sE'!s<%WO2S3]!sY:UO2S3^O3S3_!s\1SO2S3`!s4'RO2S3aO3!s$%S3bO3Q3E!sD'LO2S3c!s7$!t38!v%%YO1S3dO1S3eO2S3fO3S3g!sX:dO2S3h!u@,!sE+]O3S3i!ty1TO2S3j!s:1QO2S3k!t+:NO2S3lO3!s6'MO2S3m!uT'O3!uS&!sv/KQ3eO1S3nO2S3o!sB'f!s/'Z!s/'\!s/']Q3_!svAL!yr%pQ3cO3S3q!sJ$c!sP7!s%%nO1S3rO1S3sO1S3tO2S3u!sR1sO2S3v!tl-b!tM%g00ZmS3w!s@'c!s/%g00[YS3x!s1%\BS3yQ1!#<t$S3zQ3pO3S3{!t''PO2S3|!su&\kS3}!}F%!s$,Q!|p$!u8-!v>+!zp+a!s/'|!s}'OO2S3~!vG6!sc+h!s/'^!x8-`!sXH!wU/!vG/VO2!sr-jO!xi9!xV5!sv+!|<+!sk+a!zl,~Q3l!sy:l!s/'mQ3q!sB+!|J8uO3S40!s=4vO3S41!uE1rO2!s7'!|`+ZQ3\O3S42!tT0!t8/cQ3m!tO<!#5Y'!$-3&O2!zP4!s%/tO1S43O1O1S44O1S45O1S46O1S47O1S48O2S49!#4J146O2S4:!s:'x!s+$!zB$1@O2S4;!sN'5O2S4<!sd34O2S4=!s:13O2S4>!v\$!wE6c!vV1KQ48O1S4?O2S4@!w134:!#4/4!tS/!s:+>!s:,ZQ3i!xi949!tw17O2S4A!sC'>Q41!sX<!sM,!uc'!y-6oO3S4BQ!x^,!uo0!vy/?!#wC+O2S4C!xu&!sO%p!sX04;Q3cO3!s4'CQ3kO!ye;!#8C64?O1S4DO1S4EO2S4F!v\5!v,&DO2S4G!v{6AO3S4H!uw4>!sO'!#5Y'vQ4B!wA/!tq'g00]Wg00^CQ10Q18!#z9,4Ig00^d!se$!#Bc$HO2Q19!{e'?Q!#zn-!s%i>O1!s$Z2O4O!#9@7!w1%EO!uI$JO1S4KO2S4L!sO04JO2S4M!v^'G!s/'H!w84=!wL,uQ3v!vp1w!yh1z!y6&!s:/!y|'18!s%~!s%~8Q4IO1S4N!wXD!s$~O2Q3p!vx3zQ3~O3!xn:KO1S4O!sb'!|s8OO2!se+4@Q49!xJ1}!#=[$!#4-'!yW'!yL,F!yU4@Q4H!y68!#6i'{!s/'m!u=-^!tD2O3!#?32!s$7!$2W&!s_$!$4W+_ES4P!t\$!s+4!$<A$?O2f7!$3+&O4f3!s>&;O2O4f2!sR09O2f5!s2&=!}&$4f1!sz68O2f4!s2&<!sn$?!sF0:O2f6!s2&>!sn%O4Q!$=j+_cS4Q!$4U7!s=:!$5'AQ24Q!$6_'g00`GS4RQ1g!$5eDQ24Q!$>W%!u?$!sh$O8Q!se'!t^X!sv%;O2S4SQ1o!s7&2=!t/+!t,Bg00`iS4T!v%[!t>%4NO2S4U!$7|'!s^?4UQ!$:M'2HO2S4V!v&'!t{C!u:=aMS4W!u:U4V!vR$~!tO'6S4XQ!x=Gg00b1S4Y!sk$S!uD'FO2S4ZO3Q1oQ!sB%!$CR$4V!wo'8Q2<O1!~}$4UO3!xsL!s=;!ujV!tz&IO2S4[!uu4\!uuLTS4]!x>&!uj8[!zJ';Q4I!uj&!u|,;Q1!$M}'4^!#AX$_!v/O!zpb1:O2S4`!zpI`Q20Q!zedQ!yrJ!ve&!s+&_!$At&!#Xu&O3Q!yz@2;Q!vo%O3Q4`!vq~!vq34!yi$a!vqIa!vq~!vq=!zo%SQ25!vdF1:!vd'a!zW~!zW4!{}&2S4b!viIb!vi$[!vid!~YI!vc'a!~TB<!vY%b!vY~!vY-l!vIH1l!vI~!vI=`!vIA4^!#5r$l!vI7!uFC1oQ!y>+O8!s$;!$M~:!$Tf$i2:4__x!#hF$:i2;4__x!sB%;i2<4__x4!s4$<i2=4__x5!s4$=i2>4__x6!s4$>i2?4__x7!s4$?i2@4__x8!s4$@i2A4__x9!s4$Ai2B5__x10!s5$Bi2C!s5$!$VD$Ci2D!s5$!t]%Di2E!s5$!t^%Ei2F!s5$!t_%Fi2G!s5$!t`%G!v3$!s%L!#oa&f?!#id+HQ10f7f>O3!#t/+<O2Q1wf<!#vQ'ag00c7S4c!s\%S4d!#zu+:!#wD$!#zr&f@O2S4ef>!#ot,2KQ!sa,f!$$f'f?!#?$%g!$$V'!sd%hf=!sd,S4i!th,7!th%7!th'!tW-Q1Lf?!$&N21LQ4ef9!#qP-!sq';O2S4jQ1wf;!st4!$7>$4e!tV/!s`,:!tS%:!#wF&!uI+!u?%4hf<!s]1!t5+!sV&i!w=&=f>!sM'!s+n124!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$Gf0Q15fr!#r1$4k!#p]+4k!#pV-fFfMfEfTfLf[fofbfZfifSfafhf;f>fDfKfRfBfYfAf`f@fgf?fnOL!$X<$i2H7__sat3!}e%Hi2I!s7&!}|%Ii2J2z!$_#$Ji2K3H!s?&!$'k%fcf\O3ei2L3H35!s@$Li2M3H34!s3$Mi2N3H33!s3$Ni2O3H!t9&O!sm%i2P3H3!$Ys$Pi2Q!tL&!s7%Q!tR%!ti'R5heq_y!s5$Ri2S2H!tZ%Si2T2H6!s2$Ti2U3H1!s?%Ui2V3H1!s@%Vi2W3H!#4L%Wi2X3H2!s@%Xi2Y2r!u#%Yi2Z2q!s2%Zi2[3H29!s3$[i2\3H28!s3$\i2]3H27!s3$]!sk'^3H2!uz%^i2_2r!ul%_i2`2q!s2%`i2a3H2!t,%ai2b3H2!s@%bi2c3H!#64%c!tr'd3H2!v%%di2e2r!sE%ei2f2q!s2%fi2g3H1!tr%gi2h3H1!tr%hi2i3H1!tr%i!s+$Vi2j3H1!tr%ji2k2r!v,%ki2l2q!s2%li2m3H1!tr%mi2n3H1!tr%ni2o3H1!tG%o!s+$Ui2p3H1!tr%pi2q2r!s2%qi2r2q!s2%ri2s2H!tq%si2t2H!tp%ti2u2H!to%!#91$Ti2v2H!tn%vi2w1r!s1$wi2x1q!s1$xi2y2H!tk%yi2z2H!tj%zi2{2H!ti%{!s+$S!s+$8!$^J&CO2g00cTS4lQ2CO1O6Q1XQ4lf0!s2%ZQ4lQ1YO1O6i2|1!y|%|O8!$_;%28O2S4mg00diQ28!sZ%HQ1JQ4mQ1TO3eQ1^f0O6!tD'Cg00f7!$gz%23O3O6g00f`Q1I!$`6&DO!$g<$gJQ1DO1O6!$&Y&}5mwordpB012}o").
Qed.

Lemma lor_range64 a b : 0 <= a < 2^64 -> 0 <= b < 2^64 -> 0 <= Z.lor a b < 2^64.
Proof. intros. apply (zr_lor a b); unfold inr64; lia. Qed.

Lemma land_range64 a b : 0 <= a < 2^64 -> 0 <= b -> 0 <= Z.land a b < 2^64.
Proof. intros. apply (zr_land_l a b); unfold inr64; lia. Qed.

(* [comment removed for export] *)
Lemma sxv_testbit_lo v i : 0 <= v < 2^32 -> 0 <= i < 32 -> Z.testbit (sxv v) i = Z.testbit v i.
Proof.
  intros. rewrite <- (Z.mod_pow2_bits_low (sxv v) 32 i) by lia. rewrite sxv_mod32. rewrite Z.mod_pow2_bits_low by lia. reflexivity.
Qed.

Lemma sxv_cases v : 0 <= v < 2^32 -> (v < 2^31 /\ sxv v = v) \/ (2^31 <= v /\ sxv v = v + 2^64 - 2^32).
Proof.
  intros. unfold sxv. rewrite swrap32_eq'.
  destruct (Z.lt_ge_cases v (2^31)); [left|right]; split; auto; pow_lits; Z.div_mod_to_equations; nia.
Qed.

(* [comment removed for export] *)
Lemma free_assert_ok freed avail idx :
  0 <= freed < 2^32 -> 0 <= avail < 2^32 -> 0 <= idx < 32 ->
  Z.testbit freed idx = false -> Z.testbit avail idx = false ->
  Z.land (sxv (2^idx)) (Z.lor (sxv freed) (sxv avail)) = 0.
Proof.
  intros HF HA HI TF TA.
  apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.lor_spec, Z.bits_0.
  destruct (Z.lt_ge_cases n 64).
  2:{ rewrite (Z.bits_above_log2 (sxv (2^idx))); [reflexivity| apply sxv_range |].
      pose proof (sxv_range (2^idx)). destruct (Z.eq_dec (sxv (2^idx)) 0) as [->|]. cbn; lia.
      apply (Z.lt_le_trans _ 64); [apply Z.log2_lt_pow2; lia | lia]. }
  destruct (Z.lt_ge_cases idx 31).
  - rewrite (sxv_small (2^idx)) by (split; [apply Z.pow_nonneg; lia | apply Z.pow_lt_mono_r; lia]).
    rewrite Z.pow2_bits_eqb by lia.
    destruct (Z.eqb_spec idx n); [|reflexivity]. subst n. cbn.
    rewrite !sxv_testbit_lo by lia. rewrite TF, TA. reflexivity.
  - assert (idx = 31) by lia. subst idx.
    (* [comment removed for export] *)
    assert (Hlt : forall v, 0 <= v < 2^32 -> Z.testbit v 31 = false -> v < 2^31).
    { intros v Hv Hb. destruct (Z.lt_ge_cases v (2^31)); auto.
      exfalso. assert (Z.testbit v 31 = true); [|congruence].
      rewrite Z.testbit_true by lia. replace (v / 2^31) with 1 by (Z.div_mod_to_equations; nia). reflexivity. }
    pose proof (Hlt freed HF TF). pose proof (Hlt avail HA TA).
    rewrite (sxv_small freed), (sxv_small avail) by lia.
    destruct (Z.lt_ge_cases n 31).
    + replace (Z.testbit (sxv (2^31)) n) with false; [reflexivity|].
      symmetry. rewrite sxv_testbit_lo by lia. rewrite Z.pow2_bits_eqb by lia. apply Z.eqb_neq. lia.
    + assert (Lg : forall v, 0 <= v < 2^31 -> Z.testbit v n = false).
      { intros v Hv. destruct (Z.eq_dec v 0) as [->|]. apply Z.bits_0.
        apply Z.bits_above_log2; [lia|]. apply (Z.lt_le_trans _ 31); [apply Z.log2_lt_pow2; lia| lia]. }
      rewrite (Lg freed), (Lg avail) by lia. apply andb_false_r.
Qed.

(* [comment removed for export] *)
Lemma sxv_zero v : 0 <= v < 2^32 -> sxv v = 0 <-> v = 0.
Proof. intros. destruct (sxv_cases v H) as [[? ->]|[? ->]]; lia. Qed.

(* [comment removed for export] *)
Lemma add_bit_nocarry v idx : 0 <= v < 2^32 -> 0 <= idx < 32 -> Z.testbit v idx = false ->
  v + 2^idx < 2^32.
Proof.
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
Proof. intros E. unfold sxv. rewrite !swrap32_eq'. f_equal. f_equal. rewrite <- Zplus_mod_idemp_l, E, Zplus_mod_idemp_l. reflexivity. Qed.

Lemma lor_sxv_mod32 f a : 0 <= f < 2^32 -> 0 <= a < 2^32 ->
  (Z.lor (sxv f) (sxv a)) mod 2^32 = Z.lor f a.
Proof.
  intros. rewrite <- zb_land_mask, zb_land_lor_distr_l, !zb_land_mask, !sxv_mod32, !Z.mod_small by lia. reflexivity.
Qed.

(* [comment removed for export] *)
Lemma addw_word x y : Z_to_bv 64 (bv_swrap 32 (x + y)) = wz (sxv (x + y)).
Proof. unfold wz, sxv. rewrite Z_to_bv_mod64. reflexivity. Qed.

(* [comment removed for export] *)

Lemma sxv_eq_iff v w : sxv v = sxv w <-> v mod 2^32 = w mod 2^32.
Proof. split; [| apply sxv_congr]. intros E. rewrite <- (sxv_mod32 v), <- (sxv_mod32 w), E. reflexivity. Qed.

(* [comment removed for export] *)
Lemma free_all_test freed avail idx li :
  0 <= freed < 2^32 -> 0 <= avail < 2^32 -> 0 <= idx <= li -> li < 32 ->
  (sxv (sxv (2^idx) + Z.lor (sxv freed) (sxv avail)) = sxv (2^(li + 1) - 1)
   <-> Z.lor freed avail + 2^idx = 2^(li+1) - 1).
Proof.
  intros HF HA HI HL. rewrite sxv_eq_iff.
  rewrite <- Zplus_mod_idemp_r, lor_sxv_mod32, <- Zplus_mod_idemp_l, sxv_mod32 by lia.
  assert (X1 : 0 < 2^idx) by (apply Z.pow_pos_nonneg; lia).
  assert (XY : 2^idx < 2^(li+1)) by (apply Z.pow_lt_mono_r; lia).
  assert (Y32 : 2^(li+1) <= 2^32) by (apply Z.pow_le_mono_r; lia).
  pose proof (Z_lor_range freed avail ltac:(lia) ltac:(lia)).
  assert (HLr : Z.lor freed avail < 2^32).
  { apply Z_bounded_by_bits; [lia | apply Z.lor_nonneg; lia |]. intros k Hk.
    rewrite Z.lor_spec, (Z_testbit_high 32 freed k), (Z_testbit_high 32 avail k) by lia. reflexivity. }
  set (X := 2^idx) in *. set (Y := 2^(li+1)) in *. set (L := Z.lor freed avail) in *.
  clearbody X Y L. rewrite (Z.mod_small X) by lia. mlia.
Qed.

(* [comment removed for export] *)
Lemma le4_congr (a b : word) : bv_unsigned a mod 2^32 = bv_unsigned b mod 2^32 -> le4 a = le4 b.
Proof. intros E. unfold le4. rewrite <- (Z_to_le_bytes_mod 4 (bv_unsigned a) 32), <- (Z_to_le_bytes_mod 4 (bv_unsigned b) 32) by (cbn; lia). rewrite E. reflexivity. Qed.

Lemma free_store_val freed idx : 0 <= freed < 2^32 -> 0 <= idx < 32 -> Z.testbit freed idx = false ->
  le4 (wz (sxv (sxv (2^idx) + sxv freed))) = le4 (wz (freed + 2^idx)).
Proof.
  intros. pose proof (add_bit_nocarry freed idx ltac:(lia) ltac:(lia) ltac:(assumption)).
  assert (0 < 2^idx) by (apply Z.pow_pos_nonneg; lia).
  apply le4_congr. rewrite !wz_unsigned by (first [apply sxv_range | lia]).
  rewrite sxv_mod32, <- Zplus_mod_idemp_r, sxv_mod32, <- Zplus_mod_idemp_l, sxv_mod32, !Z.mod_small by lia. lia.
Qed.

(* [comment removed for export] *)

Lemma sllw2_word e : 0 <= e ->
  Z_to_bv 64 (bv_swrap 32 (Z.shiftl 2 (e mod 32))) = wz (sxv (2 ^ (e mod 32 + 1))).
Proof.
  intros. rewrite Z.shiftl_mul_pow2 by (apply Z.mod_pos_bound; lia).
  replace (2 * 2 ^ (e mod 32)) with (2 ^ (e mod 32 + 1)) by (rewrite Z.pow_add_r by (try apply Z.mod_pos_bound; lia); lia).
  unfold wz, sxv. rewrite Z_to_bv_mod64. reflexivity.
Qed.

Lemma addiw_m1_word y : Z_to_bv 64 (bv_swrap 32 (bv_unsigned (wz (sxv y)) + -1)) = wz (sxv (y - 1)).
Proof.
  ltac2:(KReplay.run1z (kr_t_F_malloc_free ()) [] "#%K/p%1p%2p%3p%4p%5p'2g0000S10g001HS11Q!s1$9VS12f0O!s5&60S13g006Jg002mS14g003KS15Q!s%1g0040S16O1O1S17O1S18!s2%9O1S1:O1S1;O1S1<g006mS1=Q1;g002FS1>Q14Q!sN%?g007SS1@f0g0080S1AQ!s{$2O2O2g008NS1BQ12g00:cS1Cf1g0055S1D!sN&S1EO1O1O3i201zpB0120g00LWQ1<Q!tD'1fS1FQ1>Q1?Q1@Q!s2'f0O2S1Gg005SS1HQ1D!uS$!uK&I!s6$:!t3%JO2Q!tj+S1KO2S1LQ1JO2S1MO2!t;$3Q1<f0!tC%!t2+Q1EO2!sO&NO2O3i211b!tv$1g00M3Q10!ty+O1S1OQ1OQ1M!sg-Cf0Q!uf-PO2S1Q!sy$g00FES1R!sj%pB1000Q1OO2Q!xN$Q1C!sm$@Q1KQ1HQ!uI$g00MPS1SQ!s%,!ug&T!s,%U!t5%VO2!sZ+!wt$O2S1WO2Q!s@%0!uf$0Q1Ff0!uU&XQ1NO3!wI%!tO2f0!s]&!sg7!tu-@Q1X!w-,!sZ4!wL$!t2;Q1P!t3L!s5,f1!t49!tRAX!tR'g00N5S1Y!t,<0!yl'!s%k:!{U$!s$LS1ZO1S1[O1S1\O1S1]O2!ta'!s6$^O1S1_O2Q!s@/!s%~Q!t@%`!u1E!s$;S1aO1S1bO1S1cO1S1d!ww1!u>$!uH,d!|6$NVS1e!x|'dg000jS1fO3S1gO1S1h!sA'!y<=!s}5!tC<S1iQ1@g00;@S1j!t>%NoS1kQ1i!s`$O2!s~$!s3'O3!}r%g00JDS1l!s@'g00IMS1mQ1f!s6$S1ng00IiS1og000NS1p!sA$!{D=2!u-Rq!t6&rO2Q1mQ1r!tp&!tn+OLS1sQ!sN&!sI$dQ1fO2S1tQ1o!s7'!t_=3!t_Ru!t_&vO2Q1pQ1v!t<$!t_-P3S1wQ!sN&Q1g!x7'k!tQ<4!tQRx!sG&f!wm-PYS1yQ!sA+g!#3nD5!tDRz!sG&z!tD'!uI$!s<'!t9@6!t9P!sx,!#4t-Cf7!#9k+!sX9!|B5Cf8!s[<S1{!sJ$j!y7$kQ1{!yq&!sc$!s3'!uc,l!s;'Q1n!yp$!{Q5Cf9!t=>|!yP&}O!zf%}!t1&!t/'sQ!sI&Q!zy<Cf:!t/>~!t/%20O!zY$20!zY0Q1wQ!sI&!zT:Cf;!t+=21!z43Q1yQ!s<+!z/8Cf<!sw>!w}&2!w&-kQ22!yg9Cf=!xmC!yG%!sR$>!sR2S23!sU&!#6q'_!u@$S24O1S25!s<'!sd$?!sd46!y@'_!tr$6!ss$O!y@$!s3+!y@/!s;&Q!#6$%_O2S27!yK1!t8$@!t848!sT&9!sd%29!t+&!y;,!sI&!t&$!u;$2S2:!yF'_!t&,A!t&4;!t&&<O!y6%<!y64!sI&Q24!y6-!st$B!st4=!tU&!x~1=!sg3!t]'C!sg4>!sQ&>!xn0!s<&!sa/D!xh9!x^+!#3s0E!y49!#3s5!xe0!sk1F!skFS2?!y,1?!wr&!y,$!s3'!y,0!s;%Q!xz6!tM1G!tMH@!x>&AO!yB%A!tA&!yB-!sI%Q!y76!t?1H!t?HB!t?&CO!yW%C!yW5B!xn3k!t<6I!t<HD!sG&!yw1D!t/3!uE7J!t/HE!sq&E!z?0!s<&!t%;K!t%F!sh,!#:`+fL!s_9!#:S2fM!sN2S2F!y}'d!to$F!s`$O!y}%!s3'!y}0!s;%!#:F:fN!t04G!sW$S2HO!y`%H!s|&!y`-!sI%!#:9:fO!sz4I!sz&JO!yC%J!yC5!sI%!#:+7fP!sw4K!sT&!x~1K!sj3!tc-Q!sj4L!sT%2L!xa0!s<&!sd2R!ww9!#3}%fS!sE-!#3P,fT!t9&M!~{1M!sP$O!w|%!s3'!w|0!s;%!~{5fU!sx&N!sG$S2OO!wl%O!sl&!wl-!sI%!~N5fV!sj&P!sj&Q!w\&Q!w\5!sI%!}y2fW!sg&R!v/&!wL1R!sZ3!tC$X!sZ&S!sD&S!w<0!s<&!sT+Y!w6/0f5Q1Rg00Q?S2Tg00QeS2U!#<<&!vE$eS2VO1!vK+f0!v5$f0!sH&f=Q1RQ2TQ!s]&!|B&neS2W!s]/8!s]%8!sH&fEQ!s}1@!sF%@!s}'M!sF2!|B%fH!sF'UQ!t-1P!sF%P!t-']!sF2X!sF%X!tp+0!s%Gg00VGS2Xg00<=S2Yg00VgS2Zg00WSS2[!sI%YFS2\!s1&oS2]Q!s%Ug00ZNS2^O1O1S2_O1S2`O1S2aO1S2bO1S2cO1S2dO1S2eO1S2fO1S2gO1S2hO1S2iO1S2jO1S2kO1S2lO1S2mO1S2nO1S2oO2S2pQ!t~$Q!ty$Q2mO2S2q!s:1fO2S2rg00X<S2s!uH%XeS2t!v+$!#6{&S2u!sW'dO2S2vO3S2wO3O3O3Q2Z!sB'^O2S2xg00]WS2yg00^CS2z!sp$!#\k$g00^dS2{!sT$!t1%!~Y$6!s4'D!sP$5!s%~15Q!#^Q/!s%eUO1!s$QS2|!s,%}O1S2~O1!s$]S30O1S3!s4%2O4!wU&!xP/!z,%oO1S32O1S33O2S34!sJ's!s+$uQ2qO3S35!s=4!sj%jO2S36O3S37!t'1cO2S38!sV4aO2S39!y6%!y:+xQ2yQ!x},!#eV'3:Q!y$0_O2S3;!y'3!vK$3<O1S3=O2S3>O4O3S3?!uf933O1S3@O1S3AO2S3B!sJ032O2S3C!s:'!{y'!uS,!uE2gO2S3DO3S3E!sH'vQ38!uV,O3g00ZmS3FQ!#3$&[YS3G!s1%\BS3H!uQ,IQ2xO3S3J!tE'G!s+$!sH%dO2S3K!uB-^!}6$3LO3S3M!tn:]Q3AO1S3NO2S3OO3S3P!sP33!vL$Q!sg:nO2S3RO3S3S!vk1lO2S3T!s:1kO2S3U!u3'D!ss4eO2S3V!v;/!vA+\kS3W!#9\$Z!tp4BO3S3X!v36!x_%YQ3CO3!sE1YQ3R!s:5!{2%!t/'36!u51hO2S3[Q3D!tj/!z_63:O1S3\!zZ1DQ1`!#Ed$!z\1!zW%]!};A3NO1S3^O1S3!xw$`!uy1!#6q&3<!xa%a!v1$!sJ03a!u{/!#8-'!}n+!uy,!tE%iO2S3bO3!se-!um0!uo,!#3;7]Q3_O1S3cO1S3dO1S3!xJ$f!x%3!|d&!zz$gO3S3h!tp32qQ3TO3S3iO3S3j!tH+!tB13eO1S3!yv$l!uH'!vC'3O!v,$O3S3m!sc/3L!|O1DQ2}!v^%n!|v&oO3S3p!xP45!xP&q!xP&3>!xC-AQ15!s%~1SQ1\!#8$@!s$CS3r!s/$!z-2!v&21[!v&%sQ3L!|73s!x{$!s^:S!s%y!uq%!#8F%tO1S3uO1!s$\2S3vQ3[!u;3vQ36!uc5!{@3kO1S3wO1S3xO1S3yO2S3z!vB6`!|M+!y2,!vt$Q3O!|ZH!~J${!|B9!tZ&yO!v/$|O2S3}O3S3~Q3mO3S40!s|+!#9Q&!uG-x!t|,{!x59!y:$2Q3U!xV;2|!sG%TO3!xq~!xq/2~O1S4!xJE!s$=2Q3R!w;-!#9G$!s$%!{n4!#<8&3xO2S42O!#6M0!~K0c!t''l!sL<c!z2$43!s{'cO2S44!vz3K!#7J%!sc$43!t|1!to6xO3S45!u-:wO2S46!t16f!wx,KQ3g!v,,F!xX915!s%~15!#;H$47!x+D!s$@S48!w%%9!v5&:!uC1YQ3{!v&3IQ2v!#4u;5!s%~15Q!t}$!s$`S4;!z4$2r!xR6bO3S4<!uQ<!sa$!}u+40!#4:/!{}+3!|,,!|/83O!{V243!#?K-4<!s=-D!{-6!#>L344O3S4=!sF'R!s/'TQ3U!ze<Y!#:?/o!sC049!xe$S4>!t9'!#6:$`O2S4?!v=:bO1S4@O2S4A!sV'bO2S4B!w-249Q3VO3!wG$!v]=3!v[2!#JZ4!#E<&!#JA+w!s8'9Q4?!t'1!us+!#Iz'!#IQ&!#Hq'!#HX+!#T`'!#GP'!#7u,[!sC'rQ!#HB4!u<'!u4&XQ2Y!u:-b!s/'{!wB$O!#:^3!#P4+p!tQ3!zm/V!th-8O3S4C!tN+2!#O]47O1S4D!#G|0IO2S4E!#B]/!#Gr7!#EF1!xL$F!z|22uQ2p!s:53TO3S4G!ur32r!s/&4CQ4B!vZ0!#B1;5!s%~1!#WDs!s%$3!#ECYS4HO1S4I!sPE!s$D2!#@>-!#<G2SQ1ZO1S4J!#8L$K!#Lh44K!#Oe5!wY'!s^'L!xi54KQ2q!~Q3L!|Q%!s4,6!|F2!#CO73^O2S4!}_+!#VQ&4!~'+RQ4G!si;!#5='!#>n-P!sr3!#TO13a!#R>/Z!s=-U!u$9!|x'!#YJ2DQ4IO1S4N!#Qq25Q4H!wf%!|z:3lO3S4O!uc'!#7}'`!u;34F!#Vc$4P!tc2!#894!xx-!#7z'!#7o2IQ3DO3S4!#5f'lQ3f!ug-!#7G&!#A#84NO2S4R!t80!t/'4!w4+V!xq'RQ3[!t&3!#;~/!#8K/BQ3j!#3#/!v<'!#8e5VQ2v!v-/!#Q?4!#5c'!#5X%u!wO1!w8,!yD+!v1+!#<I'!#Z+&!w|,[O3!#X16!vG4!#5#~!#5#,!s+p3q!#3tC!s$4S4S!s,%TO1!s$d!#4z/!vl6S!s+x47O1S4!#h<S!s$,S4V!u3%!#GV<SQ4SO1S4W!#6O$X!#L|=!sJ'YQ4M!sv24X!#E+%!#7%$YQ4F!zH4!#4[-q!#_K3aO!#_K0!#8r$S!v|~!y/i!}r%!uO+!#at04@!#oR~!#oR/!#Sg_1!u@+!#6Z'!#QV2IQ!#Go-z!#4,3fO3S4!#3v'g!s@-`O3S4!#6k2!t77L!s8'!#5E'!#K0&44!sm$!sh0!#56/z!tG-!sX%MQ3i!#5]A3!um$S4\!~;?S!s%{!~6[S4]!s3+2!#`s5!u0/[!sL%S4^!#V=$!sO/4^!#@$$!s4+!w$02!#I>46O1!}l45Q4V!tc%_!{P~!{P13tO1S4!$P3]!#A243~!{63!#\$,!{<,!#A8'B!sU3!#F$$pO!#5J-!#Z6:2~!#9G>!vg$!xD-!#@J+!sl/IO2Q38!}F546Q3l!tT1!#q4%!#4P3!#vo26!~b6!#Z'1n!z,0!#b`1Y!#P1-!v7,zO3S4a!sw'2Q4O!tm4Q!#HE1!#f0+|O1S4bO1S4cO1S4dO2!ug33lQ!#EU&!u-,2x!ti1I!|56I!#\G$3T!vF0!s3$!#U]-!#D4-!#3b'!#C#&2p!#`y'!u:-!tK'44!ye-MO3S4eO3S4f!|l/!#zl-!#4L20!~?94\Q39!~S<5!#M1$1O2!#7V-!#M0'!#b74!#35-5Q!#3b'2S4gQ3g!tJ3g!#>95L!#Nz-!s:+!#TU,!sb+2q!#3v+g!wA+!s$1!v:'!v42IQ4?!sw,}!w%'!yo+M!#kb,!si4!sU+!yU+!#ss'!#9X'[!sp-X!t_@9!s/&2v!s/'!zt$4c!z\,hQ4f!sf;!y&+!{S+4dO1S4hO2S4iO3!sM94bO2S4j!sE+!up+!uA+4!#ZZ&3P!#v6%!tP0!s{%x!ve&!#nu7!$3v04h!#6--!t3'i!s/'j!t<'gQ44!t8+!}9<!#GS1!s%z^!#8;7!s$O!}#19!u;1n!#ao%!s:-4AQ3bO!#pY1]O2!{R$!wI-!#nr-!s$3!y26!}^/!#|I&4e!s/'!w'+!#`4&4G!#Uv1!#bO>!{l,!{c'!#:w'!#X:+!$&t'R!u@2!uD/!#6%1!s0/g00;]Q2YO1O!$+7$<i!s4$g00_ES4k!t<$!s+,g00=IS4lQ10f8O2f4Q!s2%<O2O4f2!sQ'!s:$:O2f6g00JkS4mQ10O1O4O4f1!sv/!sQ&9O2f5!s2&=!sq$3!sF0;O2f7Q!sl-O4g00=g!s6$g00_cS4ng00>iS4o!s;'?TS4pg00@3S4qQ4qg00@SS4rg00`iS4sQ!sQ&Q4pQ!sG$Q!sB$>ES4t!sB:A3S4u!u}%CGS4vQ1!$[w$S4wg00L0S4xg00BAS4y!w[$\O2S4z!t{$DQS4{O7Q!t&9Q!s}$Q4zg00KIS4|Q!t'&_O2S4}O4Q4{O7O7g00`GS4~Q4qO1Q4n!sr9n!u5:aMS50!sY9!td@}g00CjS51Q4w!tY'6S52Q!tW+!se>g00b1S53!sp$!v5$1TO2S54!uY']O2S55O3Q51Q!sM$g00A^S56!tJ%!s[&3uO2O3Q4zO3!tQ'8Q!v#Cs!ucVwQ4x!tB&4DO2S57!t>&!s^A57Q!w|,dO2S58!w|+Q!wwXQ!wrW58Q!wm39!wmLTS5:!zE%Q!wW0Q!wR%58!v6'`!wR$57!wR~!wR31!$,t%2S5;!wWI;!wW$}!wLd!{MI!vH'3!x{'!xx%!$H6&O3!vq8!{E,q!sJ%;!vq~!vq33:O2S5<!vlI<!vl~!vl=!zM$!#31+D!vlJ18!sJ%<!z_~!z_45!z_+=!vqI=Q4|Q!#3,e!~?I!vk'<!~:A3t!vY%=!vY~!vY46O2S5>!vTI>!vT~!vT=;!vTA17!vT%>!vT8!uFB51Q!yI+O8!s$9g00E1!sm,rO2g00ESf0f2!$[;$F_S5?g00G?S5@O2Q13Q!s6%_f0f2O2Q5@O3dg00HK!u#$ff1O3O4i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x2!s4$6i274__x!%/|$7i284__x4!s4$8i294__x5!s4$9i2:4__x6!s4$:i2;4__x7!s4$;i2<4__x8!s4$<i2=4__x9!s4$=i2>5__x10!s5$>i2?!s5$!t\%?i2@!s5$!t]%@i2A!s5$!t^%A!uk$!s%G!$\S&:O2S5AQ1mf:!$]>%S5BQ24g00c7S5C!$_}$S5D!$cN+8!$_u%!$cK%f>O2f<O!$c9,oQ!sx+d!sx%EQ1gQ!ss,F!$iQ'f>!#AP%G!$iA'f?O2S5H!sy/S5I!u$,6!$^U$!$vi'!ti-Q1@f>!$k93!tv'!s~$Jf8!ty-5B!se,23Q1@Q5J!uB3!tD%!$vu$f9!$_s&!u:+!u0%5Hf;!s~/EQ5I!sG%f<f=!s>'!s+h125!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$Af0f8f?f7fFf>fMfafTfLf[fEfSfZf6f=f5fDf4fKf3fRf2fYf1f`OIi2B7__arith!|=$Bi2C2H0!s2$Ci2D2H5!s2$Di2E3H1!s?%Ei2F3H1!s@%Fi2G3H2!s@%Gi2H3H2!s@%Hi2I2r4!s2$Ii2J2q!s2%Ji2K3H28!s3$Ki2L3H27!s3$Li2M3H26!s3$M!sk'N3H2!s`%Ni2O2r3!s2$Oi2P2q!s2%Pi2Q3H2!s3%Qi2R3H22!s3$Ri2S3H21!s3$S!tr'T3H19!s3$Ti2U2r!sR%Ui2V2q!s2%Vi2W3H1!tr%Wi2X3H1!tr%Xi2Y3H1!tr%Y!s+$Fi2Z3H1!tr%Zi2[2r!t?%[i2\2q!s2%\i2]3H1!tr%]i2^3H1!t:%^i2_3H1!sM%_!s+$Ei2`2H!tq%`i2a2r!v~%ai2b2q!s2%bi2c2H!tp%ci2d2H!to%di2e2H!tn%e!s+$Di2f2H!tm%fi2g1r!s1$gi2h1q!s1$hi2i2H!tj%ii2j2H!ti%ji2k2H!th%k!s+$Ci2l1H!s1$lQ1Qg00cTS5KQ1PO1O6Q1GQ5Kf0!s2%LQ5KQ1KO1O6O8!%E8&LO2g00diQ1L!sL%3!%Dw'!%Fj,!%IT%!#Eb'2O2Q1BQ12!t7%1O3eg00f`!s\$B!sV&O1!t&$h[!s6&g00il!s?$2O6i2m1ypB012mo").
Qed.

Lemma rw_cells_congr segs m A cs cs' :
  cells_bytes cs = cells_bytes cs' -> cells_size cs = cells_size cs' -> cells_wf cs' ->
  rw_cells segs m A cs -> rw_cells segs m A cs'.
Proof. intros EB ES WF [[_ B] W]. split; [split; [exact WF| rewrite <- EB; exact B] | rewrite <- ES; exact W]. Qed.

Lemma le1_neg1 : le1 (Z_to_bv 64 (-1)) = [b8 255].
Proof. cbn. f_equal. apply bv_eq. vm_compute. reflexivity. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)


(* [comment removed for export] *)
End CANSEC2.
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

Section CANSEC3. Context {rc : runConstT}.
Definition frozen (P : Prop) : Prop := P.

(* [comment removed for export] *)
(* [comment removed for export] *)
End CANSEC3.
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

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Section CANSEC4. Context {rc : runConstT}.
Lemma wr_at_sub : forall segs m A n A' n',
  wr_at segs m A n -> A <= A' -> A' + n' <= A + n -> wr_at segs m A' n'.
Proof.
  intros segs m A n A' n' (H0 & H1 & H) LA LB. split; [lia|]. split; [lia|].
  intros i Hi. replace (A' + i) with (A + (A' - A + i)) by lia. apply H. lia.
Qed.

Lemma rw_cells_prefix : forall segs m A cs1 cs2,
  rw_cells segs m A (cs1 ++ cs2) -> rw_cells segs m A cs1.
Proof.
  intros segs m A cs1 cs2 [[WF B] W].
  apply cells_wf_app in WF. destruct WF as [WF1 WF2].
  rewrite cells_bytes_app in B. apply bytes_at_app in B. destruct B as [B1 _].
  split; [split; [exact WF1 | exact B1] |].
  rewrite cells_size_app in W. eapply wr_at_sub; [exact W | lia | lia].
Qed.

Lemma bytes_at_at : forall segs m a a' bs, bytes_at segs m a bs -> a = a' -> bytes_at segs m a' bs.
Proof. intros; subst; assumption. Qed.

Lemma rw_cells_of_bytes : forall segs m A cs,
  cells_wf cs -> bytes_at segs m A (cells_bytes cs) -> wr_at segs m A (Z.of_nat (cells_size cs)) -> rw_cells segs m A cs.
Proof. intros. split; [split|]; assumption. Qed.

(* [comment removed for export] *)
Lemma area_of_slot : forall (a : aptr) k, snd a mod 4096 = 0 -> 0 <= k < 101 ->
  area_of (aadd a (24 + 40 * k)) = a.
Proof.
  intros [ar ao] k Hm Hk. unfold area_of, aadd. cbn [fst snd] in *. f_equal.
  replace (ao + (24 + 40 * k)) with ((24 + 40 * k) + (ao / 4096) * 4096) by (Z.div_mod_to_equations; nia).
  rewrite Z.mod_add, Z.mod_small by lia. Z.div_mod_to_equations; nia.
Qed.

Lemma page_off_mod : forall b o x, b mod 4096 = 0 -> o mod 4096 = 0 -> 0 <= x < 4096 -> (b + o + x) mod 4096 = x.
Proof.
  intros b o x Hb Ho Hx.
  replace (b + o + x) with (x + (b / 4096 + o / 4096) * 4096) by (Z.div_mod_to_equations; nia).
  rewrite Z.mod_add, Z.mod_small by lia. reflexivity.
Qed.

Lemma base16_mod : forall b po, b mod 4096 = 0 -> po mod 16 = 0 -> (b + po) mod 16 = 0.
Proof.
  intros b po Hb Hp. replace (b + po) with ((b / 4096) * 256 * 16 + (po / 16) * 16) by (Z.div_mod_to_equations; lia).
  rewrite <- Z.mul_add_distr_r, Z.mod_mul. reflexivity. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma rd8_known {R} st q v (k : Z -> M R) :
  cell_read (get_shadow st (fst q)) (snd q) = Known v -> rd8 st q k = k v.
Proof. intros H. unfold rd8. rewrite H. reflexivity. Qed.

(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma optr_eqb_refl : forall q : aptr, optr_eqb (Some q) (Some q) = true.
Proof. intros [qa qb]. unfold optr_eqb, aptr_eqb. cbn. rewrite N.eqb_refl, Z.eqb_refl. reflexivity. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)


End CANSEC4.
