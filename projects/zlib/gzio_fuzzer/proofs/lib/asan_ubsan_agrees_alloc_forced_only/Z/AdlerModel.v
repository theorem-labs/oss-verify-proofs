(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/AdlerModel.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZChecksum.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZChkArith.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZChkAdl.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_AdlerModel () := KReplay.lz_vm "##PqI47Corelib7Numbers7BinNums1Z00!sD,4Init9Datatypes4list00I45stdpp9bitvector;definitions2bv00K!t/=N02!sD=8positive!sKI3C56Stdlib6ZArith6BinInt1Z2le!tR>Z01C!u[15Logic3notI!s?72eq00!t;<6of_natC!vV;6length!t_@2!t_86eq_sym!wX=bool!th>3eqbK!scA2!ug83and!s~>7eqb_neq!u'<ind!tc=lor!sC=mulC99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z:AdlerModel4csub!tI=ad!u'=6modulo!sc=pow!u-q7ZChkAdl4bn!yR/!x323nat01!te=div!yT=prod00!u,q9ZChecksum7adl_ra!v5z2bZ!u/{5ABASE!t+{=adler32_model!x$<9land_ones!sI34Znat5Nat2Z9is_nonnegK!#7[@1I4!sk&9micromega:ZM!s1';!t$%!u\$00K!sR56VarMap1!sp9!sD,!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!{A=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x;@CZ!sT$!z-$er_soundK!#:t:1!#8mA1!t:A=!t:0C!y1<4f!#8`>4la!tq/!#>/<!#=M88!#9g$_!#9L<6shiftr!#9O{;mod32_div16!tS<?!tS%_div_pow2!sO<>pow_po!~9'!#@s=!#@<84True!#=T=:pow!t&'!wx59SatDivModCZ_mod!sP&!t[C7div_mo!xS==mod!uL$boun!sMBneg!sM25!tj$8PreOmega1Z;div_0_r_ext!sL>mod!sL4!z=4ones!#8=z3ad!#83<4lxo!ztClK!#=V@1!#EN;3fs!#Ek<3snd!xlCdiv!xl1!#58H5!#>0x;combine_lor!#:A?2!#9{E8!#7vD2!w?<6option!t7H5!~nBl_mul!~n%!z@z;!#Bf%!}T$!#5Xz>!#@d&z_spec".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition csub (x : Z) : Z := if 65520 <? x then x - 65521 else x.

Definition lo16 (a : Z) : Z := a mod 2 ^ 16.
Definition hi16 (a : Z) : Z := (a mod 2 ^ 32) / 2 ^ 16.

Definition eqm (x y : Z) : Prop := x mod ABASE = y mod ABASE.

Definition adler32_z_spec (adler P : Z) (d : list byte) : Z :=
  let s1 := lo16 adler in
  let s2 := hi16 adler in
  if Z.of_nat (length d) =? 1 then
    let a := csub (s1 + bnth d 0) in
    let b := csub (a + s2) in
    Z.lor (b * 2 ^ 16) a
  else if P =? 0 then 1
  else let (a, b) := adl_raw (bZ d) s1 s2 in
       Z.lor ((b mod ABASE) * 2 ^ 16) (a mod ABASE).

Lemma mod32_div16 : forall a, 0 <= a -> (a mod 2 ^ 32) / 2 ^ 16 = (a / 2 ^ 16) mod 2 ^ 16.
Proof.
  intros a Ha.
  replace (2 ^ 32) with (2 ^ 16 * 2 ^ 16) by reflexivity.
  rewrite Z.rem_mul_r by lia.
  rewrite (Z.mul_comm (2 ^ 16)), Z.div_add by lia.
  rewrite Z.mod_div by lia. lia.
Qed.

Lemma adler32_z_spec_model : forall adler P d,
  0 <= adler -> Z.of_nat (length d) <> 1 -> P <> 0 ->
  adler32_z_spec adler P d = adler32_model adler (bZ d).
Proof.
  ltac2:(KReplay.run1z (kr_t_AdlerModel ()) [] "#$fbp%1p%2p%3p%4p'2g0000S10Q10g000NS11g000ng001Qg001oS12Q!s%$g002TS13O1O1O1S14!s,%5O1g0039S16g003US17f2O2S18g0043S19g004LS1:!t2%4fS1;g005FS1<Q15f1O2!si$5fS1=Q!t-$3O1Q19Q!sY$f3Q17O3!sI$6DS1>g006`S1?g007@S1@Q1;Q!sp%3O2O1Q!sk'2S1Ag007]S1BQ!uX'8=S1C!t#$?Q1@f1f0O2Q1BO3!t>,2f!tO$S1DpB1000!s@,1f0!ti%!se'2f1!se&!sQ%S1EQ1D!sF,3f2!sF0g008X!tC%f0n20010!s#$12!s-%0i201ypB0120i211x!s1$1S1F!u7%Q1EpB1120!s+$1S1Gf0!uu,4O2O1S1H!ux'f2O3i221HpB2122O4!tg'BQ1AO3g0099S1I!s9'?!u\%!s/$0f0g009US1Jg00:2S1Kg00:OS1Lg00;mS1MQ1LQ1Mg00<JS1Nf7g00<jS1O!tL$2!wI%1S1P!s6'4O1S1QO1S1RO2S1SO2S1Tg00=Gf5g00>bO2!u6%Ug00?AS1VQ1Nf7Q1OQ!sk,!sf$WO1S1XO2S1YO2Q!sp%Z!xi%SO2Q1UO2!u;%Q1@f6Q17O2S1[!v4'g00?^S1\!vp'0g00@>S1]g00A^S1^f5O1Q1TQ1ZO3Q1JQ1KQ1N!v-$C7S1_O2S1`!t8&Nf1Q!s8%aO2S1bi231pi241ai251b!xP$123!xP%124125S1cn!xe'20001!s4-101g00DUS1df7Q!tX%O2S1eO3!xw$5Q1>!yp&5!uM&f!x%$FQ1Gf0!ub$f2O3!x^6fO3Q!xY<!v9'Q!v4-Q1]Q1^f6O1Q1Nf8!ug&V!s3&!w?,gO3Q!u`9!u]1Q1df8!sx&O2!uG'g00F;S1hf7Q1Rg00F^S1i!{5&5O2S1jO1Q16Q17!{M$jO1O2g00GCS1kg00GcS1lO1Q11Q1l!xI$HOS1mQ10!s3%mS1n!s3'IKS1og00IoS1p!s;'JZS1qg00K9S1rQ1rg00KYS1sg00L9S1t!y5%LdS1u!v2$!w:$vg00MGS1wQ!s<&RO2O4g00MnS1xO7g00NNQ!t3&Q1sO2S1yg00O0f0f2g00ObQ1?g00P<S1zO2!wm%g00P\f0!#38$zO3dg00QH!tD%f1O3O4S1{i264__ff!xP$6i278__varmap!s8$7i285__wit!s5$8!vY'!}$$|f0i297__arith!sG$9S1}i2:4cstr!s7$:O3Q!#7O&QgS1~f7Q1=g00RES20Q!s%M!#8u&!s$3S2!s30!uc$TO3g00RjS23!ue$Ng00SHS24f8!u1%25!z=&0!#7/%0!zH&9!zH-26O3i2;1z!yp$;Q!ss&V!zz&S27!sf+!~-$!sy%26!zI&;!|j$0Q1gQ1NQ27!sE$g00Shf8f5O2O4Q!zm$UM!td$Q!ze+6O2S28!ze/28!ze&V6S29Q1P!u<&:g00V^S2;!sN$PO2S2<Q1|Q!s7&!ts$=!#8w$!#9E%2>!s|'!sT$?g00W:S2@g00WVS2A!t&%f1!u:$000i2<2Ha!uF$<S2BQ2?Q2@!si'!t-$C!t-+!sI$Dg00X:S2Ef;Q1Sf8O3Q2C!sW'Nf<!s\$O2!#:\'XkS2F!s=&!#;^'Q1SQ17O3S2GO1S2H!wk&=Q1MQ1K!sD$Vf=!sq&Q1N!s2+!#;],YLS2I!s?&Q2=Q1!tT->!u2&JO2Q2;Q2J!td3Z3S2K!sM&!vl$!t^$2S2LQ1C!s7'Nf?!sn&MO2Q16Q2M!sL$!sn/ZS2!sM'Q2G!uT'Vf@!ug&7!u$-[@S2O!s@'!sS,NfA!s9$fA!sR'Q1V!s:&!sG&B!s3,}i2=1!}1%=i2>1q!s1$>i2?2H4!s2$?i2@2H!#7y$@i2A2H2!s2$Ai2B2H0!s2$B!#8?$i2C6__sat!sH%Ci2D!s6%!sd%Di2E!s6%!t$%E!~P%S2PO3O6Q1~!{G%[fQ1RO1O2Q1hQ25Q1RQ!sH'!uX%~Q25Q!}p%gO3!|v'!}C$!v}$Q!|v-!#9F3!|7$Nf:!sR&R!~#&:!~#,!#9F;S2SQ!#=M0\DS2T!s|+`Q1N!tl$4f:!}$$!ts&_O2O3g00]`S2Ug00^>S2Vf!#7]$f1O2S2W!t=7!~v+!uW%26!uM,!tW1Q!tR-NQ2R!t@$Q1`O3Q!t$F!sn&O2S2Xg00^^S2Y!t%'Ng00_>S2Z!va07O1Q2QQ26O3S2[O3!t>&!sS$[S2!tg'!sA+O4Q2X!u08f0!tpA3Q2[!sb$!sY+!xD3f0!ws:Q2UQ2V!v/$!sT&f0!ty+R!t~$Q!uN'!s@+O2O3f!vt+If1Q1_!#6g+<O2S2]!#6g/]!zf$!#6b%XO2S2^Q2<!sG'X!~l&7!ys$S2_!#6Z0`!#5u%!#6E%X!#6E+!#6?&a!#6?0!sk$b!#6?0cQ2:Q2>Q2BQ2DQ2EfCQ1Sf@!#6F1D!#4`2`8S2d!s@&!s}$e!~r&!sX$2eO2!sf-!|0$F!sO&f!sq0!#3h%2EfEQ1YfBO3Q2b!sl'fO2S2g!sI'FQ!sb&Q!#7H&Q1NfG!s}&h!#7S-Q2h!}V&i!wp&!s6%!#7X+Q2I!s;'!#7T1Q1NfH!s{&j!sl&k!#7_%k!u20Q2KQ!sI&Q!#7P0Q1NfI!sj&l!sj&m!#7[%m!#7[/Q2NQ!sI&!#7W-Q1NfJ!sg&n!vx&!#7b'Q2OQ!s<'!#7^,Q1NfK!sZ&o!tC&pQ2o!#7m,Q!s?+q!sZ,L!sZ&r!sA&s!z{$FfM!#5%%!#;k'Y!#;k%tO1S2u!#;k%N!w>'YQ1VfN!sZ$!w:$!s2&S2v!w<0!s=&Q2_!#;i/O!sS&w!w0&w!so&!w0+!sH&!w%$Y!#;d%x!w:'YQ1NfP!si&y!w/&y!w/3!sH&Q2t!#;_+Q!u[&!v{/!s;'!sN,NfR!t'&zfR!#;]-!s='{!sM&S!s6&|!vb&T!zo1fU!#?9/U!ye&Q1N!s2+!vI/U!z^7fV!wn&}!vI&}!zS3!sH&!zR2fW!s^&~!v>&~!v>4W!zF4fX!z;6!s;'!#>r-Y!s9$fY!v;/!s:%!sG&Z!s3,kQ!#Lb-Q!#L]%Q!#LX%Q1o!#KA+qQ1r!s%$sQ1t!sc$vg00`iS30!#L&&=Q20Q!#[%&Q!#Hl/31O2S32O4Q1xO7Q1yQ1{!#K?$!#K3$!#K&%!#6a$!sS%3f!#?x$9S34i2F2r1!s5$Fi2G2q!s2%Gi2H3H15!s3$Hi2I3H1!#?w$Ii2J3H1!#@<$Ji2K3H1!#@Y$Ki2L3H1!sg%Li2M2r!t6%Mi2N2q!s2%Ni2O3H1!s3%Oi2P2H9!s2$Pi2Q2H8!s2$Qi2R2H!u1%Ri2S2H!uC%S!s+$=!s+$>i2T2H!to%T!s+$?!s+$@!s+$!#BK%!s+$D!s+$Ei2U!#B7$!sZ%Ui2V!s6%!t&%Vi2W!s6%!tF%Wi2X!s6%!tb%Xi2Y!s6%!t~%Y!s+$:!#:Z&_O2S35eO3!{,-a!~%&a!#;~%S36!#;w4=O2S37!#;w-37!#;w$^Q2`Q2aQ!#:]4DQ1SfA!#:]1E!|12d!s;&YO2S3!#Uq&!sS$38O!#:X,2i!#:F4FQ1YfC!#:F/h!t$,Ef:!#>b%6Q17f:!t#+!u|%9!tb,<!up&!t-1F!#9H+!#;'&2l!#:y0l!#3<&2m!#:n1l!#366!#8y&S3:!w:%3:!#372!#9D+!#38,2p!#3-%p!#:O4o!#3/3Q!#95%!#:E2r!#313Q1N!#9Q%S3;!th&<Q3;!#:E-!s?&!sW&2v!s4+2F!#8V'!#9w&P!#9w/P!#9w&2y!#6J0P!#9m7!#88$S3=!v9&=!#9m3!#8Z&!#9b,2z!v8&z!#6@3R!#9X4S!#9X6S!#9X4T!tY&>fT!#6C-!s=%!sJ&U!sJ&?!v&&I!z&&!#=9'_!#=9$3@O1S3A!v@&J!v@'_Q1VfJ!z6&Q!#?I$_!#9k2!s:%Q35!vG0K!{#&B!vG&B!z|0Q2K!sH&!vA$!tT$2S3C!vR'_Q!#?N$!si$D!v\%3D!v\4!sH%Q3@!v\,M!uX&!v\0M!sN3NfN!t'&EfN!v\/!s=%!sJ&O!s3+2Ff]!|t1f^!#=0/^!|r'1N!s2+!vC/^!|x7f_!{5&F!vC&F!|w3!sH&!#=02!#ed$S3G!v8&G!v84`!}#4fa!|~6!s;'!#=0-b!s9$fb!v5/b!|m-fc!s3,!uB&f!x+$HQ2;f!#4g&IQ33fU!sE&9O2S3JQ2;!#5C%S3KQ34i2Z3H22pB012Zi2[3H21!s3$[!#mG$!#mE/!s/&i2\2r!#:%$\i2]2q!s2%]i2^3H2!#;P$^i2_3H1!#9Q$_i2`3H1!#9n$`i2a3H1!#:3$ai2b3H1!#:P$b!s+$F!s+$G!s+$!#mZ$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$!#<P/!s+$!#<JG!s+$U!s+$V!s+$W!s+$X!s+$Yi2c7__sat!#>5%c!s+$:Q!#;v$36Q1I!zo$VQ1Nf!#Ub$S3L!#Q8%!#R-'Jf!x8$4!sF&MO2!#Qu'f!#QP$S3N!s[%3M!#i3';g00aPQ3NQ3L!#<c+>O2S3OO1S3PQ!#<f+OO1O2S3Q!#<i>EQ1SfBO3S3R!#<l/!{m1S3SQ2d!#O2&S3TQ2g!#P:/!#;G%!#;`0S3UQ2Ef9!#C,%VQ3J!sX&!s7%W!t=,;!s9$!se3XQ2E!sA&S3Y!{/&;O2S3ZQ!sd/=!sI&[!sg3\Q2EfIQ1YfFO3S3]!#>>,n!uR,^Q2F!sj&!#7=+31!#7=%_O1S3`!#3x%>!#3x%31Q1Vf>!u+&Q1N!s2&S3a!#3{0!s=%Q3!#A~-Nf?!sS&b!#3{%b!uu0Q2K!sH&!sC$1!#7@%c!#4-%31Q1Nf@!si&d!#4-%d!#4-3!sH%Q3_!#4-+A!s[&e!#411A!sQ3NfB!sQ&ffB!#44-!s=%!sJ&C!s3+2FQ3!#dv$S3g!#A=,z!#A=0z!y<&Q1N!s3,!t,'S3hQ2I!s>'S3i!#AK3|!s@&j!v8&!z31S3kQ2K!sL,l!#U723!#fR%3!#U,%3!#U,0S3nQ2!sL-o!#Ab/3!#ex%!vW,S3pQ2O!s?'S3q!#Ah2V!#>8%!#B-%3r!s`,s!sy$!#Tl%3t!sZ,W!sZ&u!sA&v!v|%fX!s>&w!#A{+Y!#A{/Y!#A{&!#O?$Y!vx1xQ2I!s=&S3y!#B02Z!s?&z!vv&z!#B0/S3{Q2K!sK+|Q!#Tr1[!s?&}!vt&}!vt2~Q2!sK+40!#BF/\!#BF2S41Q2O!s>&S4!#BL0]!s<$f]!sS,3Q1V!s=&S44!sM&^!s6&5!vY&Q!{C&!}z'R!}z0R!}z-!s2'!}w/R!}w8S!|+%46!vP%46!}w4!sH%Q!}l2T!s^&7!vJ%47!}l4T!}l5U!|u&!}i0U!}i5V!s9$fV!}f/!s:%S48!sJ&W!s6&9!v;&!#7x%4:!#B4+g!#B4/g!}i,!s2+!wG,;Q2I!s=&S4<!#B:2!#`_%4!#Hx%4=!}f14>Q2K!sK+?!#B@2i!s?&@!vJ&@!yn14AQ2!sK,B!#BF/j!}b44CQ2O!s>&S4D!#BL/!#aX$fk!sS,EQ1V!s=&S4!$/,$Nf!#aK%4G!s6$CQ!#BK&!wc%!#Be&MO2S4!s@$M!$+n&!s%AW!#zN4!#XY%4IO2O2f]Q!#C>&!t81P!vt$fP!s=2QO2S4!sW$QQ!sh&!#;;%fR!sX%!zY&1!#Zu3g00c2Q10f!y9$KQ!$$V+cPS4L!#[%8!#[@=g00d!}L%3O2S4MQ30Q!#Zy'g00dWS4NQ1rO1Q!t+VQ1vQ1wQ4M!sw&S4OQ!su&g00e9!s`84O!szA!ts%!#]=$!v\$!t&%O7O8O8!#\|:i2d4__x!#G`$d!|h$;f0!w+&!w@$!vo$P!wk$8Q2;f2!wa&!z/%!s++12df0fUf1!$/w'9i2e3H29!t%$ei2f3H28!s3$f!#Hp>g3H27!sM$gi2h3H26!s3$h!sZ?i2r!tB%ii2j2q!s2%ji2k3H2!#\R$ki2l3H2!#^w$li2m3H2!sM%m!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$!#Ih~!#Iho!s+$ci2n!#In%!#aJ$n!s+$:!#5I+3N!#</%N!xM&eQ3PQ!#HO=3RQ3SQ3TQ3UQ3VQ3XQ3YQ3\Q3]Q!#El$<!#84%!#:Z&=!#:Z/!#F2$O2Q3[!#:S0!#FK%!#:S-3!#`L%3a!s[&!#:I+!#Ez&!#:I,3b!#=c%b!#:?3?!#:?4@!#:?6!#EU3N!#E=%!$$3,3eQ10Q3f!s+$gQ3hQ3iQ3kQ3lQ3nQ3oQ3pQ3qQ3sQ!#AZ$!#AE$3wQ3xQ3yQ3{Q3|Q3~Q40Q41Q42Q43Q!#>F$!#><'R!v`2S!v`0S!v`'46!v`1S!v`547!#:e%7!v`4T!v`51N!#=9%S4Q!#:_%Q!vj4!#=[248!vc2V!sG39fW!#=u-!#=e$!v}&X!s3+4:Q4;Q4<Q4>Q4?Q4AQ4BQ4CQ4DQ4EQ!#:p$!#:f'!#4P$L!#8j$L!sj%4Hf]!s?&!{:%fO!t'&CQ3ZQ2;!#NU%Q4J!#9T'!#=|$!yd'!#9T4Q!#9H+!#8=:!#7h+Q4O!#6n<!#6f+!tH%0O2Q4P!#6D36O!~A%!#6;%!#64B!#6,$!#5~B!sx$i!s+$j!s+$k!s+$l!s+$!#5]~!#5]~!#5]O!s+$!#5R'!#3c$LO2eO4!|f$LQ1!$9{$e]!s3$R!#5ZM2Ef9!#a^%JQ!#k?-;!#cA/!|-'EfHQ1YfE!#lG/l!|o,E!#kw%!y=&<O2!s{0>!s{8F!#jx+!#Q}'o!#G9+2qO2Q2p!#l41!#j{&!#F~,2s!#35$2s!#Ft/Q2K!#k$+!#Fo,3<!#6p%<!#3+2!#jx'!#l%/v!#Fa2Q2O!s<+!#Q?-2w!s:&w!#3?,!s<+!sJ&y!s4+2F!#j]'u!#MG11YQ2{O2Q2z!#M921!#km22|!us&|!#PY/!#M/$1!#kc23>!ur&>!#L}51!#kc2U!#PC2!#L}$!sN13r!#Lv2!s[%0Q3u!u]&!#is%!#k9'L!#k9/!#iN$O2Q3D!ud1!#ig&!#k20!#iU$S4!#H1$Q4R!yr0Q2K!#iw'!#k#,3E!un&E!un4!#i{%!#ju-!#j%&!un0O!sN3NfP!s9$fP!uu/!s:%!sG&Q!s3+!x[%!u|0R!u|0!u='Q!$&,$!#n73R!v'8S!v'&S!v'&S!v'4S!v'5!#p]$!s^$T!v5%4T!x}7!v53U!v57U!v55V!v5%!y+3!v5,W!s3+!#<,O3HQ3IQ1|!#Nf$3K!#<A+!#q-$f!#q,$Q1|!#;p'D!s?%E!s?&}!#:>~!#:>~!#:>~!#:>hO3O6i2o3Hm!u;%oi2p3Hm!uN%p!y3'b!$>74Q!$@_&!w0$4S4U!$>G:Q!sA+O2O3!x4%5!s+$4!wl-12301012112;12;!tN$3!$Bc%7O!$Bc$!}N'NQ26!sw%3g00fF!$Av1!$Fu%4f9!$D_+f0!s<$f9!s4%1O!#Af$Ai2q2H!#Kt$q!ud'cQ1eO3eQ1[f0!sN&2Q1@Q!$_j+!sv%!s@':!#Tx$gjf5f4f3O3Q1df5Q1^f!sQ$O3ei2r2HP!uj$ri2s2Hl!s2$s!s+$<i2t1d!s1$ti2u1!sN%ui2v5adler!s5$vo").
Qed.

Lemma Forall_firstn : forall {A} (Q : A -> Prop) n (l : list A), Forall Q l -> Forall Q (firstn n l).
Proof.
  intros A Q n l H. revert n. induction H; intros [|n]; cbn; constructor; auto.
Qed.

Lemma Forall_skipn : forall {A} (Q : A -> Prop) n (l : list A), Forall Q l -> Forall Q (skipn n l).
Proof.
  intros A Q n l H. revert n. induction H; intros [|n]; cbn; try constructor; auto.
Qed.

Lemma adl_raw_cons : forall b l u v, adl_raw (b :: l) u v = adl_raw l (u + b) (v + (u + b)).
Proof. reflexivity. Qed.

Lemma adl_raw_bound : forall l u v,
  Forall (fun b => 0 <= b < 256) l -> 0 <= u -> 0 <= v ->
  u <= fst (adl_raw l u v) <= u + 255 * Z.of_nat (length l)
  /\ v <= snd (adl_raw l u v) <= v + Z.of_nat (length l) * (u + 255 * Z.of_nat (length l)).
Proof.
  intros l. induction l as [|b l IH]; intros u v Hl Hu Hv.
  - cbn. lia.
  - inversion Hl as [|b' l' Hb Hl']; subst. rewrite adl_raw_cons.
    destruct (IH (u + b) (v + (u + b)) Hl' ltac:(lia) ltac:(lia)) as [H1 H2].
    cbn [length]. rewrite Nat2Z.inj_succ.
    set (n := Z.of_nat (length l)) in *.
    assert (Hn : 0 <= n) by lia.
    assert (Hm : n * (u + b + 255 * n) <= n * (u + 255 * (n + 1))) by (apply Z.mul_le_mono_nonneg_l; lia).
    assert (Hm2 : n * (u + 255 * (n + 1)) + (u + 255 * (n + 1)) = (n + 1) * (u + 255 * (n + 1))) by ring.
    split; [lia|]. split; [lia|].
    assert (0 <= n * (u + 255 * (n + 1))) by (apply Z.mul_nonneg_nonneg; lia). nia.
Qed.

Lemma adl_raw_congr : forall l u v u' v',
  u mod ABASE = u' mod ABASE -> v mod ABASE = v' mod ABASE ->
  fst (adl_raw l u v) mod ABASE = fst (adl_raw l u' v') mod ABASE
  /\ snd (adl_raw l u v) mod ABASE = snd (adl_raw l u' v') mod ABASE.
Proof.
  intros l. induction l as [|b l IH]; intros u v u' v' Hu Hv; cbn [adl_raw fst snd].
  - auto.
  - apply IH.
    + rewrite (Zplus_mod u b), (Zplus_mod u' b), Hu. reflexivity.
    + rewrite (Zplus_mod v (u + b)), (Zplus_mod v' (u' + b)), Hv, (Zplus_mod u b), (Zplus_mod u' b), Hu.
      reflexivity.
Qed.

Lemma adl_raw_app' : forall xs ys u v,
  adl_raw (xs ++ ys) u v = adl_raw ys (fst (adl_raw xs u v)) (snd (adl_raw xs u v)).
Proof. apply adl_raw_app. Qed.

Definition magq (x : Z) : Z := x * 4223091239536077 / 2 ^ 64.
Definition magT (x : Z) : Z := (magq x + (x - magq x) mod 2 ^ 64 / 2 ^ 1) / 2 ^ 15.
Definition magred (x : Z) : Z := x - ((magT x * 2 ^ 12 - magT x) * 2 ^ 4 + magT x).

Lemma csub_mod : forall x, 0 <= x < 2 * ABASE -> csub x = x mod ABASE.
Proof.
  intros x Hx. unfold csub. rewrite <- (condsub x Hx).
  destruct (Z.ltb_spec 65520 x); destruct (Z.leb_spec x 65520); unfold ABASE; lia.
Qed.

Definition adler_canon (a : Z) : Prop := 0 <= a < 2 ^ 32 /\ lo16 a < ABASE /\ hi16 a < ABASE.

Lemma adler_canon_1 : adler_canon 1.
Proof. unfold adler_canon, lo16, hi16, ABASE. cbn. lia. Qed.

Lemma adler32_model_canon : forall a bs, adler_canon (adler32_model a bs).
Proof.
  intros a bs. unfold adler32_model.
  pose proof (adl_canon bs (Z.land a 65535 mod ABASE) (Z.land (Z.shiftr a 16) 65535 mod ABASE)
                (Z.mod_pos_bound (Z.land a 65535) ABASE ltac:(unfold ABASE; lia))
                (Z.mod_pos_bound (Z.land (Z.shiftr a 16) 65535) ABASE ltac:(unfold ABASE; lia))) as Hc.
  destruct (adl bs (Z.land a 65535 mod ABASE) (Z.land (Z.shiftr a 16) 65535 mod ABASE)) as [u v].
  cbn [fst snd] in Hc. unfold ABASE in Hc.
  assert (E : Z.lxor (Z.shiftl v 16) u = v * 2 ^ 16 + u).
  { rewrite <- Z.add_nocarry_lxor.
    - rewrite Z.shiftl_mul_pow2 by lia. reflexivity.
    - rewrite Z.land_comm. apply land_shiftl_disj; [change (2 ^ 16) with 65536; lia | lia | lia]. }
  rewrite E. unfold adler_canon, lo16, hi16, ABASE.
  split; [lia|]. split.
  - replace (v * 2 ^ 16 + u) with (u + v * 2 ^ 16) by lia. rewrite Z.mod_add by lia.
    rewrite Z.mod_small by lia. lia.
  - rewrite (Z.mod_small (v * 2 ^ 16 + u)) by lia.
    replace (v * 2 ^ 16 + u) with (u + v * 2 ^ 16) by lia. rewrite Z.div_add by lia.
    rewrite Z.div_small by lia. lia.
Qed.
