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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZChecksum.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZChkArith.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZChkAdl.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_AdlerModel () := KReplay.lz_vm "##P:I47Corelib7Numbers7BinNums1Z00!sD,4Init9Datatypes4list00I45stdpp9bitvector;definitions2bv00K!t/=N02!sD=8positive!sKI3C56Stdlib6ZArith6BinInt1Z2le!tR>Z01C!u[15Logic3notI!s?72eq00!t;<6of_natC!vV;6length!t_@2!t_86eq_sym!wX=bool!th>3eqbK!scA2!ug83and!s~>7eqb_neq!u'<ind!tc=lor!sC=mulC99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1Z:AdlerModel4csub!tD=ad!t~=6modulo!sc=pow!u%l7ZChkAdl4bn!yH/!x%23nat01!t`=div!yJ=prod00!u$l9ZChecksum7adl_ra!v'u2bZ!t}v5ABASE!t#v=adler32_model!wl<9land_ones!sI34Znat5Nat2Z9is_nonnegK!#7=@1I4!sk&9micromega:ZM!s1';!t$%!uW$00K!sR56VarMap1!sp9!sD,!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!{,=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x;@CZ!sT$!z-$er_soundK!#:V:1!#8OA1!t:A=!t:0C!y1<4f!#8B>4la!tq/!#=i<!#=/88!#9I$_!#9-<6shiftr!#91v;mod32_div16!tN<?!tN%_div_pow2!sO<>pow_po!~4'!#@P=!#?q84True!#=1=:pow!t&'!ws59SatDivModCZ_mod!sP&!t[C7div_mo!xN==mod!uL$boun!sMBneg!sM25!tj$8PreOmega1Z;div_0_r_ext!sL>mod!sL4!z84ones!#83u3ad!#8%<4lxo!zjClK!#=8@1!#D~;3fs!#EC<3snd!xgCdiv!xg1!#5-H5!#=os;combine_lor!#:2?2!#9lE8!#7gD2!w:<6option!t7H5!~dBl_mul!~d%!z6u;!#BC%!}E$!#5Du>!#@K&z_spec".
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
  ltac2:(KReplay.run1z (kr_t_AdlerModel ()) [] "#$gvp%1p%2p%3p%4p'2g0000S10Q10g000NS11g000ng001Qg001oS12Q!s%$g002TS13O1O1O1S14!s,%5O1g0039S16g003US17f2O2S18g0043S19g004LS1:!t2%4fS1;g005FS1<Q15f1O2!si$5fS1=Q!t-$3O1Q19Q!sY$f3Q17O3!sI$6DS1>g006`S1?g007@S1@Q1;Q!sp%3O2O1Q!sk'2S1Ag007]S1BQ!uX'8=S1C!t#$?Q1@f1f0O2Q1BO3!t>,2f!tO$S1DpB1000!s@,1f0!ti%!se'2f1!se&!sQ%S1EQ1D!sF,3f2!sF0g008X!tC%f0n20010!s#$12!s-%0i201ypB0120i211x!s1$1S1F!u7%Q1EpB1120!s+$1S1Gf0!uu,4O2O1S1H!ux'f2O3i221HpB2122O4!tg'BQ1AO3g0099S1I!s9'?!u\%!s/$0f0g009US1Jg00:2S1Kg00:OS1Lg00;hS1MQ1LQ1Mg00<ES1Nf7g00<eS1O!tL$2!wI%1S1P!s6'4O1S1QO1S1RO2S1SO2S1Tg00=Bf5g00>XO2!u6%Ug00?7S1VQ1Nf7Q1OQ!sk,!sf$WO1S1XO2S1YO2Q!sp%Z!xi%SO2Q1UO2!u;%Q1@f6Q17O2S1[!v4'g00?TS1\!vp'0g00@4S1]g00AOS1^f5O1Q1TQ1ZO3Q1JQ1KQ1N!v-$BcS1_O2S1`!t8&Nf1Q!s8%aO2S1bi231pi241ai251b!xP$123!xP%124125S1cn!xe'20001!s4-101g00D<S1df7Q!tX%O2S1eO3!xw$5Q1>!yp&5!uM&f!x%$FQ1Gf0!ub$f2O3!x^6fO3Q!xY<!v9'Q!v4-Q1]Q1^f6O1Q1Nf8!ug&V!s3&!w?,gO3Q!u`9!u]1Q1df8!sx&O2!uG'g00E]S1hf7Q1Rg00F@S1i!{5&5O2S1jO1Q16Q17!{M$jO1O2g00FeS1kg00GES1lO1Q11Q1l!xI$H1S1mQ10!s3%OS1n!s3+mS1og00IQS1p!s;'J<S1qg00J[S1rQ1rg00K;S1sg00K[S1t!y5%LFS1u!v2$!w:$vg00LiS1wQ!s<&RO2O4g00MPS1xO7g00N0Q!t3&Q1sO2S1yg00NRf0f2g00ODQ1?g00O^S1zO2!wm%g00P>f0!#38$zO3dg00Pj!tD%f1O3O4S1{i264__ff!xP$6i278__varmap!s8$7i285__wit!s5$8!vY'!}$$|f0i297__arith!sG$9S1}i2:4cstr!s7$:O3Q!#7O&QIS1~f7Q1=g00QgS20Q!s%M!#8u&!s$3S2!s30!uc$TO3g00RLS23!ue$Ng00RjS24f8!u1%25!z=&0!#7/%0!zH&9!zH-26O3i2;1z!yp$;Q!ss&V!zz&S27!sf+!~-$!sy%26!zI&;!|j$0Q1gQ1NQ27!sE$g00SJf8f5O2O4Q!zm$Tj!td$Q!ze+6O2S28!ze/28!ze&USS29Q1P!u<&:g00V;S2;!sN$PO2S2<Q1|Q!s7&!ts$=!#8w$!#9E%2>!s|'!sT$?g00VWS2@g00W3S2A!t&%f1!u:$000i2<2Ha!uF$<S2BQ2?Q2@!si'!t-$C!t-+!sI$Dg00WWS2Ef;Q1Sf8O3Q2C!sW'Nf<!s\$O2!#:\'XHS2F!s=&!#;^'Q1SQ17O3S2GO1S2H!wk&=Q1MQ1K!sD$Vf=!sq&Q1N!s2+!#;],XiS2I!s?&Q2=Q1!tT->!u2&JO2Q2;Q2J!td3YPS2K!sM&!vl$!t^$2S2LQ1C!s7'Nf?!sn&MO2Q16Q2M!sL$!sn-Z7S2!sM'Q2G!uT'Vf@!ug&7!u$-Z]S2O!s@'!sS,NfA!s9$fA!sR'Q1V!s:&!sG&B!s3,}i2=1!}1%=i2>1q!s1$>i2?2H4!s2$?i2@2H!#7y$@i2A2H2!s2$Ai2B2H0!s2$B!#8?$i2C6__sat!sH%Ci2D!s6%!sd%Di2E!s6%!t$%E!~P%S2PO3O6Q1~!{G%[CQ1RO1O2Q1hQ25Q1RQ!sH'!uX%~Q25Q!}p%gO3!|v'!}C$!v}$Q!|v-!#9F3!|7$Nf:!sR&R!~#&:!~#,!#9F;S2SQ!#=M0[aS2T!s|+`Q1N!tl$4f:!}$$!ts&_O2O3g00]8S2Ug00]VS2Vf!#7]$f1O2S2W!t=7!~v+!uW%26!uM,!tW1Q!tR-NQ2R!t@$Q1`O3Q!t$F!sn&O2S2Xg00^6S2Y!t%'Ng00^VS2Z!va07O1Q2QQ26O3S2[O3!t>&Ng00_3S2!tg'!sA+O4Q2X!u08f0!tpA3Q2[!sb$!sY+!xD3f0!ws:Q2UQ2V!v/$!sT&f0!ty+R!t~$Q!uN'!s@+O2O3f!vt+If1Q1_!#6g+<O2S2]!#6g/]!zf$!#6b%XO2S2^Q2<!sG'X!~l&7!ys$S2_!#6Z0`!#5u%!#6E%X!#6E+!#6?&a!#6?0!sk$b!#6?0cQ2:Q2>Q2BQ2DQ2EfCQ1Sf@!#6F1D!#4`2_PS2d!s@&!s}$e!~r&!sX$2eO2!sf-!|0$F!sO&f!sq0!#3h%2EfEQ1YfBO3Q2b!sl'fO2S2g!sI'FQ!sb&Q!#7H&Q1NfG!s}&h!#7S-Q2h!t4&!wm$!s3'!#5#'2I!s;'!#7Q1Q1NfH!sx&i!~A&j!#7\%j!u/0Q2KQ!sI&Q!#7M0Q1NfI!sj&k!sj&l!#7X%l!#7X/Q2NQ!sI&!#7T-Q1NfJ!sg&m!sg&n!#7b,Q2OQ!s?&!#7^-Q1NfK!s]&o!s]&pQ2o!#7m,Q!s?+q!sZ,L!sZ&r!sA&s!z{$FfM!#5%%!#;k'Y!#;k%tO1S2u!#;k%N!w>'YQ1VfN!sZ$!w=$!s2&S2v!w?0!s=&Q2_!#;i/O!sS&w!w3&w!so&!w3+!sH&!w+$Y!#;d%x!w='YQ1NfP!si&y!w2&y!w23!sH&Q2t!#;_+Q!u[&!v{/!s;'!sN,NfR!t'&zfR!#;]-!s='{!sM&S!s6&|!vb&T!zo1fU!#?9/U!zc,!s2+!vI/U!za7fV!wn&}!vI&}!zV3!sH&!zU2fW!s^&~!v>&~!v>4W!zI4fX!s9%!v>1X!z:4fY!t'%30fY!v>/!s='1!sM&Z!s6&!#>{$kQ!#Lk-Q!#Lf%Q!#La%Q1o!#KJ+qQ1r!s%$sQ1t!sc$vg00`AS33!#L3&=Q20Q!#[2&Q!#Hu/34O2S35O4Q1xO7Q1yQ1{!#KH$!#K<$!#K3%!#6j$!sS%6f!#@%$9S37i2F2r1!s5$Fi2G2q!s2%Gi2H3H15!s3$Hi2I3H1!#@$$Ii2J3H1!#@E$Ji2K3H1!#@b$Ki2L3H1!sg%Li2M2r!t6%Mi2N2q!s2%Ni2O3H1!s3%Oi2P2H9!s2$Pi2Q2H8!s2$Qi2R2H!u1%Ri2S2H!uC%S!s+$=!s+$>i2T2H!to%T!s+$?!s+$@!s+$!#BT%!s+$D!s+$Ei2U!#B@$!sZ%Ui2V!s6%!t&%Vi2W!s6%!tF%Wi2X!s6%!tb%Xi2Y!s6%!t~%Y!s+$:!#:c&_O2S38eO3!{6-a!~2&a!#</%S39!#<$4=O2S3:!#<$-3:!#<$$^Q2`Q2aQ2cQ2Ef5!t2&;!sO%f5!#:0'!s>%!#<H'Nf!s9%!#9}0S3=!#;T2EQ1SfBO3S3>!#;W/F!}'0S3?Q2d!#:>&S3@Q2g!#;F/!#8x%!t=3AQ2EfGQ1YfD!#;?/iO2S3B!}#'F!#9_+!#;?&2k!#;50!#9;$O2Q2l!#;,1k!#3J6!#95&S3C!wE%3C!#3K2!#9X+!#3L,2p!#3B%p!#:f4o!#3C3Q!#9I%!#:Y2r!#3E3Q1N!#9e%S3!#?Q$S3EQ3D!#:Y-!s?&!sW&2v!s4+2F!#8j'!#:3&P!#:3/P!#:3&2y!#6^0P!#:%7!#8L$S3F!v9&F!#:%3!#8n&!#9v,2z!v8&z!#6T3R!#9l4S!#9l6S!#9l4T!tY&GfT!#6T-!s=%!sJ&U!sJ&H!v&&V!yA1fW!#9i/W!y?+~!v&1W!y>7!#88%S3I!v&&I!y=3!#8Z'!y<-30!v&%30!v&4Y!y;4!#8a%!v&2Z!y94f[!tY&Jf[!v&/[!y+-f\!y'/P!#H{%!#@N'_!#@N$3KO1S3L!v=&Q!v='_!#>M%!~t$!xv&!#II%!vD,!s:%Q38!vD0!#MH$S3M!vD&M!#3b/Q2K!sH&!v>$!tT$2S3N!vO'_Q!#>w$!si$O!vY&O!vY4!sH%Q3K!vY,T!uX&!vY0T!sN3!y9$!t'$PfU!vY/!s=%!sJ&V!s3,!uP&f0O2S3QQ2;f0!sg&RQ36fUQ18Q2;f!#La$S3SQ37i2Z3H22pB012Zi2[3H21!s3$[!#mC$!#mA/!s/&i2\2r!#9t$\i2]2q!s2%]i2^3H2!#;C$^i2_3H1!#9D$_i2`3H1!#9a$`i2a3H1!#9~$ai2b3H1!#:C$b!s+$F!s+$G!s+$!#mV$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$!#<C/!s+$!#<=G!s+$U!s+$V!s+$W!s+$X!s+$Yi2c7__sat!#>$%c!s+$:Q!#;i$39Q1I!{1$VQ1Nf!#U^$S3T!#Q4%!#R&'Jf!x-$4!sF&UO2!#Qq'!wi+V!s[%3U!#i/';g00`hQ3VQ3T!#<V+>O2S3WO1S3X!#<Y,WO1O2S3Y!#<\0!#;n,3>Q3?Q3@Q!#:o$9!#Ay%Z!y^&9O2S3[!sw&!sA%\!|K,;!s9$!#;`2]Q2E!sA&S3^!so&;O2S3_Q!sd/=!sI&`!sg3aQ2EfIQ1YfFO3S3b!#<L,m!#=M+cQ2F!sj&!#3/+34!#3/%dO1S3e!#3/%>!#3/%34Q1Vf>!u+&Q1N!s2&S3f!#320!s=%Q36!#32/?!sS&g!#32%g!uu0Q2K!sH&!sC$4!#32%h!#32%34Q1Nf@!si&i!#32%i!#323!sH%Q3d!#32+A!s[&j!#351A!sQ3NfB!sQ&kfB!#35-!s=%!sJ&C!s3+2FQ3!#AD$S3l!#@0,z!#@00z!#9o&1N!s3,!t,'S3mQ2I!s>'S3n!#@>3|!s@&o!v8&o!#:#/S3pQ2K!sL,q!#TA23G!s@&r!vR&r!vR0S3sQ2!sL-t!#@U/3H!#:A2S3uQ2O!s?'S3v!#@[2V!#='%w!s`%3w!s`,x!sy$!s?%S3y!sZ,W!sZ&!u{'{!v|%fX!s>&|!#@n+Y!#@n/Y!#@n&!#NF$Y!vx1}Q2I!s=&S3~!#@{2Z!s?%40!vv%40!#@{/S41Q2K!sK+!#A%0!#=&$!s?$3!vt%43!vt144Q2!sK,5!#A9/\!#A92S46Q2O!s>&S47!#A?/]!s<$f]!sS,8Q1V!s=&S49!sM&^!s6&!z@%FfQ!{C&!}z'R!}z0R!}z-!s2'!}w/R!}w8S!|+%4;!vP&;!}w4!sH%Q!}l2T!s^&<!vJ&<!}l4T!}l5U!|u&!}i0U!}i5V!s9$fV!}f/!s:%S4=!sJ&W!s6&>!v;&!#Ks%4?!#DZ+g!#DZ/g!}i,!s2+!wG,@Q2I!s=&S4A!#Dg2!#_D$S4B!vD&B!}f14CQ2K!sK+D!#WQ2!#_a%4E!vJ&E!yn2FQ2!sK,G!#D}/j!}b44HQ2O!s>&S4I!#E'/!#M4$fk!sS,JQ1V!s=&S4K!sM&l!s6&L!s6$!#AV&7O2S4MQ2;f!#:u$!s@,MO2S4NQ2;fM!$+#&!s%AW!#y_4!#Wa%4OO2O2f]Q3[Q2;f:!t82P!v~$fP!s=2QO2S4PQ2;fQQ!sh&!#;E%fR!sX%!zc&1!#Y}3g00bEQ10f1O2S4QQ!$#g+bcS4R!#Z18!#ZH=g00cG!t6$3O2S4SQ33Q!#Z%'g00cjS4TQ1rO1Q!t+VQ1vQ1wQ4S!sw&S4UQ!su&g00dL!s`84U!szA!ts%!#\E$!v\$!t&%O7O8O8!#\+:i2d4__x!#Fu$d!|r$;f0!w+&!w@$!vo$V!wk$8Q2;f2!wa&!z9%!s++12df0fUf1!$/0'9i2e3H29!t%$ei2f3H28!s3$f!#H,>g3H27!sM$gi2h3H26!s3$h!sZ?i2r!tB%ii2j2q!s2%ji2k3H2!#[Z$ki2l3H2!#^#$li2m3H2!sM%m!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$!#H}~!#H}o!s+$ci2n!#I'%!#`R$n!s+$:!#5S+3V!#@1%V!xM&eQ3XQ!#GdI3ZQ3]Q3^Q3aQ3bQ!#Ev$<!#8>%!#:d&=!#:d/!#F<$O2Q3`!#:]0!#FU%!#:]-3f!tj&f!s[&!#:S+!#F+&!#:S,3g!#Ac%g!#:I3?!#:I4@!#:I6!#E_3N!#EG%!$#D,3jQ10Q3k!s+$lQ3mQ3nQ3pQ3qQ3sQ3tQ3uQ3vQ3xQ!#Ad$!#AO$3|Q3}Q3~Q41Q42Q44Q45Q46Q47Q48Q!#>P$!#>F'R!v`2S!v`0S!v`'4;!v`1S!v`54<!#:o%<!v`4T!v`51N!#=C%S4W!#:i%W!vj4!#=e24=!vc2V!sG3>fW!#>#-!#=o$!v}&X!s3+4?Q4@Q4AQ4CQ4DQ4FQ4GQ4HQ4IQ4JQ!#:z$!#:p1L!#8j$L!sj%4Nf]!s?&N!s?%O!t'&CQ3_Q2;!#N_%Q4P!#9T'=O2S4XQ2;!yg'!#9W4Q!#9K+!#8@:!#7k+Q4U!#6q<!#6i+3QQ4V!#6@36O!~=%!#67%!#60B!#6%$!#5zB!sx$i!s+$j!s+$k!s+$l!s+$!#5Y~!#5Y~!#5YO!s+$!#5N'!#3_$TO2eO4!|b$!#uJ$g00e0!s3$R!#5V53;Q3=Q2E!#kM%Q4MQ!#kc-9!#_#/!{p'!#k`0GQ1S!#jU$!#EM,H!#E=/Q2d!#jY'3B!sO,2n!t%2!#6i&!#ik+!#Q}'o!#G9+2qO2Q2p!#k#1!#in&!#F~,2s!#3'$2s!t]2K!#is+!#d^-!#Fe%3E!~z3!#ik'!#jt/v!#Fa2Q2O!s<+!#Q?-2!#Q5%2w!#35,!s<+!sJ&y!s4+2F!#iP'u!#MG11YQ2{O2Q2z!#M921!#j`22|!us&|!#PY/!#M/$1!#jV23G!ur&G!#L}51!#jV2U!#PC2!#L}$!sN13w!#Lv2!s[%0Q3zQ!#SY'!xT/!#SV+SQ31O2Q30!u]1Y!xR532!u]%32!xR3!#i3'!xQ/J!u]&J!u]4[!xP4!#i='!u]0\!xN4f]!s9$!#Rt+!#Rq%!xK+f^!xJ/!#hR%!#ip'S!#ip/!#h,$O2Q3O!#;K21!#ii5!#h4$S4!w@$;Q4Y!}h0!#;U$!s^%!#i^,3P!u|&P!#;K51!#iT2!#h`&!#;R1!sN2NfW!s9$!#;Y21!#iQ+X!s3+!xi%!u|0Y!u|0!u='Q!#YA$!#ln3Y!v'8Z!v'&Z!v'&Z!v'4Z!v'5!#Y5$!s^$[!v5%4[!y37!v53\!v57\!v55]!v5%!y33_!y3/!s3'CQ3QQ3RQ1|f]Q18Q3S!#=z-!sM%|fbQ!#=p&!s8%}!#<E~!#<E~!#<E~!#<EhO3O6i2o3Hm!u;%oi2p3Hm!uN%p!xS'b!$?K4Q!$As&!w0$4S4\!$?[:Q!sA+O2O3!x4%5!s+$4!wl-12301012112;12;!tN$3!$Cw%7O!$Cw$!#uk%1NQ26!sw%3g00eY!$C21!$H1%4f9!$Es+f0!s<$f9!s4%1O!#Cf$Ai2q2H!#Mw$q!ud'cQ1eO3eQ1[f0!sN&2Q1@Q!$`~+!sv%!s@':!#V{$g8f5f4f3O3Q1df5Q1^f!sQ$O3ei2r2HP!uj$ri2s2Hl!s2$s!s+$<i2t1d!s1$ti2u1!sN%ui2v5adler!s5$vo").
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
