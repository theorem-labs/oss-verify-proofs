(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/checksum_fuzzer/proofs/lib/Checksum/AdlerModel.v (theorem-labs/oss-verify-proofs@c5665593c2d8 holds it); adapted. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/zspec/zmodel/AdlerModel.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 1 of its 117 lines of code is new or changed. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/zspec/zmodel/AdlerModel.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.zspec.zmodel Require Import ZChecksum ZChkArith ZChkAdl.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_AdlerModel () := KReplay.lz_vm "##R:I47Corelib7Numbers7BinNums1Z00!sD,4Init9Datatypes4list00I45stdpp9bitvector;definitions2bv00K!t/=N02!sD=8positive!sKI3C56Stdlib6ZArith6BinInt1Z2le!tR>Z01C!u[15Logic3notI!s?72eq00!t;<6of_natC!vV;6length!t_@2!t_86eq_sym!wX=bool!th>3eqbK!scA2!ug83and!s~>7eqb_neq!u'<ind!tc=lor!sC=mulC:9OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only5zspec6zmodel:AdlerModel4csub!tT=ad!u6=6modulo!sc=pow!u9|7ZChkAdl4bn!yh/!xI23nat01!tp=div!yj=prod00!u8|9ZChecksum7adl_ra!vK~!vK&2bZ!uE~!uE'5ABASE!t7~!t7'=adler32_!s>$!xT<9land_ones!sI34Znat5Nat2Z9is_nonnegK!#8E@1I4!sk&9micromega:ZM!s1';!t$%!ug$00K!sR56VarMap1!sp9!sD,!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!{m=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x;@CZ!sT$!z-$er_soundK!#;^:1!#9WA1!t:A=!t:0C!y1<4f!#9J>4la!tq/!#>q<!#>788!#:Q$_!#:6<6shiftr!#:9~!#:9&;mod32_div16!t^<?!t^%_div_pow2!sO<>pow_po!~D'!#Ah=!#A184True!#>I=:pow!t&'!x'59SatDivModCZ_mod!sP&!t[C7div_mo!x^==mod!uL$boun!sMBneg!sM25!tj$8PreOmega1Z;div_0_r_ext!sL>mod!sL4!zH4ones!#8S~!#8S%3ad!#8I<4lxo!{2ClK!#>@@1!#FN;3fs!#Fk<3snd!xwCdiv!xw1!#5NH5!#>g~hkAdl;combine_lor!#:b?2!#:DE8!#8?D2!wJ<6option!t7H5!#3+Al_mul!#3+$!zV~!zV&;!#C[%!}u$!#6+~!#6+%>!#AC&z_spec".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.



Definition csub (x : Z) : Z := if 65520 <? x then x - 65521 else x.


Definition lo16 (a : Z) : Z := a mod 2 ^ 16.
Definition hi16 (a : Z) : Z := (a mod 2 ^ 32) / 2 ^ 16.

Lemma lo16_range : forall a, 0 <= lo16 a < 2 ^ 16.
Proof. intro a. unfold lo16. apply Z.mod_pos_bound. lia. Qed.

Lemma hi16_range : forall a, 0 <= hi16 a < 2 ^ 16.
Proof.
  intro a. unfold hi16. pose proof (Z.mod_pos_bound a (2 ^ 32) ltac:(lia)).
  split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia].
Qed.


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
  ltac2:(KReplay.run1z (kr_t_AdlerModel ()) [] "#$epp%1p%2p%3p%4p'2g0000S10Q10g000NS11g000ng001Qg001oS12Q!s%$g002TS13O1O1O1S14!s,%5O1g0039S16g003US17f2O2S18g0043S19g004LS1:!t2%4fS1;g005FS1<Q15f1O2!si$5fS1=Q!t-$3O1Q19Q!sY$f3Q17O3!sI$6DS1>g006`S1?g007@S1@Q1;Q!sp%3O2O1Q!sk'2S1Ag007]S1BQ!uX'8=S1C!t#$?Q1@f1f0O2Q1BO3!t>,2f!tO$S1DpB1000!s@,1f0!ti%!se'2f1!se&!sQ%S1EQ1D!sF,3f2!sF0g008X!tC%f0n20010!s#$12!s-%0i201ypB0120i211x!s1$1S1F!u7%Q1EpB1120!s+$1S1Gf0!uu,4O2O1S1H!ux'f2O3i221HpB2122O4!tg'BQ1AO3g0099S1I!s9'?!u\%!s/$0f0g009US1Jg00:2S1Kg00:OS1Lg00<8S1MQ1LQ1Mg00<US1Nf7g00=5S1O!tL$2!wI%1S1P!s6'4O1S1QO1S1RO2S1SO2S1Tg00=Rf5g00?8O2!u6%Ug00?WS1VQ1Nf7Q1OQ!sk,!sf$WO1S1XO2S1YO2Q!sp%Z!xi%SO2Q1UO2!u;%Q1@f6Q17O2S1[!v4'g00@4S1\!vp'0g00@TS1]g00B?S1^f5O1Q1TQ1ZO3Q1JQ1KQ1N!v-$CcS1_O2S1`!t8&Nf1Q!s8%aO2S1bi231pi241ai251b!xP$123!xP%124125S1cn!xe'20001!s4-101g00ELS1df7Q!tX%O2S1eO3!xw$5Q1>!yp&5!uM&f!x%$FQ1Gf0!ub$f2O3!x^6fO3Q!xY<!v9'Q!v4-Q1]Q1^f6O1Q1Nf8!ug&V!s3&!w?,gO3Q!u`9!u]1Q1df8!sx&O2!uG'g00G=S1hf7Q1Rg00G`S1i!{5&5O2S1jO1Q16Q17!{M$jO1O2g00HES1kg00HeS1lO1Q11Q1l!xI$IQS1mQ10!s3%oS1n!s3'JMS1og00K1S1p!s;'K\S1qg00L;S1rQ1rg00L[S1sg00M;S1t!y5%MfS1u!v2$!w:$vg00NIS1wQ!s<&RO2O4g00O0S1xO7g00OPQ!t3&Q1sO2S1yg00P2f0f2g00PdQ1?g00Q>S1zO2!wm%g00Q^f0!#38$zO3dg00RJ!tD%f1O3O4S1{i264__ff!xP$6i278__varmap!s8$7i285__wit!s5$8!vY'!}$$|f0i297__arith!sG$9S1}i2:4cstr!s7$:O3Q!#7O&RiS1~f7Q1=g00SGS20Q!s%M!#8u&!s$3S2!s30!uc$TO3g00SlS23!ue$Ng00TJS24f8!u1%25!z=&0!#7/%0!zH&9!zH-26O3i2;1z!yp$;Q!ss&V!zz&S27!sf+!~-$!sy%26!zI&;!|j$0Q1gQ1NQ27!sE$g00Tjf8f5O2O4Q!zm$VZ!td$Q!ze+6O2S28!ze/28!ze&WCS29Q1P!u<&:g00WkS2;!sN$PO2S2<Q1|Q!s7&!ts$=!#8w$!#9E%2>!s|'!sT$?g00XGS2@g00XcS2A!t&%f1!u:$000i2<2Ha!uF$<S2BQ2?Q2@!si'!t-$C!t-+!sI$Dg00YGS2Ef;Q1Sf8O3Q2C!sW'Nf<!s\$O2!#:\'Z8S2F!s=&!#;^'Q1SQ17O3S2GO1S2H!wk&=Q1MQ1K!sD$Vf=!sq&Q1N!s2+!#;],ZYS2I!s?&Q2=Q1!tT->!u2&JO2Q2;Q2J!td3[@S2K!sM&!vl$!t^$2S2LQ1C!s7'Nf?!sn&MO2Q16Q2M!sL$!sn/gS2!sM'Q2G!uT'Vf@!ug&7!u$-\MS2O!s@'!sS,NfA!s9$fA!sR'Q1V!s:&!sG&B!s3,}i2=1!}1%=i2>1q!s1$>i2?2H4!s2$?i2@2H!#7y$@i2A2H2!s2$Ai2B2H0!s2$B!#8?$i2C6__sat!sH%Ci2D!s6%!sd%Di2E!s6%!t$%E!~P%S2PO3O6Q1~!{G%]3Q1RO1O2Q1hQ25Q1RQ!sH'!uX%~Q25Q!}p%gO3!|v'!}C$!v}$Q!|v-!#9F3!|7$Nf:!sR&R!~#&:!~#,!#9F;S2SQ!#=M0]QS2T!s|+`Q1N!tl$4f:!}$$!ts&_O2O3g00_8S2Ug00_VS2Vf!#7]$f1O2S2W!t=7!~v+!uW%26!uM,!tW1Q!tR-NQ2R!t@$Q1`O3Q!t$F!sn&O2S2Xg00`6S2Y!t%'Ng00`VS2Z!va07O1Q2QQ26O3S2[O3!t>&Ng00a3S2!tg'!sA+O4Q2X!u08f0!tpA3Q2[!sb$!sY+!xD3f0!ws:Q2UQ2V!v/$!sT&f0!ty+R!t~$Q!uN'!s@+O2O3f!vt+If1Q1_!#6g+<O2S2]!#6g/]!zf$!#6b%XO2S2^Q2<!sG'X!~l&7!ys$S2_!#6Z0`!#5u%!#6E%X!#6E+!#6?&a!#6?0!sk$b!#6?0cQ2:Q2>Q2BQ2DQ2EfCQ1Sf@!#6F1D!#4`2aPS2d!s@&!s}$e!~r&!sX$2eO2!sf-!|0$F!sO&f!sq0!#3h%2EfEQ1YfBO3Q2b!sl'fO2S2g!sI'FQ!sb&Q!#7H&Q1NfG!s}&h!#7S-Q2h!}V&i!wp&!s6%!#7X+Q2I!s;'!#7T1Q1NfH!s{&j!sl&k!#7_%k!u20Q2KQ!sI&Q!#7P0Q1NfI!sj&l!sj&m!#7[%m!#7[/Q2NQ!sI&!#7W-Q1NfJ!sg&n!vx&!#7b'Q2OQ!s<'!#7^,Q1NfK!sZ&o!tC&pQ2o!#7m,Q!s?+q!sZ,L!sZ&r!sA&s!z{$FfM!#5%%!#;k'Y!#;k%tO1S2u!#;k%N!w>'YQ1VfN!sZ$!w:$!s2&S2v!w<0!s=&Q2_!#;i/O!sS&w!w0&w!so&!w0+!sH&!w%$Y!#;d%x!w:'YQ1NfP!si&y!w/&y!w/3!sH&Q2t!#;_+Q!u[&!v{/!s;'!sN,NfR!t'&zfR!#;]-!s='{!sM&S!s6&|!vb&T!zo1fU!#?9/U!ye&Q1N!s2+!vI/U!z^7fV!wn&}!vI&}!zS3!sH&!zR2fW!s^&~!v>&~!v>4W!zF4fX!z;6!s;'!#>r-Y!s9$fY!v;/!s:%!sG&Z!s3,kQ!#Lb-Q!#L]%Q!#LX%Q1o!#KA+qQ1r!s%$sQ1t!sc$vg00bAS30!#L&&=Q20Q!#[%&Q!#Hl/31O2S32O4Q1xO7Q1yQ1{!#K?$!#K3$!#K&%!#6a$!sS%3f!#?x$9S34i2F2r1!s5$Fi2G2q!s2%Gi2H3H15!s3$Hi2I3H1!#?w$Ii2J3H1!#@<$Ji2K3H1!#@Y$Ki2L3H1!sg%Li2M2r!t6%Mi2N2q!s2%Ni2O3H1!s3%Oi2P2H9!s2$Pi2Q2H8!s2$Qi2R2H!u1%Ri2S2H!uC%S!s+$=!s+$>i2T2H!to%T!s+$?!s+$@!s+$!#BK%!s+$D!s+$Ei2U!#B7$!sZ%Ui2V!s6%!t&%Vi2W!s6%!tF%Wi2X!s6%!tb%Xi2Y!s6%!t~%Y!s+$:!#:Z&_O2S35eO3!{,-a!~%&a!#;~%S36!#;w4=O2S37!#;w-37!#;w$^Q2`Q2aQ!#:]4DQ1SfA!#:]1E!|12d!s;&YO2S3!#Uq&!sS$38O!#:X,2i!#:F49!uG&9!sJ%f9O2S3:!t:'!sA$;!tH,;!uV&!sl/S3<Q2EfGQ1YfD!#;7/j!tq,F!#9Q+!#;4&2l!#;&0l!#3E&2m!#:w1l!#3?6!#9&&S3=!wC%3=!#3@2!#9M+!#3A,2p!#37%p!#:X4o!#383Q!#9>%!#:N2r!#3:3Q1N!#9Z%S3!#M8%3?Q3>!#:N-!s?&!sW&2v!s4+2F!#8_'!#:$&P!#:$/P!#:$&2y!#6S0P!#9v7!#8A$S3@!v9&@!#9v3!#8c&!#9k,2z!v8&z!#6I3R!#9a4S!#9a6S!#9a4T!tY&AfT!#6L-!s=%!sJ&U!sJ&B!v&&I!#Eo%!#=B'_!#=B$3CO1S3!#fO$0fJ!v@'_Q1VfJ!zY&Q!#?R$_!#9t2!s:%Q35!vG0K!{J&E!vG&E!{G0Q2K!sH&!vA$!tT$2S3F!vR'_Q!#?W$!si$G!v\%3G!v\4!sH%Q3C!v\,M!uX&!v\0M!sN3NfN!t'&HfN!v\/!s=%!sJ&O!s3+2Ff]!|t1f^!#=9/^!|r'1N!s2+!vC/^!|x7f_!{5&I!vC&I!|w3!sH&!#=92!#em$S3J!v8&J!v84`!}#4fa!|~6!s;'!#=9-b!s9$fb!v5/b!|m-fc!s3,!uB&f!x+$KQ2;f!#52&LQ33fUQ3:Q2;f:!s;&MQ34i2Z3H22pB012Zi2[3H21!s3$[!#mF$!#mD/!s/&i2\2r!#:$$\i2]2q!s2%]i2^3H2!#;O$^i2_3H1!#9P$_i2`3H1!#9m$`i2a3H1!#:2$ai2b3H1!#:O$b!s+$F!s+$G!s+$!#mY$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$!#<O/!s+$!#<IG!s+$U!s+$V!s+$W!s+$X!s+$Yi2c7__sat!#>4%c!s+$:Q!#;u$36Q1I!ze$VQ1Nf!#Ua$S3N!#Q7%!#R,'Jf!x-$4!sF&OO2!#Qt'f!#QO$S3!#`R$Q3O!#i2';g00bhQ3PQ3N!#<b+>O2S3QO1S3RQ!#<e+QO1O2S3S!#<h>EQ1SfBO3S3T!#<k/F!{c0S3UQ2d!#O1&S3VQ2g!#P9/!#;=%!#;y2W!#<j$!#C+$XQ!#<`'!s7%Y!#<`-31!se5ZQ2E!sA&S3[!{D&;O2S3\Q!sd/=!sI&]!sg3^Q2EfIQ1YfFO3S3_!#=L,n!uR,`Q2F!sj&!#73+31!#73%aO1S3b!#3n%>!#3n%31Q1Vf>!u+&Q1N!s2&S3c!#3q0!s=%Q3!#A}-Nf?!sS&d!#3q%d!uu0Q2K!sH&!sC$1!#76%e!#3|%31Q1Nf@!si&f!#3|%f!#3|3!sH%Q3a!#3|+A!s[&g!#4#1A!sQ3NfB!sQ&hfB!#4&-!s=%!sJ&C!s3+2FQ3!#bs$S3i!#A3,z!#A30z!y<&Q1N!s3,!t,'S3jQ2I!s>'S3k!#AA3|!s@&l!v8&l!zc2mQ2K!sL,n!#U623!#d>$S3o!vR&o!vR0S3pQ2!sL-q!#AX/3!#dn&!vW+S3rQ2O!s?'S3s!#A^2V!#>-%t!s`%3t!s`,u!sy$!s?%S3v!sZ,W!sZ&w!sA&x!v|%fX!s>&y!#Aq+Y!#Aq/Y!#Aq&!#O>$Y!vx1zQ2I!s=&S3{!#A~2Z!s?&|!vv&|!#A~/S3}Q2K!sK+~Q!#Tq1[!s?%40!vt%40!vt141Q2!sK,!#B<0\!#B<2S43Q2O!s>&S44!#BB/]!s<$f]!sS,5Q1V!s=&S4!#dY$Nf^!s6&7!vY&Q!{C&!}z'R!}z0R!}z-!s2'!}w/R!}w8S!|+%48!vP%48!}w4!sH%Q!}l2T!s^&9!vJ&9!}l4T!}l5U!|u&!}i0U!}i5V!s9$fV!}f/!s:%S4!sJ'W!s6&;!v;&!#7x%4<!#B&+g!#B&/g!}i,!s2+!wG,=Q2I!s=&S4>!#B02!#`^%4?!vD&?!}f14@Q2K!sK+A!#B62i!s?&B!vJ&B!yn2CQ2!sK,D!#B</j!}b44EQ2O!s>&S4F!#BB/!#aW$fk!sS,GQ1V!s=&S4H!sM&!#aJ%4I!s6$CQ!#BA&!wc%!#B[&MO2S4JQ2;fM!$+m&!s%AW!#zM4!#XX%4KO2O2f]!#C>'!t81P!vt$fP!s=2QO2S4LQ2;fQQ!sh&!#;;%fR!sX%!zY&1!#Zt3g00dUQ10f!y9$MQ!$$U+e3S4N!#[$8!#[?=g00eW!t6$3O2S4OQ30Q!#Zx'g00f:S4PQ1rO1Q!t+VQ1vQ1wQ4O!sw&S4QQ!su&g00f\!s`84Q!szA!ts%!#]<$!v\$!t&%O7O8O8!#\{:i2d4__x!#G`$d!|h$;f0!w+&!w@$!vo$R!wk$8Q2;f2!wa&!z/%!s++12df0fUf1!$/v'9i2e3H29!t%$ei2f3H28!s3$f!#Hp>g3H27!sM$gi2h3H26!s3$h!sZ?i2r!tB%ii2j2q!s2%ji2k3H2!#\Q$ki2l3H2!#^v$li2m3H2!sM%m!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$!#Ih~!#Iho!s+$ci2n!#In%!#aI$n!s+$:!#5I+3!}I%Q3P!xM&eQ3RQ!#HO=3TQ3UQ3VQ3WQ3XQ3ZQ3[Q3^Q3_Q!#El$<!#84%!#:Z&=!#:Z/!#F2$O2Q3]!#:S0!#FK%!#:S-3c!tj&c!s[&!#:I+!#Ez&!#:I,3d!#AY%d!#:?3?!#:?4@!#:?6!#EU3N!#E=%!$$2,3gQ10Q3h!s+$iQ3jQ3kQ3mQ3nQ3pQ3qQ3rQ3sQ3uQ!#AZ$!#AE$3yQ3zQ3{Q3}Q3~Q41Q42Q43Q44Q45Q!#>F$!#><'R!v`2S!v`0S!v`'48!v`1S!v`549!#:e%9!v`4T!v`51N!#=9%S4S!#:_%S!vj4!#=[24:!vc2V!sG3;fW!#=u-!#=e$!v}&X!s3+4<Q4=Q4>Q4@Q4AQ4CQ4DQ4EQ4FQ4GQ!#:p$!#:f'!#4P$L!#8j$L!sj%4Jf]!s?&N!s?%O!t'&CQ3\Q2;!#NU%Q4L!#9T'!#c#$!yd'!#9T4Q!#9H+!#8=:!#7h+Q4Q!#6n<!#6f+!tH%0O2Q4R!#6D36O!~A%!#6;%!#64B!#6,$!#5~B!sx$i!s+$j!s+$k!s+$l!s+$!#5]~!#5]~!#5]O!s+$!#5R'!#3c$NO2eO4!|f$NQ1!$9z$g@!s3$R!#5ZN9Q!#k,$!#kH$Q3\Q!#k^-=!#c=/!#3J&!#6&%!#i}+!#Q4'o!#FH+2qO2Q2p!#k91!#j$&!#F5,2s!~D%2s!#F'/Q2K!#j,+!#E~,3?!#6#%?!~;3!#i}'!#k-/v!#Ep2Q2O!s<+!#PN-2!#Oh$Q2w!~N-!s<+!sJ&y!s4+2F!#ib'u!#LV11YQ2{O2Q2z!#LH21!#jr22!#Oh%2!#Oh0!#L>$1!#jh23A!ur&A!#L451!#jh2U!#OR2!#L4$!sN13t!#L,2!s[%0Q3w!u]&!#hx%!#j>'L!#j>/!#hS$O2Q3G!ud1!#hl&!#j70!#hZ$S4T!un%4T!yx0Q2K!#h|'!#j+,3H!un&H!un4!#i$%!#iz-!#i-&!un0O!sN3NfP!s9$fP!uu/!s:%!sG&Q!s3+!x[%!u|0R!u|0R!u|'!$%;$!#m<3R!v'8S!v'&U!v'&U!v'4S!v'5!#ob$!s^$V!v5%4V!x}7!v53U!v57U!v55V!v5%!y+3!v5,W!s3+!#;<O3KQ3LQ1|!#Mu$3M!#;P+B!uu$fB!s~&|!#;#'D!s?%!#pK$Q1}!#9M~!#9M~!#9M~!#9MhO3O6i2o3Hm!u;%oi2p3Hm!uN%p!y3'b!$=E4Q!$?m&!w0$4S4W!$=U:Q!sA+O2O3!x4%5!s+$4!wl-12301012112;12;!tN$3!$Aq%7O!$Aq$!}N'NQ26!sw%3g00gi!$A+1!$F'%4f9!$Cm+f0!s<$f9!s4%1O!#@u$Ai2q2H!#K'$q!ud'cQ1eO3eQ1[f0!sN&2Q1@Q!$^x+!sv%!s@':!#T/$iXf5f4f3O3Q1df5Q1^f!sQ$O3ei2r2HP!uj$ri2s2Hl!s2$s!s+$<i2t1d!s1$ti2u1!sN%ui2v5adler!s5$vo").
Qed.



Lemma bZ_range : forall d, Forall (fun b => 0 <= b < 256) (bZ d).
Proof.
  intro d. unfold bZ. induction d as [|x d IH]; cbn; constructor; [apply u8_range | exact IH].
Qed.















Lemma skipn_cons_nth : forall (l : list Z) i, (i < length l)%nat ->
  skipn i l = nth i l 0 :: skipn (S i) l.
Proof.
  intros l. induction l as [|x l IH]; intros i Hi; cbn in Hi; [lia|].
  destruct i as [|i]; [reflexivity|]. cbn [skipn nth]. apply IH. lia.
Qed.









Lemma csub_mod : forall x, 0 <= x < 2 * ABASE -> csub x = x mod ABASE.
Proof.
  intros x Hx. unfold csub. rewrite <- (condsub x Hx).
  destruct (Z.ltb_spec 65520 x); destruct (Z.leb_spec x 65520); unfold ABASE; lia.
Qed.







Definition adler_canon (a : Z) : Prop := 0 <= a < 2 ^ 32 /\ lo16 a < ABASE /\ hi16 a < ABASE.

Lemma adler_canon_1 : adler_canon 1.
Proof. unfold adler_canon, lo16, hi16, ABASE. cbn. lia. Qed.

Lemma adler32_z_spec_canon : forall adler P d,
  adler_canon adler -> P <> 0 -> adler32_z_spec adler P d = adler32_model adler (bZ d).
Proof.
  intros adler P d (Ha & Hlo & Hhi) HP.
  destruct (Z.eq_dec (Z.of_nat (length d)) 1) as [Hl|Hl];
    [| apply adler32_z_spec_model; [lia | exact Hl | exact HP]].
  unfold adler32_z_spec. rewrite (proj2 (Z.eqb_eq _ _) Hl).
  destruct d as [|b [|]]; cbn [length Z.of_nat] in Hl; try lia.
  unfold adler32_model. cbn [bZ map adl].
  replace (bnth [b] 0) with (bv_unsigned b) by reflexivity.
  pose proof (lo16_range adler) as Hl16. pose proof (hi16_range adler) as Hh16.
  pose proof (u8_range b) as Hb.
  assert (H1 : Z.land adler 65535 = lo16 adler).
  { unfold lo16. change 65535 with (Z.ones 16). apply Z.land_ones. lia. }
  assert (H2 : Z.land (Z.shiftr adler 16) 65535 = hi16 adler).
  { unfold hi16. change 65535 with (Z.ones 16). rewrite Z.land_ones, Z.shiftr_div_pow2 by lia.
    symmetry. apply mod32_div16. lia. }
  rewrite H1, H2. rewrite (Z.mod_small (lo16 adler)) by lia. rewrite (Z.mod_small (hi16 adler)) by lia.
  rewrite (csub_mod (lo16 adler + bv_unsigned b)) by (unfold ABASE in *; lia).
  pose proof (Z.mod_pos_bound (lo16 adler + bv_unsigned b) ABASE ltac:(unfold ABASE; lia)) as Hm1.
  rewrite (csub_mod _) by (unfold ABASE in *; lia).
  rewrite (Z.add_comm ((lo16 adler + bv_unsigned b) mod ABASE) (hi16 adler)).
  pose proof (Z.mod_pos_bound (hi16 adler + (lo16 adler + bv_unsigned b) mod ABASE) ABASE ltac:(unfold ABASE; lia)) as Hm2.
  rewrite <- Z.shiftl_mul_pow2 by lia. apply combine_lor; unfold ABASE in *; lia.
Qed.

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
