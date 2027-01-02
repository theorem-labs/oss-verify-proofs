(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/P/F_f128_div_top.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 2 of its 66 lines of code are new or changed and 51 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzFP/SF/F_f128_div_top.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.Lib Require Import SFModelF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.SF Require Import F_sf_helpers F_sf_helpers2 F_f128_mul_core1 F_f128_mul F_f128_mul_top
     F_sf_helpers3 F_f128_div_wide F_f128_div_core1 F_f128_div_core2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_f128_div_top () := KReplay.lz_vm "##QQI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>t!sB<3pow!s}@2!sD=8positive!sKI3C!ul78eq_ind_r!v282eq!vL49Datatypes4bool00C!sF<negb!sD<3orb!v6=ltbC:9OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only4GzFP4Spec9SoftFloat5add64!tK<6shiftr!tN~shl64!t-}4hi!t,~t5mk128!z2G1!uZ~EXPK!uZ~EXPK2!z^>e!z^~8div_core!tN<4lxor!sD>and!tm}6MASK48!xJ~lo!}U>3eq!wB~6ABS_HI!t/~INF_HI!yq>o!#4%}8QUIET!uW~at7QNAN_HI!#9-<prod00!tP}=norm_denormalK!tVA!#=O<3su!#:@=ad!|qo2SF>F_f128_div_top4FD_aK!#<j@1K!#=L:1!s`B2!u2n3Lib8SFModelF:hi64_mk128!vZ<>pow_pos_nonneg!#?a74True!#Bn=:pow!sf&!ua=list01I4!sj&9micromega:ZM!s1';!t#%!uy$!#@{>!sr$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A!t8J5!t8E7!#IW=N!tV>6option02!xW<8B!vY&C!{H@CZ!sT$Checker_sound!sXA=!sX0C!{<<4fi!#?Oo!#3P0lo!#3P'!#;V|!#6q&!#7r~p:!s3+w".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac flia ::= flia_fast.
Local Ltac unfold_sf_in H ::= unfold_sf_in_recast H.
Local Ltac blia ::= blia_fast.
Local Ltac step ::= step_fast.
Local Ltac zsimp ::= zsimp_fast.

Definition f128_div_entry := 0x11360%Z.

Section Model.
  Variables a_lo a_hi b_lo b_hi : Z.
  Let aExp := shr64 (shl64 a_hi 1) 49.
  Let bExp := shr64 (shl64 b_hi 1) 49.
  Let signHi := shl64 (shr64 (Z.lxor b_hi a_hi) 63) 63.
  Let aSigHi := Z.land a_hi MASK48.
  Let bSigHi := Z.land b_hi MASK48.
  Let aAbsHi := Z.land a_hi ABS_HI.
  Let bAbsHi := Z.land b_hi ABS_HI.

  Definition FD_p2b (aSigHi1 aLo1 scale1 : Z) : Z :=
    let '(bSigHi1, bLo1, scale2) :=
      if shr64 bAbsHi 48 =? 0 then
        let '(nhi, nlo, nclz) := norm_denormal bSigHi b_lo in (nhi, nlo, (scale1 + nclz) - 16)
      else (bSigHi, b_lo, scale1) in
    div_core signHi aExp bExp aSigHi1 aLo1 bSigHi1 bLo1 scale2.
  Definition FD_p2 : Z :=
    let '(aSigHi1, aLo1, scale1) :=
      if shr64 aAbsHi 48 =? 0 then
        let '(nhi, nlo, nclz) := norm_denormal aSigHi a_lo in (nhi, nlo, 16 - nclz)
      else (aSigHi, a_lo, 0) in
    FD_p2b aSigHi1 aLo1 scale1.
  Definition FD_inf : Z :=
    if Z.lor (Z.lxor aAbsHi INF_HI) a_lo =? 0 then
      (if negb (Z.lor b_lo (Z.lxor bAbsHi INF_HI) =? 0) then mk128 (Z.lor signHi INF_HI) 0 else mk128 QNAN_HI 0)
    else if Z.lor b_lo (Z.lxor bAbsHi INF_HI) =? 0 then mk128 signHi 0
    else if Z.lor a_lo aAbsHi =? 0 then
      (if negb (Z.lor b_lo bAbsHi =? 0) then mk128 signHi 0 else mk128 QNAN_HI 0)
    else if Z.lor b_lo bAbsHi =? 0 then mk128 (Z.lor signHi INF_HI) 0
    else FD_p2.
  Definition FD_b : Z :=
    let bIsNaN := if bAbsHi =? INF_HI then negb (b_lo =? 0) else negb (bAbsHi <? INF_HI) in
    if bIsNaN then mk128 (Z.lor b_hi QUIET_HI) b_lo else FD_inf.
  Definition FD_a : Z :=
    let aIsNaN := if aAbsHi =? INF_HI then negb (a_lo =? 0) else negb (aAbsHi <? INF_HI) in
    if aIsNaN then mk128 (Z.lor a_hi QUIET_HI) a_lo else FD_b.
  Definition FD_0b : Z :=
    let bExpM := add64 bExp 0xffffffffffff8001 in
    if bExpM <=? 0xffffffffffff8001 then FD_a
    else div_core signHi aExp bExp aSigHi a_lo bSigHi b_lo 0.
  Definition f128_div_w : Z :=
    let aExpM := add64 aExp 0xffffffffffff8001 in
    if aExpM <? 0xffffffffffff8002 then FD_a else FD_0b.
End Model.

Lemma f128_div_words : forall a_lo a_hi b_lo b_hi,
  0 <= a_lo < 2^64 -> 0 <= a_hi < 2^64 -> 0 <= b_lo < 2^64 -> 0 <= b_hi < 2^64 ->
  f128_div (mk128 a_hi a_lo) (mk128 b_hi b_lo) = f128_div_w a_lo a_hi b_lo b_hi.
Proof.
  ltac2:(KReplay.run1z (kr_t_F_f128_div_top ()) [] "#$?bp%1p%2p%3p'2g0000S10Q!s%'g000NS11g000iS12g001ES13f3O!s2$cS14f3g002?g002\S15g003:S16g003_S17O1O1S18Q15Q16!s%4!sE$!sI%9!s,%:O1S1;O2S1<O2O2S1=Q!s%'g004DS1>Q10f7!tl%4bS1?!s1%5<S1@!s1&\S1Ag006:S1Bg006WS1Cg0074S1Dg008TS1Eg0094S1Fg00:TS1Gg00<3S1Hf7f8O2O1S1I!u'$7O1O2Q!uO$=SS1J!u4-J!u70K!s,%LO2S1Mg00>8S1N!vF$?WS1O!s0$A7S1PQ1DQ1EQ1FQ1GQ1Hf5f6O2S1QO1S1R!tB/!sq$SQ1NO2!s'$S1T!th%Ug00ATS1V!sk$Eg00C7S1WQ1RQ1I!t|$!tk$!s%/!tw+O1S1XO1S1YO2Q1YO2S1ZQ1MQ1Sg00CUS1[Q1Ig00D3S1\O2S1]f0Q1[!t&$!s6$^g00ETS1_Q!u%%`Q13O8Q!wC$!s+$@g00G3S1aQ!sr'GPS1bO2S1cg00I1S1dO2S1eQ1AQ1af0Q13!uN%f!s8$CQ1cQ1d!s9%gn010!s#$20000Q1Hg00JRS1h!t%%JoS1iO2S1jf0O2!tT/Q!tO&RQ!tJ%k!sz$S1l!tE%Q!u/%2O1!tC'k!tC+m!tC4Q1h!sp$!t9$nQ1`!t:,a!sB$W!u''S1o!tX%3!sI,A!sL'`!sO$!tX'p!sM&S1qO1!t3'Z!sC$!s>&r!uf%LR!s6&s!tg3!t-%q!sc$Z!sK&t!th/f0Q1c!t]>k!t:+uO1Q1tQ!t2;uQ1rg00N4S1vQ1v!#3#$O2S1w!#35&@!s=$w!s=&x!t3$E!v5$!~Z%!|/&y!t@+z!sW+Q1xg00NTS1{Q1]!v^%!t1&Q1xf1g00P<S1|!sT'|!sB%f1f0O4S1}g00P\S1~!t9$9O1S20f2O2O4i201pi213nhii223nlon20011!uR$120121122S21i231xi244nclz!sJ&3!sJ'0124Q!tM4!ty%4Q13O4!vS-100!u4-0f1!u]-!vE%!v:+[!~a&9f:O2S22O1S23!zn$Q!vF,24!vF/Q1{Q1[Q23!}E%25Q1_Q!s`%6!vU3!u%-}Q1~g00Q9f6f2O2Q20O2O4!v&97!uuJ25Q26O4f2!uuC!#4V%!{c$!uf$=f>!|x$28!s7&?f@!s7%9!#4D%!s'&EQ1FQ29!#5l1!s>'8!#6+22:f5f4f1f0f2O8i257bSigHi1i264bLo1!ug01125126S2;i276scale2!uq01!uq$7i287a!sn'94a!sn68129i2:!sk%1!sk6:!|d01!vN01!sB?i2;6bIsNaNn0112;!sL'i2<6a!s>,<!sd9!}t'C!#9k'f7!vS4<!#9#&6!s%LJ!s%~!s%HX!#:n+!s$~!s$-S2=!s/'>O2!#5&&JQ!s=,?O2g00QVS2@f8f7f6f5O4S2A!wJ'!#>7+f5!wJ4BQ!s}$!s'%A!|A/f5f7!{{02<Q2BQ1[f7!~a&Cf8Q1[f5!s5$f6Q13O8!yi<001S2DO3i2=1zpB012=Q!#B2$5!tt$?!#4S&0Q1U!tV$!#>]%Q1]f8Q1^!#=F$!#>//Q!#=b'8!#=b&2EQ!#=R5Q1jf8O!#==1lQ1fQ!#<b7n!#=j-!#:Q$o!sf%!#:l4f0Q!#<?+2FO1Q1r!#:k:2FQ!#;l18!#;l;f0!#;k,2G!#;k?2G!tC$!#8<4z!#7h3]!u>$21!#9`L8!#9`X!#94425f4O2Q!#85Mf4!#8472;!#6+6!#5q6!#5gn!#5]0!#5S?2DO3!{I06!uI$!{I/AQ1B!#5u/0!}Q4H!#HK$2IQ1OO2Q!#HS$!#:s0R!zg%!#Gy'2JQ2H!|B$[f0!}\&K!|L%6!|L6a!sN&bO2S2L!#DL$2MQ2E!#Eq%!s:&O1S2N!|56!zb$iO2S2O!|l8!}P$6!}P+P!|{;6!|{3W!tH'S2Q!}-<6!}-/R!#FG'2J!#FG,2S!|A<RQ1H!sS$!sN$T!}L22L!tD=!}L,UO1Q2T!t1<UQ2S!#Bb;2L!#BI+!|84K!}\Q!sV$!}\40!}\[:!}\R:!#BjQ28!xC%!#BM0f!#B44VQ!#B70!#A|6!~i~!~ix4!v1$!~i:2<!#S|%!~O$PQ2I!s6$!~W3f0!#=10S2WQ2<Q2HQ2Cf8Q2K!~L=7!~L&X!|4%!~I,!s7%O!un10S2Y!~I&7!~I$f8O2S2Z!t#02MQ2PQ!#3$62O!~:8!t9%S2[!~:>2Q!|t+\!~:,W!~:/]!}/<\!tK$W!sN&^!~:3X!si+_!tG6!~X'S2`O1Q2^!t4<`Q2]!~==X!~=>C!~=RC!~=[!tZ%1[f4!xe&a!td=!sL%\O2S2b!~aRb!~a60!~a?f8f?O!~`5?!~`4cQ2V!~`~!~`=!s4E!~`W!#>-,6!ub4d!#>-%e!~]$S2f!}o'!#332f0!~z$e!~z96!#6[0S2gQ2VQ2dQ1[f8!xO&hf9Q1[f6!s5&if7Q13O8S2jQ!#3948!yR&!#\,$!#=m%9!yZ$!#]['!sC&!#3E2!#3B%8!#3B$9O!#^g5f6!t,&l!t,/7!t,2l!#4L9m!t0&6!t0%7O2S2n!~N/Q1W!tk'!tN%!#3t57!sK$!t1%S2o!sL&S2p!#4#+g!#4#-q!~q<pQ1H!sS$!sN$r!tW/f9Q2k!tO<2l!t++sO1Q2!#Ja<sQ2q!#3|<k!#Z^-t!#4#3hf9O2S2u!#4&Mhf9O4S2v!#4,_:!#\J1!#4&5:!zJ&wf;!#4&Owf;!#4&Q>f@O!#4&4@!#[27f>!}]4x!#4>~!#4>~!#4>%!y^$f0Q2@f9!#V-$O4S2y!zR'PQ1DQ2dQ2>O2S2z!#Up%yQ2j!tN?O3f!sb+B!#mP,2{!~J'!#4s2g00S8S2|f0!#4p37f!#_t/S2}!wS&!#_v32<Q1[f9!yQ&~f:!#A7$13O8S30!#3s59!#3s$31!#3s-:!#3s0!sC&!#4z99!#3p$:O!}|'2YQ!#AG+!#3y&!sj&!sM%!~P68Q2[!sA&S32!#3n+}!#3n,33!~c;32Q1H!sS$!sN$4!tL/f:Q31!tD42_O1Q34!#3\;_Q33!}w<31!#@Z=~!#>j$!#3VK~f:!#@Za;!#3SD;!y$%35f<!#3SN!sV$!#3SP?fAO!#3S4A!zg4c!#3<~!#3<vS36!#3?12@f:!#39$O4S37O3f0g00SXS38!xH$yO2S39Q39i2>1b!st$>01!v`%pB212>Q!~m@T2!~j&30Q!tK41!#4d%37Q30!#4&539Q!tU&jO2!tJ01!tJ%!s:-1!s:'!#NF52f!#d_/4!#8M23:!#54+!#4g34!#L]$!#4g'3;Q2dQ3:Q2if7Q2bf5!#4I%<!}-'mQ!#@=+!#4U&2a!#4K-5!#4K0!sC&!#4K94!#4K$5O!#N302o!#P>$!#4755Q1W!s{+!#4#&=!#4?'3;!#4?->!#4?;=Q1H!sS$!sN$?!uU's!t=52a!su+@O1Q3?!sz<@Q3>!#@x<l!#4B=i!ue$!#4BLif7!#Y5Y!#BA02u!#3rC2v!#3eO<f>!yh/Q2x!zW&<!zW2!#?{~!#?{~!#?{-!{F$zQ2?O2Q2@!#o0$f4O4S3!#o203:!#ns,3AQ3<!tT?O3e!#x;%4f5O2S3BO1g00TRS3Cf4f5g00V5Q18Q1;O2S3DQ14Q13Q18O2Q12!s1$;O2!s<'<O2pB1000!s+%S3E!sK'8O2S3Fg00V]S3Gg00W9!s|%f1O3pB0000i2?2HapB012?S3HQ3FQ3G!sf'!t$/!sF$I!$2t$W]g00X=S3J!u-$XiQ!s0&YI!yF$O2g00YgQ10!s<$ZEg00ZiS3K!s8'[TS3Lg00\3S3MQ3Mg00\SS3Ng00]3Q!sN&Q3LQ!sD$Q!s?%WS3O!sB:^;S3P!tj%^fS3Q!w_$!$6X$_Ig00`!{1%7O2S3RO4g00`SS3SO7Q!sy9Q!st$Q3Rg00a3g00aZ!s6$!t#%8!t#$b=Q1:O1O3O4Q3SO7O7S3Tg00b[Q3MO1Q3TO8g00c=!t/,!$4r$c_f0f2Q38Q1@Q2|O2Q1?!$2I$dQ!|<$2Q2|O3dg00e=!u@%f!t5$i2@4__ffpB212@i2A8__varmap!s8$Ai2B5__wit!s5$Bi2C4__x1!xK$CS3U!sr$1!xK%!#kl$4f0!xT$O2!s?,!}u$4f1!s?&!xo-CS3Vf0f8f4O2i2D7__arith!t<$Di2E6__sat3!s6$Ei2F!s6%4!s6$FS3WQ3DQ3EQ3HQ3IQ3UQ!st$7f3O2!si%!s_%!sU'XO4O6!|5&6f!x%$YO1Q3Cf6f7!sq8:f6!sq9Z!sU89f5!sU9[!tH%_Q!}N&e\S3\f4f5Q3WQ!tf'_Q!t]%\!t]%ZQ!s]'!$<3%g?Q3YQ3B!xa$hb!#3A+O3e!}1%!s+5i2G4b_hi!wx$Gi2H4b_lo!s4$Hi2I4a!sB'Ii2J4a!sB'Jo").
Qed.




