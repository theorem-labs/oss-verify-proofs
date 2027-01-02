(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/openssl/bignum/proofs/lib/A/Shadow.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFP.Lib Require Import PropExec MState Mem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_Shadow () := KReplay.lz_vm "##a8I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!sD/!sf$5Logic2eq00C56Stdlib6ZArith6BinInt1Z6modulo!uX>Z!u3?1Z01!t&<2leC:9OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit4GzFP3Lib3Mem8bytes_at!sx_5GzFPA1A6Shadow4shad!svn7us!s-$!x5<4list00I4ELinuxProcessSemantics?!s<2<MemImageType7Segment!xT:3and00C!tH;3app!wn<3add!y7=of_nat!t$<6length!xWl<!xW'_app!tD,5Lists7ListDef6repe!xzp2z8!uy=to!uy$!v^<div!xb=bool!}7>3eqbK!yGA1!sFB2C!#4q?7Z_to_bv!vLn3accC;!sul5Intro<acc_zero_run!vN=mulC!{h76eq_in!{/44Znat5Z2Nat2i!{M=7div_posC4!sG&9micromega9SatDivModCZ_mod_nonneg!s,&I!sW5:ZM!s1';!t5%!v=$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!{5=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE2K!urA!}D=!#=<&2!v{<8B!uI&C!yL@CZ!sT$Checker_soundK!#=r:!~|>bool01!t:A=!t:0C!zB<4find!{#@!wIJ5!#>n=t!tN+!sB&:!s,%_dec8Z_lt_dec!zZ26Specif7sum!#6i%!#;f7not!#AU9x00!#5qm5sh_ok!#3MBdiv!#3M0!vx@!ztF5!}$F!sJG3!#5x@mod!skF7!xxI1!wW85False!#;x==mod_pos_bou!#4X=:comparison!#I8-!sL>2!|r84True01!#@og9LiaTuning9zify_doneK!}U@!#97/2!vvD5Psatz06!sOK!#5C<3nat!sEC1!u2N1!#LpF!#87E3!~=9iff!#5^A2!s_,7Classes9MorphismsDiff_impl_subrelation!sW5?R!sA'!s6%8symmetry!sQE=iff_S!sU%ic!|t=eqb_neqI!w?@!#=U+!#G>$4List=!#G;$_!#H_$!#8~9x!#8~3!#J^,1!vz88!#B7$_r!u'<:div_unique!#C><sub!tb9or!xfG4!#EFs@shad_aligned_add!tm<!#H/A;bv_uns!sn$!}/K4!uh>3Pol!|>?1Z!#7M>mo!uC$!{T?@reflexive_proper!sS?:respectf!#HF-7Program6Basics4flip!sD=impl!t1?I!t^,!th0xy!s\?J!sR,eq_dom!sc,!}EE>flip_R!sWN!~|$!sWN<eq!sUS!~},!um>?eq!w|&!vA&!xx;9mod_small!z}A=!#P-%!sR&!su;>pow_pos!#@?%!~G=p!#XP3!#<7-!#=n<:pow!t'C7!#=E$e!#36D7!ukA:bv_modulus".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition SHB : Z := 2147450880.
Definition shad (a : Z) : Z := a / 8 + SHB.

Definition sh_ok (b : byte) (a : Z) : Prop :=
  bv_unsigned b = 0 \/ (0 < bv_unsigned b < 8 /\ a mod 8 < bv_unsigned b).

Definition acc (segs : list Segment) (m : word -> option byte) (a n : Z) : Prop :=
  forall i, 0 <= i < n -> exists b, bytes_at segs m (shad (a + i)) [b] /\ sh_ok b (a + i).

Definition z8 : byte := Z_to_bv 8 0.

Definition ushadow (n : Z) : list byte :=
  repeat z8 (Z.to_nat (n / 8)) ++ (if Z.eqb (n mod 8) 0 then [] else [Z_to_bv 8 (n mod 8)]).

Section Intro.
Variable segs : list Segment.

Lemma bytes_at_nth1 : forall m A bs j b,
  bytes_at segs m A bs -> nth_error bs j = Some b -> bytes_at segs m (A + Z.of_nat j) [b].
Proof.
  intros m A bs j b (HA & Hl & H) Hn.
  assert (Hj : (j < length bs)%nat) by (apply nth_error_Some; congruence).
  split; [lia|]. split; [cbn; lia|].
  intros i Hi. cbn in Hi. assert (i = 0%nat) by lia. subst i.
  replace (A + Z.of_nat j + Z.of_nat 0) with (A + Z.of_nat j) by lia. rewrite (H j Hj). exact Hn.
Qed.

Lemma shad_aligned_add : forall a i, a mod 8 = 0 -> 0 <= i -> shad (a + i) = shad a + i / 8.
Proof.
  intros a i Ha Hi. unfold shad.
  assert (E : a = 8 * (a / 8)) by (pose proof (Z.div_mod a 8 ltac:(lia)); lia).
  rewrite E. rewrite Z.mul_comm.
  replace (a / 8 * 8 + i) with (i + a / 8 * 8) by lia. rewrite Z.div_add by lia.
  rewrite Z.div_mul by lia. lia.
Qed.

Lemma acc_zero_run : forall m a k,
  a mod 8 = 0 -> 0 <= a ->
  bytes_at segs m (shad a) (repeat z8 k) -> acc segs m a (8 * Z.of_nat k).
Proof.
  intros m a k Ha Ha0 Hb i Hi. exists z8. split; [| left; reflexivity].
  rewrite (shad_aligned_add a i Ha ltac:(lia)).
  replace (i / 8) with (Z.of_nat (Z.to_nat (i / 8))) by (rewrite Z2Nat.id; [reflexivity| apply Z.div_pos; lia]).
  apply (bytes_at_nth1 m _ (repeat z8 k)); [exact Hb|].
  apply nth_error_repeat. apply Nat2Z.inj_lt. rewrite Z2Nat.id by (apply Z.div_pos; lia).
  apply Z.div_lt_upper_bound; lia.
Qed.

Lemma acc_ushadow : forall m a n,
  a mod 8 = 0 -> 0 <= a -> 0 <= n ->
  bytes_at segs m (shad a) (ushadow n) -> acc segs m a n.
Proof.
  ltac2:(KReplay.run1z (kr_t_Shadow ()) [] "#%,>p%1p%2p%3p%4p%5p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1!s$'g002;Q10Q11Q15O1S16O1S17O1pB1!t-$8g002]S19Q19g003;S1:!s1&US1;f1g0045S1<!sf&=O2g004SS1>O3g0051S1?Q1>f2O2S1@Q1@g005MS1Ap,4segsf5g006_S1Bf4!t_$7of3O1O4g009BS1Cg009bS1DO1Q18Q19Q1CQ17O1S1EQ1Eg00:aS1FQ1Af4f3f2g00;<S1GQ17f1f0O3O4Q!sE%5!sG%O4!s3&g00;YS1Hf3g00<6S1Ig00<VS1JQ17f2O2O1O2f1O4O2!v+'KQ!t8-f1!sq%4f3Q1Hf2Q1IQ!sb%1!sb&0O4O2!tI+Q!tc%2f1O3O4S1L!s|%Q1L!s|&6!sN%!s|%6f5Q1Hf4!s|,3!s|&2!t`,g00=6!t\'f0O5f1n20010!s#$12!s-%0i203bs2pB0120i213bs1!s3$1i221a!s1$2i231m!s1$3i24!wb$!s4$4!w7$!wE-E!s%$KpB1120!s+$1!s+$2!s+$3!s+$4f0!xN'7Q1Bf6!xI$>LS1MQ17g00>kS1Ng00@9S1Og00@YS1Pf5Q1=!u\$3S1Qg00A6S1R!xT%AVS1SQ1;!sJ&S1TQ1>!z'$B3S1U!y%&Vg00BSS1W!t4%C3S1XQ16Q1TO2Q1VO3n!v;'!v:$S1Yf1O6!wF%!u#3Q1Q!wQ$!s>-H!sA+!w[&Q1Q!w\%Q1Y!x[%!sp/8Q1Bf7O1Q!ul$Q1NQ1OQ1Pf6!u]-Z!t208!t2&7!t20Z!t2'R!wA$!u}$!sj%S1[!u}$Q1VQ!uk$Q!uf&[!uf8!|d$CYS1\!t?'9f8f7O4f0!tS-:Q1Bf9!u,58!u,+!u&0;!u&&:!u&0!sa19!sa,!uA5!sC%S1]!uA9]!uA=Dhf<f;!t2&:!sm&^O1S1_!uP$!xJ$!ub+<f;g00FFS1`Q1=!tz$_O1O2!sq$FcS1a!{F$I!sv&;!sv&bO1O1!s@$!sp+>f=Q!sk$f0O2O4i251z!|;$5f0Q1bg00G?S1c!s1&]S1d!st$g00H>S1ef<Q1=f9O3S1fQ1?Q1>!t9&g!s4';f=!s9&h!#4++i!tS$Ug00HoS1jO1!}P$j!|i$I[S1kQ19f1O2S1lg00J9S1mQ19!sE$JWS1ng00K;S1o!s;'KfS1pg00LES1qQ1qg00LeS1rg00MES1sQ!sQ&Q1pQ!sG$Q!sB%iS1t!#8R$NTS1u!td$>O2S1vg00O7S1wg00O^S1x!sA$3O2S1y!w'$PAS1zO7S1{g00PaS1|Q1qO1Q1{O8g00QC!tA,rO2S1}g00QeS1~f0f2g00RWS20Q1Rg00S1S21O2S22Q1:!s9&Qf0f2O2Q21O3dg00T=!tj%f1O3S23O4S24i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x!#6,$9S25!sx$?Q1>f0O2S26!s3&!tY$7!wp%pB1!sR$8f0f=f:O2i2:7__arith!s|$:i2;6__sat1!s6$;Q1fQ1iQ1UQ!xE2T\S29!v0&!x;%Q!w^9Q!wY$Q!wI$U:S2:Q!w_&=O2S2;O4Q1zO7Q1}Q24!uq%!ue%!u\%g00UaS2<!zH+2=f0!ty%S2>!tr%O4O2!|]0=f<!{k%Q1bO2O4!t=$FQ26Q2<f0f=O2O2g00V=f1!sN'Pf!t-%O2S2?!sD%aS2@Q2<f1Q2?O2S2Ag00WAS2BQ2AO1O2Q!sE%2!si,?!si&O2S2CQ2BQ2C!vJ$WZQ17!s%$!#7&-CQ1BQ1HfBf4O2S2DO1!#3d$f0Q1VO3S2E!zX$X4S2Ff0Q2DO2O2i2<1b!xa$<O2f0Q2<f3!tO,@!tO-G!#?0%YES2HfAQ1=f>O3Q!~$,PfB!vq&I!~$'Q1efCQ1=f@O3S2J!sS-;fD!sS&K!~U+2Lp-0!vz$9!y76Z6S2M!sA$!~\$!tb$Nf1Q!yL&O4S2O!yQ,n!yQ9!yh@yQ2:g00ZTS2PQ19Q2;Q!~7&2Q13O!{_$QO3S2R!y{&S2SQ!~7+n!#3K9[7S2T!tE9{g00[[S2U!sE7f4O6O7!t-+!sj<Q2SO7O8O8!{Y;!~/%i2=4__x!#AQ$=i2>4__p!~K%>!w=,2<f0!#8>%!ue$V!#>#$27f3!#>1%!zb/f3O2S2WO2!x1'!~t/!s+$=!s+$>!yo%7fDO2Q1P!xi+Xf7f3f6O5!}7%!}4%i2?!#38$2!s6$?O2i2@3Hlt!tz$@f0O1!{q$GO1Q1:!u-$;!zM$O2Q1>O3S2Yg00\?S2Z!zO$Q1e!s-$f?!zl0;!zW$O2S2[!z?,\Q1e!tl$fA!sS2E!sS&]!{A,!z`1Q!#4l1g00\`S2^!zFU2;g00]DS2_Q1v!z$&O6S2`!xO;!u}'=!uv&ag00]kS2b!uM'c!#59+d!w'%!vy&3!sa%fBQ1H!~T&2IO2Q1;!~&+eO2O3Q2JQ2LQ2H!v;7P!v;+f!~V/FQ1=fC!ve2G!sP&gO2S2h!sS&2Z!sS$O2!xF$aO1S2i!tg&G!tg,1P!sd+jO2Q2gO2O3S2k!#J>'^HS2l!sJ$Q2!s6$oS2mg00_UO2Q2=eS2nO3!{4$hQ2<Q2g!#7G'og00`;S2pg00`WS2qfH!t8&reQ2rQ2ZfJ!to&!tg'K!tg0K!sU&sO2S2tQ1;!s8+uO2O3!u^'l!s=$Q!tV'!v4%2uO2S2v!ta$u!ta&Q2pQ2qfL!sk&weQ2wp-0!#5u,!s%%WQ1jg00b0S2xg00b\S2y!#@>$cES2z!s1&nS2{Q!s%$g00dMS2|O1O1S2}O1S2~O2S30Q!s^$Q!sY$Q2}O2S31!s:1{Q!s]$2S32!s9'|O2S33O3S34O3S35O3g00dlS36O2!|,'O3!|/,M!s\$!s+%Nf4!#7o%4O2S37O4f4Q!#8--3O2S38!#8--O4!#8,C!s=92`!#7L+!#8O?x!vO%eXS39!#8@&3:Q2_g00f=S3;!u1$!#8j03!#8m+!sU$<O3S3=!#9/+!sp'!sC$>!#Jo$zO7O8!#90A!tyA3>Q!~}/S3?!suC!#48V!u;&!wh$@Q2:Q3=!#4>'!t>D!#:N8!#;296O6S3A!ujB!tQ%:!tQ'!#;b,!s{97O6S3BO8!s$%!#;e@!#;]&A4__x3!s4$Ai2B4__x4!s4$B!#;q$i2C4__p!#<5$C!}J62c!#3$%1Q1HQ2Wf4!~`-!s@%4!#7N$3C!#BL,!{m%DO2Q!#7]&Q1Ff7Q2<f4f3O2O2f9!#<R1!#<^<A!s+$B!#<j$!s+$Cf0Q2b!#I8%@O2S3EQ1;fM!#3g$3FQ1P!s3+Gf@fMf6f;f<f?O!#=+$:Q2bei2D2H!#=B$Di2E2H!vl%Ei2F2H3!s2$Fi2G2H!#=P$Gi2H2H!#In$Hi2I2H!#9|$I!#9y-i2J!#>+$!sf%Ji2K1H!s1$Ki2L1E!w-$LQ2BQ2YO1S3HeQ3Hg00f`S3I!#L~$Q1SQ2e!#Xr&g9S3JO3S3KQ2B!#;`%!sD%!~-$g00gYS3L!sC-[!sC&S3M!sw-!#Vl$S3NQ!su%Og00hJS3Pp-0Q3Ig00i5Q3OQ3Mf0O6O3i2M5lemm!#\R$Mg00ieS3Q!th'f0O2Q3KQ1aQ1RQ3N!t5$!#I1'F!#VW%EO!#VW92X!#VP2f0!#V=22K!#V=9!#IU$f9Q3Jf0O6!tF-E!tF&DO!#Ww<!#A]$!tM/!tB/!#Yt&O4Q!wV0K!#X0$3JO3!w1-K!w1+RO2Q3L!sW-]!sW8]!sW&f0O!}K%MQ3Q!t+'f1O2Q3RQ1ag00jFS3S!vX7fO1S3TO3O2Q3S!ur-H!ur&G!ur$f0!uR41;!#?}%!uY&S3UO4i2N1n!tX$Nf1Q3Tg00je!t<&!t4$!v}/!#@L$BfF!v}%3T!v^5]!v^,!#Z31!tJ%S3V!#Z3'!s~+I!s~&H!v7$!sx2gO2S3W!u$&X!xl&5f0Q3VQ1c!s+$d!t'$Q1efGQ1=fDO3S3Y!#C-/!#A6%3ZO2S3[!#Dv%3\Q25Q28f0fHfEO!~D%!#I+%Q3YQ3\Q!#SI2!w483VO2Q3UO4g00kG!#R%6J!#R%%If;O2S3]O1Q2EO4Q2Ff0Q3]!#K7$012<Q3Wg00kaS3^!v>1!se$Hf:O2S3_O1S3`Q3X!sh$Q3WQ3_!~h$l<S3!w;%!vm'Q1^O2!w31Jf0!w#0!v2%b!w|&!v|%Q2Z!#EO$1e!vY$fEO3S3c!vq0I!vq&d!#K5'3eQ!#H^&O3Q2kQ2l!sd$Q3cQ3eQ2H!sZ$fFO3S3f!#H?/!#Ed$S3g!sr,hQ1efKQ1=fHO3S3i!tJ0!#Dw%3jO2S3!#GX%S3l!wu+!#72$!#7$$!#Er$3[Q2<Q3Z!s_&m!vN%Zf<!#Fp%!uD'ng00m>S3o!#Xq'3nO2O2S3pg00m[!#Ff+3pO2!sz$p!|c+FQ2!sv$!sA$1?!sA$>!sA%e!ur-q!uB0!ur'rO2S3s!uB'tQ2H!sA$fGO3S3u!sY,2s!vC,vQ1e!v'$fIO3S3w!sL,3FO2S3x!sO'yQ2Z!vT&!#Ij+M!#Ij+3GO2!sZ$!#IS-M!#IS-3x!uc$F!#IH0N!u3&zeQ3zQ2ZfP!s7&{!t5,Q!#Jy/Q!sG&|!#NU$!s5'}!tI,S3~Q2l!s@$!tL$S40!w<-}O2S41!tZ$}!sb%42O2S43!t`&R!s;&4eS45Q44!#@a$!#K07Q2x!#J23!s%%~O1O1S46O1S47O2!sL046O2Q34O3O3Q!#J8F!#Ie$f2Q37O4S48f!sF'38f4!#J+N!#EX9!#E=C>Q2:Q!#b#'S49!#E@,!#K?x3<Q2_Q!#J}%RQ!#JE/S4:!#H9Y!#dmAQ1wQ3>!u\+;Q3B!u_E!#Jd93?O6S4<!sdZ2SO6S4=!#Jpp8O6!#`}EQ3<!ux+>!#_TE!vqDg00n5!t,'RO3S4?!#h`'!sc?4?!z40O7S4@!#L$&!#L+J!#K|$!#Kt-!#Kl$i2O4__p!#Aw$O!~?:Ff4!#KU%!#4^%c!#Kt+HQ2Wf5!#L6-!#3e%f5O2f7O!#nW$9f6Q1>O3!#L0+2<f4!#LM%5!s{%!#LJ,;Q2<f5f7!#8Y&!#4^%of6!sY&7O2S4AO2S4B!#90$4!#]&$!#bK3!#M'[!s+$Of0!uC&F!t5%1;fS!#5k%!#Fz$!ti&4CO2Q4CfSQ1P!sH&fFf5f6f:f>fBfEO=!#AH$!uD0E!#7q+!#6i$O2O2S4D!uI&!#d9$O2ei2P2H!xI%P!s+$D!s+$E!s+$F!s+$G!s+$H!#=I73qQ3tQ3uQ3vQ3wQ3y!xF'!#c+2O!#pmIy!#4A/4?!#4A'!zHG!tK'!y+$0!yW$VQ3of0Q2VO2S4E!yb&!wh+f0Q3Gf@!#E&0!uY0!t:%!#PJ$K!#J=&jQ1^O3!#G`&P!#F5&4F!s6$!#CI'!#`;$BfJ!#GV53d!#HP'!#GP%1Q1bf0!t?&KQ3`g00nXfHf:fF!#By$!|K'!vz21l!#:1Y1{!#4t:3!#lr/1{!~g%!#xt$Q22Q2!u,$!wQ>!#lJ'FQ26f1O2Q!#wb0!{u%!#kf$<fIO2f<f;O3!wM/O4O6g010:!w<%g010TS4G!v[$WO2S4H!~U%1F!#CX&>Q4H!{F&H!#3V'<Q1;Q3_!|`%4H!s;%!#f-%!#Fo%!#J[&3Q2oQ!#Hh$3Z!u4&!t%'!x/$!#ne$!xY$I!t&+1HfJf<O2S4!#DQ%4Kf0!#JI'5Q3^!tn,3ZO2Q3m!tf,]!tf%!s>%!t\$3fQ3hQ3iQ3lQ2Z!#fO%!#C++L!#C+/!#H/%4LO2S4MQ3j!#DH0L!#DH/kQ2<Q3j!v8+pQ2q!#Yt&4NeQ4NQ2ZfO!t?2P!t?0!#Df%4O!#DE$!s5'P!tF1P!#h=44PO2S4Q!wc$P!tQ1!#E2%4ReQ4R!{Gs!#<zE!#BR,SO7S4T!#cZwy!#dh/!#cO,!#>2Y2:Q1y!#5r&4!#w2G!}G+Q4IO2S4U!xQ&1!#<-1!{Z+!|O%f2!wv&!#;-4f0Q1;!#9W%f:f=!}x'!{X-}O2Q42O2e!s@$!#9T@!#`1/!s+$JQ2Z!#QS-1e!#N++4VQ1gQ2v!#KU%4WQ!#sm9H!{%,4F!||&O3!#pm&!#:b5!sn1!tW%!st+J!#NM,gO2S4XQ3rO2O3S4YQ4VQ4WQ2H!#Rq+4Z!#OT+4L!#Oz'4[Q1e!}4$fJO3S4\!#P{/!#Nn%4!#xE'S4^Q2H!s>$fK!#u]1O!we0!#;J&!#MV035!#Ls%!#Mg/g011>S4_!s1&g!s-%2H!#nC&4`Q31O3!#Mn%!sN$Q4`Q32O3Q33!#Mq5!#Ms937f2!#MY+f1Q38!#M^D!#L%@:!#L%0@!#>f,!#oF^@!}\0!#M]I;!~?'!#qY$QQ2;O3S4aO3!ts,3!}e$!#Mv+!#H%T!xG1!zI$2!#@q$f3!{6$3C!#@-%!$Fj$`!#G{+1Hf4f2!#7J+!#F%@f0Q4PfPQ4OfBf5fN!#?y%:!{t/i2Q!#j^$!u7%Qi2R!s6%!#kn$R!s+$H!t^,<Q1`Q3!#{A$S4bO2Q4J!#Ax+H!$=D$2s!sF&c!#^K%!sd%;!#<c%Q1;!$4L&!#Jr$5g012fS4df=!sb%!}5&4ZQ4[Q4\Q4^!~%94Q1HfKf!t:$e!#BR'!t}'4KQ1;f<!t8&!#>O%1h!xJ$<f0Q2u!#=r'1eQ4e!tk&!~@%eO2!~$/Q1HfMf?O!#6A6!#={&H!#[a'!#[^,G!$$b-!$4~$Q3E!#\M,e!ss21e!~g$fL!sm%4Q!~m1!#H^Y!z{%4?Q!{4'!#9j+!#H^QQ1HQ4EQ1`f1!v&&!#j{$!#H[/4OfC!#H[<!z%%!yw%!s{,3of=Q4XO2Q4bO2f=!#7O&!sB&>Q2tO2S4fQ4cO2S4gf>O3g013GS4!xB$19p-0i2S1y!tU$Si2T1x!s1$TS4ig0144S4j!sP+!sK%!t1%O1Q!s@$p-!#vb%O1g014[!#RJ'g0159S4kO4S4lO4S4mO4S4ng015WS4oQ4iQ!s4$6MS4p!t134mQ!s;$p-0Q4lg017D!s1$kg0185O3O4O4O3!#PI%?!|1'!um&?Q4MO2Q1`Q4!#DS$O2S4q!sK%!un'Q1!w@%<!s+$2S4rQ!u_'!sA+!u_1!x<+O!$4s%O1O4S4sO4S4tQ4oQ4rQ4tQ!uB'!sl,4s!s;-!vH+8f!si&!u?$!u<$4qQ3P!sL19U!tP&qf?!#sO$=Q1=g01:DS4!$Az'O:Q3jQ3jQ!s9%3jO2O:!zE$Mf0!}{';Q4f!#3j%vQ!~-'3j!~-'S4w!sP&4fQ4wQ1eQ1HfLf>O2S4x!s_&y!~I'x!~I5Nf@!~I8S4z!#?A&H!#>3,{!#=^/N!s_0S4|Q1e!$8p%S4}!#V'%AO2Q2\!sI'~Q1efPQ1=fMO3S50!~X$!$[a&51!wL+!s%$!#dz030Q34!#dJB48!#=Cg>!#=C0:!#=CK!#IN_!#bD'!#=_J!#^K$!$'p+!#=;h3!#=;%2O2!#M#$27Q2<f1f4!#QW&3of2Q2WO2f4!#H36!#=86fQQ3}Q3|fDf8fC!#=8/!#61<4vg01;0!{j%Q4yQ!zT+4{Q4|Q4}Q4~Q50Q51Q3{Q3~Q40Q43Q45Q44Q2ZfT!#3F$!#P&'U!#P&/U!z~&Q1;!s2&S52!#P#0U!#P#45!u{&5!|F'!#O|%V!sh&3eQ53Q2Z!#rY%Q2iQ4Y!sx,J!#RA/s!vm$r!sp1!$:r%54eQ54Q2ZQ1HfZfL!}_&!uD+Q1Hf[fMO2S55!uN/Q55!uO,!s3'S56!uP0!s>%!uQ36!uQ&6!t_0Q1Hf\fN!tN&S57eQ57!#dJ6!}p:!#ol147O1O1S58!$NK$!sI-58!s7+30!#I#%!#otH37f2!$:o%6O2O4f!sE1!s@%7O2f5!#IM,3!$;:~!$;:1!#Hw$!$:x;4O1!#CB$:!$:XM!#lWP9O6Q!#qZF!#pV[4;!tI;:!#`+0!tF:!#o}C!#oa[1{Q!#nt/!#8bV!#rg%@!#Ntg:!#Nt8!#o10!#o7Xi2U4__x5!s4$Ui2V4__x6!s4$Vi2W4__x7!s4$W!s+$!#oa%!~+?!#oH04A!#N|$!#H|&Ff8Q2<f!#38+!sT'7Q1HQ3Df8!#ov68O2f;O!#ov&9!#ov45!#oC%6O!#ov1!sg&!#4X$f6f:!#5?$!s;$:!sx+:!#eA+!#Ke$of9!sx&!sW$S59!#5A%9!#@S/!s+V!#pL<U!s+$V!s+$W!s+$!$>c,<Q1;f!#d|$S5!$h7$!#7+&!u=$Pf^!s;%5:f]f^Q1;!s7'1P!s^&fPf9f;f<fEfHfLfOf[f\OB!#<H$!uq0O!#;:+\!ue&O2S5;!uy&!$he$O2ei2X3H1!#L=$Xi2Y3H1!$?=$Yi2Z3H1!$?>$Zi2[2H9!s2$[i2\2H8!s2$\i2]2H!z]%]!s+$!#qWS!s+$!#><%!$82$;Q4!#T3$Q4dQ4f!#S=&!#>I?!#SI6!t$04O6!#Ns%H!t0$!#Rp$f0O6i2^2Ea!sA$^!s+$IO4Q!#l2%bO2g01;S!$4K$g01<?Q1<!$K\+S5!#T1$!#b#%5<O2S5=Q1g!s7%g01<gQ!sJ&S5>!#G^'5?!{C'?!s^,@g01=DS5Ag01=`!s]%f1O3pB0000i2_2H!$A8$_Q5@Q5A!sc'>!{0-12_!#V_%!vH$f3Q20Q2mg01>D!t8'O2Q5=eO1Q5?!~M$!#i@S!#hL,!#F{^g01>e!s4$uQ19!ti$Q16!#;S+7!#gRF4U!#F,,!v&$!v+09f0Q4]f6!#T_/Q!yB;Q!$7D,g01?HQ16O1!|6$O3!#uL&!#R3$i2`2H!$l\$`!s+%i2a2Hr!s2$a!s>-!s2%ai2b3Hge!u/$bf0O1i2c1si2d1ln200112c01021112d1112N!s]$ci2e2Hi!s\$ei2f1!s1%f!$sL0f<O4ei2g4Hacc!s^$g!s+'0!tg$h2H!$s`$hf1f0O2n2011!$FF$12!s/&i2i2Hb!s^$i!u_%!sX$ii2j2H!$Bu$ji2k3Ha0!s3$k!zI%!s+$N!s+$!#QW$3o").
Qed.

Lemma acc_sub : forall m a n a' n', acc segs m a n -> a <= a' -> a' + n' <= a + n -> acc segs m a' n'.
Proof.
  intros m a n a' n' H H1 H2 i Hi. replace (a' + i) with (a + (a' - a + i)) by lia. apply H. lia.
Qed.

End Intro.
