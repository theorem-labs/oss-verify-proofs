(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/DeflateTaintStored.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 5 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import FlushBlockModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import TrSmallModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import Trees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateOverlay.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflateRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflFastM.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflFast1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeI1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeI2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflStored2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflStored4.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflStored5.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflStored6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflStored7.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeI4.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeL0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintBits.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintLz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintBlk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintTrees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_DeflateTaintStored () := KReplay.lz_vm "#$cfI47Corelib7Numbers7BinNums1Z00!sD,4Init9Datatypes4bool00I99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1Z<DeflateState=d!s3%_state!t4n?!t4&TaintRel3REL00C56Stdlib6ZArith6BinInt1Z2leK!v=?1C!uux<cs_avail_out!t1y7ds_strm!t+y:ds_pending!vz>!uQm5Trees8bi_flush!tB<3pow!x?@2!sD=8positive!sKI3!tS=add!w=y>!w=,!yPp6ZIface7arr_len!u3~!u3&buf!#4#15Logic2or!#4A3!s@&eq!s@:3and00!u&l@!#3H-Bits<!z4'_rel!t5}2Bx!t'}C!u:+!wH'le!t<l?FlushBlockModel:k_!t='!#94x5cstrm00K!#:Z@1!uX~eep!#6^$K!zk;1!x<}A!tM%!~hw!{d>!~wo!#==27r_clea!t/}5!t,%!ws76eq_sym!tI|?!tI$_eq_fieldT!tS88eq_ind_r!#9L<eqb!sC=ltb!#8\r6wrap32!#8[x;set!#?$'!t0x8set!#A8}?!u7-!#CL|>cset!#DY~!t3,tota!#Ef~cs_emi!#@Bs9arr_slice!{fx64!v,y<cs!w8-!~5<su!~R=8ltb_spec!#O%;8BoolSpec!#Lp=3min!t1=min!t1$!sH<>pow_pos_nonneg!#C#74True!tQ>:pow!sf&!#=h<list02I4!sj&9micromega:ZM!s1';!t#%!wk$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!#Km?3!t6K2!vP<3nat!sEC1!vBN1!wbB1I!sFA!wV76VarMap1t!ug8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!w5C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!wX8!t|36!sJF5!sJF3!sJF4K!v8L1!{Y>5PExpr!|vF3Op2!z%?!vc$1!smI3!sm<6option!t^K5!xb<8B!ut&!sH6!|W-CZ!sT$Checker_sound!sXA=!sX0!sR6!{G&4find!#WUF1!#83<eq!#9>A7reflect00!#F:73not!s?89False_!tp$!z$D7!yUE1!#9U75!t4$!#UXm!#I729aeq!#?Iq!t134r_pb!uwE3!xw+!x3&:!s,%_dec;Z_lt_le_d!x846Specif7sum!#fS$!#Qk8or!}04!s@,2!#A>{et_out_rev!uT+5Lists4List:rev_appen!#_:y:cs!tN+!t/k!#SL38rel_upd3!yX|Crel_!#KZz!#R13!t;2!t7|<!t7'!#O/o!#JY&!#R?$_id!}0E7!#C5=N!|'n9!uw&Lz=!#`>/!#NSyds_wrap!#eH9x!#r}>pro!#eMn!#Ut0!#p-'inK!tPA!#qXy=!#Rr,in!#5R~next!t1|:!#V>$dler!vF~!wr+!t2y8cs_inp!#W@z:cs!wKt!}},;!wC$32_upd!v=}!xPq!u4,9crc!u2~!~G$!|s'!#jh9x!#?{93an!~\o!#8b%3ar!vfm5ZProg3blkI!#KPB0K!}Uy!$&F01!#iw;i!#B=m!yU,8read_bufK!t&u6rb_dst02C:!t&jB!t&&TaintStored9!s,%Rel3HWc!v@l=RefDeflSafeL02SI!t$z8SI_factsI!t-sateRel3dwf!$13m!u3/I12DX!t&}SV!#@Jz9ds_w_size!t-y>ds_lit_buf!t3}C!$'20!uE%!#gi<ul!tUy<ds_lookahea!$/y}block_star!#?Iy;!$6K$!t0~!t0$ym_nex!#A]zds_matches!wP}windo!|L~!vF$bi_valid!~^}bi_buf!t-}inse!y`{=ds_high_wat!#E&m>!#6~&tored67st_w!#E,n!#:705df_wl!#8/}!zf$!t-l!$-+3r_wi!$/3|3aeq!#7t=ax!sC<7add_0_r!ti}WHIC!#UH;negb!xCy?set!#8V/!$08<e!tQz:set!~8~te<!#_/%!#9}}!u:$!|'r!#7f0set!#9}s!$F=-!#4Bn!s~&8arr_bl!$-zm:!v1&Blk3MIN!$+Q=e!#r9$!vItzlength!~f|!#iE'!#Bzv!t;3>!t;'!}4r!t63@!#iD,!uH~!uH/!#:G~!#lw-!}Is!$Cg3aeq!}R$!$3q<ax!{Qq!$G]4!$8y'_!{d%'!ue|=aeq_blit_self!#n]D4!sIE5!$L\A!#o&l!#X+2F!#=g<andb!sD<3fs!|0m!#EV19st_slide3".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Lemma flush_pending_rel0 W C B bnd ms pm s1 s2 :
  REL W C B bnd ms pm s1 s2 ->
  0 <= cs_avail_out (ds_strm s1) -> 0 <= ds_pending s1 -> ds_pending (bi_flush s1) < 2 ^ 32 ->
  ds_pending_out s1 + ds_pending (bi_flush s1) <= arr_len (ds_pending_buf s1) ->
  (cs_avail_out (ds_strm s1) = 0 \/ (ds_pending_out s1 = 0 /\ forall i, 0 <= i < ds_pending s1 -> B i)) ->
  REL W C (Bx B (ds_pending s1) (ds_pending (bi_flush s1))) bnd ms pm (flush_pending s1) (flush_pending s2).
Proof.
  ltac2:(KReplay.run1z (kr_t_DeflateTaintStored ()) [] "#%Wyp%1p%2p%3p%4p%5p'2g0000S10p-0pB1000Q!s2=g000NS11Q11g000nS12Q12g002TS13f7f6f5f4f3f2f1f0O8g0043S14g004OS15g004mS16g006PS17f2O1O1O2Q14Q!sD$7nS18f3O1O2g009OS19Q18g009kS1:f4O1O1g00;Cg00;`S1;g00<>S1<g00<cS1=O1O1S1>Q1;Q1<!s%1!sB&?O1S1@!s2%AO1S1BO2S1C!tS$g00=HS1Dg00=eS1Ef5O1Q18Q1:f5!tx%g00?JS1F!v'%@bS1G!sA$2!sA$BGS1Hg00BaS1IQ10Q16Q17f6!t<%JQ15O3g00C;S1KQ!sH&Ef6O1!s@$!s5$K!v&%f0O2S1LQ19f0Q18f7!t2%f<f1O1!wV%i201ipB1120!tM&CVf=f<f;f:f9f8!wU%O9Q13f=f<g00E=S1Mf;!sv&!uO&7!uO$3!sZ%!s7&Q1:!u'$8g00FZf8O1!tg'8!s3%!sO$8!uM%N!x-&NQ1D!sG+>O2!tc&HHS1Og00IlS1PQ17g00KJS1QQ1Qg00Kjg00MNS1RQ11Q1QO2S1Sf9O7!v=$PQ17Q1:f9O1O1Q17!s/$3Q1O!vX%Q!sl'MhQ1Sf:!s\&!sA%:f:!s\%E!s/$3g00OTf;O1!sJ'F!s+$GQ1:f;!zE'!s:&!s7$2O3Q1:f<O1Q12!s0,g00Q;S1TfDfCQ1MfBQ18f>!v3$f!vh%Af@f?f1f0f6O9!t<$2g00R\S1Uf!t`$Uf0!t`&T;S1V!u^%f2!uY%!{H%TWS1W!s?'f1f0!tR$R!s8&0O1O2i211spB0121O6O4!vO+!t2%!|j%3g00V@S1X!sA&3O1!s0$3fGfFQ1MfEQ18fA!u4%4!u4$DfCfB!wS$2g00V^S1Y!s4$0g00W;S1Z!{;&!}B$S1[g00WXS1\!sh'1S1]O2Q1[Q1]n010!s#$2!#3k$^Q15O2f4!t,%Q1Y!~;%XoS1_g00ZQS1`g00\0S1af4!yf$Ef4O1Q1^!yd&]VS1bg00_;S1cg00``S1d!t]&g00b>S1e!x2&!s^$!se+4O2S1fg00cXS1gQ!~B$doS1hQ1f!t/'1O2S1ig00fRS1j!u^$i!tK+O2S1kQ1j!{c$k!s=+S1lO!}u$2Q1aQ1l!s1&l!uq-101!v#01!uu-1!t{$ZQ16f0O1Q!ve%3!ve%mO2!s>+m!vi3n!vi%3!vi/Q1_Q1`Q1af3!vZ&!x^$nO2O2Q1bQ1cQ1df0Q!vA+!sE$!sL+!vA$oQ!v<$Q1hQ1o!sd'!v7$pQ!v2&p!s{+O2S1q!v2'q!s=+S1r!v2/r!s1&r!v2?O8i221c!{6$2Q1V!tp$!v%$Q18!|&%W!s:'f2f1!{v'!s8$!{v$!{q%S1s!{t+0!sa+!vr%3Q1X!s<&!y+$0Q13fHfGQ1MfFQ18fB!sR%5!{o$E!~@%!wq6Q17!#8^$S1t!wy&!s5&uO2Q1tQ1u!wu3v!wu%5!wu95!wu&5O1Q1v!wu0!t:&!wz,!s3$!sQ+!wz$w!wz-w!si'!wz$x!wz'x!t$+O2S1y!wz'y!s=+S1z!wz/z!s1&z!{-StQ1\!wV%!s2,!v'3{!~e6!v',!~V0{!v'A!~B/{!v'%|!v'-|!si'!v'$}!v''}!t$+O2S1~!v''~!s=+S20!v'-20!s1%20!{#C31z!zD$3!{#'!ti&!|q&W!s:'f3f2!{#-E!{#/!z|/!s^&!sl$!z|,!xk&!z|$IfHQ1MfGQ18fCO!z|$6O1O3S21fFfEfD!wj7J!zs&!#?~$2!w$$JQ22!wn223!un$S24f6!wq96!wq&6O1Q23!wq46!wq/!s3$!sQ+4O2S25!wq,25!si'1O2S26!wq&2!t$,O2S27!wq&27!s=+S28!wq/8!wq&8!zvF24!}F?f0!uID5O1!sL%!uD$9!uD-9!uD0:!uD':!uD0;!uD';!uD-<!uD/<!uD&<!z7A!z2'!#=|&BO!#=|&IfHQ!xx?!#9T$!xp%!s2'!xt3=!xt&>!xtH=O2S2?!#9f9!xr/=!vT%@!vT-@!sg&!vT%A!vT'A!s='!v?$B!vT'B!s=+S2C!vT/C!vT&C!xrG>!xr=!u=<5!u=5D!u=-D!u=0E!u='E!u=0F!u='F!u=-G!u=/G!u=&G!xkF2!~z,B!~z0!xk@Q17fC!~b%H!xs%!s-$!xo3I!xo&J!xo?f0Q2IO2S2K!|@2C!~c2!sO%!vS$L!vS-LO1!sg$!vS%M!vS'M!s='!v>$N!vS'N!s=+S2O!vS/O!vS&O!xjGJ!xj>!u=@5!u=0P!u=-P!u=0Q!u='Q!u=0R!u='R!u=-S!u=/S!u=&S!~WL0!#?l%!xjI2Hf0!x]$f0!x\3T!x\&U!~MCCO1Q2TO2S2V!xaB!sT-!vO$W!vO-W!sl&!vO%X!vO'X!s='!v:$Y!vO'Y!s=+S2Z!vO/Z!vO&Z!xfGU!xf>V!xfB!uB3[!uB-[!uB0\!uB'\!uB0]!uB']!uB-^!uB/!#M<$Q2^!xkI!~-1B!~-%_!#Ek&2Q!s2+!xX1!#O8$foQ2H!#>J&2g00gQS2`Q19!s=/!#UP%6O1Q2HO2!yW%!sD+O3!tL,D!#Sy$!#WV%Q11Q!ss%!sD%E!tj%aQ!#U|$!t#+8O1Q2aO2!#A,&1Q10f1!s[&G!s[%bQ18f:!u;3g00h5S2cQ!sF+O2S2dO3f1!tE,F!sh%eQ18f9!u]&hRS2f!s\1gQ1HQ1K!ur$!s>,!tb&2dQ2bO3O2!#XW+:O1Q2b!sH/!sZ&!#=`%hQ2c!tP&H!tP%iQ18!#VY$S2j!wF%i4Q1>Q1BO2S2k!u%$5Q1>!v8&5!s?$!s<'CO2!#[?$!s+%S2l!sK'>O2S2mg00i\S2ng00j8!s|%f1O3pB0000i242Ha!yI$4S2oQ2mQ2n!sf'!t$/!sF$pp-0p-0!wS$!y?&j\S2qg00k<S2rg00khS2sg00lTS2t!sI%m=S2u!s1&f!s-%nG!#_^$2S2vg00neS2w!s@%oNS2xQ2xg00omS2y!v@%zO2S2{O3Q!sM$Q2yO2S2|O3g010LS2}O2g0118S2~Q2rO1O3S30g011XS31!s8$g0128S32Q10Q!s+$g012VS33Q10f3O2S34f2g0134S35Q10O1O4f1Q!s2+g013RS36!s5$g0140S37g014TS38!s;'5?S39g015^S3:Q3:g016>S3;g016^S3<Q!sQ&Q39Q!sG$Q!sB$7BS3=!sB;fS3>!sB7f5O6S3?g018JS3@!se:8nS3A!ud%9YS3B!w}$!#cz%2S3Cg01:<S3DQ!sA&=O2S3E!ue$:cS3FO7S3GO7Q!tn9Q!tF9Q!tA$!sy'?O2S3Hg01;CS3IQ3EO4Q3FO7Q!uN:6O6S3JO7O7g01;jS3KQ3:O1Q37!tQVEg01<LS3LQ3H!tF+!sw'!s`AQ3DQ3C!s[&S3MO8O8g01=3!s\,;O2S3Ng01=Uf0f2Q1S!~R$1g01>Gf0f2O2Q1QO3dg01?!#fE$5f1O3O4S3Oi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!}a$8i294__x!#P%$9i2:4__x3!s4$:i2;4__p!sP%;i2<4__p!sP%<!}v2!#50$f3!#4Y$f1f0O3S3P!#4|&f2f0O2S3Qf4O!uB$9f1f3!#50&f2f3O3S3R!#4+-pB1128!s+$9!s+$:!s+$;!s+$<f0!sa&3Q18f?!#Qs$!#75&L!~I$3S!sA'2!s/&f3Q3Sf4f5O7i2=7__arith!v4$=i2>7__sat34!s7$>i2?!s7&5!s7$?i2@3z33!s3$@i2A3H!s3&Ai2B1H!v5$B!#_2$4!#8W%Q2eO2Q2gQ2hQ2jQ10Q2kQ2lQ2oQ!#5X3Q30Q!#3i%!#3^$Q!#3Y$2O2S3Tf1Q34O4Q!#3>%!{&<!~x8!}']g01?RS3U!~F+VQ3L!}0/?!~1>JQ3GO7!|6/!}/XQ3IQ3V!}&4!|U$Q3NQ3O!{_%!{S%!{J%!{B%!{:%!{2%!{&%!zz>Q19!zd%!zV%Kf4Q3P!zk%4!zk&!z_S4!z6&Q3S!{Q+3Q3SO!zF$!zx'!zO%!zD%!z9%!z-%!z#%!yx%!ys,i2C1bn200212C!#@6%11000!s'$i2D2b0!sZ$D!s+$C!tE&0Q2c!#B10g01@7S3Wf!#DF$g01@YS3X!}w'Q15O3S3YQ1Y!sH&O2Q1Yf2!#Dt%1Q!sR+3!sR$Q13fNfMQ1MfLQ18fH!#C,$;O1O3fKfJfI!#G8$f1f;!#GB8;!#Im%HO1f5O2S3ZO!#GP0H!#GP-;!#GP$!sS%4S3[O2S3\!#GR+3\!sm%!zv%!#G:$6Q3]!s<&!|e$^!#GP%3^!s<'S3_!#GO,3_!s1%3_!#IkDf1f:!uN9:Q!u@A:!u@2`O2S3a!u@-a!u@/b!u@'b!u@/c!u@'c!u@,d!u@/d!u@&d!#Ii@f!#tk%f4!xo&ef@i2E2L0!zA$Ef!#@-$A<S3fQ3eO1!|K$!#Eu$i!xv&!#yo,!u^$!#yo,!#ye+I!zD$2fN!#ye+!#y`&Q1IQ31!~o%!x]3IO1f6O4S3g!sA,<!sA2hO3fA!tR'6Q17!t;$!tW%g01AU!t/8!sl&JO1f7O4!s>,=!s>0S3iO3Q2f!t#&J!#9`$jQ18f=!#9`$!#IX&!s;0!v?%c!s;/S3kQ3j!#Ig0=O1Q3j!sW+3k!sT'!#a]$!#Id'K!#Ls&>!t,%!#9N5!#570!s%$2qQ2rQ2sQ2t!s5$!#G#$x!s%-zO1S3lO1S3mO1S3nO1S3oO2S3p!sZ03nO2S3q!s:1mO2S3r!s:1lO2S3s!t8-y!up%tO3O3O3S3uO3Q2}O2!tj4u!s+$vQ3qO3S3v!s=&!t-,!sF+sO3S3w!s='{Q2|!t$%xO3!t&:!st53w!sw-!tj&!sc43u!s7&!#J7&!sL&!#=J1!s+/3!|W$O2S3yf5!#Ix+f2Q!#J8/!sY45O2S3z!sY03!s2,S3{!#>Gs!#Gg87O6S3|!#HjF3UQ1?!xJ%}Q3D!#>`+!#IhZVQ!#IX-S3~!sVB!tD%!#>d&S40!#?_Eg01B4S41!#ARYQ1@O2S42Q3Dg01BXS4!#Hg%O2S44!uv'6!#A4_!t+$Q3}!#A437!xMP!uB@C!#B?1!xz98O6S45!#CSeDQ!v;+S4!v<b4!u1$!#Mq'4!tl-!u<99O6S48O!s$-!#DpLi2F4__x4!s4$Fi2G4__x5!s4$G!#E4-i2H4__p!#MZ$H!#74;!#MG$5!#<]&f0!#8Y&3Q!s:+2!#8G%3eg01C;S49!$;/&!sG$5f6!#<^%4f4f5O2f9!sS$!$7G%6O2S4:f=!#F31!s+;!#FK6F!s+$G!#FW-!s+$Hf0Q49!#:T%BO1Q1DQ18fOO!$6W&!#NK+OO1O1S4;!sP&O2f3f<!s]+!sZ%4;f4f7f;fFf5fKO>!#G3@O2i2I3A0!#?y$I!#N1$!#?[,I!#?[;J!#?[%O!#?[6!sh-J!sh<K!sh&P!sh3!#?:7!#>z%KO1f8!#?:->!s>0O3!#R+&Q1EfL!tJ<N!tJ&S!tJ5!#ke$5!s+$!tV6AO1f0f<!tQ/B!s9'O!zg%3Q1V!s_8Q15f;!s`/@!s:+g01CXQ1MfR!tm&Q!$7Q$O3S4<!se+!sX,g01E;fTfSQ4<fQfPfOfAf@fFO9!#B0+N!yE%=!sq'2S4>!#B3+!s>-!#B3+!sS0?Q4=!#B30AO1Q4=!sW+4?!tt+O2O2S4@!sj$!z^,S4AQ!#B00!#>2&!#>&+!#<z$!#<s+!#4TD!#5K'!#3w:!#dY&5O2f0!{gAQ4>Q4@Q!tv4!#D$K!#@{'pO3S4B!s='|!sF4rO3S4C!#A]&sQ2{O3S4D!#AW7!sK%!st54C!#B3'!#Ax3!#At8y!#AX2!#A#t|!#?6GC!#@TC45!soH!#ai&!#X]F!#?w946O6S4E!#<ne!#?5'S4F!#?8w!#CC$!#dU'48!#>ua!#=~%!#Cd+G!vbD!#esI!t$&!#E>'4H!#>ZX!#>R$!#>J4!#>BQ1!#4h%f6!s9+3!#>A&YQ!#><&S4I!sE&2!#>?,5f6O2f:O2Q4:!s%%!#>6y!#6T$FO!#>3&SO!#>3&S4J!sD/6Q17fS!#7v$KO2S4LQ19Q4K!sG&O2S4M!#^D$!sU$!sp%4Kf@f4f;f?fJfOfP!#>KB!#5b@!w74!#5h:!#Rj,3oO1S4NO1S4OO2!#5R&p!#PL+!#Pj$O3S4PQ2}O2S4Q!sv&!s/+!t#24NO2S4R!#Q7?!sU%{!s8'tQ2|O3S4S!#Pw&!#S0:!u0'4OO1O2Q4P!#6e5!#6iA3Q10!#D\$T!#QH98O2!#QE2!s>$7O2O!#he~!#he5!#hP$!#Q+'!$Y,'4UO2S4!#L5'40!#Q1=!#J;8:O6!#7sF!t2+!#7sG!#7WC!#7&E!#N}BD!v-,!#kq&!|l$W!#PE~HQ3I!v&,!vr;;O6!#PBb!#ya&!uQ0X!#PW/!t/_g01FYS4YQ10Q4XQ4VO3!uP$W!t&f!#9V&!#y$P!tZ&4Q3EO3S4Z!#RC/!#:>-!#:B\i2J4__x6!s4$Ji2K4__x!sZ%Ki2L4__x!sb%L!#:l/!#6R@!#pU,4!#H=&f7!#Q{$Q1Kf8!s9+4!#:s%!#:g,9O!#y2&4!s2%KQ14f7f8O2f!#I3'f:!#M1%4Q1Df;f:O2f<O!$-I%f:!s0&DQ15!s^$9!$-N0!#;ViJ!s+$K!s+$L!#;h-f0Q4JQ4Lf3!$`5+S!#Kq$E!#;l$!#;01!sM,FO1O2!#;?'GfJf6fMfOOB!#;CA1!#P2-f<O2O2g01G<!u{&!|9$[Q18fPO1!sA%cS4\Q19Q!s=-!#=J%PO1Q4[!w^%!sI$!sj%2O2S4]Q18fQ!sS-QO1Q4]O2Q1HfV!sP&3O2S4^O!$e`,RO1Q4^O2S4_!tB$^Q18fE!#Q}$O2f0!s;,R!tn&HCfW!su&4O2S4`O1S4a!sx,!vW$`!#V^$4`!#?0'O2S4bf5Q4`Q2f!#?I0c!zV&4M!#P@,!sG/dQ4K!#P@&4L!#P4&d!sH'!#P4%e!#kD+T!#kD&G!sg%fQ!#?a3!{x&!#PF3!#<A$T!$2--!#<&C!#31?ZQ3L!#^@-g!#8:Y4H!#7h:4O6S4h!#4j-=!#5^Z4Z!#=4'g!#4x$!#4lK;!#4#,!zX'0O2f1!#U@+!{U$f!#UQ,5!z`&9Q4]f!x5$!~H@;!zN$f9fEO2Q18fXO1f9f5f8O5!}<AO2O3i2M1l!tx$Mf0O1Q4_g01H]Q4aQ4bQ4cQ4eQ!y?>!s%/!#nm2!#EP'sQ4SO3S4iO3S4j!#EQ%k!#EQ&k!s_4rQ4D!#TT:RQ4j!#DWT!s1$4Tf6!z},!#D_4z!sE/!#nw-!#DV~!#DV4H!|$$!#@-+!#?JG4U!~1%l!#Td1!#UUZ!so&!#D`N!twAE!|V$!#>_'CO3S4m!~\+n!~\[7!#E;DL!#V6+!#Wj[!#H+F!#pHi!st&l!#BX3!ux:n!x7Bm!ye0!#Bf-!#U|]J!#523!#B,63!$=U$!#la%3!#Uz25!#m='14f!#=+&!#5i&3O2S4o!sl%6O!sn,7!#B#$!#mg18!#BY,!$l`$!#m\%p!#6F%pf7!#6F5!#AzZ;!#VL'K!#V-'X!#O3$qO2f3fEQ4q!sE&f9!#7:&4f5f8f@fDO<!#7>A3!#77+n2001121!$5E$12M!s'$!sN$1Q1MfT!#A8&!$ht%4[O4ei2N2Hk!sk$Ni2O1!s1%OO:O4Q1EfNO1f1O6i2P2HB!sA$Pi2Q2PO!s2$Qf1f0O2!tG$!$01$!tM%!v?$!$74&!sD-!$7+,Q!#l2,3`Q3[!$jx$!s9+h!#ko+3fPfOQ1MfNQ!#oF$Q!$+`&fMfLfK!$3X8=!$6$%!$-S$2S4rO!$3f0JO1Q3iO2S4s!$3N+4s!sU%!#5y$t!$3N%4t!s<&2O2S4u!$3N%4u!s<'S4vO!$3N+4!$sm$Q4v!$3N0!tv9<Q!th7f0O2S4!$sY,4w!tg/!$sX&4x!tg/!$sW&4y!tg,!$sV-4!$sV%4!$sV1!$Wl%MQ1TfOfNQ1MfMQ!$4-$Q18f<!#oT${fLfKfJf<f;fA!%&1&Q1U!$2t$U!$:d$!$y&+=!sc+!$y&+=f<f0Q!$xj2<!x@-!$_++>O!$_+&RfQQ1MfPQ18!#s@$!$FK%fO!$<;$!vt+j!sA&f9O2S4|!$$5%}Q1a!w5,?!y,&L!sM'~!wC'g01I7S50!$GD%g01JZS5!tS%!#rv&?O1!sc,4g01K9S52!$Gv'!#4e$!$uO'!s<&f9!w}%Q1jQ3S!s4$2S53O2Q4|O2S54!w\%54!yE<jf0!t{$55!x:+!uG+>Q!u9$!sv$55O2S56!sv&6!sv00!$]B'3W!vI&>O1f8O2S57!sX%!$@<&Q!s7%3Q1Y!s1&2O2Q4}!$@`-!si&@O1!#QJ$!$@l%UfTQ1MfSQ!#{p&!#sw$3S58fRfQfP!$>G&!u:0B!w[&OO1f<O2S59!{x+!wV%OO1Q!wQ2B!wQ%!sY%4Q!wL%O!wL8!s<$f<!wL,4;!#PV$S5!u2$j!tu&!tJ%;O2S5!$rR$S5=Q5<!w]7!u72AQ!u%$!su$!sg%>!sg&?Q5>!||3!$?#&!tH&AO1f;!vb&S5@Q1T!ve$!vP'fBfAfGO9S5A!}&,!ut$U!#z#%5Bg01LZfVfU!#865O3S5CfS!|U%afC!w2&PO1f=O2S5DO2S5E!wM%!s3%F!wB0P!wB5C!wB%!si%!wB'P!wB8!s<$f=!wB,!#;I$!s=,2S5G!v#&C!ta'HQ15g01N=!uI$!u4'fC!tp$fHO:S5IO<Q13!sF0!wX,5EQ5GO2S5JQ5HO2S5K!|F25F!sG&L!sG&M!{L%8f0i2R2RRpB212Ri2S3EQC!s3$S!{E'!{0+5=Q5?O8S5NeQ5Nei2T1e!|q$Tf0O1Q3fQ5@O1Q5AQ!wg$Oj!t|15JQ!tM$g01QS!sA2E!tp%Q5IO:O:!u_45KQ5MO8!#|2%R!tn;<Q5>O8S5OeQ5Oei2U1n!tn$U!$M;$V1rn10212C12V01!#>s$T1112U!sx$!un%V!#7B%f0O!#C{$B!t=,OfNQ!#8f&!#:|:!z+%!$EO$2S5PO2S5Q!yw0I!yw+3h!yb&I!yb'S5R!ye,5R!sl%O1O2S5S!yd&5S!s<&2S5TO2S5U!#;M%5U!s?,V!#;M,5V!#5w%V!#=6F;Q!u&%WQ!t+%X!t+'X!t+,Y!t+/Y!t+&Y!~U3S5ZeQ5Ze!vXF!v@+!#>O$IO1Q3hO2S5!$oO,5[!v+/!$oN&5\!te,]O2S5!$N~&5^!s?,!$N~-5!$N~%5_!v+D5WQ!sz%`!sz'`!sz,a!sz/a!sz&a!uz3eQ3gf0O6i2W2ES!y`$W!zR$Ef0O1!zM20!zM7i2X4Hlen!s4$Xi2Y3!s3'YQ1ug01S9Q!$w'%!#]F8!#U|&4i!#Uq1!#Uk2!#U&$f1Q3T!#U,E!#Tn9~Q!#\G0!#RoYLg01TSQ10Q!$Ax%>O2g01U6Q1!$1]$!#R}%5b!#QmCG!#P6CHQ5b!#Od&!#]TWK!$[V$0O2f!$cP&Q1CO2Q4oQ1KQ!#Nk%!s9$!#N#9!#]M5!%K~+DQ!#e9$!$<6'!s4&!sE$f<f@fA!#4Z%=i2Z!$c$%!$bf$Z!s+$>O2O6Q!%7%$f7O6Q!%:0$f8!s<%4!#5D-Q!%?]$!s7/7f2!#5f4i2[3s2'!s3$[i2\3s1!s3%\Q13fBfAQ1Mf@Q!#Fn'!%KR%O1O3f?f>f=g01UTS5c!sF$5cf;O1O8ei2]3Ebl!sp$]i2^3Epo!s3$^i2_3Es!$i#$_i2`3PL1!s3$`i2a2R!tK%ai2b2P!#Nx$bi2c2H!#oT$ci2d3P3!$hw$di2e2P!#Nq$ei2f2A!s2%fi2g1R!s1$gi2h2s!sU%hi2i2s!$ih$ii2j2pm!s2$ji2k2m!%L;$ki2l3bnd!s3$li2m1!tR%mi2n1C!s1$ni2o1!~[%oo").
Qed.

Lemma read_buf_window_rel0 W C B bnd ms pm s1 s2 off n :
  REL W C B bnd ms pm s1 s2 -> 0 <= cs_avail_in (ds_strm s1) -> 0 <= n ->
  let r1 := read_buf s1 (RB_window off) n in let r2 := read_buf s2 (RB_window off) n in
  snd r1 = snd r2 /\ ds_strm (fst r1) = ds_strm (fst r2)
  /\ REL (fun i => W i \/ off <= i < off + snd r1) C B bnd ms pm (fst r1) (fst r2).
Proof.
  intros R AIN Hn. pose proof (r_clean _ _ _ _ _ _ _ _ R) as EC.
  unfold read_buf, cs_emit. cbv zeta. dsr. rel_fields R.
  set (len := if n <? cs_avail_in (ds_strm s1) then n else cs_avail_in (ds_strm s1)).
  destruct (Z.eqb_spec len 0) as [L0|L0].
  - cbn [fst snd]. split; [reflexivity|]. split; [rel_fields R; reflexivity|].
    eapply rel_weaken; [exact R| intros i [Hi|Hi]; [exact Hi|lia] | auto | lia].
  - cbn [fst snd]. dsr. set (bytes := arr_slice _ _ len).
    assert (Hlen : 0 <= len <= n) by (unfold len; destruct (Z.ltb_spec n (cs_avail_in (ds_strm s1))); lia).
    split; [reflexivity|]. split; [reflexivity|].
    assert (BL : zlength bytes = len) by (unfold bytes; rewrite arr_slice_length; lia).
    set (st' := cset_total_in _ _). clearbody st'.
    apply rel_set_strm. eapply rel_set_window; [exact R|].
    eapply aeq_mono; [apply aeq_upd; exact (r_win _ _ _ _ _ _ _ _ R)|]. intros i [Hi|Hi]; [left; exact Hi|right; rewrite BL; exact Hi].
Qed.

Lemma read_buf_next_out_shape s s' n : ds_strm s' = ds_strm s -> ds_wrap s' = ds_wrap s ->
  exists st k, read_buf s RB_next_out n = (set_strm s st, k) /\ read_buf s' RB_next_out n = (set_strm s' st, k).
Proof.
  ltac2:(KReplay.run1z (kr_t_DeflateTaintStored ()) [] "##|ap%1p%2p'2g000nS10Q10g0000S11g00BaS12g00IlS13g006PS14f1O1Q14f2O1O3Q12Q11g01W5S15f2O1Q15f3O1O3g00V@S16Q13Q14f4O1Q13g01XSS17!s;$3Q17Q11!sg$0C;S18Q12g01XmQ10Q11O2S19g000NS1:Q!s1$V^S1;Q1:!sZ%W;S1<f5g01YMS1=Q14f7O1O1S1>O2f5Q1>n010!s#$2!uL%?g004OS1@O2S1Ag01ZoS1B!t=%f7Q1@O4S1CQ!s9'g00ZQS1Df7g01[OS1Eg01]3S1F!tR$3Q1;Q15f7O1g00;`S1Gg00<cS1HO1O2g01^VS1Ig00``S1Jg01`7S1K!tv&g00fRS1LQ1>Q1?O2O2S1Mg00b>S1N!vt%a[S1OQ1MO1g01c:S1P!s3$Q1?O4S1QO2S1Rg01d[S1Sg01f:S1TQ1RO1S1UQ1Q!sz%V!tz3Q!tu%>Q!tu$1S1WO2Q1IQ!sr$gYS1XQ!se-YQ1R!ve-101!s41S1Zg00=HS1[Q1PQ1Z!tn%!sb$\g00cXS1]Q1[g01i6S1^Q1\!sH'!xP$_O2!uF&`!wt01!wL+Q1Df7f1O2f0O4S1aO3S1b!z8$9!uQ$9Q!y&'Q1<f5Q1=!z[$2!s1+!xt3cQ1@O2!t-+f6!xg&d!tA06Q1EQ!xX26!v\$!vW%2S1e!vU$JQ1Kf2Q1L!t=&Q1c!uu%fQ!x7$Q1OQ1fO1!v=$!s-$cO4S1gO2S1hQ1SQ1TQ1hO1S1iQ1gO2O2!tB5WO2S1j!t=$hQ1XQ!sQ-h!wdAkQ!w_&k!th-lQ!wZ$Q1^Q1l!s>'1!sv%cO4!wO>6!wO,mO3O2i201kpB0120O2i212st!s4$1O2i221c!s3$2Q16!sf$5!~f%1Q!~a4Q18Q!xD3AQ!wYBf2!wT,Q!{O-f2!vP$Q!z{Fn!v='n!zv-o!v=-o!zl-!zi&!v=3!v#$!uz'!ut,31z!s3$3!z^02Q!#4X$4!}2%pO2f2Q1p!zb1!z_&:!s%$!vI8!vF,f!{0-8!{0$!vR08!{,68!{,/!{&+Q14!s@%L!tq&8!tq%q!u3,6Q1qO2!s,$!|c3r!vY%s!{Z-s!{Z&!s-$rO4S1tO2S1u!{Z'uO1S1vQ1t!{Z48!{Z&!tj$u!{W$!sN,u!x@Aw!x@'w!tE%!te$x!x@-x!s>'!}z$yO2!tk$!{Z>8!{Z'!#;7%!w?-C!#4T0Q!su<a!y:7f0g01jXS1z!xQ=C!sb$!s4'd!z+8Q14f5O1Q1z!se4!|O44f6O!uE4!yV'5!#5`%{!s\05!s\2!tM'Q1@g01k2S1|!so'!s_65!y{%@!t>74!zn54!sZ50!s]$3!u\+4f0!#?c+!#5y'5f1!s<+!t1-2!t152!#@N&!t1'S1}i242E2pB1124i252E1!s2$5f5!#<y$kMS1~!v|'!s%>~!s+'!sSG!s%;~!s%4!sA2!s2+!sn?g01laS20g01n4S21Q20O1Q!s-;13!w++p+029!w/$g01nVS22fqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OrO1S23!xf-p+02:!xi$Q22fr!ts~!tsJ!tq%4O3g00MNS25!zH/Q1DQ22fs!tw~!twJOrS26Q14Q26!{k,2S27!~5$4!s+$5i267ds_strm!s7$6i27Bds_pending_buf_bl!#>9$7i28;ds_head!s;+8i29;ds_prev!s;+9i2:=ds_window!s=+:i2;;ds_sel!s|,;i2<=ds_high_water!s=$<i2=;ds_bi_valid!s;$=i2>9!s;%buf!s9$>i2?9ds_inser!#?{$?i2@:ds_matches!s:$@i2A=!u_$atic_len!s=$Ai2B:ds_opt!s:+Bi2C:ds_sym_en!tG%Ci2D;!s:&nex!t6%Di2E>ds_lit_bufsize!s>$Ei2F8ds_depth!s8$Fi2G!vX&p_max!s;$Gi2H!s;+!tK'Hi2I7!s;&!s7$Ii2J!u~$l_coun!tH%Ji2K>!s;%max_cod!tH%Ki2L=ds_d!s=1Li2M=ds_!sT2Mi2N=!sl%tree_dl!s=$Ni2O!s=/f!#Cd$Oi2P?ds_dyn_d!sV/Pi2Q!s?1!sX&Qi2R!s?'l!sX/Ri2S!s?1!sX&Si2T=ds_nice!x,%!s=$Ti2U=ds_good!s=-Ui2V!w[$trategy!s;$Vi2W8ds_leve!t<%Wi2XA!x}$x_lazy!sh-Xi2YC!sA&chain_leng!w{&Yi2Z>!{@'!s>-Zi2[<ds_lookahea!y8%[i2\>!z3'_sta!zK&\i2]!ts&!s;,]i2^B!sS+availabl!w\%^i2_=!tE'!ty,_i2`?!sY+!t]-`i2a!xz%ock!tG-ai2b!|f$ash_shif!s=%bi2c<!s='mas!};%ci2d!s<+bit!|C%di2e!s<+!{E+ei2f8!}$%_!tQ%fi2g!zs&!v'%gi2h7!u:&!s7$hi2i>!~o,!sr+ii2j9!s>+!s9$ji2k!s9$!tl,ki2l!s9%!ti+li2m!s9%!sr+mi2n!{L$ast_flus!tk%ni2o9ds_metho!tm%oi2p:ds_gzinde!}D%pi2q9!s:$!u<+qi2r7ds_wr!}B&ri2s:!#5s+!s:$si2t>!#6/,ou!w-%ti2uC!#6G1!ty+ui2v>!sC1!s>$vi2w9!#4T%u!u_%w!#='~!#='Li2x1dn0112x0001r112w12v12u12t12s12r12q12p12o12n12m12l12k12j12i12h12g12f12e12d12c12b12a12`12_12^12]12\12[12Z12Y12X12W12V12U12T12S12R12Q12P12O12N12M12L12K12J12I12H12G12F12E12D12C12B12A12@12?12>12=12<12;12:129128127126f2f1O2g020<!#EQ%4!#A[+!#Fg4f0!#D{'!wc$2!#F4/0!#F4$6!#F401!#F4$7!s<%}!#ER$!#EL%4!#CgF!sJ-!#EG~!#EGKQ20Q!#E=K2!#E@&:!v4-24!#C]%;!s;$!#?x0!s+$6!s+$!s>%8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$!#;c$!#4C$!#3G$!#35$!#40$!#5=$i!s+$j!s+$!#64$!#;D$!#C]$!#?C$o!s+$!#4z$q!s+$!#BJ$!#3p$!#4f$u!s+$!#7\$!#4&~!#4&M!#3}~!#3}~!#3}B!#RH%f2O6O4O4O4Q!#Ux>`!#Ux/!#UD0!#e4&!#V59!#[`35O!#cg-28!#[c/!sC$!#[c&5O1O1S29!#[c+3Q29O2!s,$!#[c12:O2O2S2;!#[c+2;O1Q1P!s-%2:O4S2<O2S2=!#[c%2=O1S2>Q2<!#[c35!#[c%S2?Q1IQ2=Q1XQ!sQ,2=!#[f?2@!#[f%2@!tH%!th$A!#[f+2A!s>'!uy$B!#YL6!#br<e!vP06!vP/6!vP%C!vP,4Q2CO2!s,$!vP3D!tf%E!vP-E!vP&EO1Q2DO4S2FO2S2G!vP'GO1S2HQ2F!vP/j!vA$G!vA$!sB+2G!vAAI!vA'I!t9%!tY$J!vA-J!s>'!vA$KO2S2L!tb&M!v<,2L!#\T7!#[`$!s\%N!s\$!sY-N!#\Q12:Q!#\L+!sg1BO2!yP&OQ2O!t584!sL/PQ2PO3Q!#TD$2OO2!s1'PO2!|u%i2y1bn0112y01!v'%pB212y!#u+%f0O6Q14!s1$1O6!#eqCQ1;Q2D!#fK%dQ2M!#g`5!sV3!y3/9!y3%!|]4Q!sy&!#_T3!zH-!}r929Q2!#r7$2R!yq-R!yq&RO1Q2QO4S2SO2S2T!yq'TO1S2UQ2S!yq-!}4&T!yq$!sB+2T!yqAV!yq'V!t9%!tY$W!yq-W!s>'!#k6$2Q!#eq?5!#nM'2X!#e86e!wj>g020XS2Yf6g0224S2Zf!zk$!w[,2Yf5Q!s=&!t-:!s/$!#Y%'z1!#<>$zi2{2s'!s2${i2|1!#<7$|o").
Qed.

Section CleanScalars.
  Variable W : Z -> Prop.
Variable C : Z -> Prop.
Variable B : Z -> Prop.
Variable bnd : Z.
Variable ms : bool.
Variable pm : bool.
Variable s1 : deflate_state.
Variable s2 : deflate_state.
  Hypothesis R : REL W C B bnd ms pm s1 s2.
  Let EC := r_clean _ _ _ _ _ _ _ _ R.

  Lemma rel_sb_left : sb_left s2 = sb_left s1. Proof. symmetry. apply (clean_eq_fieldT sb_left _ _ EC). reflexivity. Qed.

  Lemma rel_sb_len : sb_len s2 = sb_len s1. Proof. symmetry. apply (clean_eq_fieldT sb_len _ _ EC). reflexivity. Qed.
  Lemma rel_sb_lastv f : sb_lastv s2 f = sb_lastv s1 f. Proof. symmetry. apply (clean_eq_fieldT (fun s => sb_lastv s f) _ _ EC). reflexivity. Qed.

  Lemma rel_sb_broke f mb : sb_broke s2 f mb = sb_broke s1 f mb. Proof. symmetry. apply (clean_eq_fieldT (fun s => sb_broke s f mb) _ _ EC). reflexivity. Qed.
  Lemma rel_t_have : t_have s2 = t_have s1. Proof. symmetry. apply (clean_eq_fieldT t_have _ _ EC). reflexivity. Qed.
  Lemma rel_t_mb : t_mb s2 = t_mb s1. Proof. symmetry. apply (clean_eq_fieldT t_mb _ _ EC). reflexivity. Qed.
  Lemma rel_w_size : ds_w_size s2 = ds_w_size s1. Proof. symmetry. apply (clean_eq_fieldT ds_w_size _ _ EC). reflexivity. Qed.

End CleanScalars.

Lemma dmode0_level s : dmode s = 0 -> ds_level s = 0.
Proof.
  unfold dmode. destruct (Z.eqb_spec (ds_level s) 0); [intros _; assumption|].
  destruct (_ =? _); [intros X; discriminate X|]. destruct (_ =? _); [intros X; discriminate X|]. destruct (_ <=? _); intros X; discriminate X.
Qed.

Lemma WHI_SF_LZS a b : SF b = SF a -> LZS b = LZS a -> WHI b = WHI a.
Proof.
  intros E1 E2. pose proof (SF_fields _ _ E1) as (_ & (_ & _ & _ & _ & _ & _ & Elook & _) & _).
  pose proof (LZS_fields _ _ E2) as (_ & Estr & _ & _ & Ehw). unfold WHI. rewrite Elook, Estr, Ehw. reflexivity.
Qed.

Section StoredRel.
  Variable c0 : cstrm.
Variable s01 : deflate_state.
Variable s02 : deflate_state.
Variable flush : Z.
  Hypothesis HC0 : C0OK' c0.
  Variable C : Z -> Prop.
Variable bnd : Z.
Variable ms : bool.
Variable pm : bool.

  Definition HWc (W : Z -> Prop) (t : deflate_state) : Prop := forall i, i < WHI t -> W i.

  Local Ltac si_facts HS D X V Sw Sl Epbs Hl0 Hbs Hsn Hmt Hstr Ewsz Hwr Hpo Hbv Hbb Hao Hai Hins Hinsw Hhw :=
    pose proof (SI_facts c0 _ HC0 _ HS) as (D & X & V & Sw & Sl & Epbs & Hl0 & Hbs & Hsn & Hmt & Hstr & Ewsz & Hwr & Hpo & Hbv & Hbb & Hao & Hai & Hins & Hinsw & Hhw).

  Lemma tsb_none_facts t lastv : 0 <= ds_bi_valid t <= 16 -> 0 <= ds_bi_buf t < 2 ^ 16 ->
    ds_pending (tr_stored_block t None 0 lastv) = tsb_hP t + 1 + 1 + 1 + 1 + 0
    /\ ds_pending_out (tr_stored_block t None 0 lastv) = ds_pending_out t
    /\ ds_strm (tr_stored_block t None 0 lastv) = ds_strm t
    /\ arr_len (ds_pending_buf (tr_stored_block t None 0 lastv)) = arr_len (ds_pending_buf t).
  Proof.
    intros Hbv Hbb. rewrite (tr_stored_block_eq t None 0 lastv Hbv Hbb). unfold tsb_tail. cbn [negb Z.eqb].
    rewrite upd4_pending, upd4_pending_buf. split; [reflexivity|].
    split; [unfold upd4; reflexivity|]. split; [unfold upd4; reflexivity|].
    unfold tsb_lenA. rewrite !arr_len_set. apply tsb_hA_len.
  Qed.

  Lemma sb_patch_facts a len :
    ds_pending (sb_patch a len) = ds_pending a /\ ds_pending_out (sb_patch a len) = ds_pending_out a
    /\ ds_strm (sb_patch a len) = ds_strm a /\ arr_len (ds_pending_buf (sb_patch a len)) = arr_len (ds_pending_buf a).
  Proof.
    unfold sb_patch. cbv zeta. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    cbn [ds_pending_buf set_pending_buf]. rewrite !arr_len_set. reflexivity.
  Qed.

  Lemma sb_patch_rel W B a1 a2 len :
    REL W C B bnd ms pm a1 a2 -> REL W C B bnd ms pm (sb_patch a1 len) (sb_patch a2 len).
  Proof.
    intros R1. unfold sb_patch. cbv zeta. rewrite (rel_pending _ _ _ _ _ _ _ _ R1).
    eapply rel_set_pending_buf; [exact R1|]. repeat apply aeq_set_keep. exact (r_pb _ _ _ _ _ _ _ _ R1).
  Qed.

  Lemma emit1_rel W B t1 t2 :
    REL W C B bnd ms pm t1 t2 -> SI c0 s01 t1 -> sb_hdr t1 <= cs_avail_out (ds_strm t1) ->
    exists B', REL W C B' bnd ms pm (st_emit1 t1 flush) (st_emit1 t2 flush).
  Proof.
    intros R HS Hroom.
    si_facts HS D X V Sw Sl Epbs Hl0 Hbs Hsn Hmt Hstr Ewsz Hwr Hpo Hbv Hbb Hao Hai Hins Hinsw Hhw.
    pose proof HS as (HDC & HK & Hm & Hst & Ho & Hp). pose proof (df_bl _ D) as Hbl.
    unfold st_emit1. rewrite (rel_sb_lastv _ _ _ _ _ _ _ _ R flush), (rel_sb_len _ _ _ _ _ _ _ _ R).
    set (lastv := sb_lastv t1 flush). set (len := sb_len t1). clearbody lastv len.
    pose proof (tr_stored_block_rel0 W C bnd ms pm B t1 t2 None 0 lastv R ltac:(lia) ltac:(intros _; reflexivity)
                  ltac:(intros off HH; discriminate HH)) as R1.
    pose proof (tsb_none_facts t1 lastv ltac:(clear - Hbv; lia) Hbb) as (Fp & Fpo & Fst & Fbl).
    pose proof (tsb_hP_range t1) as HP. rewrite Hp in HP.
    set (a1 := tr_stored_block t1 None 0 lastv) in *. set (a2 := tr_stored_block t2 None 0 lastv) in *.
    clearbody a1 a2. rewrite Hp in R1.
    pose proof (sb_patch_rel W _ a1 a2 len R1) as R2.
    pose proof (sb_patch_facts a1 len) as (Gp & Gpo & Gst & Gbl).
    set (b1 := sb_patch a1 len) in *. set (b2 := sb_patch a2 len) in *. clearbody b1 b2.
    exists (Bx (Bx B 0 (ds_pending a1)) (ds_pending b1) (ds_pending (bi_flush b1))).
    pose proof (bi_flush_pending_le b1) as BFL.
    apply (flush_pending_rel0 _ _ _ _ _ _ _ _ R2).
    - rewrite Gst, Fst. exact (proj1 Hao).
    - rewrite Gp, Fp. clear - HP. lia.
    - rewrite Gp, Fp in BFL. clear - HP BFL. lia.
    - rewrite Gpo, Fpo, Hpo, Gbl, Fbl, Hbl. rewrite Gp, Fp in BFL. clear - HP Sl BFL. lia.
    - right. split; [rewrite Gpo, Fpo; exact Hpo|]. intros i Hi. unfold Bx. right. rewrite Gp in Hi. exact Hi.
  Qed.

  Lemma lcopy_rel W B t1 t2 l :
    REL W C B bnd ms pm t1 t2 -> HWc W t1 ->
    0 <= l -> 0 <= ds_block_start t1 -> ds_block_start t1 + l <= ds_strstart t1 ->
    ds_strstart t1 + ds_lookahead t1 <= arr_len (ds_window t1) -> 0 <= ds_lookahead t1 ->
    REL W C B bnd ms pm (st_lcopy t1 l) (st_lcopy t2 l).
  Proof.
    intros R HW Hl Hb0 Hbl Hwl Hlk. unfold st_lcopy.
    rewrite (rel_strm _ _ _ _ _ _ _ _ R), (rel_block_start _ _ _ _ _ _ _ _ R).
    assert (ES : arr_slice (ds_window t2) (ds_block_start t1) l = arr_slice (ds_window t1) (ds_block_start t1) l).
    { symmetry. apply (aeq_slice _ _ _ _ _ (r_win _ _ _ _ _ _ _ _ R)); [exact Hb0 | exact Hl | lia |].
      intros k Hk. apply HW. unfold WHI. lia. }
    rewrite ES. apply rel_set_block_start. apply rel_set_strm. exact R.
  Qed.

  Lemma rdo_rel W B t1 t2 n :
    REL W C B bnd ms pm t1 t2 -> REL W C B bnd ms pm (st_rdo t1 n) (st_rdo t2 n).
  Proof.
    intros R. unfold st_rdo. destruct (negb (n =? 0)); [|exact R].
    destruct (read_buf_next_out_shape t1 t2 n (rel_strm _ _ _ _ _ _ _ _ R) (rel_wrap _ _ _ _ _ _ _ _ R)) as (st & k & E1 & E2).
    rewrite E1, E2. dsr. apply rel_set_strm, rel_set_strm. exact R.
  Qed.

  Lemma trip_rel W B t1 t2 mb :
    REL W C B bnd ms pm t1 t2 -> HWc W t1 -> SI c0 s01 t1 -> sb_broke t1 flush mb = false ->
    (exists B', REL W C B' bnd ms pm (st_trip t1 flush) (st_trip t2 flush))
    /\ WHI (st_trip t1 flush) = WHI t1 /\ SF (st_trip t1 flush) = SF t1.
  Proof.
    intros R HW HS Hb.
    si_facts HS D X V Sw Sl Epbs Hl0 Hbs Hsn Hmt Hstr Ewsz Hwr Hpo Hbv Hbb Hao Hai Hins Hinsw Hhw.
    pose proof Hb as Hb'. unfold sb_broke in Hb. apply Bool.orb_false_iff in Hb. destruct Hb as [Hb _]. apply Z.ltb_ge in Hb.
    pose proof (sb_len_range t1 ltac:(clear - Hai; lia) Hb) as (Rl1 & Rl2 & Rl3).
    pose proof (sb_len1_eq t1 ltac:(clear - Hai; lia)) as (_ & _ & Rl4).
    assert (Eleft : sb_left t1 = ds_strstart t1 - ds_block_start t1) by (unfold sb_left; apply wrap32_id; clear - Hbs Hstr Sw; lia).
    unfold st_trip. rewrite (rel_sb_left _ _ _ _ _ _ _ _ R), (rel_sb_len _ _ _ _ _ _ _ _ R).
    pose proof (emit_stage c0 s01 flush HC0 t1 HS Hb) as E. cbv zeta in E. destruct E as (HS3 & ESF3 & ELZ3 & Ebs3 & Eao3 & Eai3 & Eni3 & Ein3).
    pose proof (LZS_fields _ _ ELZ3) as (Ew3 & Estr3 & _).
    pose proof (WHI_SF_LZS _ _ ESF3 ELZ3) as EW3.
    destruct (emit1_rel W B t1 t2 R HS Hb) as [B3 R3].
    pose proof (SI_facts c0 _ HC0 _ HS3) as (D3 & _ & _ & _ & _ & _ & Hl03 & _).
    set (t3 := st_emit1 t1 flush) in *. set (t3' := st_emit1 t2 flush) in *. clearbody t3 t3'.
    unfold st_copy. rewrite Eleft in Rl4 |- *.
    destruct (Z.eqb_spec (ds_strstart t1 - ds_block_start t1) 0) as [L0|L0]; cbn [negb fst snd].
    - split; [exists B3; apply rdo_rel; exact R3|].
      destruct (Z.eq_dec (sb_len t1) 0) as [N0|N0].
      + rewrite N0. unfold st_rdo. cbn [negb Z.eqb]. exact (conj EW3 ESF3).
      + pose proof (rdo_stage c0 s01 HC0 t3 (sb_len t1) HS3 ltac:(rewrite Eai3; clear - Rl1 Rl3 Rl4 L0 N0; lia) ltac:(rewrite Eao3; exact Rl2)) as RS. cbv zeta in RS.
        destruct RS as (_ & ESF5 & ELZ5 & _). rewrite (WHI_SF_LZS _ _ ESF5 ELZ5), ESF5. exact (conj EW3 ESF3).
    - set (l := lc_len (ds_strstart t1 - ds_block_start t1) (sb_len t1)).
      assert (Hl : 0 <= l <= sb_len t1 /\ l <= ds_strstart t1 - ds_block_start t1 /\ sb_len t1 - l <= cs_avail_in (ds_strm t1)).
      { subst l. unfold lc_len. destruct (Z.ltb_spec (sb_len t1) (ds_strstart t1 - ds_block_start t1)) as [l0|l0]; clear - l0 Rl1 Rl3 Rl4 Hbs Hai; lia. }
      pose proof (lcopy_stage c0 s01 HC0 t3 l HS3 ltac:(clear - Hl; lia) ltac:(rewrite Ebs3, Estr3; clear - Hl; lia) ltac:(rewrite Eao3; clear - Hl Rl2; lia)) as CS. cbv zeta in CS.
      destruct CS as (HS4 & ESF4 & ELZ4 & _ & Eao4 & Eai4 & _).
      pose proof (lcopy_rel W B3 t3 t3' l R3 ltac:(unfold HWc; rewrite EW3; exact HW) ltac:(clear - Hl; lia) ltac:(rewrite Ebs3; clear - Hbs; lia)
                    ltac:(rewrite Ebs3, Estr3; clear - Hl; lia) ltac:(rewrite Estr3, Ew3, Hl03, (df_wl _ D); clear - Hstr; lia) ltac:(rewrite Hl03; lia)) as R4.
      pose proof (WHI_SF_LZS _ _ ESF4 ELZ4) as EW4.
      set (t4 := st_lcopy t3 l) in *. set (t4' := st_lcopy t3' l) in *. clearbody t4 t4'.
      split; [exists B3; apply rdo_rel; exact R4|].
      destruct (Z.eq_dec (sb_len t1 - l) 0) as [N0|N0].
      + rewrite N0. unfold st_rdo. cbn [negb Z.eqb]. rewrite EW4, ESF4. exact (conj EW3 ESF3).
      + pose proof (rdo_stage c0 s01 HC0 t4 (sb_len t1 - l) HS4 ltac:(rewrite Eai4, Eai3; clear - Hl N0; lia) ltac:(rewrite Eao4, Eao3; clear - Hl Rl2; lia)) as RS. cbv zeta in RS.
        destruct RS as (_ & ESF5 & ELZ5 & _). rewrite (WHI_SF_LZS _ _ ESF5 ELZ5), EW4, ESF5, ESF4. exact (conj EW3 ESF3).
  Qed.

  Lemma loop_rel fuel : forall W B t1 t2 mb,
    REL W C B bnd ms pm t1 t2 -> HWc W t1 -> SI c0 s01 t1 -> SI c0 s02 t2 ->
    let r1 := deflate_stored_loop fuel t1 flush mb in let r2 := deflate_stored_loop fuel t2 flush mb in
    snd r1 = snd r2 /\ (exists B', REL W C B' bnd ms pm (fst r1) (fst r2)) /\ HWc W (fst r1)
    /\ SI c0 s01 (fst r1) /\ SI c0 s02 (fst r2) /\ SF (fst r1) = SF t1.
  Proof.
    induction fuel as [|f IH]; intros W B t1 t2 mb R HW HS1 HS2.
    - cbn [deflate_stored_loop fst snd]. split; [reflexivity|]. split; [exists B; exact R|]. split; [exact HW|]. split; [exact HS1|]. split; [exact HS2|reflexivity].
    - cbv zeta. rewrite !sloop_S'. rewrite (rel_sb_broke _ _ _ _ _ _ _ _ R), (rel_sb_lastv _ _ _ _ _ _ _ _ R).
      destruct (sb_broke t1 flush mb) eqn:Hb.
      { cbn [fst snd]. split; [reflexivity|]. split; [exists B; exact R|]. split; [exact HW|]. split; [exact HS1|]. split; [exact HS2|reflexivity]. }
      pose proof (trip_rel W B t1 t2 mb R HW HS1 Hb) as [[B' R'] [EW ESF]].
      pose proof (trip_stage c0 s01 flush HC0 t1 mb HS1 Hb) as T1. cbv zeta in T1. destruct T1 as [HS1' _].
      pose proof (trip_stage c0 s02 flush HC0 t2 mb HS2 ltac:(rewrite (rel_sb_broke _ _ _ _ _ _ _ _ R); exact Hb)) as T2. cbv zeta in T2. destruct T2 as [HS2' _].
      assert (HW' : HWc W (st_trip t1 flush)) by (unfold HWc; rewrite EW; exact HW).
      destruct (sb_lastv t1 flush =? 0).
      + specialize (IH W B' _ _ mb R' HW' HS1' HS2'). cbv zeta in IH. rewrite ESF in IH. exact IH.
      + cbn [fst snd]. split; [reflexivity|]. split; [exists B'; exact R'|]. split; [exact HW'|]. split; [exact HS1'|]. split; [exact HS2'|exact ESF].
  Qed.

  Lemma wupd_rel W B t1 t2 used :
    REL W C B bnd ms pm t1 t2 -> HWc W t1 -> SI c0 s01 t1 -> 0 <= used <= cs_next_in (ds_strm t1) ->
    exists W', REL W' C B bnd ms pm (st_wupd t1 used) (st_wupd t2 used) /\ HWc W' (st_wupd t1 used).
  Proof.
    ltac2:(KReplay.run1z (kr_t_DeflateTaintStored ()) [] "#0#=p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3g0000S10p-0pB1000Q!s2-g000nS11Q11Q10g002TS12f4p,1Cf3p,3bndp,2msp,2pmf2f1O8g023PS13f5f3O2g025:p,2c0p,3s01f4O3g00C;S14g0043S15g004OS16f3O2S17Q15f3g01c:S18g006PS19f5O1O1O2!sx$6T!sx-p,3HC0f6f1O5Q14g0284S1:f6O1!s5%9QS1;!s5,:mS1<!sf$f6O2Q14!s%$5g00;`S1=g00<>S1>Q!s%:g00<cS1?O1O1S1@!s,%AO1S1BO1S1C!tu$1S1DO1S1Eg02<IS1Ff6O1O2Q15Q!s2%Q1=!t+7D!sb%G!sk%!s3%HO2!tu-!s_$GO1S1Ig02=iS1J!t&-!s2$Q!sY+g00BaS1K!x&$2?NS1Lf6O1g02A8S1M!sV+=Q1@O1S1NO2O3!t6$!sY&AUS1O!sJ%6!s@&!tS%6g02C8S1P!tK-P!t&&D]S1Q!s>%!u/&!st&F?S1R!st;GaS1S!st-S!vE/!w4&T!sx+5Q!t1%Q1MQ1T!vs&O2S1U!tA1IBS1V!sO%U!tA31W5S1W!tA-!s2$Q!t4-!sk%0=eS1X!u-;JgS1Y!sk-Y!u-&g01?RS1ZQ1Z!u6+[O1S1\!x>26g02LIS1]!sk%g009OS1^Q!s7%g00;CS1_!u\$=Q1A!u]%`!sk504mS1aQ19!sn$1S1bO2Q1^Q1bQ!se,B!se%c!se51YMS1d!se-e!se&eQ!sU72MiS1f!un-!s2$Q!xg2!s>,!{h+!sh,OIS1g!s='^Q!s2%!tz-CO1S1hO2S1iO2!s$M!t1$:f7!~N$Q1;!s0+!~S&7!uA0EQ1Ff7!}S-7!|O/!sL'IQ1J!sL-J!sL3KQ10Q1L!s=%M!sG+!|^1Q1O!s=%!y[2Q1P!t&-!s2$Q1Q!s9%!t-0R!se:S!se-!s2$Q!|83!tf'T!ud+S1j!t&0V!sJ%j!t&3W!t&-W!t&3!sa%X!te:Y!sa-!s2$Q!{b5Q1]!sL'^!s2&Q!{C5Q!{>%7!zW%k!sT&k!zW6Q!{%%!sP&l!sP&l!sP8f!tn-!s2$!w<3!s>,!y9+!sc+g!u,-!s2$Q!zdOg01XSS1mQ!#<f9!t7$2f0p,1Cf:!#<V2g02PmS1nf9f7O2S1oQ1nf8f7O2O8Q13f0Q1oO2O2i202W'pB0120O2f0Q1:f9O!{}':O!{}0:O!{}4:!{}-!sT$!{}8!sL,J!sL3!{}':!z=&!sG&!{}5:!yW8P!t&-!s2$Q1Q!s9%!t-0R!se:S!se-!s2$!{}4!tf'T!ud+S1p!t&0V!sJ%p!{}5!t&,W!t&3!{}'!te9Y!sa-!s2$!{}::!{}-!sL$!{};:!{S%q!sT&q!{}=!sP&r!sP&r!{}:!tn,!s2$!w<3!s>,!y9+!{}-!u,,!s2$!{}P!so$;f;O!zX0;O!zX4;!zX-!sT$!zX8!sL,J!sL3!zX';!xp&!sG&!zX5;!x28P!t&-!s2$Q1Q!s9%!t-0R!se:S!se-!s2$!zX4!tf'T!ud+S1s!t&0V!sJ%s!zX5!t&,W!t&3!zX'!te9Y!sa-!s2$!zX:;!zX-!sL$!zX;;!z-%t!sT&t!zX=!sP&u!sP&u!zX:!tn,!s2$!w<3!s>,!y9+!zX-!u,,!s2$!zXNQ!#7PI>!#7P2Q1nf=f;O2S1vQ1nf<f;!#7K,vO2O2!#7E-;f=O!{a0>O!{a4>!{a->O!{a;!sL,J!sL3!{a'>!yy&!sG&!{a5>!y;8P!t&-!s2$Q1Q!s9%!t-0R!se:S!se-!s2$!{a4!tf'T!ud+S1w!t&0V!sJ%w!{a5!t&,W!t&3!{a'!te9Y!sa-!s2$!{a:>!{a-!sL$!{a;>!{7%x!sT&x!{a=!sP&y!sP&y!{a:!tn,!s2$!w<3!s>,!y9+!{a-!u,,!s2$!{aP!zL,?O!zL4?!zL-?O!zL;!sL,J!sL3!zL'?!xd&!sG&!zL5?!w~8P!t&-!s2$Q1Q!s9%!t-0R!se:S!se-!s2$!zL4!tf'T!ud+S1z!t&0V!sJ%z!zL5!t&,W!t&3!zL'!te9Y!sa-!s2$!zL:?!zL-!sL$!zL;!#Q6%{!sT&{!zL=!sP&|!sP&|!zL:!tn,!s2$!w<3!s>,!y9+!zL-!u,,!s2$!zLL!#7,JB!#7,6Af?O2S1}Q1nf@f?!#7,,}O!#7,1!{U&AO!{U4B!{U-BO!{U;!sL,J!sL3!{U'B!ym&!sG&!{U5B!y/8P!t&-!s2$Q1Q!s9%!t-0R!se:S!se-!s2$!{U4!tf'T!ud+S1~!t&0V!sJ%~!{U5!t&,W!t&3!{U'!te9Y!sa-!s2$!{U:B!{U-!sL$!{U;B!{'$20!sT%20!{U=!sP&!s~&21!{U:!tn,!s2$!w<3!s>,!y9+!{U-!u,,!s2$!{UN!z;1C!z;-CO!z;;!sL,J!sL3!z;'C!xS&!sG&!z;5C!wm8P!t&-!s2$Q1Q!s9%!t-0R!se:S!se-!s2$!z;4!tf'T!ud+S2!t&1V!sJ$22!z;5!t&,W!t&3!z;'!te9Y!sa-!s2$!z;:C!z;-C!z;?C!yi%3!sT%23!z;=!sP&4!sP&4!z;:!tn,!s2$!w<3!s>,!y9+!z;-!u,,!s2$!z;J!#6hJF!#6h6EfCO2S25Q1nfDfC!#6h+25O!#6h1!{D-E!{D-E!{D<F!{D-F!{D9F!{D+F!{D9F!{D:!t&,!s2$Q1Q!s9%!t-0R!se:S!se-!s2$!{D4F!{D/!sS$S26!t&0V!sJ$2!t&4W!t&-W!t&3!{D'!te9Y!sa-!s2$!{D:F!{D-F!{D?F!zr%7!sT%27!{D=!sP&8!sP&8!{D:!tn,!s2$!w<3!s>,!vS&!sc-g!u,-!s2$!{DL!yk1G!yk-G!yk9G!yk+G!yk9G!yk:!t&,!s2$Q1Q!s9%!t-0R!se:S!se-!s2$!yk4G!yk/!sS$S29!t&0V!sJ$29!yk5!t&,W!t&3!yk'!te9Y!sa-!s2$!yk:G!yk-G!yk?G!yA%:!sT%2:!yk=!sP&;!sP&;!yk:!tn,!s2$!w<3!s>,!vS&!sc-g!u,-!s2$!ykH!#6/JJ!#6/6IfGO2S2<Q1nfHfG!#6/,<O!#6/7!zt$I!zt-I!zt9J!zt+J!zt9J!zt:J!zt-!sJ$Q!s9%!t-0R!se:S!se-!s2$!zt4J!zt/!sS$S2=!t&0V!sJ$2=!zt5!t&,W!t&3!zt'!te9Y!sa-!s2$!zt:J!zt-J!zt?J!zJ%>!sT%2>!zt=!sP&?!sP&?!zt:!tn,!s2$!w<3!s>,!vS&!sc-g!u,-!s2$!ztJ!yC-K!yC+K!yC9K!yC:K!yC-!sJ$Q!s9%!t-0R!se:S!se-!s2$!yC4K!yC/!sS$S2@!t&0V!sJ$2@!yC5!t&,W!t&3!yC'!te9Y!sa-!s2$!yC:K!yC-K!yC?K!xq%A!sT%2A!yC=!sP&B!sP&B!yC:!tn,!s2$!w<3!s>,!vS&!sc-g!u,-!s2$!yCF!#57JN!#576MfKO2S2CQ1nfLfK!#57,CO!#571!zL'M!zL+M!zL9N!zL:N!zL-!sJ$Q!s9%!xe0R!se:S!se-!s2$!zL4N!zL/!sS$S2D!t&0V!sJ$2D!zL5!t&,W!t&3!zL'!te9Y!sa-!s2$!zL:N!zL-N!zL?N!yz%E!sT%2E!zL=!sP&F!sP&F!zL:!tn,!s2$!w<3!s>,!vS&!sc-g!u,-!s2$!zLH!xx-O!xx:O!xx-!sJ$Q!s9%!se0R!se:S!se-!s2$!xx4O!xx/!sS$S2G!t&0V!sJ$2G!xx5!t&,W!t&3!xx'!te9Y!sa-!s2$!xx:O!xx-O!xx?O!xN%H!sT%2H!xx=!sP&I!sP&I!xx:!tn,!s2$!w<3!s>,!vS&!sc-g!u,-!s2$!xxD!#4DJR!#4D6QfOO2S2JQ1nfPfO!#4D,JO!#4D7OfQ!z%:R!z%-R!uk%R!z%6R!z%:!se,!s2$!z%4R!z%/!sS$S2K!t&0V!sJ$2K!z%5!t&,W!t&3!z%'!te9Y!sa-!s2$!z%:R!z%-R!z%?R!yW%L!sT%2L!z%=!sP&M!sP&M!z%:!tn,!s2$!w<3!s>,!vS&!sc-g!u,-!s2$!z%F!xa1S!xa-S!tK%S!xa6S!xa:!se,!s2$!xa4S!xa/!sS$S2N!t&0V!sJ$2N!xa5!t&,W!t&3!xa'!te9Y!sa-!s2$!xa:S!xa-S!xa?S!x7%O!sT%2O!xa=!sP&P!sP&P!xa:!tn,!s2$!w<3!s>,!vS&!sc-g!u,-!s2$!xaB!#3bJV!#3b6UfSO2S2QQ1nfTfS!#3b,QO!#O97!yj$U!yj-U!uT%U!yj6V!yj:V!yj-V!yj6V!yj/!sS$S2R!t&0V!sJ$2R!yj5!t&,W!t&3!yj'!te9Y!sa-!s2$!yj:V!yj-V!yj?V!y@%S!sT%2S!yj=!sP&T!sP&T!yj:!tn,!s2$!vH&!vY/!s>&!vS&!sc-g!u,-!s2$!yjD!x5-W!x5:W!x5-W!x56W!x5/!sS$S2!$K}-Q1V!sJ$2U!x55!t&,W!t&3!x5'!te9Y!sa-!s2$!x5:W!x5-W!x5?W!wc%V!wc&V!x5=!sP&W!sP&W!x5:!tn,!s2$!vH&!vY/!s>&!vS&!sc-g!u,-!s2$!x5@!~wKZ!~w7YfWO2S2XQ1nfXfW!~w-XO!#?[7RfY!y>:Z!y>-Z!y>6Z!y>/!sS$S2Y!x[0V!sJ$2Y!y>5!t&,W!t&3!y>'Z!y>:!sa,!s2$!y>:Z!y>-Z!y>?Z!xl%Z!xl&Z!y>=!sP&[!sP&[!y>:!tn,!s2$!vH&!vY/!s>&!vS&!sc-g!u,-!s2$!y>B!wv1[!wv-[!wv6[!wv/!sS$S2\!w;0V!sJ$2\!wv5!t&,W!t&3!wv'[!wv:!sa,!s2$!wv:[!wv-[!wv?[!wL%]!wL&]!wv=!sP&^!sP&^!wv:!tn,!s2$!vH&!vY/!s>&!vS&!sc-g!u,-!s2$!wv>!~4K^!~47]f[O2S2_Q1nf\f[!~4-_O!#>,:Sf]!y#-]!y#6^!y#/^!y#%`!xD0V!sJ$2`!y#5^!y#-^!y#9^!y#:!sa,!s2$!y#:^!y#-^!y#?^!xU%a!xU&a!y#=!sP&!$\f%2b!y#:!tn,!s2$!vH&!vY/!s>&!vS&!sc-g!u,-!s2$!y#@!wN'_!wN/_!wN%c!wN2_O1Q2c!wN5_!wN-_!wN9_!wN:!sa,!s2$!wN:_!wN-_!wN?_!v|%d!v|&d!wN=!sP&!$`O%2e!wN:!tn,!s2$!vH&!vY/!s>&!vS&!sc-g!u,-!s2$!wN<!}MKb!}M7af_O2S2fQ1nf`f_!}M-fO!}M2!xW$a!xW/aO!#HH2Vfb!sG/b!sG$!x`4b!x`-b!x`9b!x`:!sa,!s2$!x`:b!x`-b!x`?b!x6%g!x6&g!x`=!sP&h!sP&h!x`:!tn,!s2$Q1Q!u{&!x`-!s>$!v;&!sc-g!u,-!s2$!x`>!w7-c!w7/c!w79c!w7-c!w79c!w7:!sa,!s2$!w7:c!w7-c!w7?c!ve%i!ve&i!w7=!sP&j!sP&j!w7:!tn,!s2$Q1Q!u{&!w7-!s>$!v;&!w70!u,,!s2$!w7:!|oKf!|o7efcO2S2kQ1nfdfc!|o-kO!#FL7Vfe!x@/e!x@9f!x@-f!x@9f!x@:!sa,!s2$!x@:f!x@-f!x@?f!wn%!$g/%2l!x@=!sP&m!sP&m!x@:!tn,!s2$Q1Q!s9%!x@/!s>$F!sQ'!x@-!u,,!s2$!x@<!vl1g!vl-g!vl9g!vl:!sa,!s2$!vl:g!vl-g!vl?g!vB%n!vB&n!vl=!sP&o!sP&o!vl:!tn,!s2$Q1Q!s9%!vl/!s>$F!sQ'!vl-!u,,!s2$!vl8!|+Kj!|+7ifgO2S2pQ1nfhfg!|+-pO!#DD:Wfi!wu-i!wu9j!wu:j!wu-j!wu<j!wu-j!wu?j!wK%!$g?%2!$g?=!sP&!$g?%2!$g?:!tn,!s2$Q1Q!s9%!wu/!s>$F!sQ'!wu-!u,,!s2$!wu:!vD-k!vD:k!vD-k!vD<k!vD-k!vD?k!ur%s!ur&s!vD=!sP&!$cU%2!$cU8f!tn-!s2$Q1Q!s9%!vD/!s>$F!sQ'!vD-!u,,!s2$!vD6!{9Kn!{97mfkO2S2uQ1nflfk!{9-uO!#8?7Xfm!wM:n!wM-n!wM<n!wM-n!wM?n!v{%v!v{&v!wM=!sP&w!sP&w!wM:!tn,!s2$Q1Q!s9%!wM/!s>$F!sQ'!wM-!u,,!s2$!wM8!v,1o!v,-o!v,<o!v,-o!v,?o!u[%!$av%2!$av=!sP&!$av%2!$av:!tn,!s2$Q1Q!s9%!v,/!s>$F!sQ'!v,-!u,,!s2$!v,4!zRKr!zR7qfoO2S2zQ1nfpfo!zR-zO!#6e:Yfq!w6-q!w6<r!w6-r!w6?r!vd%!$^`%2!$^`=!sP&!$^`%2!$^`:r!w6-!tH$Q!s9%!w6/!s>$F!sQ'!w6-!u,,!s2$!w66!u]1s!u]-s!u]?s!u3%}!u3&}!u]=!sP&~!sP&~!u]:s!u]-!tH$Q!s9%!u]/!s>$F!sQ'!u]-!u,,!s2$!u]2!ykKv!yk7ufsO2S30Q1nftfs!yk,30O!yk;]fu!vf-u!vf?v!v<$3!sT&31!vf=!sP&2!sP&2!vf:v!vf-v!vf%v!vf3!s>$F!sQ'!vf-v!vf-v!vf6!u54w!tc%!$WJ%3!$WJ=!sP&!$WJ%3!$WJ:w!u5-w!u5%w!u53!s>$F!sQ'!u5-w!u5-w!u52!xsKz!xs7yfwO2S35Q1nfxfw!xs-!$W09!v>'y!ul%6!ul&6!v>=z!sP%!$Rn%3!$Rn8f!sM$!v>'z!v>%z!v>3!s>$F!sQ'!v>-z!v>-z!v>4!ta4{!ta%!$T#%3!$T#:{!ta-{!ta%{!ta3!s>$F!sQ'!ta-{!ta-{!ta0!wwK~!ww7}f{O2S39Q1nf|f{!ww-9!ww<!uj$}!uj%!$PP%3!$PP8ff~!uj-~!uj%~!uj3!s>$F!sQ'!uj-~!uj-~!uj2!t50p+01@!t8,!s5&Q1Q!s?+!t>-!sD+F!s]-!tD,!s;-^!s5,!tJ+!w4Jp+01C!w76p+01B!sz%2S3;!s8&A!s8&!wC+;!wC<!u5$B!ub1B!ub+B!ub6C!ub+C!ub7C!ub1!$c9-!sm0D!sm+D!sm7D!sm1D!sm+!vONG!vO:!tD&2S3<!s8&E!s8&!vO+!$Tf3!u,'F!u,+F!u,7G!u,1!$V|+g02RMp+01Hf}O2!#Hk$g00?JS3=!%Kp$SjS3>!sH$!sj%!#ZA%!s8+O3g02UJp+01K!uX'!$W43p+01I!sY$!tq%9g02ViS3?!s]$Q!t/%IO1Q!t9,3Q10Q1^f0g02XFS3@!u2&K!xt+!$K]%S3!yn$Hf1g00V@S3B!s`$6!sf&2Q!sa+MO1g00=HS3C!si&MO1f0!xt%i211z!vy$1Q!si&!sI$LO1!sp8f!#>-+1f0Q!sy+!sV$6!vx$Xc!s:,O1O6Q1O!s4&fiO6Q1^f1g02YD!sI'2eO2i222Hi!s}$2i231!s1%!v'$!u^%Nf1O1!yo%pB1123g00Q;S3!sl$M!wH'L!wH7Kp!wb$!w#$9!xZ$1g00R\S3E!vn&Q!s0%JO1O3g00T;S3F!ut$F!uQ+F!sQ&g00TWS3G!sE-!s@$f0!s}%MNS3H!sC%f0O1O2i241s!uD$4S3IO6O!#TA'!sy'!t5,O3!wJ'!s8$M!wJ&!|qLP!uu3g000NS3J!tj$2ZaS3Kg00V^S3!u+$M!wy$O1S3Mg02[?S3NQ!sS'\eS3O!tW&OO1!t^%2g02]BS3Pg02^cS3Qg02`FS3Rg02agS3S!sT$Q1TO2S3Tg02cIS3U!x4$>!so&!%R{$b>S3V!|x$1a[S3WQ19!sF&!w%$fRS3XQ18!s=/!tZ,O2!s2-4O4!s60!s213PQ3QQ3R!uM%Q3OQ3XQ1V!tZ+Q!sQ+S3Y!uZ&!uy'0W;S3ZQ1Q!sc'ZQ1S!s`+!uY$[Q3S!t+$!sn%!t'$!sy'!tV/S3\!vZ$daS3]!v,3!s3/!sY'Q3\O6O2S3^!|q$!tE,=!%Wd$2S3_O2Q3^n010!s#$20000S3`O1S3aQ1fQ3`!ux+`Q3aO2Q3`!sT-10!xB$O!s900S3bQ!ww'Q3!#o;$!s-$S3cQ!wx$Q!ws$!s:&dO1!uj$8Q3d!y:+!s,%!w^%3CQ3c!s>&!s5%1f!sb&eg02f:S3f!sE$g00WXS3g!su$F!tI%3eO2!#5C$O2!u^01S3h!tg$hO1!t>%!u=4i!w{'MQ!{;'Q3Of!tr'!y/-!vz$N!x?$Q!zj/!$V:$!uk/!s<&!uj+!s8-f1O2f!zK&!s2&!z;@N!z;+N!u9'!z8+Q!z38!$X0&!z00N!z0,N!tS%S3jO2Q!y{/N!y{/!sL$Q3j!ys%k!ys,N!ys/O2Q3k!yp3lO1S3m!x-$l!yp+lQ3mO2Q3l!yp5N!wY3n!yp-!#\0$!s-$S3o!yp1!s:$p!yp,p!yp<op!yp3!sb$qQ!yk&Q!yf,nO1Q3q!yf=r!t]$r!wS'!u32!#?p'i!#?p-!#;}&Fg00IlS3s!y$&MO1!s0&LO1Q3GQ!s@,!s;$f1!xH$H!s>%!#8u$!#8p&t!#8p&!sZ+L!st+M!#8p&!sB+NO1!s3$!#8pKQ!#Bc3!y}&KQ!#8a$N!#8a'u!|G/!#4H%P!wQ%NO2S3v!|R3P!#5k%w!|U0P!|U8P!|U4P!#82,P!#7n,P!#821!sB3!|u@P!|u+P!xH+!|uAP!|u&S3x!|x0P!|x,P!tv1S3y!}$2P!}$/!sT0Q3y!}0%z!}0,P!}0/S3{O2Q3z!}33|O1S3}!{I$|!uk+|Q3}O2Q3|!}35P!}33~!}3-!#Ni$!s-$S40!}31!s:$!wb,41!x`+!s,%!}3+40!s>&!}3,!sb$2!}3&N!}3-~O1Q42!}3<43Q1QQ43!wi'!u3344!wl'!zR/!z>/TQ!#?L4!uN+f!uE+f!yynYp!yc=!#>UE!yQ%45!yQ2!#>P9PO1Q45!yQ$46Q3_O2Q46!y:247O1S48Q1fQ47!u+'47Q48O2Q47!#>9D49!y:,49!y:%49O1S4:!y:0!s:%;!y:,;!y:<:p!y:2!sb%<!y:5!t?$4<!y:==!t]$=O!#>/8!#7G&44!#7G-i251c!s3$5Q!#IH%!#<l+!s0$M!#7G$!s@,!s;$f2!#7G%!s>$!#7G-!#I6-!sg+!s{+!#I6+!#E8+!#I6NR!#7DBOQ1!xr$>O1S4?!#7G5Q!wQ%OO2S4@!#7G2Q!#50$4A!|<0QO!#7G6Q!#7G3Q!#7G,Q!|0-QO1O4S4B!|O-!sE3!#7J?!tN$Q!sQ+!u5&!#7J>!sX$!u@$C!|w0Q!|w,Q!ty1S4D!|w2Q!|w/!sT0Q4D!|w%E!#7J+!sG$!#7J'4FO2Q4E!}63GO1S4H!{L$G!}6+GQ4HO2Q4G!}65Q!}63I!}6-I!}6&IO1S4J!}61!s:$K!}6,K!xc+!s,%!}6,J!s>&!}6,!sb$L!}6&O!}6-IO1Q4L!}6=M!t]$M!wi'!u34!zI'!zU/!zA0!#>U7!yMVf!#=i3!yE:!#=WE!y3&OO!#=WG!y3$O!y3%PQ3{O2Q4P!xt3QO1S4R!w2$!u:+4QQ4RO2Q4Q!#=@D4S!xt-!$ej$!s-$S4T!xt1!s:$U!xt,U!xt<Tp!xt3!sb$V!xt6SO1Q4V!xt=W!t]$WO!#=@8!#7+'N!#GM7Q!#\L'!#T&+N!#7#+!s@%!s;$f3!#7#,Q!#GH/4X!#7&-!sj+!#Tx+3!#]^/!x+$!#7&NS!#7&BP!#7&%YO1S4Z!#7&5R!wO%PO2S4[!#7&2R!#4h%\!{t0!$s9$!#7&2R!#7&3R!#7&,R!|<-R!#7&$]!|[-!sE3!#7&?R!v`+R!xI+!#7&@!$uR&!|r0R!|r,R!tv1S4^!|r2R!|r/!sT0Q4^!|r%_!#7#+!sG$!#QU,4_!}-3`O1S4a!{D$!#XG'4`Q4aO2Q4!#XG5R!}-3!#XG,4!#XG%4bO1S4!#XG0!s:%!#XG+4d!x]+!s,%!}-,c!s>&!}-,!sb$e!}-&P!}--bO1Q4!#X=<4f!t]$f!wc'!u34g!#6p&!zO-!z;/!#>28!yG`f!y?@!#=15f!y$2hO!#=%G!y$$h!y$%iQ!#<j$i!xl3jO1S4k!w&$j!xl+jQ4kO2Q4j!#<jEl!xl-l!xl&lO1S4m!xl1!s:$n!xl,n!xl<m!xl4!sb$o!xl6lO1Q4o!xl=p!t]$pO!#<j8!#6t'g!#6t<!#Px+!#b%'!#6t%!s@%!s;$f4!#6t,S!#Fu:!#bj+!s{'!#6q+!#Ac+!#6qNT!#6qBQ!#W;&4q!#6n5S!wI%QO2S4r!#6n2S!#`g4S!#6k7S!#6k3S!#6k,S!|'-S!#6k$s!|J-!sE3!|J@S!#6k'S!x@+O2S4t!#6n>S!#6n6S!#6n+S!ty1S4u!|l2S!|l/!sT0Q4u!|l%v!#6n+S!#6n2v!}$3wO1S4x!{>$w!}$+wQ4xO2Q4w!}$5S!}$3y!}$-y!}$&yO1S4z!}$1!s:${!}$,{!x]+!s,%!}$,z!s>&!}$,!sb$|!}$&Q!}$-yO1Q4|!}$=}!t]$}!wf'!u34~!#5=&!zO-!z;/!#=v8!yJQ!y#:f!#<g7!x^4!#<N9!x^-50Q3Cf!xV150!xV251O1S52Q1fQ51!tt'51Q5!sT$1!#<FD53!xV,53!xV%53O1S54!xV0!s:%5!xV+55!xV;54!xV3!sb%6!xV5!t?$56!xV<57!t]$7O!#<F8!#6X'~!#6X4g01@7p+!#TB&g01@YS58!#5|$!s>+3Q4>O2Q4YQ3JQ!sD/Q!$I;%!#5{KW!#5{;f2O1!#5m5V!v^%TO2S59!#5m2V!#5m4V!#5m7V!#5m3V!#5m,V!{&-VO1O4S5:!{I-!sE3!#5m?V!#5m'V!wU'!u2$;!#5m>!%/b&S5<!{w0V!#5p+V!t|1S5=!|82V!|8/!sT0Q5=!|8%>!#5p+V!#5p-S5?O2Q5>!|C3@O1S5A!zY$@!|C+@Q5AO2Q5@!|C5V!|C3B!|C-!$1w$!s-$S5C!|C1!s:$D!|C,D!xc+!s,%!|C,!#<X$!|C/!sb$E!|C&T!|C-BO1Q5E!|C=F!t]$!%jR$5G!u68H!z\:!zH5U!zH5U!wW%!yaQ!y>8!y+2UQ!xk4U!xk/U!xk8IQ!xT%I!xT3JO1S5K!vj$J!xT+JQ5KO2Q5J!xT5U!vD3L!xT-L!xT&LO1S5M!xT1!s:$N!xT,N!xT<M!xT4!sb$O!xT6LO1Q5O!xT=P!t]$!#hv$5Q!u66!#5t&5H!#5t-f1!#5;+RQ16O3S5Rg01jXS5S!#5C[!wZ$!wi%!tD%!wk%!tF+!s[$g01k2S5TQ12!sk&!st%V!st7U!vH%8Q13!sS%!t'$!#8T$p!#9g&!#7Fgg00KJS5UO1Q!|<:V!sR+Q!sM%!w5@!um-O2ei262U0!s5$6f0O1g01A<Q5RO1g02gRS5W!{9&!#[f%SO2g00gQS5XQ15!sB4Q1^!s0$!s?,O2!#9J+!sN,O3!~&$JQ!sm/W!sE%U!sm+U!s?,O!$>&N[!vk5!#3H%f2!#3G2Z!#3G4Z!#:i7Z!#:i3Z!#:i,Z!#3g,Z!#:i$Y!#4-,!sE32S5Z!#:l>Z!#:l'Z!#:l&XO2S5[!#:l>!%8%&S5\!#4f/Z!#:l+Z!u#1S5]!#5#1Z!#5#-!sT0Q5]!#5#$!$2r,Z!#:l0_O2Q5!$2r25`O1S5aQ1fQ5!#YQ'5`Q5aO2Q5!#YQ5Z!{F3!#YQ,5!#YQ%5bO1S5!#YQ0!s:%!#YQ+5!#YQ%X!v^'!#5>+c!s>&!#5>+!sb$!#YQ&X!#5>,bO1Q5!#YQ<5f!t]$f!uw%g!z#>Y!wb&h!z&0!%>M$Q!yCCi!#:N3!xx7!xf2YQ!xM4Y!xM/Y!xM8jQ!x6%j!x63kO1S5l!vL$k!x6+kQ5lO2Q5k!x65Y!x63m!x6-m!x6&mO1S5n!x61!s:$o!x6,o!x6<n!x64!sb$p!x66mO1Q5p!x6=q!t]$q!sE$!#6%&g!#:82!#4X&X!t`%VO2Q!#:4L!#4D75!x,$5!xU&r!s9$i!s9$i!tY0r!tY,!$JK$BGS5sp+01\f0O1!$KA'f0O2S5tQ1^!$GE%6g02h4S5uQ10Q5Y!us%O2O2i271j!sx$7S5vQ5TQ12Q5v!t|'Z!#6B7!zC'!{+9!#601YO1O1S5w!#63/Y!#63,Y!ul%x!s5-4S5yO4S5zO2S5{!sN1|!s51}!vE$}!s3%~!tm0!}$%X!}$%60!tz0X!}$&yO4S61O2S62!s~063!s514Q1QQ64O1S65!wW&Q5vQ5~O2S66g02iLS67!vX@5}Q64Q65g02k9S68!sSA|Q!tQ/g02laS69!sZA{Q!u</g02nKS6:p+01[!s_AhQ60Q5zQ61g0303S6;!s[$!sX<!t0$!v{'p!{j$:g031\S6<!t=%!y$,!w62f?O6O=O:O:O:!$K//!yT$0!s%$!zt$!$OV&[O1!{%$F!s3'!#r=$!%D^%O2Q!{g%^!$0f$!{g'!w{$=Q1^f!sd%6f!{Y+!}N%!$O#$!#cg&!$Qn-!tOCf!tG:!t=0!sU&\!tt'!tE8!t94Z!t9/!%NK%!sc$g01G<S6>f1!tf1!#=f$!%Jw$6?!sN%cS6@!tX%6?O2Q15Q6?!u&%Q!s?%!$SS,\!sj+!tx$S6A!sX&Af!uX,_f3!vy&7Q1^f3!uX0]!uX,f0!sE&!t+']!t++!sL$S6B!tp$HCS6!yn$`f4!wz/4O2S6DQ1^f4!t10!%D8%O2S6EfCf4f0O2O3i281L!vg$8!#5R$5Q6B!',5$1H]S6F!t0,6Eg033=S6G!tg&^!tg+!%Dj$5s!tT$^!sE:!#i'$!uM+!sE2S6H!s5-3O!$[H'!s:'!s],!sr+6H!s;-3!wb$!t,+_!t,+!%B/%0Q!u/+`!y7/`!y7&S6I!u:5`O1Q!s>$!u32!s>'S6JQ6I!t}-6I!sH,!tv,J!s;-!tv2a!tZ/a!zk+!#:7$i4Q1TQ1hO2S6K!td$6!#H1$!$^Y%!%?}%16Q1i!|&-000S6L!sK'TO2S6Mg00i\S6Ng00j8!s|%f1O3pB0000i292Ha!xu$9S6OQ6MQ6N!sf'!t$/!sF$Pp-0!s%+!~K'!s%,g00j\S6Qg00k<S6Rg00khS6Sg00lTS6T!sI%neS6U!s1%oNS6VQ!s%-g00omS6!%]u$6XO1S6YO1S6ZO1S6[O2S6\Q!sn'm=S6]!s1&f!t%&G!#Gl&6^Q!t3$Q6ZO2S6_O3S6`!sa%!s?'YO2S6a!s4'XO2S6bO3O3O3S6cg010LS6dO2S6eQ6QQ6RQ!s/,S!sp1VQ6!#3I%fQ6cO3Q!s^%g!sU'g!s^4f!s/'b!sj'WO2S6hO3S6i!sg&!s[4!uq&Q!u?,a!tV4!%d&$6jQ!sr%kO3S6lO3S6m!s|5m!t5<!tQ'g0118S6nQ6R!z~$!s$0g011XS6o!sC$g0128S6p!sh$p!$[[$2VS6qQ10!#4G$rf2Q!s5%6O2O4S6sf1!sQ%!s=&5O2S6tf3g0134S6uQ10O1O4S6vO4S6wg013RS6x!s=$g0140S6yg014TS6z!s;'5?S6{g015^S6|Q6|g016>S6}g016^S6~Q!sQ&Q6{Q!sG$Q!sB$7BS70!sB;fS71!sB7f8O6S72g018JS73!se:8nS74!v-%9YS75Q10Q1@O2S76g01:<S77g01FYS78Q10Q!sG&!'6^%2S79g01BXS7:!s>$6O2S7;O3O4g01:cS7<O7O7Q!u39Q!u-:9O6S7=Q!u%9Q!t|$Q76Q77!t\'Z!t\+>O4Q!tB%O7g01;jS7?Q6|O1Q6y!st8!w99!u#<!ta@>g01<LS7@!vD-!'7o&O2S7A!tk&S7B!spB!uM+>!se-C!uh$!sk'!vtT:O6S7D!tGB!t2%!vd/Q!v_B!svBg01;CS7E!uJ'?O2S7F!t-&!t&aFQ7@Q76!srK!x@W;Q7E!v,,!vx;;O6S7G!tQ-!t:^!v9'S7H!uuH8!sb'9O3!w|,8!s$'g01=!sl-}O2S7Ig01=Uf0f2Q3HQ3JQ5U!#>N$3Jg01>Gf0!#DJ$UO3dg01?!$s4$6f1O3O4S7Ji2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<i2=4__x1pB012=i2>4__x!#RC$>i2?4__x!#GV$?i2@4__x4!s4$@i2A4__x5!s4$Ai2B4__x6!s4$Bi2C4__p!sz%Ci2D4__p!sz%Di2E4__p!sz%Ei2F4__p!sz%F!#>]@!#BA$f6!#AR$f3!#{@%6O2!#A}%f7!sA'f2!#Ad%!#Bt&f3f6O2S7K!sH&5f6!s['9!s9+3O3S7L!#A{$5f6!w,$7K!#GG+!sh$Mf=!#E9+6f5O2S7NQ1^f5!#LW%6!#K61!s+;12=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$Ff0!#E=+eO!$zm$!#Fo+e!#Fo'e!#Dw$5!#DT+e!#F0&7O!sJ1!su/7OO2!sr,f5f3!t:/!sn'f;f4f6f7f:fMO?i2G7__arith!yl$Gi2H6__sat4!s6$Hi2I!s6%5!s6$Ii2J2z3!s2$Ji2K2H!s2%Ki2L2z2!s2$Li2M2H!s2%MO3!#K1+i2N1ln200112400021012N1112N!sS$!yc%!z,%3!#Qe%YO1fvO6Q!#Yx%yO2g033_S7PQ5wQ!#XK-!z9&!#@C%Q!#@-%!#?J%1O2S7QQ!#?+%!#4zo!#=7$EO2!#3n/!#5&:3O6S7R!#5&-HO8Q7IQ7J!~V%!~J%!~A%!~9%!}C%S7S!|k'!{%%Ef0!$ni%6=!zZ4CS7T!%&J%!#Rr+HO!#dF,p+01DO!x+%GO4O!%#b&!#La%Q5r!#Km%Q!s1%1O!s-$O!#Tq-]!#Tq8!wr%!#]e1[!#lo3[!#]b,!%tJ%!s2+4O!#Vu7S7UeQ7UeQ66eO4O4i2O2C!#4\$O!#R'$^p+01V!sp&X!s|$!#WK%!%+3,!#]2$7!to$!#o~L\!#`b?!#nD,f!#V^/!t?%2S7W!#n<>!%zG&S7X!#hT/[!#n<+[!vL1S7Y!#hm1!%zt$!s3/!sT'Q7YO6O2S7Z!wi$!t@,!#n<'7[O2Q7Z!#i+17\O1S7]Q1fQ7\!vk%PQ7\Q7]O2Q7\!#i+4[!#i+17^!#i++7!#UV$!s-$S7_!#i+/!s:%`!y8+7`!z`%Y!v^'!#i+'7_!s>&!#i+'!sb%a!#i+%Y!#i++!t?$7a!#i++S7b!tO$b!ui%c!x/6!wl8!wZ2ZQ!wA4!#rW9!wA/dQ!w&%d!w&3eO1S7f!u@$e!w&+eQ7fO2Q7e!#r@D7g!w&-!%a0$!s-$S7h!w&1!s:$i!w&,i!w&<h!w&4!sb$j!w&6gO1Q7j!w&/k!tO$!%ZE$!#kG%7cO!$F\45WQ3XQ7V!{E&!}K&lp+01WO2!#zz%!s6,!~9%WQ7lO2Q3O!s@,O3!#xK&!~A-!#rd%Q!s2+p!#oR$!#{|+!sW2[!sW-!|n&!#f,$!tI+YQ7mO!#|7N_!#37Df!$TV?!&$;&S7n!z?0^!~s,^!z&+!#_:$7o!zX2^!zX/!sT0Q7oO6S7pO2S7q!~v,^!~v1rO2Q7q!zr3sO1S7t!y0$s!zr+sQ7tO2Q7s!zr5^!zr3u!zr-u!zr&uO1S7v!zr1!s:$w!zr,w!zr%\!x?%\!zr-v!s>&!zr,!sb$x!zr&\!zr-uO1Q7x!zr/y!tO$y!ui%z!wnJ!w\2]Q!wC4]!wC/]!wC6{O2S7|Q!w+%|!w+3}O1S7~!uB$}!w++}Q7~O2Q7}!w+5]!w+28!#qr+Q80!w+%80O1S81!w+0!s:%2!w++82!w+;81!w+3!sb%3!w+5!t?$83!w+-84!tO$4!~x0!%]-01!}P6\!}P-!#k4$85p!~5$2!}403?f!{[/!w;+O3S8!#@l$4Q!#x&'!|N'`!w[+`!t%%7O2O2!#kr%!s>$a!#nx%!%?g%i2P1kpB112PS88g035Kf2!t;&`!tE+!&-F$!t$,Q87f!#q]'0!#_a3bQ6k!#`6'!#_\&!#FA+!#^k,!vf$9f!#FV&3O2O4!#FUC!#F>=g0372S8:!s1&US8;Q!#FT+TO2S8<Q79O3Q7FO3!#Te1!#Vd^>Q7@Q79!sr3!#TzE!t{$Q7F!te$S8=!#TM&8!#GoG>!s+$?!wR,!z/-f!xp$>f0O2f2O2!#Q5$!#Pd$!}}$Xf2f3O2S8?!#P53!#O{1!$;&$_!yY,!z,&aO1f4f8O!#Md$GQ7SQ!#Hw0!sQ$!#Hw+a!}?%K!#Hw&!#FK5!#n5%0!#P?/a!~&&!tC'!s=,O2S8@O2f!#<v+1!#MN8!z3$!z%%!#ei&!z#_Q79!x'$!yu$8<!ye$S8A!xnQ!#Z4$F!xq'9!sl$!zU%!sq+!xtI!xk+f!&&a%!%LJ$!vc%f1!xZ%!#xK$8>!#KK/!xV&f0!v|7fn!wp,=Q!#8V'!wj$fGO6f0O;i2Q2HK!tU$Qi2R2HP!s2$Ri2S1!s1%!$/;086Q88Q3!zq$5sf3!$-0&!$,~/Q8@O!#MG'0127!#9~/`!#9~-!#5I/Q87O6!sR0_!sR/_!sR4O3!{`4S!{T%`fDQ!#6d9!sm,!&>1$8BO2O2fEQ!#w:-!#R&$!#wX-!#7I'!#wM8!sE/!#wT5!sE-S8C!s5-!#ya2!sS$!#wi38C!#wi@!xl+!#9}'!#^:4!#862!#qn'!w6$6^Q6bO3Q6kO3S8D!#q_38D!#8`1!#8b4!s+%rf2!}[,f1Q6v!}bE!#kgQ!#Wt87O6!#85D7!#gs+!#j{=!sl@6Q7EQ7C!#33'!tAFC!#k2N!tb:2!#5$D@!#4:&6!#4:$!u^,!#5#O!#<P$@!#m9,!#:lO!s+$@!s+$A!s+$C!s+$D!zT9!#ee$5!#dm%2f3!{x,f3f4!{h'f2f4!{_&!#ey$^f2Q3Xf4!$1?'1^Q3C!#;Z$f4!#;YB!s+$!#dV-!#dP%f0Q6D!~7,c!|i+!&<b%!s<5f1f4!#3=%cO1!tN$9!#6s$!s+$L!s+$MO2i2T2Hk!v$$T!s+$PO3!#6F'!}s$!#6I9B!#6I17pQ7{O3g00foS8E!#M?%!&KI&Q5X!u5$!s;115Q1T!s;,O2!#O=+!&L&'3!s:,`!s^'!#QV%!sv'a!sv7!#3{%!#Q?Ke!#]PF!#LG+f!$hn0d!#7n+d!#7n'd!#6U$F!#L_1!sG$6!s3/!sT'Q8FO6O2S8G!#Py+!sG$!#Py'8HO2S8IQ8G!#Lv18JO1S8KQ1fQ8!$ZJ'8JQ8KO2Q8!$ZJ1S8!$Z7,8!$Z7%8LO1S8!$Z70!s:%!$Z7+8!$Z7%b!#Lc$b!#Lc,M!s>&!#Lc+!sb$!$Z7&b!#Lc,LO1Q8!$Z7,S8P!tO$!$Z%$8Q!w@PcQ!w#4c!w#/c!w#8RQ!vh%SQ8R!vh3TO1S8U!u9$T!vh+TQ8UO2Q8T!vh3V!vh-!$f`$!s-$S8W!vh1!s:$X!vh,X!vh<W!vh4!sb$Y!vh6VO1Q8Y!vh/!vF$8!&b?$!#PM%8!&ra01!|G,!&P=&Q!%gL$e!{r'd!$B26c!sX$p!}>$9S8[Q1K!w`$E!w+'!s0%b!#P[$\!$}/&f!wA'!s0%!sO$G!s@-!s;$f0!sq$!$}/$f!%4}/8]O6O4S8^!#?Y%!sm,!t%+O3S8_!#Il&!s;$eO!$}8Qh!~\I!~C+g!yl+g!zs%`!tH&!s5&a!sc$!ze-gQ8`!ze2g!ze/!sw0Q8`!ze%b!~f,g!~f1cO2S8d!s{%8!#d]28e!zS-e!zS&eO1S8f!zS1!s:$g!zS,g!zS%e!zS%e!zS-!vu&2S8h!zV,!se$i!zV&e!zV-eO1Q8i!zV,Q8hO2S8j!vt98`!#Pc$k!vS3f!vS5f!vS/f!vS8lQ!v<%m!v<&m!v<3!%_N,8!%_N%8nO1S8!%_N0!s:%!%_N+8p!v<<o!v<+q!v<,!se$r!v<6nO1Q8r!v</q!}d-jO!#g,48E!z9,!#zH/O2S8s!{[,O2S8t!#;b%!s>1Q15!|&-8sO2!w@$!sJ0O3S8u!{M0!w#,!&Oq%f!s2+S8v!#<v+!{e3w!t=,!w`&2S8x!}FNk!#g=H!yE1j!u/,j!u/+j!t`%!%\q2j!y^/!sT0Q8!%\q$8!%\q,j!}31{O2S8|Q8yO2S8}Q8!#bs28!%\;,8!%\;%8~O1S9!%\;0!s:%!#xB+9!%\;%h!yx%h!yx,90!s>&S9!#8f,!se$!#b5&h!yx-~O1Q9!#b5,Q92O2S94!vdGiQ!vK4i!vK/i!vK795Q!v4$96!v4%97Q9!%Yv298!v4,98!v4%98O1S99!v40!s:%:!v4,:!v4<9!v4+;!v4+!se%<!v45!tB$9!%Y8,Q9!+-\,94!#;l4!ye+h!uj+h!xp$9=!{D&!s5&>!#<0%k!z~'j!#<06i!sX$p!|P$9S9?!#<0/i!#<0'hO1O3S9@Q3F!%i?+!z@$9!sO+!%jQ,j!s;$f0Q!%j9$S9AQ!%j<-i!s_+j!s~%B!%j?/kO!%j?Qn!}PA!yb1m!va,m!va+m!vR%CO2S9D!y~0m!y~/!sW0Q9CO6S9EO2S9F!}N,m!}N09GO2S9HQ9CO!$p=&9EQ9C!$&E2mO1O1S9I!yv&!s;0J!v3%2S9K!s0%4S9LO4S9M!z1&C!sG+N!s8'!z%&k!z%+!u'-!z'&S9OO2Q9NO2S9P!vP?l!s[$S9Q!v70l!v7/l!v76RO2S9SQ!ux%T!sj&U!u{'R!u{/!%fl0!uD&!ub&O4S9V!tw&!uR>l!uR2W!sY&!|Z+PO2S9X!#:e1!%bA'!sj$k!#3M/!&+^-k!s;$f1Q!&+<$S9Y!#D%&!sU+!si+O3S9Z!$`9/!v<$!#D%No!{7On!{7,n!tV+n!z<%[!#641n!w{/!sT0Q9[O6S9\O2S9]!{4,n!{41^O2S9_Q!s~%!x7%\Q9[!{43n!$2S3!&Vo$9`!v,%!xJ$lO4S9aO4S9b!xH&[!sD&S9c!s8'!xZ&l!xZ0!t}&!xZ+dO2Q9cO2S9e!~XA!v-4!~<:!v-,fO2S9gQ!uo%h!uo0fQ9[Q!u7%i!tO&!u&7f!tz1j!sQ&!zV+e!#B:5!$p,L!#5Q4!~&2!}$2!#3?$k!|^'!~a+O8Q!|',Q!#\[%!#Yf%20!#Yf89[O2S9lO!#Yi,S9m!$pg,9Cf!++n$!sY%9C!$8q%9LO2S9nO!#ZL/S9o!$p]%9o!uT'm!{nOl!{n,!#4=+l!zv%pO2S9q!#4nFlO1Q9pO6S9rO2S9s!{q,l!{q1tO2S9uQ!t%%v!w''rQ9p!{t3l!{b%!$r00!s;$p+01jO2S9x!s0%4S9yO4S9zO2S9{!vR$p!sJ+|O2S9}!s;%!yy&j!#5Y4!$wS'S9~O2S:0Q!s_$:1!vY?k!u=%:!|'1k!v@/k!v@5:3O2S:4Q!v%$:5!sj&6!v%&:3Q9pQ!uF$:7O2S:8!tX&9Q!th%:!s6$!$ry$9oQ:1O2S:;Q67!xo@:0Q!s`$Q68!sN@9}Q!t8$Q69!sNA{Q!th$Q6:!{W+1o!{W:C!zq2:<!t&AvQ:6Q9zQ:7Q68Q:<!sQ>uQ!v`$Q6;!sNAsQ!w8$Q!$tV$n!sSAqQ:2Q9rQ:3Q6!#7,$!sS<!xH$!xz'p+01iO:f=O=S:=O:O:Q6<Q:<!sr&!xF$f=O6S:>!$tJ0p!zS$!#i$%!$qa/nO1!zy$c!$IW%n!#Fp'5s!#3m%1!$E,8!~4+o!zA+o!}9$:?O2S:!#v>%S:A!#3|%:?f!sD$B!sk+:?!$t|\!u-+!$tu,Q!t:%!t00!vs$O2S:C!t6<!t&4m!t&&N!$tf'Q!$ta0!#U`$!vM+S:D!$tC'1Q!s3$15Q:D!$t\:o!se+!vO&E!sX&Ef!w?02!$t_8!w?'20!w?'20!sn%FO2S:G!u%&!w<&Ff!&^I$!se%:!#<6%2S:H!sN%!$uD2!s|%Q!s|-IO2Q6C!tb&3!$uB&!$u80!tb+!$Jb'2!$`]$:JO2S:K!xy%L!te,Jf4O2S:M!sk+:J!v/%2S:!&$s$6C!t>,:LfV!$v/&!$Qy-!sq$I!uX$6>f4Q:J!w6+!s3&:M!s8+5!tt,2!tt+2!tt%O!wH&Of5!wH/5!+q-$4Q7!tw$6!ud33!sn+3!sn%P!{6'!u^'Pf6O2S:Q!se+:P!v;%2!wE/6Q:P!w+/6!+jU$!$Xk&7O2S:RQ1^f7!tP34!tP+4!tP%SO2S:T!w6%UO2S:V!tY'S!+r>$!sk&:S!uu%2S:W!sT%XQ6F!tK,:U!#~{'!t3%Q!t3-Y!#~~1!sH3!#~~1!sg5Z!s5-!#~~1!sS%g!sr3:Z!s;-3!u$%[!t0,5!t0+5!t0%\Q1!$yg+26!~1%3C!vX,6!vX+6O!$Eg$!+?U$!wv$]O2S:^!u\36O1Q:]!uU5!s>'S:_Q:]!uG-:]!sH,!u@,_!s;-!u@&`!ss,7!ty57!ty+!%YT&25!ty+aO2S:b!ud$KQ6LQ6OQ!$xo&!#68&!s%-!$%y2!$%p'\O3Q6lO3S:c!$t>8fQ:c!$;[3!$%y-w!$%Zq!$$QB!$:N/!sS@AQ77!sS,!$%l=2!soH!$&]&S:d!$mQdF!$%',9Q7>O3S:e!$=igA!$^@1!$nCdC!srK!$m/\!$oN+=O!$n$D!$mSP:e!$mS7!$+F]B!s+$!$+L%S:fp!$k9?Q1^f3f!~g+f5f!#5S&f6Q!$jO&^f1Q8!%4_$f7!$A,+!,&y%:R!+rR&!$jK/Q3Xf6f7O!#B'2!$jRgS:g!$jI,2!+m6&!#7W+;!#7W'!+qE$:h!$id+!sC%F!s0+!sW'f>!$il%=fcO=!$,E,H!s+$I!s+$!w[%K!$,]/!#>>&Nf0O1Q:QQ6FQ:VQ:XQ:YQ:[Q!#8G$:^Q:`Q!#5m9!wi9!#5s5!%'p4bQ6jO3S:iO3O3S:j!#6%;j!%+l:f!$Jz-!t>5!sB'S:kQ!%'w1!$9c2!%'?,tf3!$KH%7O2O4!$9es=!#5nG!|v%!s+$8=Q76O3S:lQ!%%^$!#6xBD!t0H!$9<N!#9dnCQ7@!#6I-!sS@!$~@$[O2S:m!u+$F!uuEG!szA!so&!$<3O!sv?8=!$PI/S:n!su`:m!$Q@PB!#8#B:n!w&B>Q7@Q:l!#7tqi2U4__x7!s4$U!#8&-!s+$ES:o!#3HA!$=b$!$|-&5!#CO'f0f1O2!#NI$!$|W,8!#8X'4!$|W25!#8w,7!#8w+:!s9+5!$>K&5Q8?!$>e$5f9f5!#9$$6f!+RJ&5Q3Xf5!#KM$p!#Iy0pf8!#9#oU!#9,-!s+$ES:qf0Q:h!tV$!#FT0!#8h/!#FT$9!v>&S:r!#9H-!#9s0:rO2!#9W0!sa$f>!#9^7!$|L&=O?!#9\N!#9Z+!${h/1!${h58!sLH!#]2$!$|6&l!#bC$J!$|9'9yO2Q7PQ9wQ!#bT%!$|/9!${}\HQ!${0X:s!${0+5t!${%<:tf0Q15p!#]C$J!#s0%p+01g!$zw-S:!ug$!$zz,9PO!$zz&!s1$1O!s-$O!#Zv'!#ie&!#\v1!#iZ&!{M&9[!|A%!#[B%9[!vy'a!#Mz$v!sT%S:w!#[K-S:xeQ!s&$;e!%ne$F!u-$O1f0O6i2V1!yB%V!#{a+f0O6!s:%i2W3EQC!s3$W!$-2k8}!$+B,}!{4$!s-$S:y!$+B0!s:$z!#r1':z!$%4::y!s>&S:{!$+B+!se$|!$+B5}O1Q:!&1H,Q:{O2S:}!#o$07!$'&,!,Ci$!s-$S:~!$'&07O1S;0!tt+;0!tt<~!tt';1!$'&+!se$2!$'&57O1Q;2!tt-;1!#qv+:!+zY/S;3eQ;3ei2X2C!}F%X!#\-&!$&|'Q9=O2S;4Q9?Q9@Q9AQ!$%7~RQ9HQ9MO2S;5!#~+$;!#\M$!t]$mO1!#~i;!sH+!#mi';7O2S;8!sm&9!t41TQ!#}>/!sd%l!t-:l!t-+l!t-/:!#}L1;!'9j/!s-$5!$Bd/k!sn+!#}I,!s@%p!#}I%!$BL%;;!$BL/j!s_+!#}I$;<!$BL/!#}Iq9_Q9b!#xs,!t3%n!v;+!#z~4!sH+!v;,=!#{,&;>!t'1hQ!#yx'S;?!$cO%!s~6m!$o9&!sv%@!#z%1;>O2S;A!#z+3!$%Y-!#v#+k!$%Y1!#mS$f2!$%Y&;B!$%Y/!#sF/O3S;C!$%Y/m!w6R20!#xi@!#u3,oQ:?!#~51oO!#u0,!#mm/Q:?O6S;DO2S;!&aB,!sJ$!#xJ';F!#~D';DQ:?!#x?2o!$%53o!#x<&m!#4;$mO4S;GO4S;HO2Q:C!y+/o!y++m!x+0o!y++o!y+/I!sg&S;J!uy<n!uy5!$+89!uy,KO2S;LQ!ub/KQ:?Q!u,%M!u,Ef!t}8N!s_&!z3+JO!$%6^!},5!|'+;?Q!|A+O8Q!{?,Q!$$m11!#x<2!#sZ&!sU$7!$$_-[!$$_+!#=}&!sK%S;O!$$L%;O!#7<<!#615kO2S;P!#6P%QQ!#6`$R!#5[+Q;OQ;9O2S;SQ67!t+A8Q!s`$Q68!sNA6Q!t8$Q69!sNA5Q!th$Q6:Q9m!sQ@9H!uC$MQ9kQ6;Q9m!sQ>FQ9SQ9G!#z`%o!sSADQ9QQ9EQ9R!#z`%o!sS<!z9$p+!$9f$p+01jO:f>O=S;T!#z^$9m!sp&9CQ9Lf>O6S;U!#z^4kQ!#M|%!#wR/!{E$CQ:C!#H#%o!#Df42!#Df2!#uy&S;!#p&'Ff1O2S;W!#Dl':F!#z:\!tb+!#z:-!t:%!t0'!#v|&!t%61!#}9=!#z,/:E!#yl-!#y:+!tC$!#yl':I!s?&I!#yS03!#yS2!#wK$O!#wH,!#y/'!#w8$!#xz5!vw$Qp!#x<';X!#tt-4!#xz8:O!wE'Y!t<,Of4O2S;Z!sO+:Op+02!'FX%!#x[%!sw%;YfW!#x[:;X!#x[,O!#x[-OO2Q;Z!#x[,:P!v7&P!#xB06!#xB2!#vL$!ty,Sf6O2S;[!sD&W!v:/6Q:S!uy/7!#wo&!#we95!#80&!#te%;\!v:']O2S;^!tB&;\!#Tg/;\!x0$!sQ'_!#w_%!t;%;]!#uM+!#ul2;`!#u%2!sH2!#tQ&\!s;-!#wF2!sY$g!sY7g!sY-O2S;a!#uy0!#vv'O2S;!#eq$G!#uK,:aO2S;c!tp3!sA'!t6'bQ:a!#va-a!sN,!sK/!s;,!t[&d!t[,8!#va48!wO+8O!#W3%6O!#ZK%2S;eQ!#go0Q:fQ!#j50<O!#j52<!vF+<!ui%f!#W\,<!t>+<!v8+<!#j5/d!#j5];[Q6FQ;^Q;_Q;`Q;aQ!w6%;cQ;dQ!uD6oQ:qf0Q;f!#ZF5!ty0!v9%:!v9&S;g!uY/!v+1;g!#ZF/<!#ZF$:!#ZF'!uo1!#ZF~!#ZF\m!%1g&6Q9nQ7PQ9IQ!$Nm%Q:sQ!#XA,lQ9`!$G#%p+01h!#XA/;h!#7}0Q;>!#XA'!s1$1O!s-$O!#8}'!$495!#Wu%;!#:\%!zW%i!#Wr/;jeQ!s&$S!#Wr-l!#WY-!#Mt+!s:/!#X%4!s+$!#Wzm|!#Wz,|!xh$!s-$S;k!#Wz0!s:$l!#V++l!#V+:;k!s>&S;m!#Wz+!se$n!#Wz5|O1Q;n!#V+-mO2S;o!#D$06!#Wz,!#4a$!s-$S;!$D+/!s:&q!tt,q!tt<p!tt+r!#Wz+!se$s!#Wz56O1Q;s!tt/r!#Hb,oO!#Wz/teQ;te!s6$Xf0O1i2Y1bn200212Y000010211000!s'$i2Z2b0!xE$Z!s+$Y!xy&d!xe`!$zkL8IO1S;u!wm$!,6`$3PQ8IQ;uO2Q8I!%Fk1;v!wQ,;!'rU$!s-$S;w!wQ0!s:%x!wQ,x!$uD:;wp!$uD1!sb%y!wN&!$uD,!t?$;y!wN,S;z!tO$z!#7p${!u[=SO1S;|!u[$!&gp'8SQ;|O2Q8!&i22;!#`x,;!#`x%;}O1S;!#_&0!s:$<!#_&+<0!u[<~!u[4!sb$1!u[6}O1Q<1!u[-<2Q1QQ<!s7%!z3'{!z30<3eQ<3ei2[2C!#6{$[!#_/'T!$x:+O2Q8[Q8\Q8^Q!$v/~!$v/&!$u\$8b!$q>%b!$g61<4!w-,<!$9C$!s-$S<5!w-0!s:%6!w-,6!$q>:<5!s>&S<7!w1+!se%8!w1&!$q>,!tB$<8!~6-<7O2S<9!uA7k!uA$l!uA&l!uA3:!uA-!,y9$!s-$S<;!uA1!s:$<!uA,<!uA<;!uA+=!uA,!se$>!uA6:O1Q<>!uA/=!yD,<!#aO41Q8tQ8uQ!$q{'8wQ!$qWx8z!$m$$<?Q8!'N42<@!vU-!'sy$!s-$S<A!vU1!s:$B!vU,B!#8$:<A!s>&S<!#Yg'!se&D!#8$4!tB$<D!vU/CO2S<E!uC;95!uC&FQ95!uC3G!uC-!,HS$!s-$S<H!uC1!s:$I!uC,I!uC<H!uC+J!uC,!se$K!uC6GO1Q<K!uC/J!xr-E!xr/f1Q9>!#jq~!#jq-3PQ9F!$k[$9M!$^K3S<L!sT4S!$i7$<M!#jD,!$h33<LO2S<N!#ih39YQ!$g9~!tp%]!$b|$!#hv+!$dF+<O!sT4g!sT&!$cA'!$bx3<OO!#`h^!wG5!vt2<MQ!$bg8!v_,Q!$aJV9s!$\x$<PQ9zO2S<Q!$\g$<R!$\g$<S!s6&T!s`3:4!s`&UQ:7O2S<V!sP&W!s`&X!$]I0<TO2S<Y!$]IB<SQ!s`$!$]IB<RQ!t8$!$]IB<QQ!th$Q6:Q!$\pA<PQ<U!$\pI!$\H$pQ:=O:Q!$Zw,!#|u3<L!#KZ'!s1$1O!s-$!~@&!#{|1<ZeQ!s&$Y!#{|5!#Jt~!#Jt/<?!#5_,!,v'$!s-$S<!$nz/!s:&\!#5_+\!#5_;[!s>&S<]!#5_+!se$^!#5_5?O1Q<^!#5_-]O2S<_!tt1F!tt-!,_o$!s-$S<`!tt1!s:$a!tt,a!tt<`!tt+b!tt,!se$c!tt6FO1Q<c!tt/b!~n-!+q>/S<deQ<d!#Jt,Q!#{X~!#{X1F!#{X$<e!#7V%f!#k?$<g!s6&h!sU1S!#7[,!#zB3<h!#5>35Q;;Q!#yH~RQ9]!#7P,!#xi+<i!sL1g!#xi,<jQ!#xB3<iO2S<k!#7N3;BQ!#wH~RQ;EQ!#uR+!#ts+<l!sL1LQ!#sq+!#sB3<lO!#sBp!v\+<j!#sB/!v?,Q!#rFG!yV6kO2S<m!yu&n!z,&o!#rF0<!|w$p!#rFB<gQ!s`$!#rFB<fQ!t8$!#rFB<eQ!th$!#rFF!#qs$MQ9kQ;TQ!#pM,!#\h3<i!#84+i!#84%i!#Vm+!#\>0<qeQ!s&$p!#\>~!#\>Wz!#\>,!+C}$!s-$S<r!#\>0!s:$s!#6R+s!#6R;r!s>&S<t!#6R'!se%u!#\>5zO1Q<u!#6R-tO2S<v!yx15!#\>,!#k1$!s-$S<!#Wk0!s:%!#Wk+<x!tt<w!tt+y!tt+!se%z!#\>55O1Q<z!tt/y!}^-!-@t/S<{eQ<{!#8H,!#\9;!#\3~!#\3BGO1S<!#YV$!'ep'8GQ<|O2!%Vi0100S<!#YV,<!#YV%<}O1S<!#YV0!s:$=!#YV+=!#YV;<!#YV3!sb%!#YV5!t?$=!#YV-=2Q1QQ=!s7$S=3!u[=RO1S=4!u[$!'Tm'8RQ=4O2!%U\0100S=!y{-=!y{&=5O1S=!&sK/!s:&7!u[,7!u[;=6!u[3!sb%8!u[5!t?$=!#X$,S=9!tO$9O!#\3,=3!z$0=:eQ=:!z$%[!z$Li2\2B!#lg$\!s+%i2]2C!s}%]!#\t$^p+01ZQ85O!%V$&_!yz'!,3d3p+01]p+01\!s[$!+>N&!%@i%]O!s0'\O1O3!'cy/!&i0+!sL$!'cy,!tN$]f0Q!'ca5!&l5+^O!'ca2_!#?lRb!|@?p+01a!y'+p!%oH2!$5-2a!$5-3a!$5-&_!y2%_!y2,!sl+!sE&S=!%FN'!t,+!s0$_!$5</!tO$!sH'O2O1S=<!#4A%=;O2S==!u73`!u70`!+4[$!u/1`!u/4`!u/<f!u#,>!u#/`!u#:`!u#+`O!}z-Q=>!{=-=O!#@w4!%G1-!xE$!s0$^O!%G10_!s;$f1Q!+2D5^!s\+_O!+2D2`!#H@Rc!y?Cb!w-0b!y?+b!y?5!,/2$=?!w90b!w9'`O2S=@!s0%4S=AO4S=BO2S=C!yN,b!sQ-DO2S=E!wP,b!wP+`!wP0b!wP+b!wP,S=FO2S=GQ!sm%H!{eK!uL/!%E54!#wh%`!yL&=D!{A9`Q!z{,!+QR,=H!x}4!$FT0!yj,_O!$FT0`!s;$f2!$FT%!$FQ/_!zH03!#L+/a!#3>Rd!x}Cc!vW0!%q_/!x}3c!}54!,12$=I!ti%!vj$aO4S=J!#3D0c!w4%aO2S=K!w%/c!w%+a!xq0!%dr+c!xq/LO2Q=KO2S=M!{<KcO1Q!t]&!s`%N!$G~-a!z73f!~Y0!,v],=MO2S=O!~\7!#NY'!&+y+`O!$G{0a!s;$f3Q!+Ol5!&'V+aO!+Ol2b!x]Se!x]Cd!vF0d!vF+d!x]5d!x]4d!~Y'!#?%+S=P!xZ1d!sH+S=Q!xZ/dO!#Aj4p!%kG/d!#6w0QO2S=R!znKdO1Q!tZ&!tFBf!t>=!x\+RO!#R0^!}'5!zo+=NQ!{,+O8Q!yh,Q!%?\'e!$F$,!{'+!%Gh/!{A,!$+Q$=J!u:%!u'+7S=S!#R~%=S!#8h<!#6EP!#80$TO2S=U!#7,%VQ!#7=$W!#5n+Q=SQ=HO2S=XQ67!tMAGQ!s`$Q68!sNAEQ!t8$Q69!sNACQ!th$!$Ei%d!sS?!uK$!uh%=BQ=Tp+01_Q!'6E$d!#3L,!v#9fH!'6L2p+01`!}b$!$Bm2!z>$CQ=Q!$3%%d!z0+!x]%g!'6@-!t2$e!+O5%=Y!$2+'!s?,!xW-1!$E<O!tV+f!tN:!t=7p!y~$!t@=!t44c!t4&K!%@Z:!#3y/O2S=!$BB+1Q!s3$15Q=Z!%@Z:e!se+!%mj$=[!sX&[!'68,h!$F&'!vq'fO1!%?~/!s<+!tW%!uW&!'6H3f!t<+!%mo$=\!$E2&1i!'6C-!sI$gO1!$pe$!$F9&!s<'!t|%!t0$S=]fL!$Ec&!vb$!$Ea'=\!$Ea$F!t+,=!$By+!%vc$!sx'!&;W4!sE31!%9$/!sE3S=^!s5-!&;W2!sS$g!sr3=!t9-O!&;W1h!t,+h!sX%!'6:,!#\n%!v/+!&\e%g!$>Q&=_!uD5iO1Q!s>$!u=2!s>'S=`Q=_!u/-=_!sH,!u$,`!s;-!u$2j!td2j!#Yw'!'6N+!%;#W\!%;03aO3S=aQ:iO3S=b!%'6&=c!sa&!s/+!sj6_Q=b!%'Q$!sY$d!sY'd!sY3=aQ6!t-$e!%+X-:k!s/3!t2,_Q=e!%<M5!s$/!%<Y|2!%%vD!%+N07F!%:I$=f!%+NI=!t0H6!%+N~!%+N=6!%+NNA!%+CJ!%:9B!%;5-!%?1f!%>/$9!%'LJ!sr@9!%>/8!ua^!%C2I!tG$=f!%+H3!%=<jp!'%LH4!#4<$!'+S%!'%S64!&C/$!%'z-4!%'z,6f!#7o,f1!&CN,6!&CN+5f7!#;M&4!/At'5f4!%+4&5Q3Cf4!'%AE!%=gOf0!$P4+!#6l$!+68%l!#8R'!$O}%1!,Cs,!s5&Q=!$O}/!sa+f;!sr,!$Os&O<!wj$!$OqN!$OK4!'#{D!#W{%@!%&k'=A!%&k$=?Q!#X_%!$OS1aQ=I!#R}%p+01]!&|g==MO!#qf&!s1$1O!s-$O!#C9-f!#Da3d!&SF%!#CG0d!#J@+!%V#'!#CM0S=heQ!s&$X!#rP-a!#rP5`!#rP5_!s:1!tC$^!#m0__!#QwB^!#Kh/!'Oz/!#Qw2^!#Qw3^!#Qw&!&iQ4!sl+p!&iX0!t&+!s0$\!#Qq/!tL$!sH'!#j1-i!x,$i!#BI$j!u93]!u90!'T\/!u93]!u94]!u9C]!u98]!u9:]!u9+]!u91k!u9$!&wm/=!&7f/S=leQ=l!#lD$]!#sFMVp!'1O%bO!'9-$O!scN!y_L!'wz>388S=m!'wz;=n!sR+Q!sM%!vw$!'wz9=n!v4/!v,%6!$Se$^1ri2_1ei2`1nn1!uV$12^!uV%12_1112`!uP%!s+$!&F;&P!|e6O!s:1!+bU&!}I4M!s:1!xS$L!}I`M!vh<!+C%%J!#:N$1S=!$Xl$!sD%O!tK,!sK$O!'qK3L!&mx$=p!#t~,pO!$zn$!#tv-pO1S=!$Y3+!s1$1F!s>&rO2Q=r!{k%S=s!s?$s!}/%t!{%$tO1!tI0!tl'3!'x=&L!}7+LO!&~h%!t{$!#wG,!s2,!$||,L!si$!s_'!ud,!|N%u!$}='Q=uO1S=vQ16Q=v!to$!&{9%=uO1O6O2S=wO1S=x!&Kx%SQ=wQ3CQ=x!+=6/=!+B81S=yO1S=zQ1fQ=y!u\'=yQ=zO2Q=y!sT1!tk$!{O3{!w@-!,EO$!s-%!wE0{O1S=|!wE,|!x?+!s,%!wA&}!#:T&}!sF+O2S=~!#42$Q=~O1S>0!#43%J!#yH,~O1Q>0!#4&+!u\2>!te$>1!wb'!u;3>!wq'!z<8K!z<<K!z<%>!+@2,>3!z<5>3O1S>4!uu+!s1$1F!s>&5O2Q>5!uy&>6!s?$!$no$>7!u,$7!z<C!,=31!z<LK!z<,!,8V+!,=v&>8!z<,>8O1S>9Q16Q>9!to$!&@/%>8!z<&>:O1S>;!z<+>:Q3CQ>;!z<0>:!w^3<O1S>=Q1fQ><!u\'><Q>=O2Q><!z<5K!x#3>!w@-!/A>$!s-%!wE0>O1S>?!wE,?!z<8>@!z<&>@!z</>A!z<&>AO1S>B!z<5>AO1Q>B!z<=!s|%C!wb'K!#8S8>2!#;a/>DeQ>De!#6c_!,FN$!#6_$O2S>E!s8&K!uU'!tI'!$SE/ei2a3HWipB212ai2b2AW!s2$bi2c3Hwl!s3$ci2d3Hhw!s\$di2e5Hins!s5%ef1f0O2n20!u`'12!s/&!sF$Vi2f4Hin!,@#$f!sTEg3Ha!,Br$g!sSEh3Hao!s3$h!sS+1!sS;i3Hbb!s3$i!sSEj3Hbv!s3$j!sSEk3Hp!tU%k!sSEl3Hwr!s3$l!sSEm4Ews!,G\$m!sTEn4Hst!t&%n!sTEo3Hmt!s3$o!sSEp3Hsn!s3$p!sSEq3Hb!x_%q!sSEr3Hl!s3%r!sSEs4Ep!t%&s!sTEt2Sl!s2$t!sR'1!sR<u2S!{8%u!sREv1V!s1$v!tQEw1X!s1$w!sQEx1!%Zg$x!sQ?2!sQ$y2Hu!sR$yi2z2HS!s2$zi2{2HW!s2${i2|1R!s1$|i2}4used!s4$}i2~2t!~_%~i302t1pB0130i311B!s1$1i321!sm$32o").
Qed.

  Lemma hw_rel W B t1 t2 :
    REL W C B bnd ms pm t1 t2 -> REL W C B bnd ms pm (hw_st t1) (hw_st t2).
  Proof.
    intros R. unfold hw_st. rel_fields R. destruct (_ <? _); [apply rel_set_high_water|]; exact R.
  Qed.
  Lemma WHI_hw_st t : 0 <= ds_lookahead t -> WHI (hw_st t) = WHI t.
  Proof. intros H. unfold hw_st, WHI. destruct (Z.ltb_spec (ds_high_water t) (ds_strstart t)); dsr; lia. Qed.

  Lemma slide3_rel W B t1 t2 have :
    REL W C B bnd ms pm t1 t2 -> HWc W t1 -> SI c0 s01 t1 -> have = 2 * ds_w_size t1 - ds_strstart t1 ->
    let r1 := st_slide3 t1 have in let r2 := st_slide3 t2 have in
    snd r1 = snd r2 /\ exists W', REL W' C B bnd ms pm (fst r1) (fst r2) /\ HWc W' (fst r1).
  Proof.
    intros R HW HS Hhave.
    si_facts HS D X V Sw Sl Epbs Hl0 Hbs Hsn Hmt Hstr Ewsz Hwr Hpo Hbv Hbb Hao Hai Hins Hinsw Hhw.
    pose proof (df_wl _ D) as Hwl. pose proof (r_win _ _ _ _ _ _ _ _ R) as AW.
    assert (HWi : forall i, i < Z.max (ds_high_water t1) (ds_strstart t1) -> W i).
    { intros i Hi. apply HW. unfold WHI. rewrite Hl0, Z.add_0_r. exact Hi. }
    cbv zeta. unfold st_slide3. dsr. rel_fields R.
    destruct (Z.ltb_spec have (cs_avail_in (ds_strm t1))) as [C1|C1]; cbn [andb]; [| split; [reflexivity | exists W; split; [exact R | exact HW]]].
    destruct (Z.leb_spec (ds_w_size t1) (ds_block_start t1)) as [C2|C2]; [| cbn [fst snd]; split; [reflexivity | exists W; split; [exact R | exact HW]]].
    assert (BL : aeq (fun j => W j \/ 0 <= j < 0 + (ds_strstart t1 - ds_w_size t1))
                     (arr_blit (ds_window t1) 0 (ds_window t1) (ds_w_size t1) (ds_strstart t1 - ds_w_size t1))
                     (arr_blit (ds_window t2) 0 (ds_window t2) (ds_w_size t1) (ds_strstart t1 - ds_w_size t1))).
    { apply aeq_blit_self; [exact AW | clear - C2 Hbs; lia | clear - Sw; lia | rewrite Hwl; clear - Hstr; lia | intros k Hk; apply HWi; clear - Hk; lia]. }
    destruct (Z.ltb_spec (ds_matches t1) 2) as [C3|C3]; dsr; rel_fields R;
      destruct (Z.ltb_spec (ds_strstart t1 - ds_w_size t1) (ds_insert t1)) as [C4|C4]; dsr; rel_fields R; cbn [fst snd].
    all: split; [reflexivity|]; eexists; split;
      [ try apply rel_set_insert; try apply rel_set_matches; eapply rel_set_window; [apply rel_set_strstart, rel_set_block_start; exact R | exact BL]
      | unfold HWc, WHI; dsr; rewrite Hl0;
        intros i Hi; destruct (Z_lt_le_dec i (Z.max (ds_high_water t1) (ds_strstart t1))) as [L|L];
        [ left; apply HWi; exact L | right; clear - L Hi Hhw; lia ] ].
  Qed.

  Lemma read_buf_snd s dst n : 0 < n <= cs_avail_in (ds_strm s) -> snd (read_buf s dst n) = n.
  Proof.
    intros Hn. unfold read_buf. cbv zeta. rewrite (rb_len_eq n (cs_avail_in (ds_strm s)) Hn).
    destruct (Z.eqb_spec n 0); [lia|]. destruct dst; dsr; destruct (ds_wrap s =? 1); [|destruct (ds_wrap s =? 2)| |destruct (ds_wrap s =? 2)]; reflexivity.
  Qed.

  Lemma fillw_rel W B t1 t2 n :
    REL W C B bnd ms pm t1 t2 -> HWc W t1 -> SI c0 s01 t1 -> 0 <= n <= cs_avail_in (ds_strm t1) ->
    exists W', REL W' C B bnd ms pm (st_fillw t1 n) (st_fillw t2 n) /\ HWc W' (st_fillw t1 n).
  Proof.
    intros R HW HS Hn.
    si_facts HS D X V Sw Sl Epbs Hl0 Hbs Hsn Hmt Hstr Ewsz Hwr Hpo Hbv Hbb Hao Hai Hins Hinsw Hhw.
    unfold st_fillw. destruct (Z.eqb_spec n 0) as [N0|N0]; cbn [negb].
    { exists W. split; [exact R | exact HW]. }
    rewrite (rel_strstart _ _ _ _ _ _ _ _ R).
    pose proof (read_buf_window_rel0 _ _ _ _ _ _ _ _ (ds_strstart t1) n R ltac:(clear - Hai; lia) ltac:(clear - Hn; lia)) as RB. cbv zeta in RB.
    destruct RB as (Ek & Est & R').
    pose proof (read_buf_snd t1 (RB_window (ds_strstart t1)) n ltac:(clear - Hn N0; lia)) as Hk.
    pose proof (lz5_eq _ _ (read_buf_lz5 t1 (RB_window (ds_strstart t1)) n)) as (Estr & Elook & Ehw & _ & _).
    destruct (read_buf t1 _ n) as [u1 k1]. destruct (read_buf t2 _ n) as [u2 k2]. cbn [fst snd] in *. subst k2 k1.
    exists (fun i => W i \/ ds_strstart t1 <= i < ds_strstart t1 + n). split.
    - dsr. rel_fields R'. apply rel_set_insert, rel_set_strstart. exact R'.
    - unfold HWc, WHI in *. dsr. rewrite Estr, Elook, Ehw, Hl0 in *.
      intros i Hi. destruct (Z_lt_le_dec i (Z.max (ds_high_water t1) (ds_strstart t1 + 0))) as [L|L]; [left; apply HW; exact L | right; clear - L Hi Hhw; lia].
  Qed.

  Definition wv (s : deflate_state) := (ds_high_water s, ds_strstart s, ds_lookahead s).
  Lemma wv_fp_tail s len : wv (fp_tail s len) = wv s.
  Proof. unfold fp_tail. destruct (_ =? 0); reflexivity. Qed.
  Lemma wv_tr_flush_bits s : wv (tr_flush_bits s) = wv s.
  Proof. destruct (tr_flush_bits_cases s) as [E|[E|E]]; rewrite E; reflexivity. Qed.
  Lemma wv_flush_pending s : wv (flush_pending s) = wv s.
  Proof. rewrite flush_pending_eq. cbv zeta. destruct (_ =? 0); rewrite ?wv_fp_tail; apply wv_tr_flush_bits. Qed.

  Lemma WHI_wv a b : wv b = wv a -> WHI b = WHI a.
  Proof. intros E. unfold wv in E. injection E as E1 E2 E3. unfold WHI. rewrite E1, E2, E3. reflexivity. Qed.

  Lemma tsb_some_facts t off len lastv : 0 <= ds_bi_valid t <= 16 -> 0 <= ds_bi_buf t < 2 ^ 16 ->
    let a := tr_stored_block t (Some off) len lastv in
    ds_pending a = tsb_hP t + 1 + 1 + 1 + 1 + len /\ ds_pending_out a = ds_pending_out t /\ ds_strm a = ds_strm t
    /\ arr_len (ds_pending_buf a) = arr_len (ds_pending_buf t) /\ ds_bi_valid a = 0
    /\ SF a = SF t /\ wv a = wv t.
  Proof.
    intros Hbv Hbb. cbv zeta. rewrite (tr_stored_block_eq t (Some off) len lastv Hbv Hbb). unfold tsb_tail. cbv zeta.
    rewrite upd4_pending, upd4_pending_buf, upd4_bi_valid. split; [reflexivity|].
    split; [unfold upd4; reflexivity|]. split; [unfold upd4; reflexivity|].
    split; [| split; [reflexivity | split; [apply SF_upd4 | unfold upd4; reflexivity]]].
    destruct (negb (len =? 0)); rewrite ?arr_len_blit; unfold tsb_lenA; rewrite !arr_len_set; apply tsb_hA_len.
  Qed.

  Lemma SF_tr_flush_bits s : SF (tr_flush_bits s) = SF s.
  Proof. destruct (tr_flush_bits_cases s) as [E|[E|E]]; rewrite E; reflexivity. Qed.
  Lemma SF_flush_pending s : SF (flush_pending s) = SF s.
  Proof. rewrite flush_pending_eq. cbv zeta. destruct (_ =? 0); rewrite ?SF_fp_tail; apply SF_tr_flush_bits. Qed.

  Lemma final_rel W B t1 t2 :
    REL W C B bnd ms pm t1 t2 -> HWc W t1 -> SI c0 s01 t1 ->
    let r1 := st_final t1 flush in let r2 := st_final t2 flush in
    snd r1 = snd r2
    /\ (exists B', REL W C B' bnd ms pm (fst r1) (fst r2) /\ PBC B' (fst r1))
    /\ WHI (fst r1) = WHI t1 /\ SF (fst r1) = SF t1.
  Proof.
    intros R HW HS.
    si_facts HS D X V Sw Sl Epbs Hl0 Hbs Hsn Hmt Hstr Ewsz Hwr Hpo Hbv Hbb Hao Hai Hins Hinsw Hhw.
    pose proof HS as (HDC & HK & Hm & Hst & Ho & Hp). pose proof (df_bl _ D) as Hbl. pose proof (df_wl _ D) as Hwl.
    cbv zeta. unfold st_final. cbv zeta.
    rewrite (rel_t_have _ _ _ _ _ _ _ _ R), (rel_t_mb _ _ _ _ _ _ _ _ R). rel_fields R.
    assert (PBC0 : PBC B t1) by (left; split; [exact Hpo | intros i Hi; exfalso; clear - Hi Hp; lia]).
    match goal with |- context [if ?c then _ else (t1, need_more)] => destruct c eqn:Hcond end.
    2:{ cbn [fst snd]. split; [reflexivity|]. split; [exists B; split; [exact R | exact PBC0]|]. split; reflexivity. }
    pose proof (t_have_eq t1 ltac:(clear - Hbv; lia) ltac:(rewrite Epbs; clear - Sl; lia)) as (Eh & Rh & Rhdr).
    assert (Hleft : wrap32 (ds_strstart t1 - ds_block_start t1) = ds_strstart t1 - ds_block_start t1) by (apply wrap32_id; clear - Hbs Hstr Sw; lia).
    rewrite Hleft in *.
    assert (Hhv : t_have t1 <= ds_pending_buf_size t1 - (ds_bi_valid t1 + 42) / 2 ^ 3).
    { rewrite Eh. destruct (Z.ltb_spec (ds_pending_buf_size t1 - (ds_bi_valid t1 + 42) / 2 ^ 3) 65536) as [l|l]; clear - l Rhdr Epbs Sl; lia. }
    set (len := MIN (ds_strstart t1 - ds_block_start t1) (t_have t1)) in *.
    assert (Hlen : 0 <= len <= t_have t1 /\ len <= ds_strstart t1 - ds_block_start t1).
    { subst len. unfold MIN. destruct (Z.ltb_spec (t_have t1) (ds_strstart t1 - ds_block_start t1)) as [l|l]; clear - l Rh Hbs; lia. }
    clearbody len.
    set (last := if (flush =? Z_FINISH) && (cs_avail_in (ds_strm t1) =? 0) && (len =? ds_strstart t1 - ds_block_start t1) then 1 else 0). clearbody last.
    cbn [fst snd]. split; [reflexivity|].
    pose proof (tsb_hP_range t1) as HP. rewrite Hp in HP.
    pose proof (sb_hdr_eq' t1 ltac:(clear - Hbv; lia)) as EP. rewrite Hp in EP. pose proof (proj1 (sb_hdr_eq t1 ltac:(clear - Hbv; lia))) as Ehdr.

    pose proof (tr_stored_block_rel0 W C bnd ms pm B t1 t2 (Some (ds_block_start t1)) len last R (proj1 (proj1 Hlen)) ltac:(intros HH; discriminate HH)
                  ltac:(intros off Eo _; injection Eo as <-; split; [clear - Hbs; lia|]; split; [rewrite Hwl; clear - Hlen Hstr; lia|];
                        intros i Hi; apply HW; unfold WHI; clear - Hi Hlen Hl0; lia)) as R1.
    rewrite Hp in R1.
    pose proof (tsb_some_facts t1 (ds_block_start t1) len last ltac:(clear - Hbv; lia) Hbb) as Fa. cbv zeta in Fa.
    destruct Fa as (Fp & Fpo & Fst & Fbl & Fbv & FSF & Flzv).
    set (a1 := tr_stored_block t1 _ len last) in *. set (a2 := tr_stored_block t2 _ len last) in *. clearbody a1 a2.

    rewrite (rel_block_start _ _ _ _ _ _ _ _ R1).
    pose proof (rel_set_block_start _ _ _ _ _ _ _ _ (ds_block_start a1 + len) R1) as R2.
    assert (Fb : ds_pending (set_block_start a1 (ds_block_start a1 + len)) = ds_pending a1
                 /\ ds_pending_out (set_block_start a1 (ds_block_start a1 + len)) = ds_pending_out a1
                 /\ ds_strm (set_block_start a1 (ds_block_start a1 + len)) = ds_strm a1
                 /\ ds_pending_buf (set_block_start a1 (ds_block_start a1 + len)) = ds_pending_buf a1
                 /\ ds_bi_valid (set_block_start a1 (ds_block_start a1 + len)) = ds_bi_valid a1
                 /\ SF (set_block_start a1 (ds_block_start a1 + len)) = SF a1
                 /\ WHI (set_block_start a1 (ds_block_start a1 + len)) = WHI a1) by (repeat split; reflexivity).
    set (b1 := set_block_start a1 _) in *. set (b2 := set_block_start a2 _) in *. clearbody b1 b2.
    destruct Fb as (Gp & Gpo & Gst & Gpb & Gbv & GSF & GWHI).
    assert (Epf : ds_pending (bi_flush b1) = ds_pending b1) by (rewrite bi_flush_pending, Gbv, Fbv; reflexivity).
    assert (Hpb : 0 <= ds_pending b1 <= ds_lit_bufsize t1 * 4).
    { rewrite Gp, Fp. rewrite Ehdr in EP. clear - HP Hlen Hhv Epbs EP Rhdr. lia. }

    pose proof (flush_pending_rel0 _ _ _ _ _ _ _ _ R2 ltac:(rewrite Gst, Fst; exact (proj1 Hao)) ltac:(clear - Hpb; lia) ltac:(rewrite Epf; clear - Hpb Sl; lia)
                  ltac:(rewrite Epf, Gpo, Fpo, Hpo, Gpb, Fbl, Hbl; clear - Hpb; lia)
                  ltac:(right; split; [rewrite Gpo, Fpo; exact Hpo | intros i Hi; unfold Bx; right; rewrite Gp in Hi; exact Hi])) as R3.
    pose proof (flush_pending_shape b1 ltac:(rewrite Gst, Fst; exact (proj1 Hao)) ltac:(clear - Hpb; lia) ltac:(clear - Hpb Sl; lia)) as SH.
    cbv zeta in SH. destruct SH as (po & st & E & Ei & En & Ea & Eo & El & Hlen' & Hpo' & _).
    pose proof (wv_flush_pending b1) as L3. pose proof (SF_flush_pending b1) as S3.
    rewrite E in *. rewrite Epf in *.
    set (s9 := bi_flush b1) in *. clearbody s9.
    split.
    - exists (Bx (Bx B 0 (ds_pending a1)) (ds_pending b1) (ds_pending b1)). split; [exact R3|].
      unfold PBC. dsr. rewrite Eo, Gpo, Fpo, Hpo in *.
      destruct Hpo' as [[A1 A2]|[[A1 [A2 A3]]|[A1 A2]]].
      + left. split; [exact A2 | intros i Hi; exfalso; clear - Hi A1; lia].
      + right. split; [clear - Ea A2; lia|]. intros i Hi. unfold Bx. left. right. rewrite <- Gp. clear - Hi Hlen' A2 A3 Hpb. lia.
      + left. split; [exact A2|]. intros i Hi. unfold Bx. left. right. rewrite <- Gp. clear - Hi Hlen' A1. lia.
    - split; [| rewrite S3, GSF; exact FSF]. rewrite (WHI_wv _ _ L3), GWHI. apply WHI_wv. exact Flzv.
  Qed.

  Lemma SF_st_wupd t used : SF (st_wupd t used) = SF t.
  Proof.
    ltac2:(KReplay.run1z (kr_t_DeflateTaintStored ()) [] "##U_p%1p%2p'2g000nS10g0000S11g00V^f0g004OS12O!sG$NS13Q13g00BaS14g01XmS15Q!s%?1Q11O2!s'$S16!s3/7!s-&8!sQ'8!sD,O2!sr76g01kMS19O2Q!s';!s`95Q19!sJ&!tB$:!t9,!s'2!sf3:!tH%!s;/g01laS1;g01n4S1<Q1;O!se$!s0?!t$%!t977!u-&S1=g038XS1>Q13Q10g02ZaS1?f0O1g02[?S1@!s@+\eS1Ag02<IS1Bf3O1f!wk$2]BS1Cg02^cS1Dg02`FS1Eg02agS1Ff3g00;`S1Gg00<>g00<cS1HO1O1S1IO2S1Jg02cIS1KQ11g02SjS1LQ1JO1Q12g00b>S1M!sA$1a[S1Ng006PS1O!sI$S1PO1g00fRS1Qg01c:S1RQ1PO1Q1B!sH&SO2Q1SO4O4O2S1T!s?$TO!wZ$Ug02D]S1VQ1U!vZ%CQ1DQ1E!uj%Q1AQ1Qg02IBS1Wf3O1Q1Vf3O1O2f!v\$X!v:'0W;S1YQ1V!s_'Yg02GaS1Z!ss$Df3Q1Q!sc&Q!v[%!wF%[g02daS1\!zu$LQ1[O1S1]Q12Q1]!ty$[!tD$!s-$O6O2S1^O1S1_Q1IO2Q1FQ1^g00=HS1`Q1_Q1GQ!v{$!xX$^n010!s#$20101S1aO1S1bg02MiS1cQ1a!uk+aQ1bO2Q1a!sY1f3!s600S1dQ!wo$!tz$d!ti&!s-$M!s<$NQ1O!s7$S1eO1!uk$RQ1e!yB%f2!wL'fQ1`!sa$f!s@%O2S1g!s:$cQ1gO1S1hg02f:S1if2g00WXS1j!st$B!sF$Q1hO2!{J'!u\3k!t$$k!wm$!u62O1Q1>!wD$3f0g00MNS1lQ1=Q1>f!sv$Q14!s5%!x7'?g00K!zK$@!y'-Bf2O1f!yZ$m!yK-Ff2!w^$S1n!vE-n!{1$!v@1nO1S1o!v@,o!zp&!s>$pO2Q1p!vJ'q!s?$q!zp%r!uR$r!zk<Q1Wf2!zf%!uF$f!sO$!zR&!z^/Q!zY+2!zY&!s]$!uO$!wV%sQ!zT,sO1S1t!u<$t!t]$s!xi&s!zT'uO1S1v!zT,u!x<$v!zO1u!wq3wO1S1x!xd$w!uJ+wQ1xO2Q1w!zJ22!zJ3y!w'-y!t_&y!zJ3yO1S1z!w0,z!x#%f1!v~'{!zJ'{!s@%O2S1|!zJ'|O1S1}Q1if1Q!z@,|O1Q1}!z@=~!sv$~!wy$20!u/3!zC%2O1O3eQ1m!wY$3!z7-!z#&f0!yp04!yp%21!uk,21!yp521O1S22!uf+!s1%B!s>&3O2Q23!up&24!s?$4!tu%5Q1VQ25!yp@4!yp%!sX$f3!ypD4!yp&!s]$B!s]%O2S26!yp,26O1S27Q12Q27!t]$6!x7%26!yp&28O1S29!ut&:Q1FQ28Q1`Q29!ys028!wL22;O1S2<Q1cQ2!#;`%CQ2;Q2<O2Q2;!ys24!ys22=!w--=!tb&=!ys22=O1S2>!w3,>O1f3!v:$!w%&?!ys&2?!s@%O2S2@!ys&2@O1S2AQ1if3!ys,2@O1Q2A!ys<2B!sv$B!sE$!y`$4!#4}$Q!#4x'3!ud%X!yp7!xH0f0!x0B5!x0&5!x0%5!x0'C!x0-CO1S2D!x0$D!u7$C!vL&C!x0'EO1S2F!~z+2E!x,$F!x,/S2GQ2E!ua3HO1S2I!vJ$H!x0+HQ2IO2Q2H!x025!x03J!x0-J!tb&J!x03JO1S2K!x0,KO1f4O2f4!x0'L!x0'L!s@%O2S2M!x0'MO1S2NQ1if4!x0-MO1Q2N!x0,S2O!sh$O!wz,5!wz&2:!wkD!wc/f0Q1F!wb&6!wb&!|?$Bf6!vg'P!wb-PO1S2Q!wb$!ti%P!u~&P!wb'R!uA$ZQ2RO1!|^1R!wT3SO1S2T!un$S!wT+SQ2TO2Q2S!sT3U!wD-U!tD&U!wD3UO1S2V!wD,VO1f5O2f5!wD'W!wD'W!s@%O2S2X!wD'XO1S2YQ1if5!wD-XO1Q2Y!wD/Z!sh$Z!wD,6!|@'!vx$2GO1!sv$GO!#;t&!|CCC!wM,7!wM&7!wM%7!wM'[!wM-[O1S2\!wM$\!tr$!#C[%2!#C[&2]!wM']!wM1S2^!sO$^!ti$2!#CX22_!w+-_!s{&_!w+3_O1S2`!w+,`O1f6O2f6!w+'a!w+'a!s@%O2S2b!w+'bO1S2cQ1if6!w+-bO1Q2c!w+/d!sh$d!w+,7!#4F2!za$S2eQ2ei201bn0112001!uC%pB212!wZ+E!wZ&E!wZN2]!sa$]!vJ%]!vJ3f!vJ-f!vJ&f!vJ3fO1S2g!vJ,g!vJ3h!vJ'h!vJ,i!vJ'iO1S2j!vJ3iO1Q2j!vJ/k!sh$k!vJ5!v;$!v67!vJ9!vx'4O1O2!s]M!#Fb4388O1Q!#@:@!sr@g02Pmf1f0!uH'1!sZ$i214usedpB0121i221t!s1$2o").
Qed.
  Lemma SF_hw_st t : SF (hw_st t) = SF t.
  Proof. unfold hw_st. destruct (_ <? _); reflexivity. Qed.
  Lemma SF_st_slide3 t have : SF (fst (st_slide3 t have)) = SF t.
  Proof. ltac2:(KReplay.run1z (kr_t_DeflateTaintStored ()) [] "##<Qp%1p'2g000nS10g0000S11g03:2g00W;S12f0g01YMg006Pf1O1O1O2g02\eg02<IS13f1O1g02C8S14!sG$2O!sx$NS15Q15g00BaS16g01XmS17Q!s%?1Q11O2!s'$S18!s3/9!s-&:!sQ':!sD,O2!sr78g01kMS1;O2Q!s';!s`97Q1;!sJ&!tB$<!t9,!s'2!sf3<!tH%!s;/g01laS1=g01n4S1>Q1=O!se$!s0?!t$%!t979!u-&S1?g038XS1@g03:PS1AQ10!v`$5!sO$0!s\$!x+$ZoS1B!sD-0Q12g02D]S1C!s7/GaS1Dg02`FS1Eg02^cS1Fg02[?S1Gf3g00fRS1HQ14f3O1Q13f3!t{%S1IQ1HQ1CQ1I!s?$!s-$!s@%Jg02daS1KQ11g02SjS1LQ1JO1S1Mg004OS1NQ1M!s[$JO1!sk$JO1O6O2S1OO1S1Pg00;`S1Qg00<>g00<cS1RO1O1S1S!zK$agS1TQ1Og00=HS1UQ1PQ1QQ!sK$!tS$VQ1On010!s#$20101S1WO1S1Xg02MiS1YQ1W!{@&]BS1ZQ1WQ1XO2Q1W!s^1g00WXS1[Q1Uf2!u'$!s^$O1O4Q!w''f3f2O4!s^00O!vP$@!vP$3f0Q12Q1DQ1EQ1FQ1Gf2!v^$4f2!vv%2!u/'\!vv'\!vv&\!s@']Q!vq$Q1LQ1]O1S1^Q1NQ1^!sL$]!vg&]!vg%O1Q1SO2!xZ$5Q16Q1?Q1@Q!yI,!y43Q!y/'f0Q1T!tu,4!tu&4!tu%4!t['_!tu'_!tu&_!s@'`!tu-`O1S1a!tu$a!sL$`!tu&`!x^'bQ1U!v6$bO1!x0/Q1b!x,3cO1S1dQ1YQ1c!|K%ZQ1cQ1dO2Q1c!sT1Q!wv%3!tC$c!wv'!wY'4!wY-CQ1VO1!s|$V!s|%!vQHf0!tM$!vH-5!vH&5!vH%5!v-'e!vH'e!vH&e!s@'f!vH-fO1S1g!vH$g!sL$f!vH&f!vH'h!vH'h!vH1S1i!sO$i!u4%i!v#84!sz$i!v#35!v#%g00MNS1j!ui%!xS%S1kQ1ki20!wO$12001!sx%pB212!vZ+O!vZ&O!vZUh!sg$h!s_%h!u,>h!u,:Q!tq$!tl7!u$9!uV'!|z$!sI9!u03g03:mf1f0O2!tK'1O1O3ei214havepB0121i221t!s1$2o").
Qed.
  Lemma SF_read_buf_window t off n : SF (fst (read_buf t (RB_window off) n)) = SF t.
  Proof. unfold read_buf. cbv zeta. destruct (_ =? 0); [reflexivity|]. destruct (ds_wrap t =? 1); [|destruct (ds_wrap t =? 2)]; reflexivity. Qed.
  Lemma SF_st_fillw t n : SF (st_fillw t n) = SF t.
  Proof.
    unfold st_fillw. destruct (negb _); [|reflexivity].
    pose proof (SF_read_buf_window t (ds_strstart t) n) as E. destruct (read_buf t _ n) as [u k]. cbn [fst] in E. exact E.
  Qed.

  Theorem deflate_stored_rel_core W B :
    let s1 := s01 in let s2 := s02 in
    REL W C B bnd ms pm s1 s2 -> HWc W s1 -> SI c0 s01 s1 -> SI c0 s02 s2 ->
    let r1 := deflate_stored s1 flush in let r2 := deflate_stored s2 flush in
    snd r1 = snd r2
    /\ (exists W' B', REL W' C B' bnd ms pm (fst r1) (fst r2) /\ HWc W' (fst r1) /\ PBC B' (fst r1))
    /\ DC c0 (fst r1) /\ DC c0 (fst r2) /\ SF (fst r1) = SF s1 /\ dmode (fst r1) = 0.
  Proof.
    cbv zeta. set (s1 := s01). set (s2 := s02). intros R HW HS1 HS2.
    assert (PB0 : forall t B0, SI c0 s01 t -> PBC B0 t).
    { intros t B0 HS. pose proof HS as (_ & _ & _ & _ & _ & Hp).
      pose proof (SI_facts c0 _ HC0 _ HS) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hpo & _).
      left. split; [exact Hpo | intros i Hi; exfalso; clear - Hi Hp; lia]. }
    assert (DONE : forall W' B' t1 t2 (b : block_state), REL W' C B' bnd ms pm t1 t2 -> HWc W' t1 -> SI c0 s01 t1 -> SI c0 s02 t2 -> SF t1 = SF s1 ->
              snd (t1, b) = snd (t2, b)
              /\ (exists W'' B'', REL W'' C B'' bnd ms pm (fst (t1, b)) (fst (t2, b)) /\ HWc W'' (fst (t1, b)) /\ PBC B'' (fst (t1, b)))
              /\ DC c0 (fst (t1, b)) /\ DC c0 (fst (t2, b)) /\ SF (fst (t1, b)) = SF s1 /\ dmode (fst (t1, b)) = 0).
    { intros W' B' t1 t2 b R' HW' G1 G2 ESF. cbn [fst snd]. split; [reflexivity|].
      split; [exists W', B'; split; [exact R' | split; [exact HW' | exact (PB0 _ _ G1)]]|].
      split; [exact (proj1 G1)|]. split; [exact (proj1 G2)|]. split; [exact ESF | exact (proj1 (proj2 (proj2 G1)))]. }
    pose proof (SI_facts c0 _ HC0 _ HS1) as (D & X & V & Sw & Sl & Epbs & Hl0 & Hbs & Hsn & Hmt & Hstr & Ewsz & Hwr & Hpo & Hbv & Hbb & Hao & Hai & _).
    rewrite (deflate_stored_eq s1 flush), (deflate_stored_eq s2 flush). cbv zeta. rel_fields R.
    set (mb := wrap32 (MIN (ds_pending_buf_size s1 - 5) (ds_w_size s1))). clearbody mb.
    set (fuel := Z.to_nat (cs_avail_out (ds_strm s1) + 1)). clearbody fuel.

    pose proof (loop_rel fuel W B s1 s2 mb R HW HS1 HS2) as LR. cbv zeta in LR.
    pose proof (proj2 (loop_stage c0 s01 flush HC0 fuel s1 mb HS1)) as HaiL. revert LR HaiL.
    destruct (deflate_stored_loop fuel s1 flush mb) as [sL1 last1]. destruct (deflate_stored_loop fuel s2 flush mb) as [sL2 last2]. cbn [fst snd].
    intros (Elast & [BL RL] & HWL & HSL1 & HSL2 & SFL) HaiL. subst last2.
    rewrite (rel_strm _ _ _ _ _ _ _ _ RL).
    pose proof (SI_facts c0 _ HC0 _ HSL1) as (DL & XL & VL & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HaiL2 & _).
    assert (Eused : wrap32 (cs_avail_in (ds_strm s1) - cs_avail_in (ds_strm sL1)) = cs_avail_in (ds_strm s1) - cs_avail_in (ds_strm sL1))
      by (apply wrap32_id; clear - HaiL Hai HaiL2; lia).
    rewrite Eused.
    pose proof (sv_inlen _ _ V) as Il. pose proof (sv_inlen _ _ VL) as IlL. pose proof (sv_nin _ _ V) as Ni.

    set (used := cs_avail_in (ds_strm s1) - cs_avail_in (ds_strm sL1)) in *.
    assert (Hu : 0 <= used <= cs_next_in (ds_strm sL1)) by (subst used; clear - HaiL Il IlL Ni; lia). clearbody used.
    destruct (wupd_rel W BL sL1 sL2 used RL HWL HSL1 Hu) as [W2 [R2 HW2]].
    pose proof (wupd_stage c0 s01 HC0 sL1 used HSL1 Hu) as WS1. cbv zeta in WS1. destruct WS1 as (HSW1 & _ & _).
    pose proof (wupd_stage c0 s02 HC0 sL2 used HSL2 ltac:(rewrite (rel_strm _ _ _ _ _ _ _ _ RL); exact Hu)) as WS2. cbv zeta in WS2. destruct WS2 as (HSW2 & _ & _).
    pose proof (SF_st_wupd sL1 used) as SFW.
    set (sW1 := st_wupd sL1 used) in *. set (sW2 := st_wupd sL2 used) in *. clearbody sW1 sW2.
    pose proof (hw_rel W2 BL sW1 sW2 R2) as R3.
    pose proof (SI_facts c0 _ HC0 _ HSW1) as (_ & _ & _ & _ & _ & _ & Hl0W & _).
    assert (HW3 : HWc W2 (hw_st sW1)) by (unfold HWc; rewrite (WHI_hw_st sW1) by (rewrite Hl0W; lia); exact HW2).
    pose proof (proj1 (hw_stage c0 s01 HC0 sW1 HSW1)) as HS3. pose proof (proj1 (hw_stage c0 s02 HC0 sW2 HSW2)) as HS3'.
    pose proof (SF_hw_st sW1) as SF3.
    set (t1 := hw_st sW1) in *. set (t2 := hw_st sW2) in *. clearbody t1 t2.
    assert (SFt : SF t1 = SF s1) by (rewrite SF3, SFW; exact SFL).
    destruct (negb (last1 =? 0)); [exact (DONE W2 BL t1 t2 finish_done R3 HW3 HS3 HS3' SFt)|].
    rel_fields R3.
    match goal with |- context [if ?c then (t1, block_done) else _] => destruct c end; [exact (DONE W2 BL t1 t2 block_done R3 HW3 HS3 HS3' SFt)|].

    pose proof (SI_facts c0 _ HC0 _ HS3) as (_ & _ & _ & Sw3 & _ & _ & _ & Hbs3 & _ & _ & Hstr3 & Ewsz3 & _ & _ & _ & _ & _ & Hai3 & _).
    assert (Ehave : wrap32 (ds_window_size t1 - ds_strstart t1) = 2 * ds_w_size t1 - ds_strstart t1) by (rewrite Ewsz3; apply wrap32_id; clear - Hstr3 Hbs3 Sw3; lia).
    rewrite Ehave.
    pose proof (slide3_rel W2 BL t1 t2 _ R3 HW3 HS3 eq_refl) as SL. cbv zeta in SL.
    pose proof (slide3_stage c0 s01 HC0 t1 _ HS3 eq_refl) as SL1. cbv zeta in SL1.
    pose proof (slide3_stage c0 s02 HC0 t2 (2 * ds_w_size t1 - ds_strstart t1) HS3' ltac:(rewrite <- (rel_w_size _ _ _ _ _ _ _ _ R3), <- (rel_strstart _ _ _ _ _ _ _ _ R3); reflexivity)) as SL2. cbv zeta in SL2.
    pose proof (SF_st_slide3 t1 (2 * ds_w_size t1 - ds_strstart t1)) as SF4.
    revert SL SL1 SL2 SF4.
    destruct (st_slide3 t1 _) as [u1 have1]. destruct (st_slide3 t2 _) as [u2 have2]. cbn [fst snd].
    intros (Ehv & [W4 [R4 HW4]]) (HS4 & _ & Ehave4 & Ews4) (HS4' & _) SF4. subst have2.

    rewrite (rel_strm _ _ _ _ _ _ _ _ R4).
    pose proof (SI_facts c0 _ HC0 _ HS4) as (_ & _ & _ & _ & _ & _ & _ & Hbs4 & _ & _ & Hstr4 & _ & _ & _ & _ & _ & _ & Hai4 & _).
    assert (Hfm : 0 <= fmin have1 (cs_avail_in (ds_strm u1)) <= cs_avail_in (ds_strm u1) /\ fmin have1 (cs_avail_in (ds_strm u1)) <= 2 * ds_w_size u1 - ds_strstart u1).
    { unfold fmin. rewrite Ehave4, Ews4. destruct (Z.ltb_spec (cs_avail_in (ds_strm u1)) (2 * ds_w_size t1 - ds_strstart u1)) as [l|l]; clear - l Hai4 Hstr4 Hbs4 Ews4; lia. }
    set (n := fmin have1 (cs_avail_in (ds_strm u1))) in *. clearbody n.
    destruct (fillw_rel W4 BL u1 u2 n R4 HW4 HS4 (proj1 Hfm)) as [W5 [R5 HW5]].
    pose proof (proj1 (fillw_stage c0 s01 HC0 u1 n HS4 (proj1 Hfm) (proj2 Hfm))) as HS5.
    pose proof (proj1 (fillw_stage c0 s02 HC0 u2 n HS4' ltac:(rewrite (rel_strm _ _ _ _ _ _ _ _ R4); exact (proj1 Hfm))
                  ltac:(rewrite (rel_strstart _ _ _ _ _ _ _ _ R4), (rel_w_size _ _ _ _ _ _ _ _ R4); exact (proj2 Hfm)))) as HS5'.
    pose proof (SF_st_fillw u1 n) as SF5.
    set (v1 := st_fillw u1 n) in *. set (v2 := st_fillw u2 n) in *. clearbody v1 v2.

    pose proof (hw_rel W5 BL v1 v2 R5) as R6.
    pose proof (SI_facts c0 _ HC0 _ HS5) as (_ & _ & _ & _ & _ & _ & Hl05 & _).
    assert (HW6 : HWc W5 (hw_st v1)) by (unfold HWc; rewrite (WHI_hw_st v1) by (rewrite Hl05; lia); exact HW5).
    pose proof (proj1 (hw_stage c0 s01 HC0 v1 HS5)) as HS6. pose proof (proj1 (hw_stage c0 s02 HC0 v2 HS5')) as HS6'.
    pose proof (SF_hw_st v1) as SF6.
    set (x1 := hw_st v1) in *. set (x2 := hw_st v2) in *. clearbody x1 x2.

    pose proof (final_rel W5 BL x1 x2 R6 HW6 HS6) as FR. cbv zeta in FR. destruct FR as (Eb & [B7 [R7 P7]] & EW7 & SF7).
    pose proof (final_stage c0 s01 flush HC0 x1 HS6) as FN1. cbv zeta in FN1. destruct FN1 as (DC7 & _).
    pose proof (final_stage c0 s02 flush HC0 x2 HS6') as FN2. cbv zeta in FN2. destruct FN2 as (DC7' & _).
    split; [exact Eb|]. split; [exists W5, B7; split; [exact R7 | split; [unfold HWc; rewrite EW7; exact HW6 | exact P7]]|].
    split; [exact DC7|]. split; [exact DC7'|].
    assert (SFf : SF (fst (st_final x1 flush)) = SF s1) by (rewrite SF7, SF6, SF5, SF4, SF3, SFW; exact SFL).
    split; [exact SFf|]. rewrite (dmode_SF _ _ SFf). exact (proj1 (proj2 (proj2 HS1))).
  Qed.
End StoredRel.

Lemma CFG_of_INV s : INV s -> CFG s.
Proof. intros I. exact (conj (iv_wbits s I) (conj (iv_hbits s I) (iv_strat s I))). Qed.
Lemma CFG_SF a b : SF b = SF a -> CFG a -> CFG b.
Proof.
  intros E (C1 & C2 & C3). pose proof (SF_fields _ _ E) as ((_ & _ & _ & _ & _ & Esy) & _ & _ & _ & _ & (Ewb & Ehb & _)).
  unfold CFG. rewrite Esy, Ewb, Ehb. exact (conj C1 (conj C2 C3)).
Qed.
Lemma CFG_clean a b : clean a = clean b -> CFG a -> CFG b.
Proof.
  intros E (C1 & C2 & C3). unfold CFG.
  rewrite <- (clean_eq_fieldT ds_w_bits a b E ltac:(reflexivity)), <- (clean_eq_fieldT ds_hash_bits a b E ltac:(reflexivity)),
    <- (clean_eq_fieldT ds_strategy a b E ltac:(reflexivity)).
  exact (conj C1 (conj C2 C3)).
Qed.

Lemma SI_intro c0 s flush : BFPRE c0 s flush -> dmode s = 0 -> SI c0 s s.
Proof.
  intros (HC0 & HDC & Hp & Hst & Hfl) Hm.
  split; [exact HDC|]. split; [reflexivity|]. split; [exact Hm|]. split; [exact Hst|]. split; [apply OUTLE_refl | exact Hp].
Qed.

Theorem deflate_stored_rel c0 s1 s2 flush :
  C0OK' c0 -> SI c0 s1 s1 -> SI c0 s2 s2 -> FREL0 s1 s2 -> INV s1 -> INV s2 ->
  let r1 := deflate_stored s1 flush in let r2 := deflate_stored s2 flush in
  snd r1 = snd r2 /\ FREL0 (fst r1) (fst r2) /\ INV (fst r1) /\ INV (fst r2).
Proof.
  intros HC0 HS1 HS2 (W & C & B & bnd & ms & pm & R & HW & HP & HSY & HL) I1 I2.
  pose proof (deflate_stored_rel_core c0 s1 s2 flush HC0 C bnd ms pm W B R HW HS1 HS2) as XX. cbv zeta in XX.
  destruct XX as (E & (W' & B' & R' & HW' & P') & D1 & D2 & ESF & Hm).
  cbv zeta. split; [exact E|].
  assert (G1 : CFG (fst (deflate_stored s1 flush))) by (apply (CFG_SF s1); [exact ESF | apply CFG_of_INV; exact I1]).
  split.
  - exists W', C, B', bnd, ms, pm. split; [exact R'|]. split; [exact HW'|]. split; [exact P'|]. split.
    + intros i Hi. exfalso. pose proof (proj1 (proj2 (proj2 (dx_st0 _ (proj2 (proj1 D1)) Hm)))) as Hsn. clear - Hi Hsn. lia.
    + apply dmode0_level. exact Hm.
  - split; [apply (INV_of_DC c0); [exact D1 | exact G1]|].
    apply (INV_of_DC c0); [exact D2 | apply (CFG_clean (fst (deflate_stored s1 flush))); [exact (r_clean _ _ _ _ _ _ _ _ R') | exact G1]].
Qed.
