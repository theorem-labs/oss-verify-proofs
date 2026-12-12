(*         (Part D, FG (C),           ): the gzhead transfer of DeflInst6x's SAFE predicates, part 1: GenBitlenModel's
   build_tree safety (bt_safe) reads no gzhead. Each predicate P gets `P (set_gzhead s g) <-> P s`, by unfolding and
               's gzsw rewrite base (spec/zmodel/DeflateGzSw0-4: every model state function commutes with set_gzhead);
   the proof-side step functions GB1 / GB3i get commutation lemmas the same way (gzsolve3). NEW. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel BuildTreeModel GenBitlenModel DeflateGzSw0 DeflateGzSw1 DeflateGzSw2
  DeflateGzSw3 DeflateGzSw4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdGzkTac.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdGzkBtU () := KReplay.lz_vm "##dZI:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState7tree_id00I47Corelib7Numbers7BinNums1Z00!tLy=d!s3%_state00C!tR+4Init5Logic8eq_ind_rC!tRk5T!s<$heap_getI!tD72eq00K!s@;1C!v-x:set_gzhead!t/tGzSw1=gzsw_!uo:9Datatypes4prod00C56Stdlib6ZArith6BinInt1Z3add!uxy3Len!t$zDadK!{J?2!sD=8positive03!vR=bool!vR?ltb!uPy=sd_max_lengthK!xCA!zxz7set_!x&o!}Z%<bl_count_set!t&|get!w}>e!w}~extra_base!t2l6ZIface7arr!uO$!u2~!u2$its!v[=sub!}&@!zLz4Freq!t%y;set_opt_l!{Sn!wz&6wrap64!#9Ryds!u-+!wv<mul!tLy9stree_has!t-y>set_static!w`p!#@=1s!t2~!t2%!vG&!#;MvGzSw03gzP!t$x18gzsw_D!#@Iy0!#@I$gzP_pair!u9yA!t2$!#8f/!t6~!t6+s!#7Mz4Code!u9x29!u9$!t-|0?!t-$!#4b,!t4x@!t4$!#7yv!t50B!uC'!#3D}!t7$C!uF+!t8~!t8$<!t8+!#4Yn>GenBitlenModel3GB1C!#FN;negb!#:i<eqb!sa<3fst!sC=snd!uG{4GB3i!#Ja;3nat!#Rc3!sE,7nat_ind!#S+73iff!u+{6gb2_ok!#Rl73and01!#SI74True!#SK9!sB%1K!v%@!#DLl!#Ih$?gen_b!uN$_find!yS<6to_na!#Uo8!ug$!#OM<2le!#PVF2!x3,7Classes9MorphismsMtrans_co_eq_inv_impl_m!sE&!s`5?Relation!s6&>iff_Tran!t;%!t9?NReflexive_partial_app!t:>!sa,:respectful!sM5>!sM+_Prop@and_iff!t#HFr!tb,roper_proxy!sY?I!sY,!sc0!s\7!vL3=iff_!u}+!t4??eq!t`:!y6-7!ua$n!#Z_yD!#A<$!{-1!|TA2!~u{7gb3i!~v0!{V=1!|?>!#A3\2DU2Zd8ZdGzkBtU7GB3i_gz".
Local Open Scope Z_scope.

(** destruct a pushed pair the predicate's let reads, on both sides *)
Ltac gzm :=
  repeat match goal with
  | |- context [match gzP ?g ?p with (_, _) => _ end] =>
      destruct p; rewrite ?gzsw_gzP_pair; cbv beta iota
  end.

Lemma GB1_gz : forall t MC X h ovf g, GB1 t MC (set_gzhead X g) h ovf = gzP g (GB1 t MC X h ovf).
Proof.
  (*                (      G12,     speed fix): gzsolve3 g's walk (gzwalk: one outermost let / pair match / if per
     step, repeated) spread over sentences, one step on every open goal per sentence, then gzsolve3 g finishes the walk
     and closes (the same steps in the same order; one sentence was 2.0-2.2 s u). A gzsw rewrite_strat pass finds
     nothing to rewrite here (z40), so it is not tried. *)
  ltac2:(KReplay.run1z (kr_t_ZdGzkBtU ()) [] "#$$Sp%1p%2p'2g0000g001PS1!s-$nS11Q10!s%%g003TS12!s1%42S13f3f2O2S14!s:%5JS15Q10f0Q13f4f3O2S16O3i201zpB012!sL$dS17!sy$4O2Q!sW$Q14Q14O3eQ13g006>S18f3f0O2S19!t1%:g007_f3f2f0O3O6!s_':!s_$Q!te$Q16!s+$5g009CS1;Q!u5$O2S1<f!u9&9cS1=g00:@S1>Q18f6!tu%?f8g00;ZS1@Q1?f8!t4$3g00=4S1Ag00=RS1BO1O!t7%;!v5'<g00>7S1C!s:+O2S1Dg00>WS1Eg00?4S1Ff9O1!uF%Gg00@XS1H!sh'!sB$Q1=f5Q1AQ!t2%O4Q!sG'f0f5O4n010!s#$20000S1Ig00A8S1JQ18f9f6O2f;f3f1O4!uj$CQ1<Q1Ef;f!w&$H!v#%f0f1O4S1Kg00BVS1Lf0f2Q!v,$D2S1Mf0f2O2!tT-3S1N!sv'0g00ENS1Og00EkS1Pf=O1f5O2g00GOS1Q!sI%HgS1Rf=O1g00JKS1Sf5Q!sR%O2!vn$JhS1T!uE1!s`%KFS1Uf1f>f6O3!s9%LaS1Vf2g00NCS1W!ty%OZS1Xf2!t0$Q;S1Yf0!v\$f1O2!s$$1O2S1Z!u-'!sM$XS1[f@!sY$S8S1\f0Q!su'T]S1]f0O1Q1Yf1!s:%VAS1^f@f8O2f2!s|,f0!u-31!vz/6O4S1_i212X4pB2121i222X3!s2$2i232fq!s2$3i242xb!s2$4i252X2!s2$5!t,01S1`i262X1!sC$6i271xi284bitsi298overflown2001127000121128129!sY$8i2:1n!s1$:g00WaS1aQ1!xb$3f5!y1%0Q1=Q1>f6f8Q1@f6!{`%S1bO3!xw,!{Y2Q1IQ1Jf9!z10`!tt%!t[=!tV%O3O3!~i%!sr$!t%%@f5f7Q1@Q18f5!~N%cf7!tW%d!x{$!~M'=f0!te,S1e!u451O3!u1/S1f!t?,!t<-!t'%g!t%/Q1b!ui/!s^-7!vF,!tw$g!t01h!#4v+=!uC+!sJ0Q1hO3eQ1dg00Y;S1i!tQ%f2O4O6!uo$cf7Q!ub%!sB$Q1d!sC'!t#+>!sL/!t$0!uP'f!uE'!#5E$!wz1CQ1DQ1EQ1Ff:!#4;$Q!#43-:!#43$6!#43-S1j!#46-6!#464kQ!#41$:f7O2f<!}<$!#410<f6O2Q1KQ!#3Q,Q1OQ1Pf>O1f7O2Q1Q!s:$Rf>O1Q1Sf7!sC&O2O3Q!#335Q1Uf1f?f8!y1&!~J,Q1[fAO1Q!~@,Q!~;1Q1^fAf:!~6F_!}y%!}s%!}m%!}g%!}a9l!{eCQ!}2%4!y^&7f9Q1@f7f9f2!zp1!x#4kQ1Jf:!v{0!t<D!|u27!v=$G!zf&CQ1GQ1GO3!x}-!{/$m!sB$C!sK$D!yH%f0!y<0<!y<%8!#:I83f8!y95nQ1nO3f!tT%D!st0;!st%7!z21o!tu&DQ1oQ1o!|G$!sa0f2f7O4S1p!sO,pQ1pO3ei2;1bn0112;!tO'!v-$;i2<1E!s1$<!sY'IQ1IO3!{~'mQ!{R/1!{R5!sL$!w]+5!w`$!wl,f0!{o&<f9O2f>f7!{o4>f8!{o;@O1f9!{o/@!{o%9!sC&!{oAAf:!{o8C!{oCCf<!{ouq!zY=!{i&7!vW4f<!vP0!si>O3!ya%!s%%2!sU$8Q1Jf=f?f8!#@m$rf:O2S1s!sC$!#5c&!wO-@!sF%t!#=R-!{,$Lf0f3!v:$Mf0f3!#AA0!wz3BO1f;!wz/B!wz%;!sC&!wzACf<!wz&Vf2!wg'Xf2!wg%0Q1=f6!#@_-!xG0E!xGCEf>!#@HO7O4!xSQu!wh%!x?&;Q1Jf>f@f9f!}w$v!t#$!sJ&O3O3i2=1dpB012=!~%$1Q1s!}r&1Q1sQ1s!v~&!#4V$t!#4V+tQ1tO3Q1EfA!w4%!#4N'!#:p$<!#4N%!#Km$8f3f?O2S1wf5O4S1xQ1LQ1wf6!xC%!s1$!xD1S1y!xG3EO1f>O2S1z!xJ,!w8$Sf>!sF&!xJ8S1{!xM+Ff?!xMC9!xM<H!xMCHfA!xMP:!xM=S1|!xP7!xG&?!w&4f3f5!|9%3!vt'f3!vs5}!sT$!t%8!}x'2!x1$!x%-2!w<%~f4O4S2!#;A$!xV%xf0O3i2>1p!yZ$>!y>$<Q20!y>&<Q20Q20O3e!u-&>!t~,2f4O4O3S21g00ZZS22!sG$!s>&6!sf-1!sf$!#3Y'Lf2f5!yN'~f5O2S2!#C|-24O3f>!x%&5Q11f0!s^$}!z@$25!#<n%=!#Bz&Mf2!sk%!#QZ%!t6,!vh$eO!zy$Q!s_+0!|8'!tZ/2!#B}-3S27!vR$28!|[+28Q28O3eQ23g00\>f2f5f>!#S7$L!u>$Q2!v,$9g00]f!s~$24f>!v&+1Q29!si$!v%&25!uW'!#6E,!|9'FO1!ud%:!|9,F!|9%?!sF&!|992;!|9+Gf@!|9C:!|9<I!|9CIfB!|9P;!|9>2<!{6%!y{&@Q1Lf4f7!{l&4!#FI$!#9#0!sY'!#Bm'=!t8$!#5=$z!#5=+zQ1zO3Q2:!#57,0!w1%f0!vz,!~x$SfAQ1PfH!vz<=Q2=!#BO'!sd-G!sd%@Q1PfG!yX'>!tS&0Q2>Q2>!#BK&0Q1T!s@+1TQ1TO3e!#B70i2?2b!#B=$?!s+$<!sU'{Q1{!xB&!#[t%_NS2?f2!x[%S2@!{i'!uT$Uf3fHfAO3S2A!#N22U!s[,B!tx,@Q2B!{K$?!#3?$BO2S2C!sO%g00`i!s\%fB!#MX-UQ!sI'!sd$!}N&2A!tZ'!#MJ&V!#Q<$EO2S2D!zO+Q2DO1S2E!zS+<f3O2S2FO2S2G!zY6K!zYCKfDO2f4O2S2H!z\J=!z\'S2I!z_/!zP&DQ1Uf4!{Z$!|`'5!|`,5O1Q!tx/!si1!#TF4!#4%$Vf4!uz,18f4fDO2S2JO1S2K!v'+;!|q%S2LO2O1S2MO2fD!#5r4!t^4!v,$!vb%N!#ZX%2O!wA%P!#6?2Xf4O1!ws'1!sv1f0Q!sg'fEO2Q!sd+!#6D-!uA/!sr$!t|%!ty%S2Q!#6C+QQ2Q!yv$Kg00bI!uk%O6Q1VQ2JQ2MO2S2Rg00cof4fDQ2M!#bp'1Q2R!sc$!#6=&PQ!#6=4!y6$L!y6;!#EX$^fLfEO2f5!vv%S!y6H>O4S2T!y9'U!xN%!y3&FQ1Vf6!uw,6!t<%2Q1=f=f4!#6_0!sb'!#4f7!{B$!#4j+!{Q&!s<%3!uQ+!#4v'!uj&f0Q1\!#C%$IO2S2V!uo+Q2V!tZ%!#<]$^fNfGO2f7!up%W!td&2V!uq38!t#-f3!vf,3O1Q!s]'S2Xf3!s_1fIO2!#?i'!y0%\!#9p+]!#3X$HO2S2YO1S2ZQ1Y!#Td%^fMfFO2f6!th%[!{R%\O!sU$!{R22X!u]%]!{,3]!#:y$!{,/!u4+f0!u/+fIO2Q!sd+!{,/!t{/!sr$!tW%O2S2^!u-%_!{0,_Q2_!{0$Zg00eV!uP%O6Q1\Q2YQ2\O2S2`g00g?f2fHQ2\!{0/`!sc&!tJ%2Y!s},YQ2Y!#8_+102010!#8Y4!#5d3Q18f0f!~M$a!xm-a!zI'2!u5$b!x`'a!x`:!#6]<!sb'!|63fF!#;r$!x`+!}<21!sm,1O1Q!|}+1!#<J2cfG!xY,!~1'!}7,?O4S2d!}7%!}-&H!t;,MO1Q2^f2!}z5!sZ'!|~2!#GJ30fHO2!~E%e!#GG,!sH-1fIO2f?O4f0!sq&!#GU'eO!#GU'eQ2e!#GU+HQ2TO3Q!#GA$H!#3N$O6i2@2w6!si$@Q2cO!#4j3!t=%GO2S2f!x<-f!v_-Q2f!wO20O6!y8%i2A2w5!t,$AQ2OO1Q1VQ!#<_'2E!#7w+!sY-B2w4!sY$BQ2AO1Q1U!#3X$CO2!#?%$!sS/C2w!ux%CQ2;O1!s='D2w2!s=$DQ1}O1Q1y!s[,!v>'9!z{'!#Fh&DO1f=O!#UD,DO1Q1Sf=!sC&!#UD@Ef>!#FbB8!#Fb;GO!#?/AGf@!#FbO9!#Fb>g!s/$!#Fb&>Q2!~Z%!s=&O3!~T31!~T/i2E2w1!v{$EQ1v!w:'!ze's!uN'<Q1Ef?!#^1$!#^N6AO1f:!w4/!xZ$Sf:!sC&!w4ABf;O!#^N6D!vgCDf=!#^Ns2h!s=$!#Xy&:Q1r!vo$!s=&!vo$!#aq%=f:O2!#]]&g00hi!#]l&f:O5O!}A%;i2F1a!s1$Ff1f0O2!#^e%>01!#^e$012!#71$>!w['G2w0!sX$GQ1fO!ud%>Q1?f8Q!#{4&!#pD1!|U/H1w!sc$HQ16O1Q13!#D5$1O2f3!sP/!xT%g00jLS2if5f4Q19f2f1O!yd'0Q!s>%f3!s=%!us$i2I1g!t/$Ii2J3ovf!s3$Ji2K1h!s1$Ki2L1X!s1$Li2M2MC!s2$Mi2N1t!s1$No").
Qed.

Lemma GB3i_gz : forall t MC X bits n h g,
  GB3i t MC (set_gzhead X g) bits n h
  = (set_gzhead (fst (fst (GB3i t MC X bits n h))) g, snd (fst (GB3i t MC X bits n h)), snd (GB3i t MC X bits n h)).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdGzkBtU ()) [] "##Ixp%1p'2g0000g001PS1!s-$nS11Q10!s%+g00>WS12f5g0042S13f4g00JKS14f1g00=4S15g00=RS16O1O2S17O2S18O2S19g00>7S1:Q1:g005JS1;g009CS1<Q1<Q!t:$O2S1=!s-&>Q1:Q1>f0g00@XS1?Q!sA$Q1?!sR%g006>S1@f6f2O2S1Af4O4Q14f3Q15Q!tO'BO4Q!sa4!t$$1g00khS1Cg00lFS1Dg00:@S1EQ1Af8Q13f6Q1BO2S1FO3S1Gf5O2O1g00A8S1Hg00LaS1IQ1Ag00NCS1Jg009cS1Kg00OZS1LQ1AO1S1Mg00Q;S1NQ14f5Q1GO2g00KFS1O!t8&!t-$PO2O2O1O2!s8$f5O4Q1An010!s#$20100Q14f4!uS/QO4Q1BO4!sM-001!uf7@g00lcS1R!s7'R!sI'!w&%!sZ5f6!vn%!v_>Q1CQ1DQ1Ef6!u=+S!vE%Q1HQ1If6Q1JQ1KQ1Lf6O1Q!uz+SO2S1TQ1O!s`+!ut4S1Uf6!uO00Q!ug:S1VO3S1WO3f2!v{$m@S1X!tx'WO3O4Q1X!u9'VO3O4O3!yn$5dS1YQ1>!vQ8Q!vL6!vD45f!t+$4f2!w_/ZO4S1[O3S1\O3f1O2Q!t^,\!t^2[!t^$2!vk,5f7Q13f5Q1ZO2O3f4!vo%:!s%$;!t|::Q11f0!w=%Q1@f7f3O2S1]!wG+Q1]O1S1^!wK&6Q1Ef7f9Q13f7Q1QO2S1_O!sZ$`Q1OQ1]f9Q!s8%!w_&9Q1_f6O4Q1]!w]3!xB$!ut,aO4!wq&!vtZ!uE1f7!y\,7!y\&`Q1O!u5%!tq7S1bf7!ts3!td'S1cO3S1dO3f3!w_0d!w_2c!y?-3TS1e!#3{$_NS1f!{X-g!sS$!w^;!wV%!wM+!wE%`f0!vu6!vUBb!t}%!u=,hO3i201zpB0120Q1e!sS$@!}-0M!t>$TQ1gO2S1iO2O1S1jO2f2O2!sU$!u-<f0!ti8!tC$11d!tC$1!tC$0!~=+!u~A@!x:-f0!x5'f!x553!v5:hO3!ub4!#3m7!u^$O2S1k!#3U'!ugBf0!t771Q!~|?U!sz%!#4B&O2!u\'kf2!#4w,g00hiQ!tY+f2O5O6Q1Mg00bI!#:[$O6!y<$AQ1jO2g00cof6f2Q1jO3O6Q1f!#8v+g00`i!z;&f2O4O6!z9CA!xy4!#9`6!u;'!ua:!}iGU!sl,S1lO3S1m!#77$!|q-m!|q2l!|q%eQ!#7+a6!tJ/nO3S1o!tJ4o!tJ2n!#6v$i221bn0112201020101pB2122!s:7!w3':!s+$2f5Q13Q1@f4f0O2S1pQ!#A#$qO2!uB7pf2O4Q17O!#<@DQ1pf6Q1qO3S1rf3!#<A+Q1p!#7y,p!#<C'3Q1rO2Q1O!s`,!xU+6Q1q!#:E$p!#?72Z!t_&!#?$EQ!#>{9Q19!wX64!ubMf4f6Q18O3S1s!ua/f4!~5,4!u_/s!u_$!s]+!u^/8f3O4f4!#8J2!u]9S1tO3S1uO3f0!yA0u!yA2t!ze+;Q1>g00m]S1vf6f5Q1pf3f2f1O6!vSL!s_$f4!s^'S1wO3S1x!tT4x!tT2w!tT&i231gpB0123i241h!s1$4i251n!s1$5i264bits!s4$6i271X!s1$7i282MC!s2$8i291t!s1$9o").
Qed.

Lemma gb1_ok_gz : forall t MC f X h ovf g, gb1_ok t MC f (set_gzhead X g) h ovf <-> gb1_ok t MC f X h ovf.
Proof.
  intros t MC f. induction f as [|f IH]; intros X h ovf g; cbn [gb1_ok]; [tauto|].
  rewrite GB1_gz. autorewrite with gzsw. destruct (h <? HEAP_SIZE); [|tauto].
  destruct (GB1 t MC X h ovf) as [X' o']. cbn [gzP fst snd]. rewrite IH. tauto.
Qed.

Lemma gb2_ok_gz : forall ML f X ovf g, gb2_ok ML f (set_gzhead X g) ovf <-> gb2_ok ML f X ovf.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdGzkBtU ()) [] "##Nrp%1p%2p'2g001PS10g00o:S11g00oYQ!s-$1nS12Q10Q10g010:S13g010SS14f5f3g006>S15f2f0O2S16f1O4Q!sB%f2f1O4O2i201gpB1120i213ovf!s3$1i221X!s1$2S17i231fpB0123Q!t@-22S18g012MS19Q19pB1000Q!s21g012iS1:i241H!sj$4!sH$:!s2%O4Q13Q14f4g013ES1;Q!tw,4Q1;!tx'e!sV$0!s+$1!s+$2Q11Q17!t`-03TS1<!tk%3dS1=g015CS1>f6O1f2g00JKS1?f6g00=4S1@g00=RS1AO1O2S1BO3S1C!ss$3g015cS1Dg016>S1Eg00JhS1Ff0O2g00>7S1Gp-0g00>WS1HQ1FQ1?f2Q1@g016ZQ!sz$1S1IO2S1JO2S1KQ14f7f5g00BVS1LQ!s%&5f3f!tM$Mf0Q1?g00D2S1NQ1Mf0O2Q1@!sr%2O3S1Og009cS1Pf0!s?,S1QQ1PQ1NQ1OQ1QO2Q1I!sU%Rf7Q1?!s@$Rf7!ss1Q1JO4Q19n010!s#$2010!t?$DQ1E!uF$=Q1>f7O1f3Q1?f7!tY1SO2S1TQ!u|$Q!uS+!uK'Lf3Q1S!tK%!s1$!u@3U!u%$S!u</V!u<'UQ1V!u<-W!u<,W!u<3S1X!u?$S1Y!uB6S1ZO2i251z!yG$5Q1<!yD$5Q1Lf2Q1C!s~'6Q1CO2S1[!t^/\O3S1]!|J%^!s^$3!v;$!uk:f0Q!u9'!s1$!u8-_!u8,_!wNM!u2$61d!u2$6!u2/Q1]!t7$C!t}/`!v]'^Q1`!tK&S1aO3S1b!u;%c!u;Bf0!tv'f0!tuF0!tu+!tp7bf6!uj'cf6!ss/S1dO3!{B%!t]=f0!t@K0Q1N!x;$O2S1e!}t%!uY;!z^5!|W1fO3S1g!x6+!sW$gf1O2!x>1h!x>,5Q1hf1O2!vN3!s[%!xI>!zP-0!sp$!zP-e!{I1i!x?$S1j!uSJU!u7%f0!u#+k!u#0k!u#jQ!th$!vI$j!t9+lf6O2S1m!tzG!~8$f!tJN!#6f&1!{D&nO2S1oQ1G!s%$3!#4j28O1f4Q1?f8!vo1pO2S1q!td%f0Q14f8f6!y404Q1p!{q&4Q1p!vI1S1r!uk$p!yQ/s!yI'rQ1s!yB-tf8!wA'tf8!so3uf2O2Q1?f3!uH&vO4S1w!#7>:!u&5uQ!sY%x!sY6O2f!wJ%!w;,X!w1-YO2g017?!wa$3g0189!t3'w!t>,xO2S1yg018jp-0!s%%i271BpB1127!s`%9e!s?%!t<$3O4Q1Dg01:LQ1qg01;>!t1+<1!s1,gO3Q1qO4Q1wQ1xf0O;Q1yQ!t:$=W!sM$yO2O9i285lemma!xs$8f4Q1XQ1Jf1O3Q18!yw'YO2S1zQ1y!#?_$S1{Q1{Q1zg01>CS1|!uB%!t/$qQ14f9f7!x\,5!yF&9O1f5Q1?f9!wl1}!xy&5Q1}!x03~!xf$}!xy-20!xy'~Q20!xy,21f9!xy&21f9!so1Q1?f4!sP%4!uM$!{,-:O1f6Q1?f:!tI022O2S2!xM$:f8!uD,6Q22!u#&6Q22!u#224Q1P!sH$!u#,5!u#&24Q25!u#-6f:!u#'6f:!u#55!u#&f1f0O4i292H!#By$9i2:2H!#C3$:f0O5!#Cs$S27Q27O4O2!x$-9O2S28!z,'!s4$!#Dl%S2:Q2:Q28Q!x-&9Q29!s/&18Q23Q19f1Q1:O4!tD%!t>5;Q2;O4i2;1bn0112;01!|+$1pB212;!#5h&lf0O2f6O2g00\>S2<Q1lf6f0O3O6!sJ'i!#:Q$`O2Q2<!#5Q$!sG'[Q2<f2Q1C!s7'LQ1cf6Q1dO3g00]fS2=!#;X%df0O4!sI&^Q1`Q1aO3Q2=Q1]!s4%!sF-6Q1CQ1\!sF$!#8k%\!sE'!y/$6O1!sL$BO3S2>g01>`!s=&f2Q1B!sR'!#5n,2>O2!#74&oQ14f6f4!yP+Q16Q2>!#AJ+!sS%!yR/?!yR$>!yR/@!yR'?Q2@!yR-A!#>>'2A!#>>0O3Q1n!#ERBC!tv:l!s}&m!svGO2e!#5V%6g01@KS2Bf4!vR$!#K$&6Q!s9%!#K+=i2<2I!#L$$<!s+$3f0!z/&3i2=2ML!s2$=o").
Qed.

Lemma gb3i_ok_gz : forall t MC f X bits n h g, gb3i_ok t MC f (set_gzhead X g) bits n h <-> gb3i_ok t MC f X bits n h.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdGzkBtU ()) [] "##UEp%1p%2p'2g0000g001PS10g00o:S11g00oYQ!s-$1nS12Q10!s%+g010:S13g01@jS14f8f7f5g006>S15f4f0O2S16f3f2f1O7Q!sH'f4!s9'O2i201gpB1120i211h!s1$1i221n!s1$2i234bits!s4$3i241X!s1$4S17i251fpB0125Q!ti422S18g012MS19Q19pB1000Q!s21g012iS1:i261H!sp$6!sH$:!s2%O4S1;Q13Q14f7f6g013ES1<Q!uK17f6Q1<!uL/e!se$0!s+$1!s+$2!s+$3!s+$4Q11Q17!u%403TS1=g009CS1>Q1>!sH%O2S1?!s-&@g00@XS1AQ!s9$Q1A!sl'5g00lcS1B!s7'B!sI%g00m]S1Cf9f8!tq+6S1DO3S1EO3f0O2g00m@S1F!sa'EO3O4Q1F!t3'D!s6%@Q13g00>7S1Gp-0g00khS1Hg00lFS1If3g00JhS1JO2O1S1Kg015cS1LQ1Lg016>S1Mg00=4S1Ng00=RS1OO1f2O2Q1Mf2Q1Ng01BJS1Pg016ZS1QQ1P!s%-Q!s%'OO1!s$5S1RO2O2S1SQ!t@$Q1MQ1Jg0042S1TQ15f5f1!ua$JKS1U!t>$!sq%2S1VO2S1WO2g01BoS1XQ1WQ!sv%!wL$?Q10p-0f0!wZ+p-0f1Q14f>f=f;f1f8f0f2O7i271pi282X'i292n'n2001127000120128129S1Yi2:1xi2;2h!sH':!sH'712;!tH%9n010!s#$20100Q!w<$Q1K!uT$!u]0Q1Tf5Q!u=%ZO2Q1XQ1Z!u86Q1Cf:f9!}9'O6S1[Q1Y!tQLS1\O!{0%7Q1=!y2$Tf4Q1Uf1!vm/]O!y^%3!u%>f0!tv$f0!tu+4!ti$7Q15Q!{+4Q1[O3S1^O3f1O2f!z[%!sH%^O3!zi-[O3O7!v]:\O2i2<1z!u7$<Q1HQ1If2Q!zn%Q1G!s%$!u&&f0!t{-!uP%f3!zh%3!u$&S1_!wJ36Q1Uf3!v%,O2S1`!wV&`!s]+aQ14f;f:f8!ub:C!sD$6!wm%O6S1bO3S1cO3f2O2f5!us-c!us0b!us>!uK-!u,%a!y/1b!{B5?f>f<f1f9!{B%!{17!yPLO2f0Q1[Q1@!tE+!w2$!w&34!w&%4!vK+d!w&37Q1Uf4!w&1e!w&&e!s]+fQ14f<f;f9!w&8f0O3S1gO3f3O2f6!vp-g!vp-f0!vo,LQ!tY&f!~qC@f?f=f1f:!vUU!vD%?!sz+!vD;8!vD%8!ue+h!vD3;Q1Uf8!vD1i!vD&i!s]+j!t~+!zH:!#9^%f1f0O4S1kO3S1lO3f7O2f:!vT-l!zF0k!vU0!tj%j!vG5BfAf?f1f<!vG=!v3%pB112<f0!v314fCfBf@Q15f2f:O2!w;$0!#=%$!s@$f!s9+S1mO2g017?!{R$3g0189!vu5<!vu%<!v>+n!vu3?Q1Uf<!vu1o!vu&o!s]+pQ14fDfCfAQ15f3f;O2f>!#>Z$S1qO2S1r!v:&!t/%!sV,f3!sO,sO2S1tO2S1ug018jS1vp-0!s%%i2=1B!v5$=!uE%9e!s?%!v8$3O4S1w!#<e$:LS1xQ1ng01;>S1y!uw+<1!s1,gO3S1zQ1nO4Q1rQ1tQ!t:-!t5+Q!sz$Q1x!u$$!sp&Q1zQ1pO4Q1qQ1sf0O;O;Q1uQ!u'$=W!sK$uO2O9i2>5lemmapB012>f?!we'f:O5Q18!wU5;!wU%;!vv+{!wU3>Q1Uf;!wU1|!wU&|!s]+}Q1m!s0%~Q1u!#D&$S20Q20Q1~g01>CS21!wR$t!u0$!xd4@Q1Uf=!t502!{D$XQ22!#:^,EfDfBf4f?f3f2O7O2Q21!uG/>O2S23Q1Mf>!s\$S24!t9&23Q24!y&&!tG-AQ1Uf>!tG15!tG&5!tG-FfEfCf5f@f4f!}1'!t7%?!sL$!tV$!s~-CQ1Uf@!s~16!s~&6!vV'2!|X$HfGfEf7fBf6f5O7S2!wo6@!wo%@!t`+LQ27Q28!tV%!sm$IfHfFf8fCf7f6O7!v7'!t\$EQ1UfB!t\19O2S2:!t_$9!vJ&;!tG5B!tG%B!tG-1LQ2:Q2!yR$4fJfIfGf9fDf8f7!v7'!s}$1TfFQ1UfC!tF/!vK%!zJ&!t5,DO2S2<Q1MfD!tZ&=!wr5GQ1UfD!u<1!x_$?!u<$!x`'@O2S2AQ14fLfKfIf;fFf:f9O7S2!uD$8Q2<Q2=f5f4O4!s5$AQ2B!s/$?Q2@!#70$f2O4O4i2?2H4!|]$?i2@2H!#K1$@f1O5i2A2H!#K5$Ai2B2H!#KS$Bf2O5i2C2H!#CM$C!#LV$f1O5!sb%!sL&0!s6&6S2CQ2CO!zZ$!#:#$!};%}!#6~-!#90=!#Kh'f2f1O4f0O4S2DO3S2EO3!#7\$!#9=+2E!#9=-2D!#9=+~!#Mj&;!s+$9!s+$8!v'$2i2D1d!#93'1012112D12<!#F#$!sK%!sF37!sF$2127Q1;i2E1bn0112E01!#@>$!sB$EQ1TQ16Q1]O2g007_f4Q1]f0O3O6Q!#Mi$!#Oq+6g01CK!#M}-f0O7O6!#:J%9f8g01@KS2Ff6O1!#PQ19f8Q!s?%!#PUMi2F2I!#Ql$F!s+$5f0O!x~%5i2G2M!xL%Gi2H1t!s1$Ho").
Qed.

Lemma gb3_ok_gz : forall t MC f X bits h g, gb3_ok t MC f (set_gzhead X g) bits h <-> gb3_ok t MC f X bits h.
Proof.
  intros t MC f. induction f as [|f IH]; intros X bits h g; cbn [gb3_ok]; [tauto|].
  (*                (      G12,     speed fix): the two gzsw rules this goal needs, not the whole base (6.5 s u) *)
  rewrite ?gzsw_bl_count_get, ?gzsw_gen_bitlen_loop3i. destruct (negb (bits =? 0)); [|tauto].
  rewrite gb3i_ok_gz. destruct (gen_bitlen_loop3i 574 X t MC bits (bl_count_get X bits) h) as [X' h'].
  cbn [gzP fst snd]. rewrite IH. tauto.
Qed.

#[export] Hint Rewrite gb1_ok_gz gb2_ok_gz gb3i_ok_gz gb3_ok_gz : gzk.

Lemma bt_safe_gz : forall s t g, bt_safe (set_gzhead s g) t <-> bt_safe s t.
Proof.
  intros s t g. cbv beta delta [bt_safe].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
  first [gzk_stepf g | solve [gzk_close]].
Qed.
