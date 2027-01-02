(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/MI_WFree.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 1 line of the source is left out. *)
(* Modified by Theorem Labs, 2026-12: 3 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import STree Malloc MallocCtrl KInv
  MI_Tree MI_Inv MI_Kit MI_Arith MI_List MI_Geom MI_Ext MI_Shadow MI_Read MI_Pres1 MI_Pres2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_MI_WFree () := KReplay.lz_vm "#$]^I47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?2!sD=8positive!sKI1!sKG3!tw>tK!uV72ex01!up29Datatypes3nat!v7:2eq!v6>6to_natC!s`13Nat3addK!t>@2!sEA1!s{25Peano2l!t;8subC4!tr&9micromega;ZifyClasses;rew_iff_rev!uE<3max!xV@1!sa=add!sC=!tnE9and_morph!sOB5mkrel!wX=of!wX6!x:%7iff_sym!sc34Znat5Nat2Z7inj_iff!tSEapp!sK68ZifyInst@!tV%_!y7%_eq!zU:q01!t:B6!t:$2!u'+5!u&$8!x}$Na!z'+!uKC!sI/!si7sub!si>;inj_sub_max!sM>6inj_lt!wd<8max_spec!|z9or00!{|<4list02I!vL5:ZM!vW,!t?$Proof00K!sRM2!sR6=Ring!sU+5Psatz06!sOK!sxL4!sO67EnvRing3Pol!#5j>1Z03!u\N1!v|B!#5y<!sF%!vp76VarMap1t!tX8!sD,!x$7!sD,!t$75Tauto8GFormula08I!vpC7!sQ'0C!su;5eKind!u^=uni!t\?4kind01!t|F6!sJF5!sJF3!sJF4K!v8L1!z+>5PExpr!zxF3Op2!spG4!sIE!zQ>!wQ$1!t[I3!sm<6option!uLK5!u%E3!ys<8B!w,&!sH6!}J-CZ!sT$Checker_sou!zP?bool!#5n>!sF$1!t@A=!t@0!sR6!}@&4f!|'5!#Ax+0!#<E+5Lists7ListDef3nthC99OSSVerify6Proofs4zlib;gzio_fuzzer3libDubsan_halts_any_exit4Spec6Malloc<size_c!#;D$!#=_78eq_ind_r!#<%A7!#A'%!#4F?1!#:n=8!#;=$cc!sJ>9is_nonneg!uxl:!ux,I!szfI_Inv5inv_R00!swqA!swsM!swsL!swsG!swsS!swn6!sw$H00!zJl4aptrI!stmrea00I:!svc8MI_WFree5BLOCK9blk_facts!uqi!vk$9is_blocks!#6{<prod!#Am>!sF$!wTncptrI!#;1B0C35stdpp4base6lookupI!s:'gma!s'%!sN,9decidable;prod_eq_d!#Hs-!#EM3N00C4!sb%7n!sB%1N6!s]%!s?4Z!s?'!t<'countable>!t<$!s5+!sG5;N!sD@Z!sD5!uP$;gmap_!un%!x}l5bslot!x9l7s_slots!#@GC1!u8l4boff!v-oize!#VK=ul!{^mUNIT!#<Nlget_stride!v+l2MR!tnl2IB!tfl8is_valid!sxl:live_gro!|ji!wX%m_last_idx!szl;slot_start'!{[mhosts!#;Vlghdr!#8nm8s!w_%sK!tpq!#42l5ig_ok!#A#k8!ue$_ok!vcg7MI_Geom9!xS$_mem!#4oloptr!stl5m!tk$!#M266!#M2$C!#9L:3fst!x;l6s!|m$!w@m>!}j-_eq!twl9g_presen!#g@83not!~2mmeta!~2n7s_metas!#8ama!sxm!tq'are!swn6NSLOTS!#3|lm!#CBj!v`+!ug$!yKl6reg!#I1$!sxk9s_!sz%!yOm;i!zI%kin!#rK<6modulo!#4/<snd!#6UlPGSZ!xEmfrontie!#7Ol7a_check!swl8c_secre!#KNl5s_ct!#BTl8a_nslot!~jna_nex!}sm7is_p!#:Tg!#Mm&one5!stmtbi!#Ptmm_avail!swofreed!#eQ'!#g0$4List2In!#gH;ma!#T8l3blk!ssl6x_pen!uF86in_mapK!#]D}!#U3mg_li!#j/59SatDivModCZ_mod!#h{%!#i&m!tM'ai!ste!#HQ'!#TM$_g!#TPl7g_align!#pXA2!#DP79False!#H$5!$,1%and_!#pI:5!sb$!#pL-!#H~-or_ind!$+M73and!$2#4!#oi'trans!#I{;sym!t\84True!#sV3!sB/!zRpsc!#4%k;m_sizeclas!#9Tl8m_maplen!#9Vmn_lis!$9?9o!#SSn8g!#]]r6cnt_of!#`d<pow!sC=eqb!#C~;4and!sD>negb!vP<2!#ED<eqb_eq!sF<7eqb_n!#PXm5g_top!#Ink5rkin!#m8n6r_kindK!tor3!}|mround_up_p!#{xl5r_!}yo4gend!}\o!#3issh_!#A;n8ish_hdr0!{?l7cellval!#R0ncell_rea!#PNl!#lx$hadowK!upt!#86e7MI_Read:known_byte!#Vql!un%!#hLp!sz%!sxl7r_cell!#@t85proj!$15,N!#8I'Nat1N2le!#6Tls_ti!#Tum5r_hav!#8Cnhav!#Mwl9ish!ug$!#BFe!#Lj'9bf!#@<k!s{+6bf_b16!#>><div_mo!$Pj=div!#MLBdiv!#ML0!$B1E7!$>F=3Pol!$?67!sG03!$?0D5!u0+!$9N'div:!#ON$mul!#X2l5gbaseC!#Rhl3HDR8!s{$_bm!s~r5p_snd".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Lemma guard_true {R} tag (c : bool) (k bail : M R) : c = true -> guard tag c k bail = k.
Proof. intros ->. reflexivity. Qed.

Lemma size_class_28 sc : 28 <= sc < 48 -> 292 <= size_class sc.
Proof.
  ltac2:(KReplay.run1z (kr_t_MI_WFree ()) [] "#$rPp%1p%2p%3p%4p'2g0000S10g000NS11g000iS12g001ES13g001cS14Q14g002HS15Q15g002mS16O1O1S17O1S18!s2%9f0O2g003RS1:f0Q13Q!sc$!s%'5Q!s\';O1S1<O1!s4%=O2!s^%ng004HS1>Q1>Q!t^$4gS1?Q1>g005AS1@f2O1g005aS1Ag0068S1BQ!s%sg006WS1C!tl%DO1S1EO1S1FO1S1GO1S1HO1S1IO1S1JO1S1KO1S1LO1S1MO1S1NO1S1OO1S1PO1S1QO1S1RO1S1SO1S1TO1S1UO1S1V!uw%!s$,S1Wf0O2S1XO3g0076S1Yf0Q1VO2S1ZO2i201npB0120S1[g007NQ1@f1O1Q1WO2S1\g007eQ11Q!vT$!sC+AQ1WQ1\O2S1]O3S1^Q1YQ1\!t$&_O2!sY'0g008PS1`g008mS1af1O2S1bg009KS1cQ19Q1`Q1ag009hS1dQ1bQ19O2O2S1eO2S1fO3S1gQ1:Q1e!xp-5!s+$!xm&hO1S1i!s2%jO2S1k!xn$:EQ1^Q1_Q1gQ1kg00:nS1l!u>$0!uG%!xk$;SS1m!t|%O1!sD$>g00<3!s9%Q1m!uj%mf0O1O!s<%>f1f0!vr$<P!s1$2O3i211y!vk$1i221x!s1$2!vQ+bg00=3S1n!sz$!tQ%0Q1@Q10f0!sR'm!s:$`Q1af0O2!s<%g00=Xf1f1g00>ES1oQ10f1O2O<S1pQ1]Q1fg00>_S1q!u3%!t+-0g00?E!s~$!s%%cg00?e!x+$9Q!sq$!w4$S1r!x,$eQ!sk:@H!sk-0!tt+Q1d!uu&2i231m!u$$3!yh%g00@h!uu,Q1p!tE'rOBS1sOBO<Q!wU,Y!t%$:g00AOS1t!t]'sQ1VQ1j!tz'!xL$uO<O6g00B1S1vQ!yj%g00BSS1w!z7$:!s;&!x0'bf1O3!zS&2f1Q1a!sB-Q1aO3O2O2!w?&!s0$0Q!t$$Q1df!v@'xO2Q!t--Q!s7%?!v&-xO2S1yQ1x!t;,Q1x!t<$S1z!sR'y!t?2!vb$!{Z&Q10p-!s%&!wE/BmS1{g00CMS1|g00D9S1}g00DeS1~!sI%ENS2!sW%GO2Q!s<'F7S21!s1&`!s-%GA!|F%2S22Q!sY&FO2S23O3!s6'CO2S24O3S25!{L$G_S26O2Q1{Q1|Q1}!t-%Q23!s/'1!s+$!sv+EO2S27O!sE+!s<%DO2Q24O3O!t8$!sv@7!s`1BQ1CO1!se=25!s7$g00HKS28Q1|O1!sO%!u5$HkS29!s;$g00IKS2:!v%%IiS2;Q10f2O2f1Q!s2%3O2O4g00JGS2<!~r$g00JeS2=g00KIS2>!s;'L4S2?g00LSS2@Q2@g00M3S2Ag00MSS2BQ!sQ&Q2?Q!sG$Q!sB$N7S2C!sB;[S2D!sB7f5!{Y$O?S2E!sb:OcS2F!uO%PNS2G!vX$4!x[+Hg00Q1S2Ig00QX!v{$!sI%6O2S2Jg00R;S2K!s9$9O2S2LO3S2M!v&$R^S2NO7O7Q!u09Q!tc9Q!t^$Q2Mg00S>S2OQ!t-&aO2S2PO4Q2NO7!scBHQ2IQ!sS+O7O7g00SeS2QQ2@O1Q2=!sd9!wE8!u6<!w;96O6!tlBJ!tl$!vg%5!w2+R!t|+!vOYRQ2O!uj,!tl;7O6!t1%!v$B!tPWL!tP$R!wiIRg00TGS2S!xN'=O2!ux-!tm'!tVWJQ!zo$TnS2T!tg'HO3!yQL!ta+jO2S2U!y\,8O8O8g00UQ!sh,AO2S2Vg00V3f0f2Q1og00VeS2Wg00WES2X!#8A$!s6%ef0f2O2Q2XO3dg00XQ!{B%f1O3O4S2Yi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127i284__x!#>C$8i294__x!#<I$9i2:4__p!sP%:i2;4__p!sP%;i2<4__p!sP%<!#9D4!#:b$f!#@l%f1!#:M-z!s;,!#:A'!sT$5!s?'f3!#<7,3!~#$f6!sO%!#;5$9f4O2Q1:f4!xt%!#D8+f3Q1c!sG&O3!sI&jO2O2pB1000!s+2127!s+$8!s+$9!s+$:!s+$;!s+$<f0!s~,a!sw$Q1af6!tL$!#<E%3!#<E%f6f1f3f2f4f5O9i2=7__arith!w?$=i2>2z1!s2$>i2?2H!s2%?i2@2z0!s2$@i2A2H!s2%AO4O4g00Y0S2ZQ1>Q1[O2Q!s1&>!#GS/3O1Q1XO3Q1Z!#CU%0!vD$!#FE1!s//!#FQ$2[O1S2\O1S2]!#ID'2^O1S2_g00YJS2`!x;$!t2$g00YfS2aQ1aO4O2f0!tV35!tV/!s@06!#IE&f1O2S2bO3Q1Yf1Q1VO2Q12Q2_Q!t8+7O1Q!t30!sk'8!sk+3O2O3g00[<!sA$!s:$!y#$>Q1Yf5!s}4f!sx-!xi'!vD%Yf4!sT&>Q1Z!tY02b!s[,i2B2Hn!y$$Bf5Q1YQ1C!#KM$2cg00[ZS2dQ2c!y&'!~d$e!#EM4Q1t!s_$a!#E?&aO2!#EP&uO<f0O4Q2eQ!#?A%Q!#?4+\AS2f!#3E%!#>l$!#4BAK!s+$_O2S2gQ2OQ2g!#4z'VQ2Y!#32$!~~%!~u%!uq'_O2f0!zo'C3Hn!s3%C!wl1!#NX$CO2!vA,e!vq$B!wJ%Q1Bf0O!xN%S2hQ1>Q2h!si7Bf1!#BP$!we-12Bf1!sk%Q1C!sl+iQ2dQ2i!ve$3!{$$!w/&j!w/:!sd'!sS'!w9%!s4%!w>6j!w>3Q!w9Q!w-%K!t3'!}#/5Q!#PF$!|n%k!s,%l!#:\'!wZCl!wZ,!wS=!#F;+!wX;!w[&O1S2m!vr&n!w`$n!sv:!wc%1S2o!wh<D!so&p!wc$p!wc'!#3h+q!wk&r!wk:DQ2q!wa&2q!w\6r!w\q!#5`-5Q!#Zk&!ty%sO1S2t!w\Lt!w\GD!wW@2mO1S2u!vb&v!wS$v!wS92oO1S2w!wO<E!sk&x!wO$x!wO'!#]S'2y!wO&z!wO:EQ2y!wO'y!wO6z!wOt!s%27O1S2{!wW/|O1S2}!wWL}!wWGE!wWAuO1S2~!vj%30Q1>Q30!wW:wO1S3!#4j<F!sk&2Q2dQ3!#>m$3Q2[O1S33!wR%34!wR:FQ33!wR&33!wR534!#4Yr2^O1S35O1S36!w6K36!w6GF!w6A~O1S37!vI&8!w6$8!w6931O1S39!w6<G!sk&:!w6$:!{g'hO1S3;!w6&<!w6:GQ3;!w6';!w66<!#8is5Q!#8U%3=O1S3>!w;L>!w;GG!w;@37O1S3?!vN&@!w;$@!w;:9O1S3A!w;<H!sk&B!w;$B!w;';O1S3C!w;&D!w;:HQ3C!w;'C!w;6D!{KtsO1S3EO1S3F!w6LF!w6GH!w6A?O1S3!z^'H!w6$H!w6:AO1S3I!w6<I!sk&J!w6$J!w6'!x?$K!w6&L!w6:IQ3K!w6'K!w66L!#8/r2|O1S3MO1S3N!w6LN!w6GI!w6AGO1S3O!vI&P!w6$P!w6:IO1S3Q!w6<J!sk&R!w6$R!#@m+!#7n$SO1S3T!w>&U!w>:JQ3T!w>'T!w>6U!w>s35!#3`$V!w;LV!w;GJ!w;AOO1S3W!vN&X!w;$X!w;:QO1S3Y!w;<K!sk&Z!w;$Z!#<$&\O1S3[!w3&\!w3:KQ3[!w3'[!w36\!#3[r3=!w3%]!w3L]!w3GK!w3AWO1S3^!vF&_!w3$_!w3:YO1S3`!w3<L!sk&a!w3$a!{H'iO1S3b!w3&c!w3:LQ3b!w3'b!w36c!{@tE!w3%d!w3Ld!w3GL!w3A^O1S3e!vF&f!w3$f!w3:`O1S3g!w3<M!sk&h!w3$h!#Hs,h!uO%i!w8&!#R1:MQ3i!w8'i!w86j!w8tMO1S3kO1S3!#QfK3!#QfGM!w;AeO1S3!#Q]%3n!w;$!#Q]93gO1S3!#QY<N!sk&p!w;$!#QY'<O1S3!#QT%3!#QT:NQ3!#QT&3!#QT53r!#V2x2^!#Lq%3sO1S3!#QJK3!#QJGN!w@AmO1S3!#QJ%3v!w@$!#QJ93oO1S3!#QJ<!#<q&x!w@$!#QJ-;!uT%!#QJ%3!#QJ:OQ3!#QJ&3!#QJ53z!#Hfu!#7w&{O1S3|!w@L|!w@GO!w@AuO1S3}!vS&~!w@$~!w@:wO1S40!w@<P!sk%41Q2dQ41!w@'8O1S42!w;%43!w;:PQ42!w;&42!w;543!{Zzs!{Z&44O1S45!w@K45!w@GP!w@A}O1S46!vS&7Q1>Q47!w@940O1S48!w@<Q!sk&9!w@$9!#@K&{O1S4:!w@&;!w@:QQ4:!w@':!w@6;!#8+skO1S4<O1S4=!w6L=!w6GQ!w6@46O1S4>!vI&?!w6$?!w6:!zr$@!w6<R!sk&A!w6$A!#Hp+3S!yd%B!w;&C!w;:RQ4B!w;'B!w;6C!#D`s!{O$S4D!w8LD!w8GR!w8A>O1S4!#a[%4F!w8$F!w8:@O1S4G!w8<S!sk&H!w8$H!#7|+!w8'I!w8&J!w8:SQ4I!w8'I!w86J!w8t{!tg%K!w8LK!w8GS!w8AEO1S4!#H,%4M!w8$M!w8:GO1S4N!w8<T!sk&O!w8$O!#3Z&]O1S4P!w3&Q!w3:TQ4P!w3'P!w36Q!w3s44!w3%R!w3LR!w3GT!w3ALO1S4!zX'T!w3$T!w3:NO1S4U!w3<U!sk&V!w3$V!{E,2\!uO%W!w8&X!w8:UQ4W!w8'W!w86X!#7lr4<!tg%Y!w8LY!w8GU!w8AS!#w?%Q2d!s9'UO1S4Z!s<%1:Q1c!s%^!$FM%!#wT+!s0~!s0~!s0'!yH$[!yH94Z!s8$c!$PJ%!sX$!w5$2S4\Q!s%\!va%O1S4]O1S4^O1S4_O1S4`O1S4aO1S4bO1S4cO1S4dO1S4eO1S4fO1S4gO1S4hO1S4iO1S4jO1S4kO1S4lO1S4mO1S4nO1S4oO1Q1n!uJ$!uM%!$A<$mQ1mQ4\g00\_S4pQ4UQ4o!sO>Q4pQ4NQ4n!sJCGQ4m!sJC@Q4l!sJC8Q4k!sJC0Q4j!sJB3wQ4i!sJCoQ4h!sJCgQ4g!sJC`Q4f!sJCYQ4e!sJCQQ4d!sJCIQ4c!sJCAQ4b!sJC9Q4a!sJC1Q4`!sJB2wQ4_!sJCoQ4^!sJB!$$`$Q4]!sNAf1!#4-'o!sD$!|X%2O<!s$I!#8A3[g00]Cf2O!$9t$aQ1mf2!~E$!$;9$!#8_3:!s<$!#8e$!$Ii'1!#8-$!#8s&!$A}9!#92?PQ2!$Af/!$BqA!sr@T!s+~!s+?R!#;C,6O1O2S4qO3Q!s'~qO3Q2SQ!$Bv'!vV,!$Fp83O6O8O8!#<t:pB0127!s+$:!$A&&2!$YC%!#;~af!#;y~!#;y~!#;y8f3!$BM9:f!$&t9!s%[f4O1!s$J!#AL,Q1mf4O1f1f2O!xQ%=i2D4cstr!s4$D!#B<$!#Ar$!s+$0f0O1n0112001020111!s;&!sK~!sK~!sK~!sK~!sK~!sK~!sK~!sKkQ1@f9O1f0O!#5<$A!$eN$n21010!s#$12!s/&!sF%!s|&!sL&01!sL,122000i2E1E!|T$E!~O%g00]h!#<}$ei2F1H!sh$Fi2G2sc!s2$Go").
Qed.

Lemma guard16_arith S stride i off n q last :
  1 <= S -> 16 * q = stride * i + 16 * off -> 16 * off + n <= stride - 4 -> 0 <= n -> 0 <= off <= 255 -> 0 <= i <= last ->
  (stride = 16 * S \/ last = 0) -> (stride <= 16 * S \/ 292 <= S) ->
  S * i <= q < S * (i + 1).
Proof.
  intros HS Hq Hfit Hn Hoff Hi A B.
  destruct A as [E|L0].
  - subst stride. assert (q = S * i + off) by lia. subst q. nia.
  - assert (i = 0) by lia. subst i. assert (q = off) by lia. subst q. lia.
Qed.

Lemma guard17_arith stride i off n q last maplen :
  16 <= stride -> 16 * q = stride * i + 16 * off -> 16 * off + n <= stride - 4 -> 0 <= n -> 0 <= off -> 0 <= i <= last ->
  16 + stride * (last + 1) <= maplen * 4096 ->
  q <= maplen * 4096 / 16 - 1.
Proof.
  intros. replace (maplen * 4096 / 16) with (maplen * 256) by (rewrite <- (Z.div_mul (maplen * 256) 16) by lia; f_equal; lia).
  assert (stride * i + stride <= stride * (last + 1)) by nia. lia.
Qed.

Section BLOCK.
Variables (X : extras) (st : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr).
Hypothesis INV : INVL X st L BL LS.
Variables (c : cptr) (off n : Z).
Hypothesis Hk : In ((c, off), n) BL.

Local Notation R := (MR st).

Record blk_facts (m bm : aptr) (i ai : Z) (a : aptr) (ar : area) (ka : Z) : Prop := mkBF {
  bf_slot : s_slots st !! c = Some (m, i);
  bf_hosts : s_groups st !! bm = Some (mkGhdr (Some m) ai);
  bf_mem : m_mem (R m) = Some bm;
  bf_c : c = (fst bm, sstart (R m) i);
  bf_i : 0 <= i <= m_last_idx (R m);
  bf_li : m_last_idx (R m) <= 31;
  bf_ai : 0 <= ai <= m_last_idx (R m);
  bf_off : 0 <= off <= 255;
  bf_n : 0 <= n;
  bf_fit : UNIT * off + n <= get_stride (R m) - IB;
  bf_stride : UNIT <= get_stride (R m) /\ get_stride (R m) mod UNIT = 0;
  bf_b16 : 0 <= snd bm /\ snd bm mod UNIT = 0;
  bf_notA : tbit (m_avail (R m)) i = false;
  bf_notF : tbit (m_freed (R m)) i = false;
  bf_notH : s_groups st !! c = None;
  bf_sc : (0 <= m_sizeclass (R m) < 48 /\ (get_stride (R m) <= UNIT * size_class (m_sizeclass (R m)) \/ 28 <= m_sizeclass (R m))
            /\ (get_stride (R m) = UNIT * size_class (m_sizeclass (R m)) \/ (m_last_idx (R m) = 0 /\ m_maplen (R m) <> 0)))
          \/ m_sizeclass (R m) = 63;
  bf_top : m_maplen (R m) <> 0 -> snd bm = 0 /\ gend (R m) <= m_maplen (R m) * 4096;
  bf_maplen : 0 <= m_maplen (R m);
  bf_area : s_areas st !! a = Some ar /\ a_check ar = c_secret (s_ctx st) /\ snd a mod PGSZ = 0 /\ 0 <= ka < NSLOTS /\ m = mslot a ka;
  bf_shadow : blk_shadow_ok st ((c, off), n) m i;
  bf_hdr0 : known st (fst bm, sstart (R m) (i + 1) - IB) 0;
  bf_bytes : forall q v, cell_read (get_shadow st (fst q)) (snd q) = Known v -> 0 <= v < 256
}.

Lemma block_facts : exists m bm i ai a ar ka, blk_facts m bm i ai a ar ka.
Proof.
  ltac2:(KReplay.run1z (kr_t_MI_WFree ()) [] "#'rzp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3p,3INVg000NS10g00_<p,1Xp,2stp,1LO3S11Q!s@$`MS12!s?$O!s8&a^!sR-2LSO3S13!sA%bo!s=-2S14!s=%d@!sX55!sA%eQ!sA/B!tH$6g00fb!s:-2S17O2S18O2S19O2S1:O2S1;O2S1<O2Q10Q11Q1<g00Y0S1=g00h4S1>Q1>Q1=Q!s/'g0000S1?Q1?!s=$!s/+!sF,iBS1@Q1@!sF+g00jRS1Af6f5f4f3f2f1f0O7i202kapB0120O2i212ar!s4$1O2i221!sA%2O2i232ai!s4$3O2i241!s3%4O2i252bm!s4$5O2i261!s3%6S1BO2S1Cf!uN&!uW$!wK,;Q!sA%!s800Q13Q1:!sA&!s1%0Q14Q19!s:&!s1%0Q15Q18!s:&!s1%0Q16Q17!s:&6Q17g00ko!w`1f1g00mBS1Dg00mbS1Eg00nBS1FQ1?O2!vM$DQ!s4$p,1cp,3offO4p,1nO4S1Gp,2HkO6!w7/!wI'0g004gS1Hg00oPS1IQ1E!sH$?O2S1JO1S1Kg0102S1L!t0$Jg010FS1MQ1>g010Zg0118S1Ng011VS1O!x$$11oS1PO4S1Qg012HQ1NQ1Og012iS1R!tH$Pg013GS1SO6S1TQ1JO4g013eS1U!tO$QQ!s<,4>S1VQ1GO1g015M!wC&O6S1Wg016^S1XQ1J!u{$>Q1?!y>$4O2O3!w#$0g000iS1Yg008mS1Zg017@!su$S1[O2Q1YQ1[g001ES1\g002HS1]Q!s%4g002mS1^O1O1S1_!s,%`O1S1aO1!s4%bO2O2S1c!tF$YQ!t9$8N!t9&dO2S1eQ!tV$9KS1fg019]S1gg01::S1hQ!t\%!sN$ig009hS1jg01;HS1kg01<\S1l!us$f1O2!v'$=hS1mO2!s$'!{F'S1n!{6'oO2!xg'o!y}&>Q1n!xr/Q1HQ1KQ1WQ!vf22!vf0!uL%e!uO$iQ1jQ1kQ!t^'2O2O1Q!tY5!t@&!t4@4!t4L4!t44!s~?5f1!s~J5!s~2!u+&!s~:7f3!s~J8!s~4!sWB9!sW0!tU&!sW?<!sW2!sO<=!sO-!s~&!sO9@!sO-g01?4!#4:1Fp,1cfAf=f9O8!|k$1@FS1p!sd%A!tS&!{e&f=!|m$f=g01AZS1q!t5+AO2S1rO1!t^%HQ1>p,1cg01BnS1sQ1r!u$$3!uL+!t-&B!t-2>!t-%>Q!t%-BO2S1t!t%3Q1sQ1tf>!s|%!uy&!s|&D!|2,>g01DCS1u!s@%0fFO3i271b!{6$7!tK0!t[$YfB!tK/FO2S1v!tK8vfB!tK+pB1000!}C&!t:+H!#4`&!t/&E!t/%E!t//IO2S1w!t/8wfE!t/'!sk-F!sk%F!sk/JO2S1x!sk8xfF!{B%!v?$!sk'H!sk%H!sk/LO2!sh8!sE&MO2fIO2O3f5!uY+6fNO3!#4%,HQ1Ig01ERS1yO1Q1L!v-$yQ1M!#8R,yO4S1zQ!#8f/!s:${f8g01FbS1|!t,$O1O6!}c$yg01H4S1}!s4$>fPO2f0!|1$3!#>M$!#4E+HQ1IQ!tK2zQ1{f:Q!s|4Q!sw+R!sw,g01ID!#BC0f\fSf;f1f0O8g01JS!sE2!sC$O6g01Kg!sA2ef<fTf;O7Q1Hg01M;S1~g01NI!vu+T!}V%!tU$<!tO&OXS2!ya%!wE,UO2S21fQO2!s?$!wh'f0!uz&2f7Q1DQ1N!#=G$P4S22!s4%f=!s{$PQS23Q!si%O4S24g01QaS25!u%2ffUf=fQf<O8O6!xy-24!sm$S:!sV2Vf>f4f2O7g01TMS26!xu+TfS27!wP+27!xu027O4S28!xu0!s:%9fVg01V6S2:!ww+g00SeS2;Q27O1O3!s{/28Q29fWQ!sT-Q1I!sO$g00>ES2<!s6'f0!{C&!s5%!sj3X!sj/f0O3!sO%!sX>Z!sX4!uu'!t>%1Q!u%0Ci282PrpB1128i292Em!s2$9f1!t6A[!uT1XQ27!zn$!t>2!s@&1O2!tF/g01WG!y[%rf]f2f1O5!#Dj0!#Hv/Q10!|U'@!|U,@!}z1@O4S2=!}z1!s:$>f2g01XYS2?!||1@f1O2S2@O3S2A!#5#/0O2S2Bg003RS2Cf0g01YjS2DO2O2S2E!zA%f`g01[:S2Ff!}a$S2G!#9D$i2:1k!{h$:!#@3%1!s-&2!#8T,!u]9!tW%!t1+aQ!s{'!sv9!#BM+!ssFc!ss<!w9M2=Q2>f3Q!vj/2@!#9K$!t7+dQ2Ff3!x}%!t=5!u&&!t:K5!t:AfQ2Ff5!t:5!t+J6Q!y+52!#BX&!t3+gQ2Ff6!t33!#EP2!t098!t064!t04iQ2Ff8!t0,!szA9!sz65!sz'!{++!}'$Cf1Q!zw%!t8&jQ2Ff9f1!#@4/!t8<;!t867!t844!t8%4!t81mQ2Ff<!uc%!#>p15!sW%5!sW1nQ2Ff=!u@'!#>\/7!sW%7!sW1qQ2Ff@f8!#:C%\I!#8S$+01HfA!sp$5!si$=g01][S2HQ2H!vx,2H!uf&N!s=$M!#PQ$Q1RQ2HO4S2IQ1U!s:3JQ!#:b'BO3S2Kg01^mS2L!#5b0H!~o%M!vF$g01`@S2Nf0O1!tL'?g01aUS2Og01b5S2P!s{/Qg01bRS2RO2Q1Z!w2&YQ2RQ2QO!#P[$fQ2QQ2RO2g01c`S2S!tN$Q2Kf0!yW%!s$%i2;1!#Wa$;!yj,?g01e2S2Tf=O1g01fCg01gU!u8'1S2U!tB&!sS&hdS2Vf=O!y`$3!y6$HQ1~g01j6S2Wf>O!#>m&!ul$X!#8S-!yk71!~11;!sK$O3O1S2Y!#F5$i2<2a'pB112<O!#K?+=Q!x1@2IQ!wg/CO3S2ZQ!wb/!wX&Q!wS2Q2OQ!wI+!s]$[Q!wD7[!wD,!sG&!w?+Z!w?1!w:4Q2T!vF$!vz0Q2V!s;%!vu/Q2Wf?O1Q!vf%!v/&!v%,!|#&!v%QEO3S2\!v%T!s]$]!v%8]!v%,]!v%2\!v%;!u&QFO3S2^!u&T!s]$_!u&8_!u&,_!u&2^!u&7!x'0B!x'7B!x'7C!x'@!#NV'!v#LHO3S2`!v#T!s]$a!v#8a!v#,a!v#2`!v#1!tqJIO3S2bQ!#5]41O2S2c!t{+1!t{;!sg$d!t{8d!t{,d!t{2bf1!t{,!wt0F!wt7F!wt7G!wtI!u{FKO3!ux63O2S2e!ux+4!ux;LO3S2f!ux8f!ux,f!ux22!sd,f4!v&12Nf5!t;;MO3S2g!t;8g!t;,g!t;:MO3f5!t;'!w=0J!w=7J!w=7K!|3JNf7!u;;PO3S2h!u;8h!u;,h!u;:PO3f8!u;6!t/-QO3S2i!t/8i!t/,i!t/:QO3f9!#CT0!vB$N!vB7N!vB7O!zYM!u/1SO3!u+8!sF'TO3S2j!u9,j!u9:TO3f<!u9-!sl1UO3S2k!sl,k!sl:UO3f=!#D1'!u}'R!u}7R!u}7S!u}J!tl1W!t@%!ti%!s;'X!v7'!ts4XO3f@!ts4U!ts7U!ts7V!ts?!sx-V!sx7V!sx7W!sx;!#I&+!sx$X!sx7Y!sx7Z!sx=!sa-Z!sa7[!sa9!tY0Vf\!sa7^!sa9g003nS2l!sR$Bp+01TQ!s4&!#sE-!#wq5!#Qa3Ap+01Z!#wj0pB!#wd$!#T-2!s-$3!s-&4!s-&5f{!tJ$!tARYp+01A!tDUp+01P!t?1!t6@Xp+01@!vA$!t9Kfq!vk1!s}7Wf~p+01Sft!szAfb!sr$!si7Vf}p+01Rfsfd!si7f^!u]-!sX$Uf|p+01Qfrfcf_!sX,fZg01kF!#ly0!w'$f{!up%q!vU$fpfvO:!#be,!sC$O2!sC$O2!#j}$lWS2mQ1Hg00VeS2ng01meS2og01o3S2p!sb/UO2S2qO1!td$O2g00WES2rO3S2sQ1HQ2nQ2og020DS2tQ!sP-Q!sK%ug021US2vQ1>f0g021lg022HS2wQ1FQ1V!$$u$4S2xO3S2y!#M1,!#g:50!#g:/2;!sK$!#M1$z!s]'>O1g023US2{p,1X!|m&S2|O5i2=1spB212=Q!#f-'2q!u$'1>Q!v6$!uK%Q!v#1VO2S2}!uU%R!uU+~!sU-tQ!sF430Q2yQ2zQ2|O5!yE&0!#ft'!#6]+|O3Q23!tY,O4S31Q!#fh2p+01f!y<0{O8O6Q2mQ2sQ2uQ!w+$Q31Q2x!#Ps/!vh5Q31!vi;!vf-Q!va+1X!t$%O2O3O5g00[<!su$!u@4}!u@&!{_%O2O4!vuAWO2S32!vU%S!vU&!vr0!sC4!vo5p,1cfo!v#&~Q30!v#%!#i{$xO3S3!v'A!#pG$!yo:34!v/=p,1cO2O3S35O5g024eQ!{=0Q!$+%+2vQ1F!t`+g025@p!#4j1ufffbf^p!}~$tfrfqfzg026]!xt5!s]%fufsO!#uh$YQ1Z!#ry,!sJ$O2S36O1S37!#>$$37Q1\Q1`O1S38O2O2g027kS39!#>?+gO3S3:!#AS%!sz$3:!s1+2RO2S3;!s4'!#B/,i!#>v%O2!#:a'000p-0!$2d$HKS3<g00CMS3=O1g00HkS3>Q!s3&IiS3?Q1?f1O2S3@g00JGS3AQ1?!sE$JeS3Bg00KIS3C!s;'L4S3Dg00LSS3EQ3Eg00M3S3Fg00N7S3GQ!sQ&Q3DQ!sG$Q!sB%[!s?7f3O6S3Hg00O?S3I!sb:OcS3J!uG%PNS3KQ1?Q1^O2S3Lg00S>S3Mg00R;S3!{x$!w%$4g00R^S3OO7S3PO7Q2;Q3EO1Q3PO8g00UQ!t;,FO2S3Qg00V3f0f2Q2<!{k$rO2S3R!{y%g00Wef0f2!{r&dg00XQ!tW$Zf1O3O4S3Si2>4__ffpB212>i2?8__varmap!s8$?i2@5__wit!s5$@i2A4__x1!|[$Ai2B4__p!s4%B!x0%Q10f1Q1Yf0!uK%2Q1Yf1!s2$!#@@,A!s+$Bf!zK9[O2S3TO1S3UO2Q3Uf2O3i2C7__arith!tY$Ci2D6__sat0!s6$Di2E1H!s1$Eg028\!{nAp+01Lp+01Hp+01Gg029j!sX5a!}#+Xf~O7g02;>!|nB!#4b$36!#46$TO2!w^$<Q2nf0O2S3V!#52:YO2S3W!s]%UO2!#su$n!sT03T!sE%WO2S3X!#tq$0g00BSS3Y!sP%f1!#9B%ZQ!s9'!#5q%!t9-\O2S3[!sr%X!#9t'\Q3YQ33!s+$4Q35O2S3]O2S3^!#Rd'6Q10Q3ZQ3\!#zu$!s9/3O2O1S3_!s<14!s<%`!s<15!s<%a!s<-\!sh&!s914!s955!s923!t3+b!s<1!t3&c!s9'4!s9+dO2S3eO2S3fO2!s$1!vd&2g02<OS3gO3S3hi2F1P!zp$Fi2G1E!s1$Gf1!x9;ZO2S3i!v~%VO2S3j!#:H%0!w[-r!w=&k!wo3!xT0l!sL&mQ3^O2S3n!wP0kQ3m!v,2k!wP+o!s<1!vC&p!s<1!v0&q!s<-m!wP5m!wP5m!wP'!vb'S3r!ve,g02<oS3!#C{'rQ!vi%tg02=NS3u!~V%!$@J%2S3vQ1Y!s4%Q1bO2S3wg02=kS3xQ3vQ3wQ!sY+!v~'yQ!#JR$!#3C2!vE$zO1S3{O2S3|Q3xQ!sS+[!sS2_O2S3}O1S3~O2S40!t5+!td$41Q2CffQ2DO2S42Q3xQ!s9%g!s9&3Q3u!|>$k!||>bO2S44!xB%^!||'45!x?$O2S46!wX04!{F+!x/%!ww%!wg/45!wg445!wg445!wg3!{I+3xQ!tC2!u0:cO2S47!u0%_!u0+8!toD8!to58!to58!to=u!tiDdO2S49!ti%`!ti+:!{4$4;!tl@:!tl5:!tl5:!{F44<!v^-!t1@!u&:eO2S4=!u&%a!u&+>!t]5>!t]5>!t]5?!vL,!tWR!{B$@!tW%b!tW+A!tW5A!tW5A!tW5B!v4'!tURgO2S4C!tU%c!tU+D!tU5D!tU5D!tU5E!v++!tOKhO2S4F!tO%d!tO+G!tO5G!tO5G!tO5H!u|&!tMKiO2S4I!tM%e!tM+J!tM5J!tM5J!tM5K!ut&!tGEjO2S4L!tG%f!tG+M!tG5M!tG5M!tG5N!ul$!tEEkO2S4O!tE%g!tE+P!tE5P!tE5P!tE5Q!#3-+!t?:lO2S4R!t?%h!t?+S!#;h&4T!t/-S!tB5S!tB1S4U!~Y$T!u_DmO2S4V!tF%i!tF+W!t05W!t03X!uJDnO2S4Y!t&%j!t&+!#BH'4[!t,-Z!t,/S4\!u5$[!u5DoO2S4]!t1%k!t1+^!ss1_!txC20O!#T;%l!sj+`!#?W&4aQ3f!t]$!s/%uQ3bQ3e!y_$!s/%uQ3cQ3d!s8$cQ3dg02>HS4b!#<Z?26O2S4c!tE$2!#Lf&!#Ap$4!sq%k!#9J<28O2S4e!sc%4!u&+ffDg02>dS4g!sb>9O2S4h!sb%5!sb+i!$WB%1i2H3H1!#`,$Hi2I2H!#W6$IQ3kQ4fQ3x!#M3$S4j!#kJ&f1O1Q4j!#CX$fDQ!tM%33!sy%S4kO!#N6$H!so,33!so-l!s/'mf0f3O1Q4lf0fSO1!u~'4fE!s{'4!s{'n!s{'S4oi2J2H6!s5$J!sL%!t+-p!s/'qf0f6O1Q4p!#D~$!s{,5!s{'r!s{,s!su-5!su-t!s/'uf0f8O1Q4t!w0;@O2S4v!w0%<!w0+wQ33!tI%!s]:BO2S4x!s]%>!s]+y!vo-z!vo0JQ4wQ!vc,{!s~;AO2S4|!s~%=!s~+}Q34!wz%!s]:CO2S4~!s]%?!s]'50!wQ,51!t]'i2K3H10!s3$KQ4}Q!wC+52Q4yQ35fC!t8>D!}=&2@!t5+3!wc,54!t5,L3H1!s3%LQ4yQ!w[+55!#M|$fB!xI$3!ts-6!xI+57i2M3H1!#h{$MQ33!tv-8f0f\!y;&!tK$!sp+!tV+9!sp,:!si-!tR+;f0f^!y/%34!uj+!s1%!si&<O1S5=!sl'>!sl'4!sl-?Q3sQ3xf<O2S5@pB212Mi2N3H14!s3$N!s9'O3H13!s3$O!s9%!s+$L!s+$K!s+$Ji2P2H9!s2$P!s8'Q2H8!s2$Q!s8%!s+$I!s2/i2R2H7!s2$R!s8'S3H1!~n%SQ4dQ4b!x:;7O2S5A!x=%3!x=+BQ3^Q3xQ5BQ3kQ4i!}9+!sl::O2S5!#BV$26!sl+D!#4Z&!{k-S!sw%!}_,5E!s/%Q3RQ3k!sX$1!uB%S5FQ5EQ5D!sS-G!#4$%!#3w%3fGQ!#4e+S5!t2%RQ4m!su4JS5IQ4l!#4b$W!#4b-IQ!#4S,5J!s/$JS5KQ4q!sl4QS5LQ4p!#4J+JQ!#4;,5M!sc'NQ4u!sc4PS5OQ4t!#48=F!|h'B!vc+PQ33fK!}D>H!sZ'D!sZ+Q!#42'!#4/0S5RQ5P!#42+5Sf0f?!#7o&`!v3%!t5:I!t5'E!t5+TQ34fL!ti>K!sZ'G!sZ+U!~I+!ti0KS5VQ5T!~?-Wf0fB!~?%5UQ35!t7@M!t7'I!#=8'5!t47Q5U!}q+f0fD!~\&3!u?%!#4&+!sT'8f0ff!#3l-LQ!#3]+!sK';f0fh!#3N-MQ5<!sK3!#3,&FO2S5X!~S-N!s2-O!s2-M!s2-!#3'/!s21012P!yw,!s<-Q!zr,!s^-R!xw%!{|,!s<'212S!sB$R!}7,!s<-IQ3^Q4b!u|$]!|I$3Q3kQ5DfF!~xA;O2S5!#E3$27!xt+Z!wc6I!sw$G!~l&5FQ5GQ5Z!~Z-[!sG$!sS'4mQ!~/5!}k%!}Y+!}=%!}'+5RQ5S!tw;G!yY'C!tt+\Q34fJQ4gQ!{Q%!yg8\!zr+Q5QQ35fI!zf>J!t3'F!t3+]!zi9LQ5Q!zi+!z`&H!z`-S5^!s/$MS5_!zf%b!zf/H!zf3MS5`!zi%d!zi/I!zi3M!zi,>O2S5a!xs$!zK%N!s2-!#:b;!sl$!zQOI!sB$!zQ3!s<%!zK3!s<%SQ3]!zK$4!#Cy$!s/$kQ5ZfG!zKA<O2S5b!wH%8!wH+c!#:E6S5d!sz$[!z<'e!zQ$[Q5c!zQ-f!#9|%HQ!#Gc1SS5g!za2X!#9j-J!#9j,!uv%S5h!zz/f0f:!sW,5fL!#9^,!vk%!{A1QQ33fM!zj$]!#8L3S5!%$G$Q!yk$!#8L'jQ5VQ5W!sX$5!#9Z?L!zv'H!#6^?LS5kQ5]!#AT,l!zy&J!#6[2MS5m!zv%!zN$pf0fC!uf&!t'$K!{#-S5!$z'$O!{#%g!{#/L!{#-S5o!sN'?f0fG!sN&!{3$AO2i2T3H16!y_$T!{'-N!s2-!{CAQ!t,$!{C3!{3+!{I<!#6B$!{I3!#6nA5Q5dQ!z5,fQ!yh;!yO1!yF&K!yF3J!yF/f0f=!sc&QQ!y3&PQ!y#,kQ5lQ!wg1!w^&J!#3_3!w[%f!w3$f0fE!x4&4Q!wT&N!#3X+@O2!uZ$!#3O-!#3[F!#3K-!#3aN!w>Vf0O!#QW$S!s0+!s:/C!s0&T!uQ%f0!$+4%!sd%O!s6+N!v:%!s6+O!s+$L!s6+!#DW$K!s6+L!s+$P!s6+K!s+$Q!s6+P!s+$J!s6+!zH%R!s6+!u|%If6O5i2U2H4!s6$Ui2V2H!$qe$Vf^O5i2W2H!#Mf$Wi2X2H!x8%Xp+01AO5i2Y2H!#O}$Y!s+$Ep+01PO5!$8?%F!s+$G!#3+%3jQ3g!#t213g!#6S%pQ!#s_05p!#s_35p!#^u&5q!s<1!#\g$5r!s<1!#[-$5sQ!#ru-!$$5%3gO2S5t!tt/n0112701020101f0f3!z<&G!s+$!#|F$t!#|F2!#|</tQ!#|,;3l!#{s%!#\%0pQ!#{L35!#r-$ZQ!#{<25uQ3Z!v12u!#cA35u!#`s35u!#^w&10Q!#{e$!#{U$3aQ!#yv53h!#y_$!#yZ5tQ!#yK-5v!#8&$!x?0X!u<&w!#tD&^O2S5x!u?0wQ3k!tq2w!xJ+y!s<1!xJ&z!s<1!xJ&{Q!#oj43fO2S5|O2S5}O2S5~!uQ/sQ3tQ3u!#wx&!#x%,3yQ!#wP'!#w+$41Q!#vp'!#vf'!x%/!#vQ360Q5xO2S6!uP-60!uc460!w|460!w|460!w|'!u9,Q3xQ!t'/!t\0!#u}262!tH52!tH52!tH52!tH7u!tB7!#uV263!tB&S64!sw-3!xL'65!s<1!xL%66!s<1!xL%67!tN+!un$4!un:!#t~26!#xK&S69!s~-!#xN&S6:!s<1!t<&;!t<-!ub8!#t]26<!t6+=!sx-<!t6+>!s<1!t6&?!t6&!uJ$=!uJ:!#tB26@!s|+A!s|-@!s|+B!s|+!u28!#si26C!sv+D!sv-C!sv+E!sv$!tr$D!tr:!#s>26F!sd+G!sd&!tZ8!#rU26H!s^+IQ5~!tB$!s/%uQ3oQ5}!}L$!s/%uQ3pQ5!}^%!s/%u!~R%!s8$q!#l8I!#]v0pQ!#kv2S6JQ5x!tW$J!sO0!#^836KQ3k!#e=2pQ!#kN36L!#Zy&!#Q{2!sh$!#JA+6M!#Vl'1O1Q6M!#[\3I!u=$x!tf1!#S826NQ33!#Sr$!sN/!#Hq,=O2S6!#ua$29!s]+P!#h\+6Q!tx0RS6RQ6N!#J,+6Sf0f5!#[S&U!#[S2!t;0>O2S6!$2s$2:!t;+UQ34!#NA$!vZ0!#jx26V!#fm+6W!#E{16U!#[J+6X!#l%&pQ6VQ35!t'6!#kF1!#K^8JQ6V!#[>-:!#J8%!#VM'J!#ah6KS6Y!#H:']!#NK'!#aX%!#aU7LS6Z!#HU+!#aE%K!#aB6MS6[!#Nz%!#M8$K!#\m9e!#HL'!#Lt%K!#Lt2!#H6%KQ5?Q!#\ID!#Em%!tT&!s<-L!u<,!s^-!uc&!v3,!s<'!#HO-!#\S4!s2/!#Gi%!{T&!sH-!#T|&5xQ!#w+%^!w&&!xQ0!#v>26\Q3k!#qP2pQ!#hN36]!}Z9SQ6\Q!}N'Q6L!#uc'!|s%!sW5RQ6L!|6+Q6]Q34!#p-2pQ!#VV36^!#[z8JQ6]!#[z+6NQ!#n{&6P!z|9Q!}]$!#[Q'kQ33fA!#Vo2PQ4m!}v/V!#Vl-B!#Vl2KQ4q!|j,!#P@$B!#P@2KQ4u!|;-3Q5!#yd$!zW&!#q4+!#pm%!zW&!#pa+!#p?%!#d+,9!#HQ%!#d%XP!s24!z45!#c5<!#7Y$F!xW'!#7d9L!y0-]!#xP'6^!y0<]!y0-NQ!#wJ&6P!xk<N!xk-^Q!#s}&6U!xk<^!xk3B!xk7Q!#4[,!#\Y/D!xk7Q!#4V-!#|2%KQ4uQ!#4D1F!#4D9`!#Uj-F!#j39b!#ZG-G!#j3=;!y,E!#4eQ!#S6$!#4e2!yK;!#b5<!#3J$G!xr'!#3U7S6_Q6]!yN+S6`Q6RQ6S!sX$!$%I%6!#o^+S6a!y%1S6b!xS$!#;='c!~i&D!#>,=?O2S6d!#3y$;!#3y'e!y[+S6f!y^1S6!zT$!#`%'6h!yd&C!yd4S6i!yg2Y!yg+4!#9c%S6j!y]/f0f;!#c5-G!#3S2L!ys3!#i6%L!#i3-f0fA!#a;-I!yo3!#a8%e!yo/J!#a8-6k!sN'?!#\z%4tQ!#i;%!#a&:L!s21!z$6!yp+!z-j!#`r,6_Q!yF,bQ6cQ6gQ6hQ!wI;!w=1!w4&F!#7a6!w4+f0f>!#`{%!#mA0!#m$0!#eX,4Q!vf&!#`J,=!#`JM!}f~!}f$!#`:~!#`:~!#`:3!s0$U!s+$Vf^!s6&W!s+$!#_z&!s3$!#_tE5v!#_t-!#ZM$5p!#\c4wQ5pO!#Uu%!#Z:$!#Z&$!#Yr$!#_p$!#_`$5s!#\<6!#_KQ1!%k|$!$hx9S6l!$iJ'!%RT$1y!%RT/!s@$6lf0O3S6m!s8%Q6m!sD-!%Qi$!$ie$!#]x+y!sf1!%Y5$!%Q8%!$UZ$!$ji'!s@$!%Q8%!sm%!sb2!s>+S6ng02??!u%,;!t/22O2S6og02?]!sh6f0O4f1O!$l8/!si+oO3Q20!s>4!tu+IQ1yp-0f0Q3xg02@9i2Z1on10112Z000210!s#$i2[1e!wc$[g02@U!th&3O2f0O6!~=$!~-$0!wo&Yi2\3Heq!s3$\!y~%Q26Q6nO1S6peQ6p!#_G8!$XJ'\O2S6q!$Wu%\!$Wu1`O2S6rO1S6s!#V}%!sP']!sP2aO2S6tO1S6u!#Vi$!$XD$hO2S6vQ2CfhQ2D!sj&!s6$i!s6&uQ3YQ63Q3YQ4:!$Wj&6w!#XU,3Q!$T6$!s3$5!s+$!s?%7Q!$SI&!t#&!s\/8Q4>!s\+9!s+$:!s+$;Q!$RH&!#Xb-6<Q4A!#XE$x!s6$=!s+$>!s+$?Q!$QJ$!t5&xQ!#[:/!#`Q'!#[S$6BQ!$PI$!t,0C!#]4'!}l$!#Ze$6EQ4H!s}+!#eA,6F!#a=,6GQ4K!su2H!#[w'!~]$6IQ4N!sm&!#er,!#NG/!$M?1!#b3&4Q!#[a;!$LX1!#[^'{Q10Q4TQ4U!tA&{!tA,4W!v/'4X!t#/4!$fP'6|!s6$[Q4\!se&|!se-^!uo'4_!se0`!ug+}!s6$!#jJ$!se$}!ug7!#{G/1O!$JX%m!us2!sj%!$K>A2!sd'n!v#3~!#^%%!s/&!#^%H6\!{R$f!#kR$70!sg$\Q6LQ5D!#R$'!$02+i2]3H18!~9$]!#9x$!sR$G!#]0/5G!#R^%DQ!#[p']S71!sW'S!$I&-!#[d%!#FT$EQ!#Zd'!t,%RS72Q6X!$HU'f0fR!#\=4!$Ey37!#Jk%!#[%2!$Ej1!#M>2!tB%PQ73!#[%-9!#D%%0!#^v5!wb0E!wb&2A!tV+4!#OS2!t1'50!#OS+53!#IS'5!#OS3!sW%LQ5!$EI+Q74!#IJ'5\!u;9MQ74!$1k2C!#N@+]S7!#@0%!#CM$_!v|'Z!#G[-D!#G[+!s|%NS76!#NO5E!#G^+!sN+7!#G^$!#Tq&sQ3xf?!#8w%!$tx$N!#B_&!#Gk1!$%{4!#Ce$!#Tb4R!s24!#[|4!$&1-TQ70Q4bQ4i!#[f%4iQ6]Q5Z!#TI'!$181!uD%T!sK$[!#TI+!{1&Q!#NX+CQ!#NI'!zw&Q!#N:'BQ!#MW'!xl'6h!yZ0!#d-378!#Z8%gQ!$Oc$!tc5KQ78!yY+!#ZM-!#T`%!$Nd$BQ!$N%'!y_&S79Q52!#ZP'!}8,!$MO$C!zD'!yk95!|$0;!xK&3Q!yd&M!yd9!yK2!y22!$Kq%!y';!$'bF!$'n4!#[34!y'%!x}%!#I>$J!#Zy6NQ5c!#Zy%P!wk1!#j027:!vA6J!sh$f!#Z4,3!#Te+!x67!#Z4$!#[>'P!#[>+e!~i9RQ6P!#[>,U!w|+!#iN$!#3s66!$EA+!uI1!#UL27;!#[[%g!yV$!z6:;!t~,4wQ34!zg&y!#4i:4w!t~,4}Q35f@!y|$0!y|;4}!#4i2?!#4i,!s+$!#4f%[!z$'V!#4f-@!#4f3Q!$Si4A!#4c3!zT%Z!#4`-4O2S7<!yJ$!#4cX!z@;!#4?&!#[n5^Q7:!#[n%UQ78!#4?6S7=!sN%!#r|'!s+%S7>!yY$!#:F%6e!z2:S7?!y\$!#qg&7@Q72Q6X!sX$!#9P%7!#;e:S7AQ6e!#[E+7B!#4S%CQ!$\U'!yB&S7CQ4{Q79Q!$Zl'AQ5!x]2S7DQ!$Y|'@!xW4S7E!#gL-!$S9,3!sv&!#:B3F!x]%_!x]/B!x]:[!#4B%!xSw!#3m'5Q7=Q7>Q7?Q!w1+7AQ7BQ!v?/!u~%!ue;!uL1f0f<!#YY'35Q!$[a%!uQ%S!uQ%\!sP'?!sP&!{9$6!#<s%S!ug-S!umw!#Y6'T!s0+!s:/!#YJ&!#d%%!#Wz'!#YZ~!#YZ+R!#YZ1!#Yj+!$QN&=!s6&!#fP$Uf`!s6&V!s+$Wp+01C!s9&X!s+$Yp+01RO5!uz$E!#YP%Gi2^1g!s1$^f0O1Q6n!#WE,!#Ug'!sS&!#T2-112^00!#]]'!#XT$Zg02A1!%6dA3YQ1!%u$+g02B?S7GQ36O1S7HO2Q2CQ7HQ1\g001cS7IQ!s%+1]Q!&C[%7J!&CO$O1S7!#OW$1Yg02CTS7L!sq&MQ1\Q!sd/!sp0^!sf'!sn,NO1S7O!ss%0Q!%T{$!tW$Q1aO1S7P!%VZ-37!%\C'26!sS'M!s:$O1S7QQ26g02DfS7R!u},O!&7,%!#QX$!u~0Q7GQ3WO1S7S!uy&SQ!uP+Q7L!sC&TQ!tp4SQ!th11q!sR$!tm6T!tm&Q26Q!te-Y!te,!tc7iO1S7U!tc&U!tc&S7VQ!$;D%YQ1k!sL&WQ1gQ1hg00]hS7XQ7UO1O2S7Y!%E1%!wV'!&Ha$O1S7ZQ7U!tG+!tt%WQ7Y!uF3!t+$[!u5$S7\!uI-L!sB&]!w@+^!w#+!sI&U!v>$S7_O2!%|8$7V!vq$]!vi/!ug/TO1S7`!ug&`!wL2!sC$a!sa$!vK7[O1S7b!sb&b!sb+!vH/!sI$c!vH%Q7XQ7b!vC%!%lN%7ZQ7b!v12cQ7d!v13[!xQ'!v'0!s<'!y~-!sC&b!u}$O2S7ef!u'1!#]1,]O2O1S7f!u7&f!us2zO1S7g!us$g02F7S7h!ux4}O1S7i!sg&i!ux8!sI$j!ux-i!ux%k!ux,i!y{%l!u{-jQ7k!}80~!x~&m!uy1!t+$n!x~+o!v#3i!v#$g02FQ!#4X4_p+01Gf|fzQ!%ME-mO3S7p!%ME-7pO2Q!%M:7o!%M:=Q3<Q3=O1Q!%M'%Q3@Q!%Lo%Q3B!%KV6Q!%LQ8Q3HQ!%L/8Q3J!t7$Lg00TGQ!%Kj$!wL$4Q3OO7S7q!%Ke,7qO8Q3QQ3!#<F$>!s+$?!s+$@pB012A!s+$!%J?/2Cf0!xF'2Cf1!s2$!ub+!%J?47GQ6tO1S7rO2S7sQ7rf3O!$r?$C!s+$DO8!}N$l!s+$mQ!#4c/LQ6r!{;+S7t!#3O%!&UA$!#8U&S7u!t5$rO1S7v!wB,Q2CQ1gQ7jg02GcS7w!y5$!z|$I3!#4>%!#8Y$!#4K,]!#8o32S7x!y['!{/-!t=%y!{/-v!sS%z!{/,!t[$S7{!zv,6s!zv&|!u_4!vD$}!ub+~!sk$uQ7r!uH5yQ7w!tO$O2Q!tk%!}@&7s!}0$r!}07!t/$80!u#-!sg$S81!u#,!t:$!},,80Q81!},/6u!u5%82Q7!$GK'f!t3-44O1!t0-G!s7$S8!#4A%!t5&83!u%+!#5$&47!#:S7LQ49!xn,84!v2'G!s>$S85!v:41k!sr%7w!s-$!v?1!t<+!s{'S86!t?4=O1S87!tB+8!tB-!sA$9!tB8!t]$:!tE$9!tE+Q!#5v-89!#5n$89!wd7!t&%;!vZ,8!sm$S8<!vU,9!wd2;Q8<!#8h14=!vf'88!wf-!sF,@!w-;CO1S8=!um+>!um-!sA$?!um8!sA$@!um$C!um,4gQ!#8e-4FO1S8A!uu&A!uu8!sI$B!uu-A!uu%C!uu,AO2O2S8D!ux-BQ8C!ux3!sp$E!#;e44F!#;e/S8FO2f:Q4gQ8DQ8Ff5g02IPS8GQ!sd%!$X708G!t'$I!sj%!$X51!sC&O!sC/!ts+2nQ1?g02ImS8Hf1g02JKS8IQ8G!td$RO1S8J!s^$S8K!vb$1jQ1gQ8J!#FB3N!#F0,8LO2S8MQ1hO2!}$1R!#4e%8Nn01!#v,$20000Q8N!vJ3R!#?-3!tY%!vB&i2_2E!#7~$_!$X`'!uc&L!uc&S8O!#i#$!uF&OO1S8P!sA&Q!vb1Kf0O3S8R!vX07LQ4YO1S8S!v[+S8T!v^2Q8HQ2rQ8If1!vA-7LQ4]O1S8UQ8LO2!v&$S8V!v,1]!v,'W!v,3W!v,3!sr$X!v03U!v0+S8YO2i2`2EM!v3$`!v3/7LQ4VO1S8Z!us&[!#]O$8\Q7h!t3'!tg/Y!tg']Q8]!tY3Y!#4P'^!tY-S!}V+_O2S8`Q2<!s>$]O2O3S8a!vT;Q2r!yp/S!vM$S8b!vP&cQ8]!v;3]O3Q8`O2!#|T$`!u^'[!%Ug$8dg02JiS8e!ti'c!sY'!|`$^Q8_!uA$!&IO&!vB$f1f0O2S8f!yH%!s`$f2f1O3S8g!#ZQ%8!vJ&!sR$3S8i!sd,2f!vM$!%Z3$S8k!#4<%8k!sX&3f!u|$!#\$%g02KC!t@%f1n20!uV'1!uW$00!$f@$6i2a!&kL%a!u#&8!$a@$6!s+$af0Q!y%$f4!#@E%E!uN4f!$,j$26Q8gO1!u>'m!s7$iO!y9+!$g/$S8n!u-'n!sH$l!sY'g02Kc!u#?i2b1y!ty$bi2c1x!s1$c!u+'!&Vr$b!s+$cf0!zv%f1!u+'O4!#4C3!y5,3g!y5$!xwG!$/22!#UZ%`!s+$!$Fy$_!uh'O!v7%!~e+!~X%!~;83g!~;,8VQ!}c98YO2!}/+8\Q!{W8!sp$!{W'!{AH8d!sp?!v:r!sJ:_!sJ%Q8FeO4O4i2d2S!$nQ$di2e2S!#Y|$e!y5%!y3+101!$/8&!sF$Ei2f2S!#b%$f!sR+1!sR3i2g2a!%kE$gO3i2h3Hml!s[$hi2i3Hsc!s3$i!t<Cf!&An%7_!s+$\!s+$^!#V`1Z!#V`,!#59'7`!#W_13!#6d$!#?}0a!#5E%!sx2[!sx'Q!#R,$!sS%f!sx3{!sx6g!sx9^!sx+!#KK'7o!sJ2_!sJ%!y>$!#RU-v!#RM%v!#@f,7{!ye,7yQ7z!tV%7|Q7tO!#QI1v!#TJ%f0Q82Q!#Bu24O1S8o!u+9b!t`&!sZ37O1S8p!sZ9c!$'V$!u:18!&VI$Q85!#Bz38:!#Br,5!#:N$q!#Br+5O!#Ei0:Q8q!ub%86Q84!ub285!ub-8!th2f!th$8e!th1?!th&?!th5@!th-?!th%r!th,?!th2@Q8r!#<S2C!#GS'>!tx3?!tx$f9O3i2j2_!#g0$j!|2%!};Ek3Hl!$~n$k!sSC!|xM!sD-2!~1$!s'$!#eR$Q7Qg02LD!#W{4!&6^%vftf0!#Sq$!#5<%!#WY%!sE$O3!|:&!&PlOp+01BO3!&Mk71Hg02MSS8sg02NdS8tf0O1g02P4S8uO3S8v!wR-gQ7]!#?z%wg02QES8xg02RZS8yf0!#Fn$!|R$Yg02SiS8{Q3iO1Q8w!w~'!vE$;O!#3k/!uY/B!uY]C!uY:!u83a!u8&|Q!tz&Q8{Q3TO1Q8|O2S8}!tx1!tv9C!tv'8}!#Nx,!sH/D!u@]F!u@Jg!u@&~!u@0zO1Q8~!w73!tUVG!tUJn!tU%90!tU0}O1Q90O2S91!tX/!vm9G!vK'91!vm$!tuOI!tuJ}!tu&2!tu/6tO1Q92!#3]+!tDKJ!tD3!&UO%1HQ8sQ8tf1O1Q8uO!#4y-gQ8o!tS&3Q8xQ8yf!#P5$!t\'44O1Q93!tZ1!vH1K!ym+!sX%7O1!t#$p!t#$O!#VF+!u9EL!u93e!u924!u987!u9&4!u9&4!u91=O1Q94!u90!st%5!st77L!#X:$!sy%5!sy&5!sy1@O1Q95!v2=O!v22C!v2&=!v22!tV%7!tV;I!tV+6!tV&8!tV1IO1Q96!tV1!sb&L!sb+7!sb&9!sb1LO1Q97!u8;S!u82O!u8&P!xD3?Q8M!t/&;!t/1V!sY&Z!sY&Q!$>d$!t72V!t72YO1Q8bO2fAf0O4i2l3Hg!#GL$li2m3_!%5j%m!#;?10!#<:4n3_!%6+%n!#FP10!#<:7j!sLCi2o2r'!s2$o!sR712c!sx1Y!sx?212!#|2$hg02U7!#{FA!vZ&!&lA8f!&s-5b!&s-'!w9%TfbO!&Qa$S9!#=d-!#nB,fO3S99!&Wb+S9!'F$$!#B2%f^!#l%$^Q!&|z%9;!sk$>!t{$Q2Ffff^O2O3S9<O2S9=O2S9>O2fZQ4gQ98Q9>f9!s1$:Q9=!$6P$9;Q9<fVfUO4!s$%g02V!&sO%!&KJ&\Q1G!v-+Tp,2Hkp+01PO8g02WZ!sS2p!&7#'Q!&FL$TQ1\!#k_$2S9?f~Q39Q!u\+YQ1ZQ99!#qL:h!#qL7!|t$!#qL3g00IK!s>$?Q1?f2O2f1g00\!#q_$O4!#qiZ!#qf?N!tZ$ZO2S9@Q3MQ3L!#qg%!#rFB!sS$!t}$!#nu&2S9A!sc&!&?0-!tdV!tY$g00TnS9B!t='!tx%!wP,CO3S9D!t|H9DQ3MQ!sq%9AQ9CO3!tw+!#t7Bi2p4__x!#>&$p!x$&10Q2BQ1Yf0f!#N{'!xk%1ff1!tt/!'<P$Q9EQ1ff2!s@,!y%0!#tk&pf0Q7[p+01Vf|!#tZ0!t0,9?!sy&?Q7wQ36!st%eO8Q1E!z4%O!'Np$Hg02Xlg02Z?g02[R!{N$!&Lx+1O3O2!zh,!s5$g02\ff0O1O3g02^9!sY22O3!sW,2O3f1g02_NS9F!v6'N!#3k%9F!#=?'9F!&}3/9FO4!&}0/!s7$!t1+6!tH$``!#4</9Ff3!#4<$!#4p$!#^G$NO2S9GO1S9H!t9$?Q9G!t9$?Q1PQ1SQ9GO4S9!&~F$!s:1Jf3g02b2S9Kf4!t4+GQ1D!t$%f2!'IQ&g02cCS9L!#4s+!vT$Cf3!$'N%g02c^S9Mf2g02d:S9N!u1'2Q9L!v60!tv/9IQ9Jf2Q9Kf8!tO71f0!'Pp-!tJ&2!tJ%2!$+r&9Mf1Q!t@-S9O!ym'i2q1t!yl$qi2r1v!s1$!'88$Z!sw$?Q3>Q!v^%P!tI$!x#%P!x#&?Q9P!vl1P!x#&!s7/!ul$eJ!u:-P!',r$Q2vQ9Gf1!yJ$9M!yM$!vx%O3!u$/!#5m-i2s2c!#d1$si2t2hl!s2$ti2u1u!s1$u!y{01N!tz+1N!tz01N!tz21NO4!zl$fYf7!#;''N!$h@%9O!}A-qi2v2pg!s2$v!xN$gi!#8q0e!zm,8O3f5f1O6!&a}%0O7O3i2w2H!#]_$wi2x3Hsh!s3$!#de$qi2y2v!#>D$yi2z2o!s2%zi2{2!sP&{f0O6i2|2Hq!s6$|!s+$ri2}1!s7%}OMi2~1U!~{$~!s+$F!s+/!#;T&!s$%!sY$ji303HnspB0130!#@9C313Hck!sS$1!sSE23Hfr!sS$2i333Hpg!s3$3!#WWC343Hal!sS$4!sSE53Hm!tb%5!sSE62H!ta%6!#XXG;!u\21!#Bp2!sF'1!#Bj9i373E!tm&7i383H!'a|$38!#EAC392H!sR%9!sRC!s+$0!#DlG1!sLH2!sL?212[!sL$!$b}$9i3:2m!vt%:!#eZ$!#NV$!'DQ5Y!'DQ/!'D,'!#ag&!s[&!s>&!sF,S9Q!$ss'!s@02Q9QQ3sQ1!#pi$1O!$H@$\!tm/!$Cq&1!$Cq$601!&W4$!sP$!%|g$Z!s+$8i3;2EcpB213;i3<4Hmem!s4$<i3=2GO!s2$=i3>3Hm!}V$3!%5C$3!wf7!vL-!vr$3;i3?2Hi!s2$?!xlE@2Hm!sR$!#?Z$!{B8!zH7!sx72122i3A4Hfit!sz$Ai3B2Hn!s2$B!tZEC4Hoff!sT$C!y07!sT1D2H!#3W$D!|+?!z&+4!zPH6!zPCi3E3ISH!tG$Ei3F2IS!s2$F!uUEG2IG!sR$G!sREH2IL!sR$H!sREI2IM!sR$I!sREJ2IA!sR$J!sREK2IR!sR$K!xcB4o").
Qed.
End BLOCK.

Section HDR.
Variables (X : extras) (st : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr).
Variables (c : cptr) (off n : Z).
Variables (m bm : aptr) (i ai : Z) (a : aptr) (ar : area) (ka : Z).
Hypothesis BF : blk_facts st c off n m bm i ai a ar ka.
Local Notation R := (MR st).
Let p : aptr := aadd c (UNIT * off).
Let stride := get_stride (R m).
Let e : Z := snd c + stride - IB.
Let res : Z := e - snd p - n.
Let q : Z := (snd p - snd bm - UNIT) / UNIT.

Lemma p_snd : snd p = sstart (R m) i + UNIT * off.
Proof. subst p. rewrite (bf_c _ _ _ _ _ _ _ _ _ _ _ BF). reflexivity. Qed.
Lemma p_fst : fst p = fst bm.
Proof. subst p. rewrite (bf_c _ _ _ _ _ _ _ _ _ _ _ BF). reflexivity. Qed.
Lemma gbase_bm : gbase (R m) = bm.
Proof. unfold gbase. rewrite (bf_mem _ _ _ _ _ _ _ _ _ _ _ BF). reflexivity. Qed.
Lemma c_snd : snd c = sstart (R m) i.
Proof. rewrite (bf_c _ _ _ _ _ _ _ _ _ _ _ BF). reflexivity. Qed.

Lemma q16 : UNIT * q = stride * i + UNIT * off /\ 0 <= q < 2^16.
Proof.
  destruct (bf_shadow _ _ _ _ _ _ _ _ _ _ _ BF) as (_ & _ & _ & _ & Q & _). cbn [bslot boff fst snd] in Q.
  rewrite gbase_bm in Q. subst q p. cbn [snd aadd] in *. rewrite c_snd in *. unfold sstart in *. rewrite gbase_bm in *.
  destruct (bf_stride _ _ _ _ _ _ _ _ _ _ _ BF) as [S1 S2]. subst stride.
  replace (snd bm + UNIT + get_stride (R m) * i + UNIT * off - snd bm - UNIT) with (get_stride (R m) * i + UNIT * off) in Q |- * by lia.
  split; [| exact Q].
  unfold UNIT in *. pose proof (Z.div_mod (get_stride (R m)) 16 ltac:(lia)). rewrite S2 in H.
  replace (get_stride (R m) * i + 16 * off) with ((get_stride (R m) / 16 * i + off) * 16) by lia.
  rewrite Z.div_mul by lia. lia.
Qed.

Let SH := bf_shadow _ _ _ _ _ _ _ _ _ _ _ BF.

Lemma p_mod16 : snd p mod 16 = 0.
Proof.
  ltac2:(KReplay.run1z (kr_t_MI_WFree ()) [] "##SZp%1p%2p'2g00[<S10g0000S11g009KS12g01PQg01<\p,2stp,1mO2S13p,1iO2g019]S14g01::S15p,3offO2S16O2S17Q!so$4gS18!s1$1aUS19f0g001ES1:g001cS1;Q!s%'g002mS1<O1O1S1=O1!s/%>O2g008mS1?O3i201zpB0120S1@Q!u&$h4S1Ap,2bmQ1AQ!t<$Q19Q12!s%%g01b5S1Bg0118S1CQ11f0O3Q15O2Q!u5$;HQ13O1S1D!uP%S1EO2Q16O2Q1>O2Q!tG%11a!tG$1g02i<!v0'c!um%p,1np,1m!tU$p,1ip,2aip,1ap,2arp,2kap,2BFO<g000NS1Fg000iS1GQ15Q1DO2S1H!u3-D!tn&?O3S1IO2Q1FQ1HQ1I!uW5Q1BQ!uM$!tK$O3S1J!sc&!u=5S1Kf0!so%g02jQ!u=]!t_$GQ1?Q1JO2S1L!tg-J!u3/M!u3&LQ1MQ!tM%LQ1Mg02kcS1N!ua$>g00>ES1O!y@$2lDS1Pg009hS1QQ1Q!uX-1pO3S1R!tC$!uM$S1S!s-&TO2!tR%p,1qQ1TO3S1UeS1VQ1UQ!t%$!sq$Qp,1eQ1RO2p,1nO2S1W!s_,3resQ1WO3S1XeS1YQ1X!sa-!w1/1cO3p,6stride!{t$=hO2S1Z!tT-eQ1ZO3S1[eS1\Q1[!sq'D!sJ,!sg&Q1DO3S1]eS1^Q1]g02laS1_Q!uS+`!w3'SO2!s1'!s?$a!s4'TO2pB1000!s+%S1bg027kS1c!wW$>f6O3Q!sU,!wm%!si$d!s`'S1eQ1c!wX%O2S1f!sS'!z]$g!sd1!sK'h!tF3ig00HKS1jg00CMS1kO1g00HkS1lQ!s3&\AS1mQ11!s3$JGS1n!s3&2mRg00KIS1o!sE'L4S1pg00LSS1qQ1qg00M3S1rg00O?S1sQ!sQ&Q1pQ!sG$Q!sB%cS1t!#42$R;S1u!w?$!u#$vg00Q1S1wQ!s<&?O2S1xO4g00R^S1yO7O6g00UQ!t%,rO2S1zg00V3f0f2Q1Og00VeS1{g00WES1|!xA&!s6$ef0f2O2Q1|O3dg00XQ!t6%f1O3O4S1}i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4!|i'>!|a$g02=k!w3%f0i257__arith!sR$5S1~i266__sat3!s9$6i27!s6%4!s6$7i28!s6%5!s6$8i29:heq_!zI%!s:$9i2:5heq_!s5%:i2;7heq_res!s7$;i2<!sF$q!s5$<O3!tr'D!|5$4!t{$P!y<+20O2S21Q1hO2O3Q1N!z<%Q!}S&!|v%!|1%^Q1]Q1`Q1bQ!zy+7O3Q1eQ1fQ1iQ1_!s},2Q!zU/20!zJ223Q1~!u{%!uq%!ug'=!uw%!s<%=!ui%!u`%!uU%!uL3J!uL1!|H&24O2S25Q1dO2O3g01OXS26!sW$h!s+$!v1-21f0O2O3!#:[$f!x}$7O6!sJ2!zK$O3Q!sl&d!sl-!tQ$25!sl53!sl,!sJ&!sl'!v|J:!v|3!s<$<!#35-24!vx'Q22Q23!t<$!s%0g00BmS27Q1kg00D9S28g00DeS29!sD%F7S2:!s1&`S2;!s1%GAQ1<O1O2S2<g00ENS2=!s@%68S2>Q!s%$g006WS2?O1O1S2@!sU%AO3Q!t&$Q!s}&2n6S2B!t\$;!s{$g02nWS2C!sJ$<Q1<Q!tD$!~O%2DO4O3Q!t<$Q2@O2S2E!s6,!sH$FO3O3g00G_S2GO2Q!uS$Q28!tE'A!tN/Q!tI0Q!tD&!t>%:!uZ&!tQ$!tF&!t;$!t0$Q!t'$1jQ1kO1!s7$!#6#+IKS2H!sp$H!v4%IiS2IQ11f4O2f2Q!s2%6O2O4f!sK&!s:&5O2f3Q!#6d%O4O4Q!#6c'0JeS2J!#666Q!#6M8Q!#6H&PNS2K!s1%2HS2L!ue'!wX%MQ1wg00TnS2N!wX%o8S2!#;9$vQ!s_$Q1<O2S2PO3Q1xO3O4Q1yO7g00SeS2QQ1qO1Q!tiV!t'';Q2L!t_-RQ1wQ!tZ$Q!tU3;!z5+S!tZ1Q!tU_1vg00S>Q2R!st3!u4A!tk$!tw&!s+/P!#:A&!yX'O3!sS'S!u@&!ug'2S2T!yd%!uW%=O2S2UO3Q1vO3!u~-!s+/M!sC%!sx&RQ!sh'!vJ+UO3!v7+O8O8O8Q1zQ1}pB2122!s+$!#9Z$4i2>4__x1pB012>i2?4__x2!s4$?i2@4__x!#4c$@i2A4__x4!s4$Ai2B4__x5!s4$Bi2C4__x6!s4$!|P$!s%38!{b$!#74'f0!#E>$2!#7Q&f6!sB,2!sB-G!#9=$!#BV%!sG$!#Ge%f3!}W/4f4f5O2O2f!#G^+!sO'7!s6&4f8!sJ%!t6&6O2!#7:$!#9p+!s++12>!s+$?!s+$@!s+$A!s+$B!s+$Cf0Q1DQ1J!#HO'iQ20Q24f:f;fDO!#:4$5!#:b4!#:X$i2D!#:h$!s<%D!#:h:!um5Q24!un0Q20!#Ll$O2!#O0'2V!#;-%W!s],!#;B%!#J{%4Q1>!sU'O2S2X!#:Z'2WQ1@g02o[Q!sm&Q2Xf0O6i2E2H1!te$Ei2F2H0!s2$Fi2G1H!s1$G!s7%!s2%Q1Kei2H2B!yc%Hi2I2B!y}%If1f0O2n20010!s#$12!s/&i2J2a!t#%Ji2K2S!sd%Ki2L2S!sd%L!sd=!s^%g030;Q13O1g031J!#<T+9Q1!xy'?O3eQ1Rg032bO6o").
Qed.

Lemma res_nonneg : 0 <= res.
Proof.
  subst res e p stride. cbn [snd aadd]. pose proof (bf_fit _ _ _ _ _ _ _ _ _ _ _ BF). pose proof (bf_n _ _ _ _ _ _ _ _ _ _ _ BF). unfold IB, UNIT in *. lia.
Qed.

Lemma get_meta_eq {T} (k : aptr -> Z -> Z -> M T) bail : get_meta st p k bail = k m q i.
Proof.
  pose proof SH as S. unfold blk_shadow_ok in S. cbn [bslot boff bsize fst snd] in S. rewrite gbase_bm in S.
  destruct S as (K4 & K3 & K2 & K1 & Q & K5 & Kr & KU).
  pose proof res_nonneg as RES. pose proof (bf_i _ _ _ _ _ _ _ _ _ _ _ BF) as Hi. pose proof (bf_li _ _ _ _ _ _ _ _ _ _ _ BF) as Hli.
  unfold get_meta.
  rewrite (guard_true 10) by (apply Z.eqb_eq; exact p_mod16).
  unfold rd16.
  rewrite (rd8_known st (aadd p (-2)) (byte_of q 0)) by (eapply known_at; [exact K2| cbn; lia| reflexivity]).
  rewrite (rd8_known st (aadd (aadd p (-2)) 1) (byte_of q 1)) by (eapply known_at; [exact K1| cbn; lia| reflexivity]).
  rewrite (rd8_known st (aadd p (-3)) (i + 32 * Z.min res 5)) by (eapply known_at; [exact K3| cbn; lia| reflexivity]).
  rewrite (rd8_known st (aadd p (-4)) 0) by (eapply known_at; [exact K4| cbn; lia| reflexivity]).
  cbn [Z.eqb negb].
  rewrite (u16_bytes q Q).
  assert (Ebase : aadd p (- (UNIT * q) - UNIT) = bm).
  { pose proof q16 as [Q1 _]. pose proof p_snd as PS. pose proof p_fst as PF. unfold sstart in PS. rewrite gbase_bm in PS.
    subst stride. unfold aadd. destruct bm as [br bo]. cbn [fst snd] in *. f_equal; [exact PF| lia]. }
  rewrite Ebase. unfold get_group. rewrite (bf_hosts _ _ _ _ _ _ _ _ _ _ _ BF). cbn [g_meta].
  rewrite (land31_idx i (Z.min res 5)) by lia. fold (MR st m).
  rewrite (guard_true 11) by (rewrite (bf_mem _ _ _ _ _ _ _ _ _ _ _ BF); apply optr_eqb_refl).
  rewrite (guard_true 12) by (apply Z.leb_le; lia).
  rewrite (guard_true 13) by (unfold testbit; rewrite (bf_notA _ _ _ _ _ _ _ _ _ _ _ BF : Z.testbit _ _ = false); reflexivity).
  rewrite (guard_true 14) by (unfold testbit; rewrite (bf_notF _ _ _ _ _ _ _ _ _ _ _ BF : Z.testbit _ _ = false); reflexivity).
  destruct (bf_area _ _ _ _ _ _ _ _ _ _ _ BF) as (Ha & Hck & Hal & Hka & Em).
  rewrite (guard_true 15) by (rewrite Em, (area_of_mslot a ka Hal Hka), Ha; apply Z.eqb_eq; exact Hck).
  pose proof q16 as [Q1 _]. pose proof (bf_fit _ _ _ _ _ _ _ _ _ _ _ BF) as FIT. pose proof (bf_n _ _ _ _ _ _ _ _ _ _ _ BF) as N0.
  pose proof (bf_off _ _ _ _ _ _ _ _ _ _ _ BF) as OFF. fold stride in FIT.
  unfold UNIT, IB in Q1, FIT. fold stride in FIT.
  rewrite (guard_true 16).
  2:{ clear K4 K3 K2 K1 K5 Kr KU RES Ebase.
      destruct (bf_sc _ _ _ _ _ _ _ _ _ _ _ BF) as [(Hsc & Hle & Hst)| E63].
      - fold stride in Hle, Hst. unfold UNIT in Hle, Hst.
        pose proof (size_class_bound _ Hsc) as SB.
        assert (A : stride = 16 * size_class (m_sizeclass (R m)) \/ m_last_idx (R m) = 0) by tauto.
        assert (B : stride <= 16 * size_class (m_sizeclass (R m)) \/ 292 <= size_class (m_sizeclass (R m))).
        { destruct Hle as [Hle|H28]; [left; exact Hle| right; apply size_class_28; lia]. }
        clearbody p stride e res q. clear SH Hle Hst.
        pose proof (guard16_arith _ _ _ _ _ _ _ (proj1 SB) Q1 FIT N0 OFF Hi A B) as [G1 G2].
        destruct (Z.ltb_spec (m_sizeclass (R m)) 48); [|lia].
        apply Bool.andb_true_iff. split; [apply Z.leb_le; exact G1| apply Z.ltb_lt; exact G2].
      - clearbody p stride e res q. clear SH. destruct (Z.ltb_spec (m_sizeclass (R m)) 48); [lia|]. apply Z.eqb_eq. exact E63. }
  rewrite (guard_true 17).
  2:{ clear K4 K3 K2 K1 K5 Kr KU RES Ebase.
      destruct (Z.eqb_spec (m_maplen (R m)) 0) as [|NM]; cbn [negb]; [reflexivity|].
      destruct (bf_top _ _ _ _ _ _ _ _ _ _ _ BF NM) as [B0 GE]. apply Z.leb_le.
      unfold gend, cnt_of, sstart in GE. rewrite gbase_bm, B0 in GE. fold stride in GE. unfold UNIT in GE.
      pose proof (bf_stride _ _ _ _ _ _ _ _ _ _ _ BF) as [S1 _]. fold stride in S1. unfold UNIT in S1.
      clearbody p stride e res q. clear SH.
      eapply (guard17_arith stride i off n q); try eassumption; lia. }
  reflexivity.
Qed.

Let ea : aptr := aadd (aadd bm (UNIT + stride * i)) (stride - IB).

Lemma ea_snd : snd ea = e.
Proof. subst ea e stride. cbn [snd aadd]. rewrite c_snd. unfold sstart. rewrite gbase_bm. lia. Qed.

Lemma ea_off d : snd (aadd ea d) = e + d.
Proof. pose proof ea_snd as EA. unfold aadd at 1. cbn [snd]. rewrite <- EA. reflexivity. Qed.

Lemma get_nominal_size_eq {T} (k : Z -> M T) bail : get_nominal_size st p ea k bail = k n.
Proof.
  pose proof SH as S. unfold blk_shadow_ok in S. cbn [bslot boff bsize fst snd] in S. rewrite gbase_bm in S.
  destruct S as (K4 & K3 & K2 & K1 & Q & K5 & Kr & KU).
  pose proof res_nonneg as RES. pose proof (bf_i _ _ _ _ _ _ _ _ _ _ _ BF) as Hi. pose proof (bf_li _ _ _ _ _ _ _ _ _ _ _ BF) as Hli.
  pose proof (bf_n _ _ _ _ _ _ _ _ _ _ _ BF) as N0.
  pose proof ea_snd as EA. pose proof p_fst as PF. pose proof c_snd as CS.
  assert (CF : fst c = fst bm) by (rewrite (bf_c _ _ _ _ _ _ _ _ _ _ _ BF); reflexivity).
  assert (Hres : res = e - snd p - n) by reflexivity.
  assert (He : e = snd c + stride - IB) by reflexivity.
  assert (Hst : stride = get_stride (R m)) by reflexivity.
  assert (Hp2 : snd p = snd c + UNIT * off) by reflexivity.
  pose proof (bf_hdr0 _ _ _ _ _ _ _ _ _ _ _ BF) as H0. rewrite sstart_succ, <- CS, <- Hst in H0.

  assert (OFF : forall d, snd (aadd ea d) = snd c + get_stride (R m) - IB + d) by (intros d; rewrite ea_off, He, Hst; reflexivity).
  clearbody q. clear SH.
  unfold get_nominal_size.
  rewrite (rd8_known st (aadd p (-3)) (i + 32 * Z.min res 5)) by (eapply known_at; [exact K3| clear OFF; subst e stride res p; cbn [fst snd aadd]; unfold UNIT, IB in *; lia| cbn [fst aadd]; rewrite ?CF; first [reflexivity| exact PF| symmetry; exact PF]]).
  cbv beta. rewrite (shiftr5_res i (Z.min res 5)) by lia. cbv zeta.
  destruct (Z.leb_spec 5 (Z.min res 5)) as [R5|R5].
  -
    destruct (K5 ltac:(lia)) as (B0 & B1 & B2 & B3 & B5 & R32).
    rewrite (guard_true 20) by (apply Z.eqb_eq; lia).
    unfold rd32.
    rewrite (rd8_known st (aadd ea (-4)) (byte_of res 0)) by (eapply known_at; [exact B0| clear OFF; subst e stride res p; cbn [fst snd aadd]; unfold UNIT, IB in *; lia| cbn [fst aadd]; rewrite ?CF; first [reflexivity| exact PF| symmetry; exact PF]]).
    rewrite (rd8_known st (aadd (aadd ea (-4)) 1) (byte_of res 1)) by (eapply known_at; [exact B1| clear OFF; subst e stride res p; cbn [fst snd aadd]; unfold UNIT, IB in *; lia| cbn [fst aadd]; rewrite ?CF; first [reflexivity| exact PF| symmetry; exact PF]]).
    rewrite (rd8_known st (aadd (aadd ea (-4)) 2) (byte_of res 2)) by (eapply known_at; [exact B2| clear OFF; subst e stride res p; cbn [fst snd aadd]; unfold UNIT, IB in *; lia| cbn [fst aadd]; rewrite ?CF; first [reflexivity| exact PF| symmetry; exact PF]]).
    rewrite (rd8_known st (aadd (aadd ea (-4)) 3) (byte_of res 3)) by (eapply known_at; [exact B3| clear OFF; subst e stride res p; cbn [fst snd aadd]; unfold UNIT, IB in *; lia| cbn [fst aadd]; rewrite ?CF; first [reflexivity| exact PF| symmetry; exact PF]]).
    rewrite (u32_bytes res) by lia.
    rewrite (guard_true 21) by (apply Z.leb_le; lia).
    rewrite (rd8_known st (aadd ea (-5)) 0) by (eapply known_at; [exact B5| clear OFF; subst e stride res p; cbn [fst snd aadd]; unfold UNIT, IB in *; lia| cbn [fst aadd]; rewrite ?CF; first [reflexivity| exact PF| symmetry; exact PF]]).
    rewrite (guard_true 25) by reflexivity.
    rewrite (guard_true 22) by (apply Z.leb_le; rewrite EA; lia).
    rewrite (rd8_known st (aadd ea (- res)) 0) by (eapply known_at; [apply Kr; lia| clear OFF; subst e stride res p; cbn [fst snd aadd]; unfold UNIT, IB in *; lia| cbn [fst aadd]; rewrite ?CF; first [reflexivity| exact PF| symmetry; exact PF]]).
    rewrite (guard_true 23) by reflexivity.
    rewrite (rd8_known st ea 0) by (eapply known_at; [exact H0| clear OFF; subst e stride res p; cbn [fst snd aadd]; unfold UNIT, IB in *; lia| cbn [fst aadd]; rewrite ?CF; first [reflexivity| exact PF| symmetry; exact PF]]).
    rewrite (guard_true 24) by reflexivity.
    f_equal. rewrite EA. lia.
  -
    replace (Z.min res 5) with res by lia.
    rewrite (guard_true 22) by (apply Z.leb_le; rewrite EA; lia).
    assert (Kr0 : known st (fst c, snd c + get_stride (R m) - IB - res) 0).
    { destruct (Z.eq_dec res 0) as [E0|NE]; [| apply Kr; lia]. rewrite E0, Z.sub_0_r, CF, <- Hst. exact H0. }
    rewrite (rd8_known st (aadd ea (- res)) 0) by (eapply known_at; [exact Kr0| clear OFF; subst e stride res p; cbn [fst snd aadd]; unfold UNIT, IB in *; lia| cbn [fst aadd]; rewrite ?CF; first [reflexivity| exact PF| symmetry; exact PF]]).
    rewrite (guard_true 23) by reflexivity.
    rewrite (rd8_known st ea 0) by (eapply known_at; [exact H0| clear OFF; subst e stride res p; cbn [fst snd aadd]; unfold UNIT, IB in *; lia| cbn [fst aadd]; rewrite ?CF; first [reflexivity| exact PF| symmetry; exact PF]]).
    rewrite (guard_true 24) by reflexivity.
    f_equal. rewrite EA. lia.
Qed.

Lemma free_hdr_eq : free_hdr st p = SRet (Some (wr16 (aadd p (-2)) 0 (wr8 (aadd p (-3)) 255 st), m, i)).
Proof.
  unfold free_hdr. rewrite get_meta_eq. cbv beta zeta.
  unfold slot_start. rewrite (bf_mem _ _ _ _ _ _ _ _ _ _ _ BF). cbv beta zeta iota.
  match goal with |- get_nominal_size st p ?e ?k ?b = _ => change (get_nominal_size st p e k b) with (get_nominal_size st p ea k b) end.
  rewrite get_nominal_size_eq. reflexivity.
Qed.
End HDR.
