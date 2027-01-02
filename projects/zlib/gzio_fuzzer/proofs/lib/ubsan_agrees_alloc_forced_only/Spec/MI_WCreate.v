(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Spec/MI_WCreate.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 5 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl KInv
  MI_Tree MI_Inv MI_Kit MI_Arith MI_Bits MI_List MI_Geom MI_Ext MI_Ext2 MI_Shadow MI_Read MI_Pres1 MI_Pres2 MI_Pres3 MI_Pres4
  MI_WFree MI_WFree2 MI_WKill MI_WNtf MI_WGroup.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_MI_WCreate () := KReplay.lz_vm "#$QhI47Corelib4Init5Logic3and00!sA82or!s@:5False00C!sx8not!s?87and_ind!sC86or_indK!tr<1K!tr;1!sw89!tr$!sz<2or02C99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only4Spec6MI_Inv4one5!s~q!s>$4aptr!u_88eq_ind_rI35stdpp4gma!s'%00C!s:&9decidable;prod_eq_dec!xK,7Numbers7BinNums1N00C4!sb%7n!sB%1N6!s]DZ!s]6Z!s]&!tZ+countable>!tZ$!s5+!sG5;N!sD@Z!sD,I!w9vmeta!va,4base6insert!s:'8fin_maps:map_!sB1!wH$Bgmap_partial_alter!y3v7s_metas!}F9iff!~>9eq!~>49Datatypes6option!uv3lookup!uZ0;!uZ$!s?%K!suC!}&tKit;aptr!{94!tO$6Specif7sumbool00!toD1!wfv5!y`$!#5N8!}t%!wg84True!u%4!sB/1C:!t{m:MI_WCreate6CREATE7m!yn$0!{U4@!x\%!{X&_eq!y#09!y#$fma!y>1:!s=$empty!sU6o!sU9merge!t+7old!zD6finmapC56Stdlib6ZArith6BinInt1Z2leK!#4k>1!sD@2!sD=8positive!si?!sK,3!~cwm_avail!t%yfreed!#33;4!|k%!#<>vtbitK!tFA1!x^>t!wUG2!sg<6moduloC!tO;3snd!#>+vUNIT!s~v8c_secret!#5;vs_ctx!t#v;c_init_done!w2wopt!#='v@c!|C$_meta_hea!y>w<c!~R%!t3$!t-vB!t-/!#BK$!t4vG!t40are!t9}Bc!t3&!sK$shift!xiy!uA,!xiz!t20t!#8FxB!w_4s!#4Cxactive!#3Bxunmap_seq!t,v9c_bounce!v6w5c_seq!#LGu8brkstate!#=Hr!u,'brk!t#v>c_mmap!~z%er!#=J;3pow!zewm_maplen!t&qI_Inv7x_fresh!t%v6x_orph!#@P<fst!tEype!#LF92ex00!{>v6reg!#Qi$!~Hvs_!t+%s!u/v5rkind!u-x6r_kindK!u'|3!}>=mu!#:3v;round_up_pg!#4mvr_len!uK=ad!#Lu=pro!x5y7s_slotsK!tIA1!~$v5host!#:~v:m_last_idx!u,v2MR!#5,vsstar!#Dbv:get_strid!#A>wm_sizeclas!x9xsize_!t+v!z@%know!}I>sub!sC<4la!#TPr!#=H$byte_of!td=div!#^vBne!#aJ;sym!#=I;4and!uh-N!tG+Nat1N3eq!v,=3le!sC>!s`Atb!#pX8eq01C4!s]&4Bool!s'$=andb_true_iff!t}<6eqb_eq!#Yx<leb_le!sF=!sfDtb_lt!u1:x!#\'=7div_pos!uR+9micromega;ZifyClasses7rew!uX1!zA3of_N!skB5mkrel!#v58iff!x}$!t-24Znat3N2Z7inj!tO7!sG+9is_nonneg!tT69SatDivModCZ_mod!sP&!sWJdiv!sW1!#:?<list01I!sw5:ZM!v1,!u0$!}Y$!#nZ=!sr%0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eK!#lM4!u@-uni!t\?4ki!#{B$!t|D4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE2K!urA1!vY<8B!u#&C!yJ@CZ!sT$Checker_sound!sXA=!sX0C!y><4find!v#I5!#3L@mod!x1F7!t:I!#4`=add_0_r!#9n&7tactics<f_equal_help!}XB2K!vZ@!}X02!u#D5Psatz06!sOK4!yg>3Pol!#qXA3!t6K!zT=3nat!sEC1!vBN!sR7!#46+3!sD@!}_F4!sIE5!sIE3!#ppA2!#=U;8eqb_refl!zS<=mod_pos_b!}P$!sM@neg!sM25!t}$8PreOmega1Z;div_0_r_ext!sL>mod!sL+!#D+h3Lib9LiaTuning9zify_done!#8&;:comparison!$#^=!sL/!}2O!{QL5!sOK7!}2C2!sGC!tbL!sO7!#5d25!sJF3!#7c'!#A&'div:!#@W$mult!z,<8mul_comm!sh;div!sh$!uID3Op206!t7<2gt!$''~TE5nslo!#QHo7MI_Geom9!#QE$_g!#QHv2IB!u&w8hosts_ok!$7wvghdr!#Z}w8s_groupsK!u+{1I!#Rbt8!u&$_ok!$+$w7g_align!w5v6s_tic!#nbv:s_next_ri!#;0<>pow_po!#NR'!sN;:pow!#Ml'!#5aC!#>jE7!#Ar=N02!#5`7?!#6J$plus_full!#Z}vgbase!~kw;!~k%!t-t!z`'un!#]0@;lt_ge_cases!#8S~TE=C_!t[&_out!#VkA;!#WX%_rev!sQB9not_m!#sG$!sOAand!sO'!#Wk58!t=%fl!u}~!u}1hdr".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Lemma res_excl a o : a mod 16 = 0 -> 12 <= o mod 16 -> ~ (a <= o < a + 12).
Proof.
  intros Ha Ho [H1 H2]. pose proof (Z.div_mod a 16 ltac:(lia)) as Da. pose proof (Z.div_mod o 16 ltac:(lia)) as Do.
  pose proof (Z.mod_pos_bound o 16 ltac:(lia)) as Bo. rewrite Ha in Da.
  set (qa := a / 16) in *. set (qo := o / 16) in *. set (r := o mod 16) in *. clearbody qa qo r. lia.
Qed.

Lemma one5_iff_create (A B E : Prop) (C D : Prop) : one5 A B False False E -> ~ C -> ~ D -> one5 A B C D E.
Proof. ltac2:(KReplay.run1z (kr_t_MI_WCreate ()) [] "#%O[p%1p%2p%3p%4p'2p-0!s%/g0000S1!s-$KS11f4Q11f3Q11g000eS12Q11Q12f2O!s$&Q!sS$1BS13Q10f4f3O2O1S14Q10Q!s:&Q12!s;%5!s;$5!sA-!so$1!s7,3!sR+6!s;$6!sA-!sR2Q12!sS+7!s</!sN%S18Q18!tu'!s$/Q13f!so$!s,$g001[S19Q11f7Q11f6!uY%!u_&5!s\'S1:!tZ,7f6!t2%;!s:-!t\+<!s;$<!sU/5!s@%=!s:,6!sU+>!s;$>!sA-!sU'?!s:$!uS1!sA&@Q1@!uQ70!u>0!x-&!u<,!sG$!u'/f4!wG17!x/%!s7$!t|/!sN36!sN-!tu%!x`/!tt%!x#+!s4$!t|5O2Q!vs/8f7!uR%A!s:-!vD+B!s;$B!sU/!wJ&C!s:$!w;/!uW%!vV1!sS&DQ1D!tV79!s|&9f8!sO%E!t8,9!tS+F!s;$F!sA-!u&'G!tm-!s+%A!tS6!sS&HQ1H!tQ5!x%$!zF$8!x-+5!sY$!sG,!td/!uI%!s7/5!s7+!t]%C!sC,8!sC-!th%?!sC,6!tg%!s4&!tB%!wv:!tO-:!v5+I!s;$I!sA-!vd'J!s:$!vU/!sg%!v51!sS&KQ1K!t@5!w`';!t=+L!s]$L!t=,;f9!s@%M!tW-!t]0!sF&N!tK6!sA&OQ1O!tI3!wX$;Q11f:!w]+7!sW$!sG,!tO&:!sl%P!s:/8!wf1;!w+'0Q!tw&J!tq/!sC,!tt%!{l/!ts%!s4&!tP%!wf:!v4-<!vO+Q!s;-!tx'R!s:$!vi/!u2%!v;1!sS&SQ1S!t83!w^'=!t5+T!t5,=f;!s:%U!s:$Q!s+-!tU&!sF&V!tC6!sA&WQ1W!tA1!wV$=Q11f<!w[+9!sU$!sG,!tM&<!sj%X!s:/:!wV1=!vt'0Q!tu&R!to/!sC,!tr%N!sC,:!tq%!s4&!tP%!wV:!v2->!tc'Y!s:$T!s+-!tu%!u|1!sS&ZQ1Z!sy1!w?'?f=!sI%[!t2-!wS+\!s;$\!tM/!sU&]!t;6!sA&^Q1^!t9/!w7$?Q11f>!w<+;!sS$!sG,!tZ&>!sh%_!s:/<!w71?!vU'0Q!u&&Y!tm/!sC,!tp%V!sC,<!to%!s4&!tP%!w7:!v'-?!v'+`!s;$!s+%_!uu6!u3&aQ1a!sr/!w0'@!so+b!sW$b!t2,@f?!s@%c!s}6!sA&dQ1d!vQ01fAQ11f@!vw+=!sQ$!sG,!t%$Af@!sf%e!s:/>!vr1A!v8'!s7,?!s71@!sY3@!sY-!u+%]!sC,>!se'!s4$!tf%!w0:!u|-A!v?&!s8$e!v$6!u@&fQ1fO!v}4B!v}+g!sy,BfA!s:%h!su6!sA&iQ1i!vT-1fCQ11fB!vz+?!sO$!vu2CfB!sd%j!s:/@!vB1C!vd3C!tB%!tn/!sY2B!sY-!u&%c!sC,@!se'!s4$!tf%!vu:!uz%j!ul6!u-&kQ1k!va3DfC!sC%l!s^6!sA&mQ1m!vJ-EQ11fD!vO+A!sM$!vJ2EfD!u[1E!tS%!s7/!v62E!t=%!s7,D!sY3D!sY-!t}%h!sC,B!se'!s4$!tc%!vG:!ua7!t}$S1nQ1n!v?+!sH1E!sH%oQ1o!v%+GQ11fF!v-+C!sK$!v%2GfF!u=1G!v:3G!up3G!t;%!s7,F!sY3F!sY3F!tn'p!v=-!vT&E!v7-!tq%!v7:!ug1!u,$S1qQ1q!yH-Q12fG!s@%rQ1r!v#&IQ11fH!v++E!sI$!v#2IfH!s^%s!s:/!v;2I!uq3I!t<%!s7,H!sY3H!sY3H!to't!s:$p!vD/G!v&-!tt%!v&:r!ue,!u,$g0028S1ufKQ11fJ!#OR/I!s[%S1v!v,&!sJ+!v2%G!sH'!v,/KfJ!tt%w!s:/!vA&x!s:/!uw2K!st$1S1y!s:,J!s_%!s7/!s\2J!s\'z!s:$t!vM/I!v3-!tz%!v38fKfLfLfDg002TS1{fNfMf1f0O4O1i203H13pB0120i212H2!s2$1fLfLQ12pB1000!s+%f0f1O1!s=-fN!}9$Q1{fPQ12!sz'!ss%S1|!sp&N!#Th$!sq/S1}f0f3O1!sA/!sk%!su$R!su+S1~!sx+20!sx&P!sx621f0f5!sx2RfQ!sw%TfR!tm22!u_'RfQ!sr43f0f7O1!s@-fS!tk+U!tk,2!sv+!ss&S!th75fTQ12fCQ1{fV!vG4i222H6!s2$2!sO$!w=3UfUfBQ1{fWfV!sa332H7!s2$3fU!tg$!s`/!sr%fAQ1{!s1&0!u+%6!u|,7i242H8!s5$4!sL%!u648Q12fWf@!sn%fX!us'9!tV,52H9!s2$5S2:!sU$!sl4;!sb%!sl'Y!sl'<!sl,63H1!vh%6S2=!sV$!sm4>!sf$1fZQ11fYQ11fWQ11fVfX!~&$2?O2S2@O2S2!#Mg,ZfYO2S2BO1S2!#S',ZfWO2S2DO1S2!#RG,ZfVO2S2FO1S2G!s=/XO2S2HO1S2!#P{,Y!sk%JO1S2K!s=/!sk$LO1S2M!s=/!sk$NO1S2O!s=,W!sT%PO1S2!#MM,W!sT%RO1S2S!s:&!u`$S2TO1S2UO2S2!s`$!tR$!s?$!u`$ZO2S2[O2S2\O2S2]O2S2^g002oS2_fZQ2@f>O3Q1{Q2CQ2]Q2BQ19f[fZQ12f[f[f?f0!|Z$f9f1!|c29!#_4$!s803O1f^!s7,A!~:&f@f4!s/%;!}R4;f6O1fb!s7/7O1fc!s7,7f8!sc%7f9!s/%4f:!s/$g003IS2`!t$$O2S2apB2121i271H!s1$7!s+$6!s+$5!s+$4i282H4!s2$8i292H3!s2$9!s+$!s2%2!sm%!sh%i2:3H1!s9%:i2;3H14!z[$;!zn%f0O5!s0$:Q2Ce!vj$EQ2\Q2D!vj%X!vj%YfW!vj'>!s/'=!vs&f8!vj48!vj$_!s7/4O1f`!s7,2!vi'!uv%6O2S2b!ue/S2c!uh%!ub%!u\%S2di2<2H0!s5$<!uL%!uE;E!uE%GQ2[Q2F!uE%W!uE%XfV!uE3Q2di2=2H!vV%=!t%AG!t%%IQ2ZQ2H!t%%Y!t%%Zf9!vH`!#8N&f9f5O1fa!s@/7!yW'7!vZ/8O2S2e!vK-6!s2-5!vc5i2>2H!s>%>!u]AI!u]%KQ2YQ2JQ19fZ!y#%ZfYf?!uK'!|Y:!s824!|k1[!|b'B!s/'A!uo'<f6!sd2<!|c3<f8O1fd!ve/!|k&8!|k&f4f;!vC/<O2S2f!ue$!|$&!vI-!vC6S2g!s/$!yz%!|g6!vXAK!vX%MQ2XQ2L!vX%!z:$ZfX!vXbZ!vX3Q!ty&=!tyYM!ty%OQ2WQ2N!ty%!{2$ZfZ!tyb=!ty'1!xJ'C!s/'B!xS&f=!{3'!s\-!xK20!xB'>f:O1ff!s@/<!s@%;!s/,=!s/%6f>!v<&!xn$?O2S2h!v44!|?H!vp->!w&YO!w&%QQ2VQ2PQ19fX!x}%XfXfW!w&'!s/+!w<+>!w<&!w3<!#6P,!#3632!|V'!ux%7O2S2i!uf-5S2j!uc:!ya%!#6^AQ!uK%SQ2UQ2R!uK%!yO$XfZ!uB,:!uK`0!y=':!#<W20!#<F&4!s/&!u]&9O2S2k!uN-!xKG>S2l!uiGSeQ2TQ19fW!u`%WfZfV!u`3Q!sr&!#9:AUeO4!s$5!u%-!t{/!z05>!s2-8!s2-9!s2-!zT%1i2?3H1!#Ew$?Q1vQ!#PX%!wA$!u1$J!#EM$mQ10Q11fL!#PV'!#Sb$!sF%!#PQ0LfKO2O1S2n!s:/!#ON$2o!s:/!#P+1L!#Q2%2!#Rz$!#PW$!#Q&$!#QD$!#TQ/J!#P,,!tV%!#P,:MfMfEQ1{fOfN!#K$0!uo%fMfM!yU+!y[&NQ!#OG%7Q1}fOQ!#LO&QQ!#M4+q!sm09!sL$!sn2S2rfPfO!#LO$RfP!tM68fP!s`$!tM0PQ!#LH$~!sQ0>Q!#Om8!sS&{!#NG$!tl&s!#Lt+t!sd%!sO$!to4u!#>}'!sx,TfT!sw%VfU!#Pg2v!ss&T!t<$!sr1wf0f9O1!s@-!{\$7!u4'8Q2:Q2;Q2=Q!#LX$2AQ2^g003hS2xfZQ2@Q2_fYQ2?f=O3!#I9A1O1f\!~V/A!|}%@!#3D3!#Hv&!s8/5!#B<0?!#IJ&>!#:9&<!w/4<f6!#?T27!#:/0!#IJ<Q!#I;%!#8^'!~+2!#964!#45-!s\/?!s2'!#HzU!vSr\!#=K&!#Lw'?!s8'=!#C23=!vK3!#=e$e!s7,!#C2>f!v\MS2y!s/$<!ve_!#JB?!ver[!ve3Q!u8&=!u8_!#KQ?!u8r!#R^&f1!#=,&!#I''@!s8'>!#3m3>!xo30!x]&f?f:O1fg!s@/!#CD%!#CV>h!vA4!y-%6!s2-!||;!v}%!#>?4!w7N!#M'?!#S+';!s/':!#ObLQ!#RQ%!{M2z!s/$!#@$A!#K7?V!td3Q!s{&!#@1A!#J9?6!ua_!#REPe!v5-!xTG4!uMA!#H\Q<!s/';!#F7LQ!#H%%!tj5!#H%m7!tp_!#H%Pk!wHSS2{!u_G!#Gw?!uV'Q!sr&!#Gwh!t{%4!u/4>!u5-!s2%!#3#4?!t:$1Q2mQ1u!v}$!tw$KO2S2|!#Gc%M!#Gh'JQ11fIfK!#Gc4MfL!#G&$}!s:/!#G>%~!s:/I!#Gc0M!#HD%30Q10Q!#Gi$!#H<$!#HV%z!sR,J!sR%!#Gq'K!#Gc:Q12fNfNfFQ1{fPfO!#F=51fNfN!y8+!y>&OQ12fEQ!#GH17Q2rfPQ!#GV&Q21fQfP!#G~$SfQ!#GB7QfP!t'3QQ12!#Gw$SQ!#Fm'31!#GP0!sL$!s`2S32fRQ!#G4%2Q2ufSfSf@Q1{fUfT!tM63fS!t2$!sk/!s}%f?Q!#m}+!s+$4Q28!|-+!|@/!#@a$!#Fw$!#;#$!#mT,Q12fY!#o%&fZ!tR65!sI$!uz30f=O1!s=-!sg$1f\Q11f[!#mQ'Xf!$6&'S33!xn,\f[O2S34O1S3!$KE,\fYO2S36O1S37!s=/XO2S38O1S39!s=/ZO2S3:O1S3!$Gi,[!sk%<O1S3!$GX,[!sk%>O1S3!$BI,[!sk%@O1S3A!zk$!#mL,Y!sC%BO1S3C!s:&!uI$S3DO1S3EO2S3FO2S3GO2S3HO2S3IO2S3JO2S3KO2S3LO2S3MO2Q2`Q33f>O2Q1{Q35Q3MQ34Q19f]f\Q12f]f]f@f1!#]<0@!#:L30fC!#40$A!#AJ30fE!sA%B!#642B!#G130fH!sR%C!yG6J!sA%D!#A92:!#c>0MO!#4@$3S3N!#4C,!#JZ-!#4[-!#UZ;!s+$!#6%$!#6925Q35e!vO$7Q3LQ36!vO%Z!vO%[!vO|_!#]60!xG$O!uB%S3P!uE_7!uE%9Q3KQ38!uE%Y!uE%Z!uE|^!uE'!u;'!u8_9!u8%;Q3JQ3:!u8%[!u8%\!u8|;!#>P+!#Ba%2!#_B0J!zK&!#NX-8S3Q!u`_;!u`%=Q3IQ3<Q19f\!z9%\f[!#@g'!u4/B!ti%=!#@p30fD!sA%>!#E%2^f!#ss/GO2S3R!te$3S3S!tn'!|e+!#>f-!u-<=!u-%?Q3HQ3>!u-%!yz$\fZ!u-k]!u-'!t|'!tyY?!ty%AQ3GQ3@!ty%!yc$\f\!tyk:!#IF+!y[&2!#tT0I!yR63S3T!uIYA!#K`&3F!#K`4Y!#Do&!s/'!tQ&CO2S3U!t#$<!t,@!#J@%3CQ3EQ3B!t,%!vP$Zf\!t,,6!s/'5!}6'!t6%D!ua&6S3V!t<%S3W!uFACeQ3DQ19fY!t6%Yf\fX!t63Q!su&=S3X!suAE!#G1<:!w'-!#h64!#hB:!#G7:!#g{&2|!#G7$f!$S\$1fN!#G1'!$9F$fL!#G+4NfM!#F\0N!#F0&!s7,J!s73L!s7'!#G%%~!s+$!#Gn$!$:+/L!#F{,!tM%!#F{;OfOfGQ1{fQ!#f:7?S3YfO!#f=3S3Z!#f@$F!#f@27S3[Q2!$68$fEQ!#F419S3\Q!#E{$!$6}$8S3]Q23!#f`$CQ!#fR+!s+$>S3^Q2u!#G,$BQ!$6l12S3_Q25fTQ!#f1%3S3`Q2w!}m%f@!#F?3S3a!#FBA12fXfAQ!$4B+!s+$5Q2>!#FW%!$4>+!{y%B!#FW%[!#FW:Z!vX2!#FW%!s=,!#FW%]!#F\'!$5/$f[!#FW+!$N7,]f\O2S3cO1S3d!s=/ZO2S3eO1S3f!s=/YO2S3gO1S3!$HB,]!#GD$iO1S3j!yf$;!s+$7!s+$5!yl$!$5|/!sU$kO1S3l!#F8'!s:$mO1S3nO2S3oO2S3pO2S3qO2S3rO2S3sO2S3tO2S3uO2S3v!#E|%b!#E|'dQ3vQ3cQ19f^f]Q12f^f^!#=z%!#Y#,!#=z^!#iB,!#E|^h!wv,!#EcG?!#35,?!#3;,!s2%!#4k;d!#6{$fQ3uQ3e!v6%[!v6%\!v6|`!#CD7!u8Zf!u8%hQ3tQ3g!u8%Z!u8%[!u8{Q!#GY%!u%Zh!u%%jQ3sQ3i!u%%\!u%%]!u%}Q!u%_j!#GJ'r!#GJ4!#@e^!#Kj/!#B`g;!#Mv'q!#Mv4!tyiQ!#FGZ!#MC%5Q3p!#S34!tjk!#CmY!#QN$2CQ3o!#xi4Z!#AV&!s/'Q!#CcH!#v9$3lQ3nQ3k!s{%!ug$[f]!sr-!#C8AleQ3m!#DH$!sc$Zf]!#EF+!#B~Bn!#B~~!#B~-!#c7%fLQ3YQ3ZQ3[Q21Q3\Q32Q3]Q23Q3^Q2uQ3_Q25Q!#>x$3aQ!$L\$Vf?!#=p%W!#=p:V!xR+!xX&!sS$?Q!$M,+!s+$6Q2;!#=z%!#]I$Q11fVQ11fUfWO2S3wO2S3xO2S3y!#DP$!#[h$!$JS0UO2S3zO1S3{!sC$!$K/,XfVO2S3|O1S3!#e&,X!sZ%~O1S40!s=/WO2S41O1S4!#Ef,V!sT$43O1S4!$}o,V!sT%5O1S46!s:&!u,%47O1S48O2S49O2S4:O2S4;O2S4<O2S4=O2S4>O2S4?O2S4@O2Q2xfYQ3yQ2xfXQ3xQ2xfVQ3wQ2xfUfWf:O3!s$%!#LL%4@!#LL4!}I$f[!},,<!#733<!}Q4<f4O1f]!}b/!#xW%=f!$%62!#}j:!#qZ/!#7y%!#}b'?!sm4?f6!#xE2I!sR%@f8!#xE2K!t['!#~P%=!#xq&!#xW48!#xW1>!{[7!$7dC:!|K-!|W5!st%8!t$:!#s_BMQ4?!#w'4!w~r!$#4';!#7I3;f2!wu:!su%!#A,,0fG!s@%!#Te'9!#[B&6!#r[1!vzHS4A!s/$<!ve_!#ym$3{Q4>Q3z!ve%V!ve%W!vesZ!ve<Q!uA&=!uA^3{!y$%KQ4=!#~k4!uAr:!#}s&!sA+:!t/$!#xB/!#=8%;f3!#xB2F!s@%8!v/'8!y$'6!#|v1!|sM!xnZ!$$Z$3}Q4<Q3|!#Xd$!|U$YfXf8!{U4!$#T:!$-u/@!x]'!$40%:!sm4:!|D$!vK94!vK:!|DE>!ua'!|DAB!s/$!|D%!#4C:!y{<}!vN$40Q4;Q3~!vN%!|>$YfW!vNbY!vN<Q!u&&=!u&X40!u&%2Q4:Q41!u&%!|#$YfY!u&b9!{n49f!#L-1!#Kt':!sl$!#:x8!{nC!xIH!v<Y2!v<%4Q49Q43Q19fW!x@%W!$iv$!t_%!$%_4!u=+7!{3$!#3+6!$_0$!v&74!#>6&!$OL%!uJA!$-FF44!u>%6Q48Q45!u>%!xT$WfY!u5,6!ww46f1!xK:7f!$e<1!#KV'4!#lS'b!u5AS4C!u2G6eQ47Q19fV!u%%VfYfU!u%<Q!s{&!$,z@48!$NsZ!#IWB0O!$pL$?!s0+!s:/C!s0&!tf%6!t`+!sd%5!s6+!sL%4!#Kq+!s+$3!s6+!$fy$2!s6+!$v2$>!s6+!#cV%!s6+>!s+$9!s6+!$pq$7!s6+!$p=$1f2!s6&=!s+$<!sL%g004BS4Df4f3!w1%f2O5!%KO0Q4Df7f6f4f3f5O5!wR%!s+/ei2@1D!sw$@i2A1C!s1$Ai2B1E!s1$Bi2C1B!s1$Ci2D1A!s1$Do").
Qed.

Section CREATE.
Variables (X X' : extras) (st st' : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr).
Variables (m p : aptr) (ai : Z) (mr' : meta).
Hypothesis INV : INVL X st L BL LS.
Hypothesis IDLE : In m (x_idle X).

Let sc' := m_sizeclass mr'.
Let last' := m_last_idx mr'.
Let cnt := last' + 1.
Let stride' := get_stride mr'.
Hypothesis R_prev : m_prev mr' = None.
Hypothesis R_next : m_next mr' = None.
Hypothesis R_mem : m_mem mr' = Some p.
Hypothesis R_freeable : m_freeable mr' = 1.
Hypothesis R_maplen : 0 <= m_maplen mr'.
Hypothesis R_li : 0 <= last' <= 31.
Hypothesis R_ai : 0 <= ai <= last'.
Hypothesis R_full0 : sc' = 0 -> ai = last'.
Hypothesis R_sc : (0 <= sc' < 48 /\ m_maplen mr' <= 256) \/ (sc' = 63 /\ last' = 0 /\ m_maplen mr' <> 0).
Hypothesis R_masks : 0 <= m_avail mr' /\ 0 <= m_freed mr'
  /\ (forall i, 0 <= i -> tbit (m_avail mr') i = true -> i <= ai)
  /\ (forall i, 0 <= i -> tbit (m_freed mr') i = true -> i <= last')
  /\ (forall i, 0 <= i -> tbit (m_avail mr') i = true -> tbit (m_freed mr') i = true -> False)
  /\ (forall i, ai < i <= last' -> tbit (m_freed mr') i = true).
Hypothesis R_stride : sc' < 48 ->
  (stride' <= UNIT * size_class sc' \/ 28 <= sc') /\ (last' = 0 -> m_maplen mr' <> 0 /\ 27 <= sc') /\ stride' * cnt < 2^20.
Hypothesis R_stride16 : 16 <= stride' /\ stride' mod 16 = 0.
Hypothesis R_align : 0 <= snd p /\ snd p mod UNIT = 0.

Hypothesis X_fresh : x_fresh X' = Some m \/ (sc' = 63 /\ x_fresh X' = x_fresh X).
Hypothesis X_fresh_old : x_fresh X = None.
Hypothesis X_idle : forall x, In x (x_idle X') -> In x (x_idle X) /\ x <> m.
Hypothesis X_zomb : x_zomb X' = x_zomb X.
Hypothesis X_nozomb : x_zomb X = [].
Hypothesis X_part : forall i, 0 <= i <= last' ->
  one5 (tbit (m_avail mr') i = true) (tbit (m_freed mr') i = true) False False (x_pend X' = Some (fst p, snd p + UNIT + stride' * i)).
Hypothesis X_pend' : forall s, x_pend X' = Some s -> exists i, 0 <= i <= last' /\ s = (fst p, snd p + UNIT + stride' * i).

Hypothesis NOPART : ai < last' -> LS (LActive sc') = [].

Hypothesis SITE :
  (m_maplen mr' <> 0 /\ snd p = 0 /\ x_orph X = Some (fst p) /\ x_orph X' = None /\ x_pend X = None
     /\ exists r, s_regions st !! (fst p) = Some r /\ r_kind r = RKGroup /\ m_maplen mr' * 4096 = round_up_pg (r_len r)
        /\ snd p + UNIT + stride' * cnt <= m_maplen mr' * 4096)
  \/ (m_maplen mr' = 0 /\ x_pend X = Some p /\ x_pend X' = None /\ x_orph X' = x_orph X /\ x_orph X = None
     /\ exists pm ip bpm, s_slots st !! p = Some (pm, ip) /\ hosts st bpm pm /\ fst bpm = fst p /\ 0 <= ip <= m_last_idx (MR st pm)
        /\ p = (fst bpm, sstart (MR st pm) ip)
        /\ snd p + UNIT + stride' * cnt <= sstart (MR st pm) ip + get_stride (MR st pm)
        /\ sc' < m_sizeclass (MR st pm) < 48 /\ get_stride (MR st pm) = UNIT * size_class (m_sizeclass (MR st pm))
        /\ (exists v3, known st (fst p, snd p - 3) v3 /\ Z.land v3 31 = ip /\ 0 <= v3 < 256)
        /\ known st (fst p, snd p - 2) (byte_of ((snd p - snd bpm - UNIT) / UNIT) 0)
        /\ known st (fst p, snd p - 1) (byte_of ((snd p - snd bpm - UNIT) / UNIT) 1)
        /\ 0 <= (snd p - snd bpm - UNIT) / UNIT < 2^16).

Hypothesis SH_hdr0 : forall i, 0 <= i <= cnt -> known st (fst p, snd p + UNIT + stride' * i - IB) 0.
Hypothesis SH_ghdr : forall o v tk, snd p <= o < snd p + 12 -> r_cells (get_shadow st (fst p)) !! o = Some (v, tk) -> (tk < s_tick st)%N.

Hypothesis E_metas : s_metas st' = <[m := mr']> (s_metas st).
Hypothesis E_groups : s_groups st' = <[p := mkGhdr (Some m) ai]> (s_groups st).
Hypothesis E_slots : forall s, s_slots st' !! s =
  if (fst s =? fst p)%N && (0 <=? snd s - snd p - UNIT) && ((snd s - snd p - UNIT) mod stride' =? 0) && ((snd s - snd p - UNIT) / stride' <? cnt)
  then Some (m, (snd s - snd p - UNIT) / stride') else s_slots st !! s.
Hypothesis E_shadow : s_shadow st' = s_shadow (hdr_havoc p st).
Hypotheses (E_regions : s_regions st' = s_regions st) (E_areas : s_areas st' = s_areas st) (E_next_rid : s_next_rid st' = s_next_rid st)
           (E_tick : s_tick st' = s_tick st) (E_secret : s_secret st' = s_secret st) (E_reserved : s_reserved st' = s_reserved st).
Hypothesis E_ctx :
  c_secret (s_ctx st') = c_secret (s_ctx st) /\ c_init_done (s_ctx st') = c_init_done (s_ctx st)
  /\ c_free_meta_head (s_ctx st') = c_free_meta_head (s_ctx st) /\ c_avail_meta (s_ctx st') = c_avail_meta (s_ctx st)
  /\ c_avail_meta_count (s_ctx st') = c_avail_meta_count (s_ctx st) /\ c_avail_meta_area_count (s_ctx st') = c_avail_meta_area_count (s_ctx st)
  /\ c_meta_alloc_shift (s_ctx st') = c_meta_alloc_shift (s_ctx st) /\ c_meta_area_head (s_ctx st') = c_meta_area_head (s_ctx st)
  /\ c_meta_area_tail (s_ctx st') = c_meta_area_tail (s_ctx st) /\ c_avail_meta_areas (s_ctx st') = c_avail_meta_areas (s_ctx st)
  /\ c_active (s_ctx st') = c_active (s_ctx st) /\ c_unmap_seq (s_ctx st') = c_unmap_seq (s_ctx st)
  /\ c_bounces (s_ctx st') = c_bounces (s_ctx st) /\ c_seq (s_ctx st') = c_seq (s_ctx st) /\ c_brk (s_ctx st') = c_brk (s_ctx st).
Hypothesis E_mc : 0 <= c_mmap_counter (s_ctx st') < 2^32.
Hypothesis E_usage : forall sc0, 0 <= sc0 < 48 -> usage st' sc0 = usage st sc0 + (if sc0 =? sc' then cnt else 0).
Hypothesis E_usage_keys : forall sc0 v, c_usage (s_ctx st') !! sc0 = Some v -> 0 <= sc0 < 48.

Let IR := proj1 INV. Let IA := proj1 (proj2 INV). Let IM := proj1 (proj2 (proj2 INV)). Let IL := proj1 (proj2 (proj2 (proj2 INV))).
Let IG := proj1 (proj2 (proj2 (proj2 (proj2 INV)))). Let IS := proj1 (proj2 (proj2 (proj2 (proj2 (proj2 INV))))).
Let ISH := proj2 (proj2 (proj2 (proj2 (proj2 (proj2 INV))))).

Ltac slim := try clear SITE; try clear E_ctx; try clear E_slots; try clear X_part; try clear X_pend'; try clear R_masks; try clear R_stride; try clear R_sc;
             try clear E_usage; try clear E_usage_keys; try clear SH_hdr0; try clear SH_ghdr; try clear X_idle; try clear NOPART.
Local Tactic Notation "lia" := slim; Lia.lia.
Local Tactic Notation "nia" := slim; Lia.nia.

Lemma m_meta0 : s_metas st !! m = Some meta0. Proof. exact (proj1 (im_idle _ _ _ IM m IDLE)). Qed.
Lemma m_unlisted h : ~ In m (LS h). Proof. intros H. apply (proj2 (im_idle _ _ _ IM m IDLE)). exists h. exact H. Qed.
Lemma MRm : MR st m = meta0. Proof. unfold MR, get_meta_rec. rewrite m_meta0. reflexivity. Qed.
Lemma m_not_live : ~ live_group st m. Proof. exact (idle_not_live _ _ _ _ _ INV m IDLE). Qed.

Lemma C_MR x : MR st' x = if aptr_eqb x m then mr' else MR st x.
Proof. unfold MR, get_meta_rec. rewrite E_metas. destruct (aptr_eqb_spec x m) as [->|NE]; [rewrite lookup_insert_eq| rewrite lookup_insert_ne by congruence]; reflexivity. Qed.
Lemma C_MR_other x : x <> m -> MR st' x = MR st x. Proof. intros NE. rewrite C_MR, aptr_eqb_neq by exact NE. reflexivity. Qed.
Lemma C_MR_m : MR st' m = mr'. Proof. rewrite C_MR, aptr_eqb_refl. reflexivity. Qed.
Lemma C_keys x : s_metas st' !! x <> None <-> s_metas st !! x <> None.
Proof. ltac2:(KReplay.run1z (kr_t_MI_WCreate ()) [] "#$WYp%1p%2p%3p%4p'2g005ZS10g0072S11g007PS12Q!s9%dg008BS13g008`S14g0099S15g009WS16O4S17g00:0Q13Q!sF$:QS18Q15Q16g00:oS19O6S1:g00;MS1;O4S1<g00<gQ10Q1;Q!s4$=;!s40WS1=!s7$7Q1:Q1;O4O4p,1mp,3mr'g00>7S1>p,2stO1O7S1?!s_%?RS1@g001BS1Ag00?kS1Bg00@ES1CQ1;O1g00@gS1D!t=/A;S1E!t=1S1Ff1f0O6g00ATS1G!sc$O3O1Q1AQ1BQ!su&Q!sp-Q1Ff1Q!te,6Q!s]-O2i201gpB0120g00B6S1Hf0p,1mO2g00CUS1I!t#$0!s<&3S1J!t;$JO1O2Q!sD+1!sD'K!sD$KO1Q1@!tdA2Q1?!t]1!sVD!u<;f0!tU&2!tU'LQ11Q1!u&$!sk$!tZB0!tZR0!vp?11x!vp$1!tR$!xP+D5S1MQ1;!yE%O2S1N!t,,!tn2f0!s{/S1O!t]@!u\%!t_,S1P!tb321o!tb$2!tb-Q!t]$g00DWO2S1Q!t\<Q1N!sv,S1RO1S1SQ1OO2!sz%g002TS1TQ1S!s_3Q!s_/UO1S1VpB1000Q1VQ1S!s2'SQ1Ug00F0S1W!sc0!s1'CQ1;p-0f0g00FLg000eS1Xn101122000210!s#$i231e!td$3S1Yg00FhS1Z!tS'f0O6Q1Xg003IS1[Q1Xf0O2S1\i242H1pB2124i252H0!sj$5Q1Vei261H!s5$6!u'$RQ!tr/NQ1YQ!t04Q1\!ss%!sm'S!tc%6O4Q1Pg00GDO6!x48?!~<$Hj!s@$2!~^+O3S1]g00IL!s90^Q!#3&,O3S1_g00Ic!s90`Q!#4e,O3S1ag00J;!s90bg00JR!s90cg00Jj!s90dQ1Hg00KA!s<$H!s<&e!u8$!z<'!#5g+O?O6f3f0O6!wV%f0!|d&LO!|$/!|i33!{01f!zT0!{nAf4!}M=!zh+1[S1gg00KZS1hg00L6S1ip,5last!}L$jQ1h!s6'g00LTS1kg00M2S1lQ!s%'g00MWS1mO1O1S1n!s,%oO1S1pO2S1q!|R6f!~11rQ1rO2Q1jQ1qQ1gQ1hQ1ip,2aiO2S1s!tS$2a!th0t!#4vC5!uw;S1uQ1uO2Q1sQ1t!t>+g00N<S1v!wx&1O2S1wg0000S1x!sI+OWS1y!sI/zQ1xQ15!sG%!|Q%{Q1Bg00Q2S1|g00QRS1}Q!t#,f1O2g00RjS1~O3S20Q1hf2!ue&!~d%!s+%i271ipB1127S21!t6'{!uj$|Q1}Q!tX,f1O2Q!su%2!su&!vJ'!sx/!ss'3!ss,20!sv82!sv&Q1X!sg2!sm-4!sj$xg00SJS25!u9$f0O!tP$0!tP,O2Q22!s`16O2S27O2S28O2S29O2S2:!xAD7!xA<2;Q2;O2Q1wQ2:!xA'kg00SfS2<Q!s%+!zd%!za$2=O1S2>p,7stride'O2S2?!tL$5g00TKS2@!sC,Q2>O2Q1iO3S2A!twD9!tw=BQ2BO2Q2?Q2A!z:/TkS2CQ13Q15p,1pO3S2DO2S2E!t`%Q2@Q2Dg00UHS2F!tY+G!tYD;!tY=HQ2HO2Q2EQ2G!tY$!uq&V`S2Ig00X<S2Jp,3st'O1O1Q2IQ2J!sr'1O3S2K!y^$!s]&YUS2LQ!sX1L!sX3M!sX%g00[4S2Ng00\LS2O!s]2O!s]3P!t7&!sX$^0S2Q!sX2Q!sX3R!ti/_PS2S!sX2S!sX3T!sX/a6S2U!sX2U!sX3V!sX/baS2W!sX2W!sX3X!u>/dGS2Y!sX2Y!sX3Z!sX/ekS2[!sX2[!sX3\!sX/gOS2]!sX2]!sX3^!u>'2!#J6$Q19Q10O4g00i5S2_!sf2_!sf3`!sf75O4S2ag00jQS2b!si2b!si3c!u''ag00l0S2d!sX2d!sX3e!wC/mMS2f!sX2f!sX3g!z7%nfg010DS2h!sW2h!sW3iO2S2jO2S2kO2S2lO2S2mO2S2nO2S2oO2S2pO2S2qO2S2rO2S2sO2S2tO2S2uO2S2v!}UD=!}U=wQ2wO2Q2KQ2v!#30,11!x>1S2xO2S2yQ25Q2xg013?S2zQ1k!#5F+S2{!s6&!#5K$|O1O2O2S2}!tnD?!tn=~Q2~O2Q2yQ2}!tn$zQ29!swDA!sw<30Q30O2!sn'gQ2MQ2u!swDC!sw=1Q31O2!sn'gQ21Q28!swDE!sw=2Q32O2!sn'gQ2PQ2!#?pDG!sw=3Q33O2!sn'gQ23Q27!swDI!sw=4Q34O2!sn'gQ2RQ2s!swDK!sw=5Q35O2!sn'gQ24Q26!swDM!sw=6Q36O2!sn'gQ2TQ2r!swDO!sw=7Q37O2!sn'gQ2VQ2q!swDQ!sw=8Q38O2!sn'gQ2XQ2p!swDS!sw=9Q39O2!sn'gQ2ZQ2o!swDU!sw=:Q3:O2!sn'gQ2\Q2n!swDW!sw=;Q3;O2!sn'gQ2^Q2m!swDY!sw=<Q3<O2!sn'gQ2`Q2l!swD[!sw==Q3=O2!sn'gQ2cQ2k!swD]!sw=>Q3>O2!sn'gQ2eQ2j!swD_!sw=?Q3?O2!sn'gQ2gQ2i!swDa!sw=@Q3@O2!sn%g0028S3AQ1x!s%$!#M8$3sc'O2S3BQ25!s4%!#86&!#Fo'l!#8R&3CO1!s$%S3DO2S3EO2S3FQ1hg013\S3G!#Is&!sj1|!s['HO1S3IO2S3JO2S3!#D&+!tH,1lQ1o!#<+%3L!sG-!#J%$!#F3$3M!v0'5Q!tC/!sB$NO1S3OO2S3PO2S3Q!v^Dc!v^=RQ3RO2Q3KQ1gQ3FQ3J!stDd!st=SQ3SO2S3T!sq'gQ3BQ3E!szDf!sz=UQ3UO2S3V!sq&3!sn+0O1g0158S3Wp,2X!v?$M!#`T%O2O3S3XQ1xQ3L!sW-Q!sR,3Wp,1X!wN%YO2S3Z!tuDh!tu=[Q3[O2S3\Q3X!tr$xQ3O!xL+Q2D!x'&]!s:'CQ13!u7$6SS3^!tY%!u6$3g017mS3_!#LX/3`!uI%a!sf1Q3^!ur+G!s8$O3S3b!sK-!vD%8JS3c!t3'G!s<$O3S3dg019dS3eg01:>S3fQ3f!sb,3f!uy&3!s=$2!#j>$Q18Q3fO4Q1E!s723`g01;Z!v@-MQ3ff0O2O!#ST$Bg01=7g01>Rf!tf%?l!sA'Q15g01AGS3gQ!|v;<Q3H!}X'O1O2S3hg01Adg01CCf0!|d%!}d%D\S3iQ3iQ2DQ2FO2Q3g!#Q`+p,3cntO2S3jO2S3kQ3hO2!s$%i281rpB0128O2S3lO2S3mO2S3nO2S3oO2S3pO2S3q!xP$N!w/1Q!w&,!zG&p!w|%r!sN6!w|,!wS&s!xI<!y6'O3S3t!sL6!xE+!xn&uQ3e!zw$0!s/$5Q15!s8,!se'g01E9!s7$5O2S3v!{U+3v!#b%-Q3v!xZ&!s7/p,1pg01EY!x[1vg01G4S3w!s~%f2f1O4!xm&g01GT!sU$f0f!y$+!ys$!{Q&f0O3S3xQ3`!sD&!#7k%!#ZX$hf1g01Hmg01JK!sn%2O2S3y!#Hx$!su'!w<$Q3w!sy%Q3xg01KaQ3yf!yG$zO4!t'&hQ3kQ3iQ3zg01M;Q3yO1S3{!sr+x!#9#'g01NY!sF&|O2Q25Q3|Q3D!tE/5Q3{Q3gQ2Fg01P8S3}Q3!#Jb$!t<$!wM+!u~$QVS3~!u9$!tw-`g01RoS40Q2D!#8w&!#Z%$2O4f0!|61SLf0Q1pO2!vh+{Q25f0Q3I!{0,92v3!{1$9!tv%!tB6Q!t=%2{O2O4g01SjS41g01UEQ40!sC'C!we,O2!|\%2FO2S42Q1i!uX+!t'<1k!u?%2O4Q41Q42!s8-!wQ'1iQ42!vy%42Q2zQ2{Q2>!uA'!s$7i2:3bpm!uV$:O2i2;2ip!s4$;O2i2<2!sB&<O2S43O2S44O2S45O2S46O2S47O2S4!#LYDi!#8B;49Q49O2S4:Q3qQ1gQ3OQ3!#G'Dj!sw=;Q4;O2S4<!sq'gQ3]Q3!#G-Dl!sz==Q4=O2S4>!sq'gQ3aQ3!#G1Dn!sz=?Q4?O2S4@!sq'gQ3bQ3!#G4Dp!sz=AQ4AO2S4B!sq'gQ3dQ3!#G7Dr!sz=CQ4CO2S4D!sq%p,8R_!#8Q$f<O1!#em$0KQ1h!#cK,!}z$Q3}!#Dh%!#U\$4E!#d\$!#D`&n!#9x$!#E4'4!{u$G!{n$MQ!#>:%h!}|'lQ!#E/&!sW'!#hA&S4HQ25Q3j!{Y&!t0,lQ!#ea/!tV'IO2S4JO2S4KQ1gQ4GQ4!#C8Du!v@9S4LO1S4MQ4MO2!sq'gQ4HQ4I!szDw!sz;NO1S4OQ4OO2S4P!st&3AQ4EQ4F!s}Dy!x;=QQ4QO2S4RQ4EQ1T!snAz!sn=S!s`A{!uO;TO1S4U!w~'VQ4VQ4SQ4Tf1!#tY$XQ1\i2=3H45pB212=i2>3H4!#wz$>Q4Uei2?3H41!s7$?S4WQ4WO4S4Xi2@3H4!#sz$@Q4FQ4X!s2%f3O6i2A3H4!#7n$Ai2B3H39!s3$Bf0O5!sN%!sx%!s6%212BS4Yi2C3H4!#z6$Ci2D3H38!s3$D!s]+Bi2E3H37!s3$E!s=+Di2F3H3!#w,$F!s=+Ei2G3H3!uE%G!s=+Fi2H3H3!s3%H!s=+GQ48!}y$NQ47Q4<!s/&1gQ3rQ46Q4>!s/&1gQ3sQ45Q4@!s/&1gQ3tQ44Q4B!s/&1gQ3uQ43Q4D!s/'Y!uO%!uH3!uA3!u:3!u33!u+3p,4SITEO6i2I3H3!wq%IQ3Z!tR$LQ3YQ4:!s/&3AQ3qQ!#98Ek!zJ=ZQ4ZO2S4[!#98/4>!#8N24@!#7d24B!#6z24D!#68Rt!tg=\Q4\O2S4]!#684>O1Q!#4+-4P!#3B24R!~U64UQ4UO2!}sG|!tf=^!s`A}!}s;_O1S4`!}s'aQ4aQ4^Q4_!}s1J3H46!|Q$J!xh$=Q4`!$&h$@S4bQ4bO4S4c!s7$A!}^$!s2&f3!$$D%>!s+$C!yg+A!sc%!}P+CS4d!s9$?!s+$!}y,!{0II!{02!{@,I!|~1>!|~4@!|~4B!|~4D!|~4]!s/'!u+z!|~+!s5$!$/]$G!sE/7X_freshO6i2K3H3!#5^$Ki2L3H2!#5^$Lf1O5i2M3H3!#6A$M!tD2LQ3Q!}v'PQ3T!s/&1gQ3M!|w$V!s/'AQ3XQ3ZQ!#Tt'!~?%!#Cg1!#B}4!#B;4!#AQ4!#@g4!#?}&Q1TQ4\Q4M!z]'eQ4e!s8$L!z]/!yW$!#89%Q4M!zV%BS4fQ4fO!#7=$!#5fs!#7l~3f<f9!uS&TQ4M!~8Av!~8;gO1S4h!vY'iQ4iQ4MQ4g!vY-[Q1Xf3O2S4j!vc1h!vc%KS4kQ4kO4!#<+$!viy!{Q1M!#9JA!#8`y!#7v&!w8$hQ4O!vV'lQ4l!s8$N!z14!#4r%Q4O!vL%CS4mQ4m!z1&!~qYM!vV2!vf,M!#4w~3f>!z1/!$8,Ax!z1;nO1S4o!vY'pQ4pQ4OQ4n!vY,!z#&!vY+o!z#+qQ4q!z#&C!v_y!#6R@M!#6R-!tc%!s+$L!sH-B!#6=0p,4R_scO6i2N3H3!#E&$Ni2O3H2!#E&$O!sS,i2P3H2!#E&$P!s=+Oi2Q3H2!t?%Q!s=+Pi2R3H2!s3%R!s=+Qi2S3H!$@\%S!s=+Ri2T3H2!#8Q$T!s=+Si2U3H2!#8J$U!s=+Ti2V3H2!#CI$V!s=+Ui2W3H1!#91$W!s=+Vi2X3H1!uE%Xf2O5i2Y3H2!uc%Yi2Z3H1!uL%Zf2!s[&Wi2[3H1!uL%[!s=+Xi2\3H1!s3%\!s=+Zi2]3H1!uL%]!s=+[i2^3H1!t7%^!s=+\i2_2H!sS%_f4!s<&]i2`3H1!uy%`f8O5i2a3H1!us%ai2b3H1!ui%bp,4E_mc!s`&^i2c2H!um%cp,5E_ctxO5i2d2H!ul%di2e2H!uZ%ep,7R_alignO5i2f2H!u[%fi2g2H!sx%gp,:!#DC&16!t5&_i2h2H!tn%h!sk$masksO5i2i2H!tu%i!s+$4!ym$ai!s_&!s+%6!s;$liO5!}C33!$F&%1Ub!s>$]Q1^Q1_Q1`Q1aQ1bQ1cQ1dQ1HQ!$DP5f3!#gv$!~K$0!s8%O3S4rg01VD!s9'4f0O4!sI%f4!$O@$!#92%2f0!$LF$j3Heq!}s$j!t~%Q1AQ4rO1eOAO6i2k2N!}F%kf0O1i2l1si2m1nn200112l0102111231112mi2n1d!st$!#Yb$!$-,$p,7E_metas!}W&1o").
Qed.

Lemma p_free : s_groups st !! p = None.
Proof.
  destruct SITE as [(Hml & P0 & HO & _ & _ & r & Hr & Hk & _)|(Hml & HP & _ & _ & _ & pm & ip & bpm & Hs & Hpm & Hf & Hip & Ep & _)].
  - destruct (ir_orph _ _ _ IR _ HO) as (r' & _ & _ & NG). apply NG. reflexivity.
  - destruct Hpm as [aipm Hpm]. pose proof (is_part _ _ _ IS _ _ _ ip Hpm Hip) as P. cbn zeta in P.
    rewrite (slot_start'_eq _ _ _ IM _ _ _ (ex_intro _ aipm Hpm)), <- Ep, HP in P. unfold one5 in P.
    destruct (s_groups st !! p) eqn:E; [| reflexivity]. exfalso. destruct P as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & nDE). apply nDE. split; [congruence| reflexivity].
Qed.

Lemma C_groups b : s_groups st' !! b = if aptr_eqb b p then Some (mkGhdr (Some m) ai) else s_groups st !! b.
Proof. rewrite E_groups. destruct (aptr_eqb_spec b p) as [->|NE]; [rewrite lookup_insert_eq| rewrite lookup_insert_ne by congruence]; reflexivity. Qed.
Lemma C_hosts b x : hosts st' b x <-> (b = p /\ x = m) \/ (b <> p /\ hosts st b x).
Proof.
  unfold hosts. rewrite C_groups. destruct (aptr_eqb_spec b p) as [->|NE].
  - split; [intros [a H]; inversion H; auto| intros [[_ ->]|[NE _]]; [exists ai; reflexivity| congruence]].
  - split; [intros H; right; auto| intros [[E _]|[_ H]]; [congruence| exact H]].
Qed.
Lemma C_hosts_old b x : hosts st b x -> hosts st' b x.
Proof. intros H. apply C_hosts. destruct (aptr_eq_dec b p) as [->|NE]; [| right; auto]. destruct H as [a H]. rewrite p_free in H. discriminate. Qed.
Lemma C_hosts_old_ne b x : hosts st b x -> x <> m.
Proof. intros H ->. exact (m_not_live (ex_intro _ b H)). Qed.
Lemma C_MR_hosted b x : hosts st b x -> MR st' x = MR st x.
Proof. intros H. apply C_MR_other. exact (C_hosts_old_ne b x H). Qed.

Lemma gbase' : gbase mr' = p. Proof. unfold gbase. rewrite R_mem. reflexivity. Qed.
Lemma sstart' i : sstart mr' i = snd p + UNIT + stride' * i. Proof. unfold sstart. rewrite gbase'. reflexivity. Qed.
Lemma slot' i : slot_start' mr' i = (fst p, snd p + UNIT + stride' * i). Proof. rewrite slot_start'_sstart, gbase', sstart'. reflexivity. Qed.

Definition nslot (s : aptr) : Prop := exists j, 0 <= j < cnt /\ s = (fst p, snd p + UNIT + stride' * j).
Lemma C_slots s : (s_slots st' !! s = s_slots st !! s /\ ~ nslot s) \/ (exists j, 0 <= j < cnt /\ s = (fst p, snd p + UNIT + stride' * j) /\ s_slots st' !! s = Some (m, j)).
Proof.
  ltac2:(KReplay.run1z (kr_t_MI_WCreate ()) [] "#%>^p%1p%2p%3p%4p%5p'2g005ZS10p,7E_slotsf0O1g00?kS11g00@Eg01E9S12Q10g0099S13O2S14O1S15g00@gS16Q12g008BS17Q!sF%8Q14g007P!s^%7dQ17g008`S19Q13g009WS1:O4S1;g00:0Q17Q19g00:QQ13Q1:g00:oO6S1<Q14O4S1=g00A;Q10Q1;Q!s<+>f0g01EYS1?p,3st'O1O6g00Q2S1@Q15g01V`S1AQ!s%$g01W>S1Bg017mS1C!tD$3f0O3Q!s3'p,1pO3S1DO2g01W[S1Eg00L6S1Fg01RoS1GQ1Gg00TkS1H!sg/H!sg1IO2g00UHS1JO2S1KO2!sx$X8S1Lg00TKS1MQ1Kp,7stride'O2Q1F!sL'US1Ng01UES1O!sL2S1Pp,3cnt!sR%0D5S1Q!w6$1G4S1R!vA$3p,1mQ1PO4O2Q16Q!wX$Q1=Q1>f0Q1?p,2stO1O6n010!s#$20000O3p,:R_!t:%16g0000S1Sg00KZS1Tg00LTS1Ug00SfS1VQ!s%'g00MWS1WO1O1S1XO1S1YO1S1ZO1S1[!u41\Q11!xR$M!s>,Q1[O2S1]Q1FO3S1^O2Q1SQ1\Q1^g000KS1_!s7$1Q15!uE$0!uE,3Q!xj/!sD9!uc&O3g001BS1`g019dS1a!tW$3!t&$SQ1TQ1Ff0O2S1bg00SJS1cf0!w3,S1d!tQ$0f4Q1R!x]%Q1Dg01D\S1eQ1eQ1IQ!x^%fg01AGS1g!u[,f0O2O2O4S1hO3S1iO2i201jpB0120O2O1O2Q!t`0d!s+$i!um94!um2Q!sA$!xl-f0O4O2S1jO3O2O2!t5+2f0!vx+72S1k!t'$@!s+$!|6&Q1B!{w+f6O3Q1DO2Q1EQ1FQ!{f$!{T+!sD%IO2!um&lO2O2Q1LQ1MQ1l!{C6Q1NQ1O!sB2S1mQ1eg01HmS1np,3mr'O1Q1UQ!yi$2S1o!sb%!u[4Q1m!{I76!{I=!u^$!yd,f0!vw37!yH1Q1`Q!y>3bQ1cf0Q1oO2S1pO2S1q!y/&8Q!xK%r!w7-!xF4q!s+$r!tO&1Q!wi5i211o!s5$1Q1l!s^$!wa77!wa0!zx%s!wF'f0!w%1t!wH$S1u!wK'!sG3v!uG&wO2Q1@g01Y2S1xQ1@f0O2!t{$@!tU98!tU11!xr,f1!xq<!sA3!xP$!#6H$@!t;?:!t;13O2S1y!t>+3!t>4S1z!tA+!sD0S1{!ug&|!tG'!#3k-@!wb&!z16Of4!so1}!|x%~!zE3;!ya/S20!zH3!z71;!z7B!yz'<!yz%21!yH'S22!y}<21!uG0!|R9Of5!uG023!|c7<!|c?!{%621EpB1122f1!x??9!x?12O2S24!x?+2!tg15!xB%26!xB+2!y]4S27O2S28g00RjS29O3g003h!xJ-!uy6{!uh+!wX-:!x-1:!w[>;!w[&;!uz,S2<O1S2=!w^9;!t['~!v[4!vI$@!t~'@Q1Af1!}:$2!vJ$!s=&f!s6%S2>!s6&1!s6&?O2pB1000S2!sk$2?!sG&0!sG$O!~&,f2f1!s}&S2A!s[%Q2A!t1,3!tA%2>!sy'g01YL!t\%f1n20!xt'1!xu$000i232b!u@%3i242b1!s2$4S2B!uM&2@!y+$3!s+$4S2Cf0!y+6;!y+14O2S2D!y++4!~E52EO2S2F!y+$}!xv&Gf1!vO-Q2F!v`&!s4%G!v,+S!z^1!tU-<!tU15!#51,5!tR6H!wk+!sv%NQ23!tZ&I!s?&!#8W4!yV$>!yV&J!zb>Of7!{t1K!zs%!yU2f0!uE<>!uE17!uE-7!#7P6!uB11Of8!tO1L!uS&M!y>&BQ!x=+!tD-A!tD1:O!~B$N!tG&:!sy1O!vi&Pf2!x&0N!x&0P!x&8!tB-B!tB1;!uE4!tJ$;!tJ1Q!tJ$!woAD!wo$!wl@=!s|1R!wlE!u/-D!u/1=!u/9>!wt4!wH2!sx-G!sx&S2S!s{&@O2S2T!w#2S!w#0T!w#5!sy-H!ts'!tg/!t%$A!v^CJ!v^EC!uS/!v[B!tc-J!tc<!s;,7!s%$!uI,!#6W/1Q17f2f1O3!#6>&U!s;&1f0O3S2V!s^,!#68-W!#68&W!sU&3f2!sj'g01Ym!#6/@51m!uN$5i261n!s1$6!tx&2UpB1125!s+$6f0!uc,MO3S2XQ1D!x4%1!sT$XQ1!yU$!w>+!uz&!u\0T!u2%S2Y!u\'ZQ1T!sI&!sX+!uV/[!sO'\Q2[Q1T!uV$!#8_+ZM!sc%S2]!uY9!uT%!uO'!tk$2Z!uO3FfHf3!tn$!s2$O2!u=4L!ws33!ws%S2^!to'_!s>&!wv$!s^,!uC/`!sR'aQ2`!sU&!wv1Z!wv&S2b!uFM_!uF3MfJ!~e1c!#46$!u1&Q!s6$!ws6N!u\0c!ws'd!u,'eQ1c!ws1N!uV0f!sO'gQ2fQ1c!ws2[!ws+h!uSMe!uS3OfL!uS1iQ1ofC!u$$Q!s3$O2g01[m!~b9U!~bEN!t-1j!~e6Q1OfM!sM1kg002TS2l!t:$TQ1FQ2kO2S2m!tg$k!#:M%n!#5-+0fT!#Tz-Q1eQ1fQ!#Te-!sh&oO2O4O3S2p!u-=2kO4O2S2qQ2qO3S2rO2Q2lQ2mQ2ng01\G!t~/Q1x!tB$!#SV0TO!#SV-2s!xU&3fMQ2sO3S2teS2uQ2t!se%g01M;S2v!#S:&!sU'!u5/!sC,3S2weS2xQ2wg01\h!sR$7!#3[+VO3S2y!#3K%1!t,%]OS2zQ2yO1S2{Q2zQ1DO1S2|O3S2}g01]m!v['1Q17O1!sI$1Q13O!t&%7g01^R!{['zf1!sI$f0O1O3Q2Vg01^o!zQ%O3i271y!xK$7i281x!s1$8Q2yQ2{!vM&2{O2Q1DQ2|!s7'|O2O<f8O4S2~Q!ta$_PS30!tv%31!xu'|O2S32Q3!#6B,XO3S33O1S34!sL'zQ33O1O2S35g01`3S36!wx/[O2S37!sS%!z8038!sh&1[O2!s1']O2S39!}1%!}L&3:Q36fS!sb,f:O3S3;Q!sg,MfT!#;F/!#IC&3<g01`dS3=!sG/f;O3S3>!sf-OfU!sf9?!x?%aUS3@g01b5S3AO1g01baS3BQ!s3&cAS3CQ13f!u|$Dg01c_S3E!x?$g01d=S3Fg01daS3G!s;'eLS3Hg01ekS3IQ3Ig01fKS3Jg01fkS3KQ!sQ&Q3HQ!sG$Q!sB$gOS3L!tc%h:S3M!y\$FO2S3Ng01h]S3Og01iDS3P!sA$WO2S3QO4g01igS3RO7S3Sg00ATS3TQ3IO1Q3SO8g01jG!tA,JO2S3Ug01jif0f2!yM$@Q29!#6?&g01k[f0f!#BF&dg01lG!tZ%f1O3O4S3Vi294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x!#Lj$<!sr$b!#:x%!vu$W!y'+12<f0fVf=O2i2=7__arith!sl$=i2>6__sat5!s6$>i2?!s6%6!s6$?i2@!s6%7!s6$@i2A5cstr0!s5$Ai2B4cstr!s4$Bi2C2E!s@%Ci2D;heq!#ff%'!s;$Di2E5heq_d!s5$EQ!#3l$2xQ2wQ!|h$Q31Q32Q34Q35Q37Q3:Q3;Q3<Q3>Q!ys$Q3@!y\$Q!yd&Q3DQ!yP&Q3F!xs7Q!y29Q!y,$Q!y$&!}'$XQ3OQ3QO4Q!xf%YQ!xa+!si@Ng01lfS3Z!sc/[O8Q3UQ3V!x=%!x1%!x$%!wx-TQ1[f0O2S3\Q1c!x&&!x#1!}>-XO2S3]!x#%!wu%!wk%!wa%!wX%!wP%!wJ%!w;%!w2%O4f0O4Q2lQ2pQ2rg01mMS3^!#8|/!wU~!wU-!vu+g01mnS3_!w|VQg01nRS3`Q3N!w9+aO6S3b!w>G3!#m7%f1Q1FO3g000eS3c!#6E-!wE%Q!w5\!#Dm&MQ1eQ2oQ1M!#?/0O2!tF$F0S3d!xy$M!#?v0Q!#;5%3fOQ1e!#>l01OfO!sr1S3e!#:}&F1z!u_$F!#Fp$3O6!sn&N!sn42j!#O?%O3Q!tT&eQ3e!#OR$!tN+Pf0O3!sy+3eg01o9Q3e!#m&$!tq&3eO3Q12!#=>&K!se'!#>8,1O3S3f!#>8$3W!#=D&5!wH$S3g!{f$!#d]%3!#>u$3f4!uo2}O2O3S3!#nn$0f6!#B6C3!v<%jO4S3kO3i2G2DM!xJ$Gi2H2E4!s2$Hi2I2E!#[u$Ii2J2E2!s2$Ji2K2E1!s2$Ki2L1!#4g$LfW!tD'!#B8/!t\+f1f0O4!#BE-!v-5!sS,2f1!sS%!v8&3gQ3hQ3iQ1k!sH$D!s+$1Q10!sZ,0f7O4!utC1Of6!#?%0l!z7$4O3i2M2sr!xD$Mg01oZ!sl$0!sx/O3S3mQ3mf6Q3j!#Dx&!|+&Q3mO2!#E4-f6!#E%,3n!#E%'5Q3nO3S3oeQ3o!#3a%!#3O%6!#[0-f6O3!#@//9!u/1p!#5m&Q3=!sB/f7!s^0O!#[10!s[+13!s%2g0207S3qQ3Ag020WS3rg021CS3s!sD%1lS3t!s1%2US3u!s1%36S3v!#s8&3wg023TS3!#GL$24=S3yQ!s%$g024\S3zO1O1S3{O1S3|O2S3}O3S3~Q!t3$Q!s^$Q3{O2S40!s4'zO2S41O3O3g025;S42O2Q!tv$Q3r!s_'}!s/'t!s+$wQ40O3S43Q!s`%Q!s[%!#7A$!s7$!#BZ'25gS44Q13Q!s+%!#Bf$4O2S45f2g026ES46Q13O1O4S47f1!sO05O2f!s2'6O2S48O4O4!#<p`P!$'4$M2S49Q49!v|%1S4:O2S4;Q3`g026cS4<!u+$!#7f$Q!s]%Q1V!wS'4=O!sr&!sj+2S4>O3!#8m%!#=b+!trV!tU'7FS4?!u'+Q1XO2S4@!tE-!t]&!tJ$AO3S4B!tMg!#@$$4@!sr4!#;j@!u&&iS4C!tn$!s+%=Q4>O3Q4B!v9+O8O8!#;|Bi2N4__x!#Ru$Ni2O4__x!#8d$Oi2P4__x4!s4$Pi2Q4__x!#U5$Qi2R4__x6!s4$RQ!}>4!#3,'!#3L$0f1O2f2O!#\_&3f6Q1gf4f5!s9%TQ1[f5!#3d'3Q1eQ1e!sF%Q1gf6f7O2S4DO!#Yc'!#=j4!s+$N!s+$O!s+$P!s+$Q!s+$Rf0f;Q1O!#f50!#6R-JQ1If<f5f6fbO9!#>\?!#>J&8f7f4!#;s%!#7j,7f6O4Q3kO3e!v=$G!s+$H!s+$I!s+$J!s+$K!#9k$i2S2s!#}H$S!#7_$!#R2$i2T1pn200112T01012112612Ff9f7f5f3f0O!#IT$G!s+/Q1xQ15Q2qO2O4O4O4!s=$Hi2U1H!s1$U!s+$I!s2-J!s2-K!s2'!tu,!t]%!#[7'!tX$!#[7&2122!sX-!uU%2!sXNH!sXO!#@>%!#]U&28g028LS4EO3g002o!#Z8&5!#yv2!#w4/Q2:O3S4FQ!#v^B2!#z;4Q2lQ!s`$!w,':O2Q2<!sl&22Q3cf0!st,2JO!#[u$SQ3WQ1cf1!$$<%!#@w%?!#>%A!$%G$O4O3!t#&!$30&3O2Q1cf3!su1B!suC4!su+1k!#>U1!sU75!sU%S4G!sS$!#D+'!#|}0!#D'$2Q!$+n$uO2Q1wO2Q4E!u+$!}5$!x-%Li2V1s!vi$V!#BA24G!#B56!#~68!u,C6!u\,!tf;!#_#/!sh57O2S4HO2!#A3,4I!w,&3f1Q4IO3S4JeQ4J!#A32!#yV1!wt$4O2!#A;/!#CD04K!#P&,!#AA%5!sl65!sl/2!s[3!#6{-!#N|2!#>X%7f1!#=z%3O2!#=u-!#;j?!#=6,!#9g-3QQ4=O3Q!#<#$4>Q4@O3S4LO3Q3QO3!sC%3`Q4L!#:}'!#:#>!s+$N!s+$O!s+$P!uH0!w?$!wv-e!#9I$Q1gf2f3O2S4MO2!#p8$O2Q4MO3!#8c:f0!#vc-!#8F$!#5{%=i2W!#Xd$!#3|$Wi2X!s6%1!s6$Xi2Y!s6%!{6%Y!s+$!#8\%!y2,HO3S4NeQ4NQ3d!#sp&D!zJ&!$3g2f0Q!$3J$zO2Q1|!z^&i2Z1b!u}$Zf1Q29g028lQ1D!#NZ'!|#-29Q24O2Q26O2Q27!{H+!#5'&2ZQ2\Q2Y!s^'E!#lE$Q29!#<:&Q2]f0!#l?J\!ve$!#q4/4Q1k!sE$!|Q/:!}|&!u=%L!|536!{G66!|528!#Ij6!|2,7!si67!si0O!#K514O!sl3^!t31Q1!#r6%!y8/FO3S4PO!$3P$3f9!#Sv34OO2Q3p!#@'+g029NS4Q!tM1!#[P$!s81!#n%'O!sF%2O!uj7g02:5!#Lq0Q1c!tr1!ss%!s;/2Q!v5%!$$&%!ss/\!#A>0Q4P!|p'Of<!t51F!uK-;B!sD2!s^,M!$$I0f=!s],0FhS4Rg02;hS4S!$$q14TeQ4TQ3^!uD/[!wP-Q1[!wI&U!wI'!sQ/eQ1g!sI$O!sg2S4VO2Q1]!w\,Q4Q!sJ0Q1xg02=Gg02=m!we'!sb$eO!|H$39!s:$]!s:$O2Q4RQ4S!t54WeQ4Wp-0p-!#QF5Q13Q!#QD&>SS4X!#OH1g02??S4Y!s4$!#Ob0!#PG%y!s%7|O1S4ZO1S4[O1S4\O1S4]O1S4^O1S4_O1S4`O2S4aO3S4bQ43O3S4cQ4cO!s0$d!#Pv3!tO$4c!#Pw'!t_=4_!#\F$!#RI,4\O2S4e!sP4ZO2S4fO3!sy%c!s/&!#RM'!t3$g02?hS4gQ13Q1UQ49Q4:O1S4h!#N'$i!tY5g02@QS4j!sX$Wg02A2S4k!sE$u!sl&!#P5&lQ1W!s<'FO2S4mO4S4nO3S4o!v~,4`O1S4pO2S4q!uP+4a!uY1^O2S4r!s:1!xm$s!um&4oQ3}!uY%!u]%!sm%q!#U2+40!wD%t!sF/!w?%i!w89!t^%~O3S4uQ4u!se%v!sa94t!sd0!v>'Q!v9&w!s2$lO4O3S4!t$'!sn%b!uL1]O2S4x!tY4sO3S4y!t+'w!uc0!uG5!x>-1Y!#S@$!tv4!wF+p!sE$3~!so%S4z!uX8g02AS!s7$nO2S4{!wo34r!ts$!t\7!vB+{!|d-z!y:%|O!{W,!u,+!$V^,Q1VQ!zL$!s$,2!|5&S4!x_/42O2O2S4~!#Zu%!s/,!~S'!}-+!t<&|!{{$!w01!zk$3vQ1Z!tm$50Q4aO!sD'50!y[&O!|W5!y[9!xu2!{x%!s;%!#YE%!y71mO4O3!y;$51!y;0r!y#4e!sC,!{j'51!{j1!{Q1!zw_!u$6!uB&l!u$,2!u$0!{%'4e!s/'!z|'52!z|<z!yO=!s>/0Q4f!yL3[O2Q!#5D&O3Q!y275!#8[%Q53!#`U-O!#`Y,Q!#`T-45f2Q48O4f!s>1!#I;$7O2f5Q!#`d'f3!s2,!#`JCg02B<S54!sB;`S55!sB7f9O6!#JNA>Q3ZQ3X!#\s&!#^aD!s=:_!#_7X!#sA,O6!#_9M!#LK&?!so'!#a3'XO1O2O3Q!#bT,O8!uL[a!taI4A!ta$@!t>~!t>0!#eM'!#f#'O2S56!vm1!tS\[!s_+!z09!#|wBQ3OQ4A!#PV'!vWC!#}G,!u+_b!wqJ@!yT4QQ56O3Q4A!yGO!t2F!t+'4=O3S57!#hRI!w:^=!t1'!~l::O6!#kIb>!yz0!srD!$'CKQ3OQ!vA+!#j%$!s$1!#W6R!s+$Q!s+$Ri2[4__x7!s4$[i2\4__p!$1%$\i2]4__p!#ai$]!#J7>1Sf7Q1cf2!#K#'UQ!$$<&!#P{%2!#LP'f8O2f4!#L<,!sG+F!#js'7f6!sE23!sE/9!#O4,!$,m%4!#Q;,f9O2Q1cf9!#a-$!sn0!#}e$!tl3!#Ri%f6f;O2f:!tk49Q4D!#Ma$!t/%8O2f?O!#_,&:!tj&TQ1[!tJ%!#Td$gf:!$S;$!#TY-!s+V!#m&C!s+$[!s+$!#W|$]f0Q1cfHQ1oO2Q39Q4VQ1OfB!#Rp0M!s71fBQ1]fH!s9,f2f3f5f6f8f9f@fDfPfQO!$+t$=!uZ+!sU-GO2O2ei2^2H!$6L$^i2_2H!$6h$_i2`2H!#lV$`i2a2H!#]B$ai2b2H3!s2$bi2c2H!#]&$ci2d2H!#]F$di2e2H!#]b$e!s+$!#lR$W!s+$X!s+$!#]Z%f4f2O!yS$21!$Q1%@Q1y!$J%$!#]\$2D!#]T1f0Q!$\d$I!#\b%!#]G,f0!#]?129Q2EO2Q2G!#]74_Q2aQ2^!sV'L!#]75b!#]7La!#]714K!w8$!#]84<O2S58!s=$!#Vg$t!#Vg$59!#]I%!sZ'!#Xa23Q!sI&Fg02CD!sE258g02CdS5:!t:1O6f6f4!w'42H!w'/1L!t~%O!#aa/f0Q1NQ2K!$/l$5;!w6C29Q1NQ3l!#m4&!w62eQ2gQ2d!sV'N!w66h!w6Mg!w622LQ1o!w67>O2S5!$:~$cQ!$rQ&5=!w33!$\N/S5>!w6$!sL%!x5&f!s:$1p!s:&!#b81!$`c05?!#4&%:!#b;1!w{0!#3r0S5@Q3=!$`015A!so&;!#kM/R!sa3B!#8=+!#kM8!#I3$2O2f1!#I#+!$&IB!#=Z9!#=,94!#HsB3QQ3Z!#~x+!$@|%!#Y/&!#@D'S5C!#=%,5C!#;{M\!#;<,Sf2!$zT%ef!$|I,!zY$!#uj$ef2!s>/!#7i9\f0!wJ&CO2Q!$}D+fCf?!#l1+f!#ki$!s6%!$G\$!#}Y-DQ1OQ5!y{0g02DF!z6/!yi05?Q5@Q5AQ5B!xC7!$@hN!w[Cg02Df!#H?0!$@ADg02EM!$@@$!$DQ<LO!#8m$=!v4;O3O6Q5<Q!#4d/>O2O6f8f6!#4d35;!#8i/M!#4\'f0!#4I=29!#xd%!s\%9!s\$@p-0f0g00FLQ3cn0112Z!$x'&i2g1!$%{$gQ4RQ4E!ss$3cg003IQ3cf0O!$#3'!#~e'H!s2-I!s2-!$$u$2i2h2E!$=G$h!t%$!#z;%fCf0f9O7i2i2E!#zD$ii2j2H!%/M$j!$$110!$$1-0!$$]&0!sL7128!sL+Q2=eO4!v?&2!ud&1020101f0O1!t~-Z!tf%!%,78!%0L&f5O6i2k2SM!sx$ki2l2S!#F&$l!$&3<i2m1a!t,$mi2n2ES!s2$nQ!%4Z=0!%4Z?0!%##3g02Eif0!#^o%!%2{51Q10f1!$_u/!sz11!t@2!$}~3!y0%Vo").
Qed.
Lemma C_slots_old s : ~ nslot s -> s_slots st' !! s = s_slots st !! s.
Proof. intros N. destruct (C_slots s) as [[E _]|(j & Hj & Es & _)]; [exact E|]. exfalso. apply N. exists j. auto. Qed.
Lemma C_slots_new j : 0 <= j < cnt -> s_slots st' !! (fst p, snd p + UNIT + stride' * j) = Some (m, j).
Proof.
  intros Hj. destruct (C_slots (fst p, snd p + UNIT + stride' * j)) as [[_ N]|(j' & Hj' & Es & E)]; [exfalso; apply N; exists j; auto|].
  rewrite E. inversion Es. destruct R_stride16 as [SP _]. assert (j' = j) by (clear - H0 SP Hj Hj'; nia). subst. reflexivity.
Qed.

Lemma new_key_range j : 0 <= j < cnt -> snd p < snd p + UNIT + stride' * j /\ snd p + UNIT + stride' * j + 16 <= snd p + UNIT + stride' * cnt.
Proof. intros Hj. destruct R_stride16 as [SP _]. clear - Hj SP. subst cnt last'. unfold UNIT. split; [nia|]. assert (stride' * j + stride' <= stride' * (m_last_idx mr' + 1)) by nia. lia. Qed.

Lemma old_slot_not_new s x i : s_slots st !! s = Some (x, i) -> ~ nslot s.
Proof.
  intros Hs (j & Hj & ->). destruct (is_valid _ _ _ IS _ _ _ Hs) as ([bx Hx] & Hi & Es).
  rewrite (slot_start'_eq _ _ _ IM _ _ _ Hx) in Es. inversion Es.
  destruct (new_key_range j Hj) as [K1 K2].
  destruct SITE as [(Hml & P0 & HO & _ & _ & r & Hr & Hk & _)|(Hml & HP & _ & _ & _ & pm & ip & bpm & Hps & Hpm & Hf & Hip & Ep & FIT & _)].
  -
    destruct (ir_orph _ _ _ IR _ HO) as (r' & _ & _ & NG). destruct Hx as [a Hxx]. rewrite (NG bx) in Hxx; [discriminate|]. rewrite <- H0. reflexivity.
  -
    destruct Hpm as [aipm Hpm'].
    assert (NH : s_groups st !! (fst bpm, sstart (MR st pm) ip) = None) by (rewrite <- Ep; exact p_free).
    assert (Hf2 : fst bx = fst bpm) by (rewrite Ep in H0; cbn in H0; congruence).
    assert (Hi2 : 0 <= i <= m_last_idx (MR st x) + 1) by (clear - Hi; lia).
    pose proof (@sep_hdr0 _ _ _ _ IM IG IS pm bpm ip (ex_intro _ aipm Hpm') Hip NH x bx i Hx Hf2 Hi2) as D.
    rewrite sstart_succ in D. rewrite Ep in H1, K1, K2, FIT. cbn in H1, K1, K2, FIT.
    assert (NEQ : x <> pm \/ i <> ip).
    { destruct (aptr_eq_dec x pm) as [->|]; [right| left; congruence]. intros ->. clear - H1 K1. lia. }
    specialize (D NEQ). clear - D H1 K1 K2 FIT Hj. lia.
Qed.

Lemma old_hosts_not_new b x : hosts st b x -> ~ nslot b.
Proof.
  intros Hx N. destruct (hosts_ok _ _ _ IG _ _ Hx) as (a & Hb & GO).
  destruct (Z.eq_dec (m_maplen (MR st x)) 0) as [Hml|Hml].
  - destruct (g_nest _ _ _ _ _ _ GO Hml) as (px & ix & Hs & _). exact (old_slot_not_new _ _ _ Hs N).
  - destruct (g_top _ _ _ _ _ _ GO Hml) as [B0 _]. destruct N as (j & Hj & ->). cbn in B0. destruct (new_key_range j Hj) as [K1 K2]. destruct R_align as [A0 _]. clear - B0 K1 A0. lia.
Qed.

Lemma p_not_new : ~ nslot p.
Proof. intros (j & Hj & E). destruct (new_key_range j Hj) as [K _]. apply (f_equal snd) in E. cbn in E. clear - K E. lia. Qed.

Lemma blk_not_new k : In k BL -> ~ nslot (bslot k).
Proof. intros Hk. destruct (is_blocks _ _ _ IS k Hk) as (x & i & Hs & _). exact (old_slot_not_new _ _ _ Hs). Qed.

Lemma new_not_group j : 0 <= j < cnt -> s_groups st !! (fst p, snd p + UNIT + stride' * j) = None.
Proof.
  intros Hj. destruct (s_groups st !! (fst p, snd p + UNIT + stride' * j)) as [h|] eqn:E; [| reflexivity]. exfalso.
  destruct (im_hdr _ _ _ IM _ _ E) as (x & Ex & _). apply (old_hosts_not_new (fst p, snd p + UNIT + stride' * j) x); [| exists j; auto].
  destruct h as [hm ha]. cbn in Ex. subst hm. exists ha. exact E.
Qed.

Lemma gcnt_C sc0 : gcnt st' sc0 = (if sc' =? sc0 then cnt else 0) + gcnt st sc0.
Proof.
  rewrite !gcnt_unfold, E_groups.
  rewrite (zsum_perm _ _ (Permutation_map (gterm st' sc0) (map_to_list_insert (s_groups st) p (mkGhdr (Some m) ai) p_free))). cbn.
  unfold gterm at 1. cbn. rewrite C_MR_m. fold sc' cnt. f_equal.
  f_equal. apply map_ext_in. intros [b hb] Hin. apply In_map_to_list_regions in Hin || (apply (proj2 (list_elem_of_In _ _)) in Hin; apply elem_of_map_to_list in Hin).
  unfold gterm. cbn. destruct (g_meta hb) as [x|] eqn:Ex; [| reflexivity].
  rewrite (C_MR_other x); [reflexivity|]. intros ->.
  destruct (im_hdr _ _ _ IM _ _ Hin) as (x' & Ex' & Hmem & _). rewrite Ex in Ex'. inversion Ex'. subst x'. rewrite MRm in Hmem. discriminate.
Qed.

Lemma C_get_head h : get_head st' h = get_head st h.
Proof.
  destruct E_ctx as (_ & _ & F3 & _ & _ & _ & _ & _ & _ & _ & F11 & _). destruct h; cbn; unfold active, ctx; rewrite ?F11, ?F3; reflexivity.
Qed.
Lemma C_frontier rid r : frontier st' rid r = frontier st rid r.
Proof. destruct E_ctx as (_ & _ & _ & _ & _ & _ & _ & _ & _ & F10 & _). unfold frontier. rewrite F10. reflexivity. Qed.

Lemma C_TK u hl : r_hav (get_shadow st (fst p)) !! u = Some hl -> hl_ticks hl (s_tick st).
Proof.
  intros Hu ch Hin. unfold get_shadow in Hu. destruct (s_shadow st !! fst p) as [sh|] eqn:E; cbn in Hu.
  - exact (proj1 (proj2 (ish_ticks _ _ ISH _ _ E)) u hl ch Hu Hin).
  - rewrite lookup_empty in Hu. discriminate.
Qed.
Lemma C_read_out q : ~ (fst q = fst p /\ snd p <= snd q < snd p + 12) ->
  cell_read (get_shadow st' (fst q)) (snd q) = cell_read (get_shadow st (fst q)) (snd q).
Proof. intros Hq. rewrite (get_shadow_ext (hdr_havoc p st) st' (fst q) E_shadow). apply (cell_read_hdr_havoc_out p st (proj2 R_align) C_TK q Hq). Qed.
Lemma C_known_out q v : ~ (fst q = fst p /\ snd p <= snd q < snd p + 12) -> known st q v -> known st' q v.
Proof. intros Hq K. unfold known, SHd in *. rewrite C_read_out by exact Hq. exact K. Qed.
Lemma C_unknown_out q : ~ (fst q = fst p /\ snd p <= snd q < snd p + 12) -> unknown st q -> unknown st' q.
Proof. intros Hq K. unfold unknown, SHd in *. rewrite C_read_out by exact Hq. exact K. Qed.
Lemma C_unknown_hdr o : 0 <= o < 12 -> unknown st' (fst p, snd p + o).
Proof.
  intros Ho. unfold unknown, SHd. cbn [fst snd]. rewrite (get_shadow_ext (hdr_havoc p st) st' (fst p) E_shadow).
  apply (cell_read_hdr_havoc_in p st (proj2 R_align) (fst p, snd p + o)); [reflexivity| cbn; lia|].
  cbn [fst snd]. intros v tk H. apply (SH_ghdr (snd p + o) v tk); [clear - Ho; lia| exact H].
Qed.

Lemma hdr0_res b x i : hosts st b x -> (sstart (MR st x) i - IB) mod 16 = 12.
Proof.
  ltac2:(KReplay.run1z (kr_t_MI_WCreate ()) [] "#$6`p%1p%2p%3p'2g005ZS10Q10g0099S11g01GTp,2stf2f1O3g02GMp,1X!s:$p,2LSp,2IGf3f2f0O7g0000S12g00KZS13g00UHS14g01M;S15g01JKS16!sy&O2O1S17O2g00?kS18Q11g00TKS19Q17Q14!sA$L6S1:O3O2Q12Q13Q14Q15Q!sl'3!sl%;O2Q!sg$Q19Q1;!sb$Q1:O3!s<+g01RoS1<g01KaS1=!sh+4O2f3O2g02HkS1>!tB%TS1?g00SfS1@Q!s%'g00MWS1AO1O1S1B!s,%CO1S1DO2Q1?!sL,2S1EQ!sO'F!s,%GO3f0!u755O2O1!u40!sB,6O2O1!uB,g02JA!wF78f7f5O7g019dS1H!so$1!vM$8g00@ES1Ig02K^S1JO1g00@gS1KQ10Q1Jg007P!xb%7dg008BS1Lg008`S1M!wW%9WS1NO4S1Og00:0Q1LQ1Mg00:Q!t4$Ng00:oO6S1PQ1JO4S1Qg00A;!t-$OQ!s<+Rf9g02M8S1S!u6$O1O6g00D5S1T!tW$2NTS1UQ1TQ10f8O2f0O2O2!um$OnS1V!up1f8f9f0O6O2i202aipB0120O2Q!uv1Q1IQ1JO1Q!ug'Q1QQ1Rf:Q!tU-!tB$JQ!tK+9!tK,Q!tF49f:!tF%!t@%!x#-<Q!ym-9O2f8O2Q1>O2Q!y7%!xp&!thB<!th?;!th?;f<!th%!t/A=!t/?<O2f1!t/;<f=f!sZ$!ui9=O2f<!ui8!tZ<?!tZ?>!}P%!tZ9?f@f4O6g02QL!sA2@fAf5f0O7!#38&:g00TkS1W!zz$1fAO3S1X!}'0X!|u,!#3p+:Q!sY+BO3S1Y!sY0Y!#3l5!v02BO2fA!v08!t+1D!tD%!sk+!s>'EO3!~]/072S1ZQ10fF!vd$!tC,g01D\S1[Q1[!sd,0O3!tC$g01AGS1\!#3a-FO2O1fEO2O!#4h$BO1S1]!tt/i211a!{J$1g01mMS1^!t%,FO3S1_Q1Dg01Y2S1`!tX$5p,3mr'!#4~+p,7stride'!sC/3S1aeS1bQ1aQ!s`&[p,5last'!t[$AO1O2S1c!sm,3cntQ1cO3S1deS1eQ1d!sa%g01HmS1f!tH5!sv'f!tF/geS1hQ1g!sc+NYS1i!sc53sc'Q!s?-3S1jeS1kQ1jg01\hS1l!sQ$Lg02RgS1mp,3st'O1Q1m!{6'!y+&g01]OS1nQ!sK,O1S1oQ!s9&!sS%1S1pO3S1qg01]mS1r!w/%!t3%O1!sS$8Q11O1!s?$Lg01^R!xp'nf!s>$nf0!tE+Lf!xn$g01^o!s1$2O3i221y!x@$2i231x!s1$3S1s!ti-Q1o!wZ'oO2!to,Q1p!s>'pO2O<p,6E_tickO4S1tQ1qQ!v0-TAS1u!sx,u!v02!uC$u!v'/v!s9'!v'+wO3S1xQ!u~@s!sl-Q1v!tn'vO2!sr,Q1w!s>'w!u-%:E_next_ridO4S1yQ1xg01_PS1z!td2{!}]'vO2S1|Q!sG&!tr+}!sF'wO2S1~!sF$!xR/2!~F+oO2S21!sG'!sg'2!#3l'pO2S23g01`3S24!|u,P!}x$f;O3!sP'DO2S25!s4'!#31,Q!~K&O2pB1000g02U_!#?{&!#?p$26!s6'CO1S27O1S28O2S29g00SJS2:Q1:Q26O!tf'28O2Q!s<$g013?Q26!s9$S2;!t4'!s+%S2<!sX'6O2S2=g00FLS2>g02VG!s]%f1O3pB0000i242H!#3`$4S2?Q2=Q2>!sf'!t$+S2@pB1!sI$AQ2!#Ai/RO2O1S2B!#4Z%!s_%BO2Q!v70!sV,T!#A}$!v;-!s+%Q24!#4O-!vy$C!sh%!s>,!s}1!sV4!s'$E!v'1FQ!x2-p,!~7$2G!sW&H!u#'G!u#2!sH+IO2S2J!sy1Kg01aUS2Lg01b5S2MO1g01baS2NQ!s3%26ES2O!|$$g01c_S2P!s3'mng01daS2Q!s8'eLS2Rg01ekS2SQ2Sg01fKS2Tg01fkS2UQ!sQ&Q2RQ!sG$Q!sB$gOS2V!#5%$h:S2W!|e$!u&$Xg01nRS2YQ!s<&:O2S2ZO4g01igS2[O7O6S2\g01jG!t+,TO2S2]g01jif0f2Q1`g00Q2S2^g00RjS2_!#79$2^g01k[f0f2O2Q2_O3dg01lG!t9%f1O3O4S2`i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7!#4<&DQ1:O3S2ag000e!w9'bf0i287__arith!sX$8i297__sat17!s7$9i2:!s7&8!s7$:S2ci2;!s:&9!s:$;i2<!s7%20!s7$<i2=!s7&1!s7$=i2>!s7&2!s7$>i2?5cstr!s5%?i2@!s5$!sU%@i2A!s5$!su%Ai2B4cstr!s4$Bi2C;!#59+!sI%Ci2D7!#7V$!s7%Di2E7heq_sc'!s7$Ei2F9heq_last!s9%Fi2G!sJ$cn!vO%Gi2H;!s[$!{i%!s;$H!#7|+_Q1[Q1\!#>T$UES2d!s:$!}-$!}I$!s3'O3g00F0S2e!#@O&!#4t&GO3S2f!~7&1!t#'!sD'HO3S2g!t4+Q2dQ2g!sz&!#;%&I1zpB012If0!y1%!#F,&2f!s_1f!th+:!#E8$^!#3:-G!#3j$h!y4$!#@8$!#?[$!#>|$kQ1jQ!#;>%yQ1xQ1{Q1|Q1}Q1~Q20Q21Q22Q23!~h/fR!#7t$=O3Q!#7i7SO3S2i!#7l11`dS2jQ!s>$f>!sa/2d!sa,TO3S2k!sa0Q29Q2<Q2?Q!#6?3U!uS%l!#6?/l!#6?<W!sV%m!#6B7c!{K%!{@%!{5%!{&'J!{;&3!s7$J!{2%!{%%!zx%!zp%!za%!zV%!zK%!z>%!z3%!y|22h!x51h!yw-!s3+O3Q!yr,!u>,H!u>%n!yv3!sH,I!sH%o!t21o!#5<%p!y}'!yx/A!yx,n!s]1n!yx3!y^a!xN$f?!yT;UO3S2q!xq2jQ!s9$f@!yO;V!#>u1!yL3!xc&!s`'m!y;=Y!#<T;j!sM/X!w$%r!s}0r!s}/2d!sV/Z!s}<CQ2FQ2HQ2KQ!#Ka-\!#Ld'01BQ2aO1S2s!#3P2]O3S2t!wu1t!y`/!s3%S2u!x]%!}B%29NS2v!sC%Q1`g02=Gg02=m!#A]&!s[$eS2wO3!#PR+2u!sE%2u!t/&g00FhS2xg02;hS2y!te,^!u2&S2zeQ2z!#4B1^!v%+Q!uH,!sE,_!vx%{!uL1{!uL/!s3%S2|!uL,Q2v!s>%Q!u+2|!u+&|!sg'2xQ2y!t?/`!t^+S2}eQ2}Q1^!#@U&!tp,2G!t_1G!sv+I!tT2G!tT/2J!tL$I!tL1!#A['~eQ2~Q1^!#Bo1!tE+!s>/!tL,!sT2O2Q2D!tS0!sG0!tZ,E!tZ$D!tZ0!#D9230eQ30p-0p-!#['$!s%6g0207S31Q2Mg020WS32g02??S33!sD%1CS34!s1&lS35!s1%@QS36!sh$!#IB$g02A2S37!sD%2US3!#Pw$236Q1CO1O2S39Q1AQ!s>$!#Bk$3:O4O3S3;g023TS3<!sX%4=S3=Q!s%4g024\S3>O1!s$%S3?O1S3@O1S3!#TL$3BO3Q!tz$Q!tu$Q39Q!s{$Q3@O2S3C!sE3;!sE'?O2S3DO3Q!uk'?h!tt$!vc$E!sL'>O2O3S3FO3O3O3!s<'AO2S3GO3g025;S3HO2Q!vl$Q32!su%!tB1!vS/Q!vN$!v1'DO2!v?$!v4&IQ!uF/!so%EQ!u;5IQ!u0%!te+GO3Q!tU$2LQ2MO1!s<$!#Hc+5gS3J!s`$J!#G^$cAS3KQ11f4O2f2Q!sC-Q!s>%8O2f8Q!#I@%O4!s2/O4f1!sX0!s@&f5!sb&7O2O4f3!sv06!sv1O4O4Q!#J9+d=S3L!#Id6Q!s=:2\g00ATS3MQ2SO1Q!#JJ8Q!#JE&iDS3N!w7$E!#Q?,3OO2S3PQ2Yg027iS3Q!xw%7FS3R!uO$XQ!s]&!sZ&2S3SO3!s;-EQ!#kG$O2S3TO3O4Q2[O7O8Q!tg'!uMR!u=>Q2Zg01h]S3U!#LL%26O2S3V!tC&!tABg02Vk!s?7O5Q!vdGQ2ZQ3Ug02WO!xD$Vg02X2Q27!z'$!un'!upE!t2@!vw&BO2S3WQ2YQ!wY$Q!wT3!}5$XO3Q2Z!tJ+!tFaTQ2YQ2Z!srg2XQ3UQ3P!w]LB<S3Y!x}W!t6$!{=+FO1O2!tC&g02B`S3Z!se7f:O6!uYE!t`XX!t`03O!t`-Q!t[:;!t[0!wkA!xz$!#U/%GO2!y,&!y9&X!s5'S!v2-!}j&[!#5e$X!s,%Yg026c!sa-!s+%W!sG$!sl'PQ!s\'!t>%]O2!{M0!s$,Q2]Q2`pB2125!s+$6!s+$7i2K4__x1pB012Ki2L4__x!#qd$Li2M4__x!#I7$Mi2N4__x4!s4$Ni2O4__x5!s4$Oi2P4__x6!s4$Pi2Q4__x7!s4$Qi2R4__x8!s4$Ri2S4__p!t>%Si2T4__p!t>%T!#>M@Q2b!#@<$f5!#@4'f2O2S3\f8!#?~-=Q2@!s2&!sV-3\!#Jx'!s;$:!#nJ%3Q1D!#t&$!#CS%f;O2f=!s7,D!s7$?O!#n1'[Q1G!tM$[f7Q1\f8f9!#Db$!#Di%<!sI$[f!#F_$Q1\f;!sH']!tv,!s+J12K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!#sP%1Q2D!#q+-2I!s4&!#KU/hO2O1S3]!#DE%G!#C5,3]!#H@+iO3S3^fgQ2dQ!sS+dQ3^!s1$f9fAfQfafbp,7R_alignp,:R!#XP%16O!#Qy$8!vg5!#M|/hO3S3_!v['!#LP1g!tx%`!t@%f!w?7Q!sc-3`!sJ'!wA$ei2U3H1!#Zu$Ui2V2H!#\e$Vi2W2H!#],$Wi2X2H!#]J$Xi2Y2H!|:%Yi2Z2H!|L%Zi2[2H4!s2$[i2\2H!#Te$\i2]2H!#\w$]i2^2H!#\t$^i2_2H!tF%_i2`1H!s1$!}G%!tQ%:!s+$!#Uq5!s+$Ji2a!#Uw%!tD%a!s+$!#UwY!wHBJO3S3a!wH,pfH!w/9!sJ-o!sJ']!#VP-!t/:KO3S3b!xQ:J!xQ%c!xQ%IO!~B$d!tK&S3!t#%!u6%9f0!sk&G!#Vf&Q1Z!sA%!tH$!#Wa-f0!sM0!#oN$GO2Q19Q3e!sR$g02XPQ1GQ!t>%3O6!uc-!t~,3c!te%!uc$f0O!y6%`i2b2D!xj%b!s+%i2c2D!xp%!#[@$cg02Y!ua,EO2S3fO1g02ZN!$-'4MfFfEfCO7!$#,43ff!t[$!#{r/ei2d3A1!#7,$di2e2A0!s2$e!#u+$n20010!s#$12!s/&!u1'f2GO!sR$fi2g2Hb!s2$g!s^?0!z~$0121!sL+1!sL,123000i2h1e!t1$hi2i2SM!sW$ii2j2SG!s2$j!tiEk2H!#v}$ki2l1!$-;$l!s+$3i2m1!ty%mo").
Qed.

Lemma C_unknown_any q : unknown st q -> unknown st' q.
Proof.
  ltac2:(KReplay.run1z (kr_t_MI_WCreate ()) [] "#$l\p%1p%2p%3p%4p%5p'2p'3g005ZS10g02[nS11p,2stf0O2S12g008`S13g017mS14g008BS15g0099S16f1O3S17Q14Q15Q16p,1pO3S18O2g00CUS19g00?kS1:!sG$7Q18O3S1;g001BS1<Q1;O1O2Q19Q!sI&!sp&f2O3!sS&=Q1<Q1=O1Q11p,3st'f3O2f0!sX33!sX+>g02]IS1?g00TkS1@!sH&4O3S1AQ!s6'!t|'B!t|$0KS1Cg00SJS1DQ1AQ!s>&KZS1EQ1BQ1AO2S1FO2Q1CQ1D!sm+f5O3S1G!sV$Q!sQ&GO2!t|,6!t|%!sX-6O3S1H!t0&2]nS1If7g01Y2S1JQ16g01M;S1Kp,3mr'!v@%:!u$$7stride'Q!sC-3S1LeS1MQ1LQ!se'D\S1Np,5last'g00LTS1Og00MWS1PO1O2S1Q!s|,3cntQ1QO3S1ReS1SQ1R!sp+HmS1T!tW5!t$%Q!sA-3S1UeS1VQ1U!sc+NYS1W!sc53sc'Q!s?-3S1XeS1YQ1Xg02_ZS1ZQ1<g0000S1[!xW3;O3S1\!xZ&]Q1[!w<'@!sG/^O2!w:$^Q1N!sD$Og00SfS1_Q1_g00M2S1`Q!v'$1S1aO1S1bO1S1cO2S1dO2O2S1eO2S1fO1!z@$!tV%6g01]OS1gQ1\O1S1hQ1gQ18O1S1iO3S1jQ!s\%kO1g02`ES1lQ1fQ1kg02`nS1mQ1]Q1eQ!sO$g01]mS1n!u-%!u^%O1!sx$:Q16O1!s?$5g01^R!s9%Q1gf1!sI$f0O1O3!sZ%f1f0O3g01^o!s1$2O3i201ypB0120i211x!s1$1S1oQ1\Q1h!wh%Q1hO2Q18Q1i!s7'iO2S1pO<S1qg02aWS1rQ1eO1O6!t/$\hS1s!u9$jQ1qf7O4!s0$s!tV%g02RgS1t!{_%O1Q1tp,2st!tx+6!uR$!sF+O1S1u!s9'!sN%1S1vO3S1wQ!v5@o!sl-Q1u!u4'uO2!sr,Q1v!s>'vO2O<p,6E_tickO4S1xQ1w!u-/TAS1y!sx,y!u-7y!u-/z!s9'!u-+{O3S1|!u-D!t4-z!tn'zO2!sr,Q1{!s>'{!u-%:E_next_ridO4S1}Q1|g01_PS1~!z:%20Q1Eg00L6S21!x3%22Q1~!u&123Q1EQ21!t>$S24!sG'!u8'25!sF'{O2S26!sF$!ws/27!sG'uO2S28!sG'!sg+9!sF'vO2S2:!sF$!}m'CO3S2;O1!sI'gQ2;O1O2g02U_Q1OQ1_!}E'2<!s6'!s%/!sB&=!s,%>O1S2?O1S2@O2S2AQ1DQ21Q2<!#7+$21Q2@!~a%21g013?S2BQ2<!s<$S2CO2pB1000!s+%S2D!s['<O2S2Eg00FLS2Fg02VG!s]%f1O3pB0000i222Ha!|`$2S2GQ2EQ2F!sf'!t$/!sF$Hg01`3S2I!#7d-OQ!u7%JO2S2K!sb%!sF,!u9,!sF$L!s4%g00TKS2M!sn-!sF%N!uC3OQ2IQ1Bg00UHS2PO2S2Q!w='BO2S2R!t-'P!t9,MQ1B!s7$S2S!sw3Tp-0p-0!zR$6g01aUS2Ug01b5S2VO1g01baS2WQ!s3%25gS2XQ16Q!s+$g01cAS2Y!#=m$2S2Zf2g026ES2[!{}$O4f2Q!sF%1O2O4S2\g01c_S2]!sF$g01d=S2^g01daS2_!s;'eLS2`g01ekS2aQ2ag01fKS2bg01fkS2cQ!sQ&Q2`Q!sG$Q!sB$gOS2d!tf%iDS2e!tw$=O2S2fg01lfS2gQ!s<%!#8o&2S2hO4g01igS2iO7g00ATS2jQ2a!tW$mnS2k!t<92B<S2l!sB;`S2m!sB7f4O6S2nQ!s`9Q!uQ9Q!uL$Q2hg01h]S2oQ2fO4Q2iO7Q!t5:5O6S2pO7O7O6O8g01jG!sN,bO2S2qg01jif0f2Q1Jg00Q2S2rg00RjS2s!#=h$2rg01k[f0f2O2Q2sO3dg01lG!t[$1f1O3O4S2ti234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!|u$6i274__x2!s4$7i284__p!sB%8i294__p!sB%9!zh/Q1D!#;V$Q1[f3!#>h$f1f2O2f4O2!#C}$eS2u!{S/!}m$6!s+$7!s+$8!s+$9!#CI1IO3S2vQ1dO2S2w!#8s,4!sG,O1Q1iO3Q2vQ1BfBO5i2:7__arith!u[$:i2;7__sat17!s7$;i2<!s7&8!s7$<i2=!s7&9!s7$=i2>!s7%20!s7$>i2?5cstr4!s5$?i2@!s5$3!s5$@i2A!s5$2!s5$Ai2B!s5$1!s5$Bi2C!s5$!sq%Ci2D4cstr!s4$Di2E;!#9o+!sI%Ei2F7!#<4$!s7%Fi2G2E!s2%GO4i2H7heq_sc'!s9$Hi2I9heq_last!s9%Ii2J!sJ$cn!xY%Ji2K;!s[$!#5+$!s;$Kf6O3i2L2L!xT%Lf0!#91$1BQ1HO2Q1?!wS,7O3S2x!wS$!#Hk%!s4+EQ1dQ2xO2O!#I-38O3S2y!sN0yO!#I-,9!#I-39O3S2z!sX$g01E9S2{!#>&&2Q1;Q!#E^12O3!#E[%!s8'3O3!t>&:Q!sb'O2S2|g01G4S2}!su'8!#F4$g01RoS2~!#KV&O2O4f4O3i2M2L2!zW$Mi2N2G1!s2$Ni2O1E!s1$Oi2P1U!s1$Pf:!s}'!#OD$Q!t6'!|'$4!t]%1!#H0+!sF,2f1O4!#Mn%!uT2!sK,3f2O4!ua3!sE,4f3!sj%!vT$072!s>$8!s+$!t^30f5!t^'2|Q!v,4Q2~f6!v#+!u=/6O4O3!ud%i2Q1n!yJ$Q!t/4Q18f4O4!x,$oZ!tu$!t50O3S30Q30!t=,5!t=&f5!#Br%2|!#3-$Q30O2Q!#N4%!#MH$!#Li$YQ1XQ!#E6%}Q1|Q23Q24Q25Q26Q27Q28Q29Q2:Q2AQ2DQ2GQ2HQ2KQ2Og01`d!tF$JO2Q2RQ!#>8+1UES31!sB'!#=50Q2QQ2T!#5H%2UQ2VO1Q!#<{%!#<p$Q2Zf1Q!#<\'S32Q!#<I%!#9A?g027iS33!sh$!#;W$PO2S34g026cS35!s?-!#B~%2S36Q34O3O3g01nRQ36!#9y'qQ2!~O%!#4I$!#4^$5!#8-$!#7~$!u:&!#6K%Nf0Q2~!#L?%2!#B]$!#7B+f0fE!wb$!sm$:!s+$;!s+$<!s+$=!s+$>i2R!#6,%!#5I$R!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$H!s+$I!s+$J!s+$KO8!tv$Pf5f2f3O7!zf>!{o65f4O4S37O3!{%,37O3e!s{$M!s+$N!s+$O!t5%i2S1z!s1$S!{6%!v&%i2T1pn200112T01012112Q12Sf9f6f3f0O4!tgGf:!tW-f:O3g00F0!s]=^!#Dj$38!}2%|!#6#+!tb$U1q!ts$Ug02b5Q38!|&=s!#3v1f?O3S39!#3l%!#<8&39O1S3:Q1iO3S3;!#MnB39Q3:!}Z&3:O!#R5'pO<f;O4Q3;!}K10Q22!}Q<!#K~-GO3S3<!#K~-3<O1O2!}v5!}?@!}&/^!#C\T34Q2gQ!}B%36g01h:S3=!t:$cO2S3>O3!|w+!#En$!t5Y6Q2oQ34!sr4!#E_U!tm%2!vI$oQ!#34$34Q36O3S3?!t0+!si@?!ul$>!sS&O7O8O8!#3PNDf0Q1Nf1!vD&@O2Q1Ef2f1O2!#\#%21Q2~!~,$2S3A!#:c$3A!sV$!#6e0!#4'0!#>#/MO3fCfFO!tW%!#4:;!s+$?!s+$@!s+$!#45FG!s+$!#4;62f;f0O6i2V1!sE%V!#3O$!#A`'dQ2zO2Q1If:!}C=Z!#]s,!}I->O3S3B!#;Y%C!#_K5!sG$D!vN&DQ!#^q%3EO2S3FO!#^q/!|B$BO1S3G!~+&HQ!sO%IO1Q1lQ3FQ3IQ1mQ3CQ3EQ!sE$!~NDBQ3G!~N'G!~N0S3JQ1rQ3E!#]M$Q1s!t#$HQ3Jf:O4Q3H!~iZFO3S3K!~i0K!~i?!#KR/!#=03\!~oa!#=,$hQ3!wP$LQ!#OV0!}n'!#QM7!~,<!#Q$<p!#Q'Af!}_$L!}_,7O6!}aI!s+$!#<G$!#N{1E!#>B$1cO!}g'f3Q1[f4Q1Df2Q3@O2O2O2Q!#O#L!{%1LO3S3M!#F}%!#N|0L!#N|+3M!#N|%!u1$!~;r!#39%!~=6f9O3i2W2G!#R6$Wf0O1n20010!s#$211000!s'$i2X1o!s[$X!#?&$!sQ=!sL-O!#3,$<Q1>O1Q1If4!~d6!#Ir+[Q1FQ!#p#%!~I$O2S3Ng001[S3O!{w%!#m+&O2S3PQ1E!#m<+OQ1`!s%-!#`X$3Q!s,%RO1S3SO2S3TQ2uQ3PQ3TQ!sz,2aiO2S3U!sw$2ai!t4/V!sW$UQ3V!sW+g00N<S3!#n4,S3X!#8:'g00OWS3Y!sD/Z!sD$!z-$21f0O2S3!v#$2rg00QRS3\Q!su,!zG$2sO3S3]Q1Ef2!to&!z@/i2Y1i!z3$YS3^!t+&!sz'Q3\Q!tN,!su-_!su&!uT'!{:4YS3`!ss,3]!sv8!#Yy&!{{5!sm-a!ue$[Q1D!u4$!#Xp$Ef0!tK,O2Q3_!s[1bO2S3cO2S3dO2S3eO2S3f!wF$XQ3f!wF'J!#cL-S3!#7Y%Q2NQ21O3S3h!sX$gQ3hQ3OQ2!#o=&2S!sF&iQ2uQ2RQ3i!sx$!#q$$0V`S3jg00X<S3k!#h_+Q3jQ3k!#hN'O3S3l!#q_,0YUS3mQ!sX1m!sX3n!sX%g00[4S3og00\LS3p!s]2p!s]3q!t7&!sX$^0S3r!sX2r!sX3s!ti/_PS3t!sX2t!sX3u!sX/a6S3v!sX2v!sX3w!sX/baS3x!sX2x!sX3y!u>/dGS3z!sX2z!sX3{!sX/ekS3|!sX2|!sX3}!sX/gOS3~!sX2~!sX240!w[+7PS41!uF%9WS42g00:oS43Q10O4g00i5S44!su1!s6&!su-5!tO&!sp$Q42Q43Q16O4S46g00jQS47!si27!si38!si'6g00l0S49!sX29!sX3:!wR/mMS4;!sX2;!sX3<!ui%nfg010DS4=!sW2=!sW3>O2S4?O2S4@O2S4AO2S4BO2S4CO2S4DO2S4EO2S4FO2S4GO2S4HO2S4IO2S4JO2S4K!}E$lQ4K!#6?,11]!tG0S4LO2S4MQ1DQ4LQ2!t'$NQ2uQ4MQ4N!}_'5Q2;!#D_$4O!uq$!#<\0CO3S4P!#D_$4P!#9<%!sk$!sT7DO3S4Q!sT&Q!sT'3OQ3ZQ3e!u+$!s/$3OQ3nQ4J!s8$!s/$!u>%1BQ2vO2S4RQ2w!t4$R!#_p/J!#_p&3OQ3^Q3d!sg$!s/$3OQ3qQ4I!s8$!s/$3OQ3`Q3c!s8$!s/$3OQ3sQ4H!s8$!s/$3OQ3aQ3b!s8$!s/$3OQ3uQ4G!s8$!s/$3OQ3wQ4F!s8$!s/$3OQ3yQ4E!s8$!s/$3OQ3{Q4D!s8$!s/$3OQ3}Q4C!s8$!s/$3OQ40Q4B!uN$!s/$3OQ45Q4A!s8$!s/$3OQ48Q4@!s8$!s/$3OQ4:Q4?!s8$!s/$3OQ4<Q4>!s8$<Q4>g0028S4S!wW$!#;y%p,3sc'O2S4TQ1D!s4%!#wE,b!zJ$1S4UO2S4VO2S4WQ1Eg013\S4X!#:7&!#ww/2?!s['YO1S4ZO2S4[O2S4\!|A+!t6-`Q3R!{W']!sG-!#?C%2!s?$^Q1<!#9B%!tC-!sB%_O1S4`O2S4aO2S4!wi$4\!ut$WQ4[!s5$!s/$3OQ4TQ4V!s8$!s/$4S!}I%@ES4cQ10O1g0158S4dp,2X'O1g00D5S4eQ10p,1mO2O3S4fQ1[Q4]Q1:Q!s\&Q!sW+!s0$1X!uE%gO2S4h!t=$f!t:$[Q4`!uY+!{'$!sN$i!#4'&cQ15!tR$6SS4j!so%Q4e!{;$8!tK%k!sR1Q4j!tH'2j!s8$O3S4l!sK-!uK%8JS4m!sw&2j!s<$O3S4ng019dS4og01:>S4pQ4p!sb,4p!ux$@gS4qQ15Q4pQ4!$-3$3g00:QS4rQ4pO4g00A;S4s!sA%Q!s<&Q18g01;Z!#5%&6Q4eQ4p!$-?$!t3%g01=7g01>Rf!tu%?l!sA'!#wh$AGS4tQ!y~:1_Q4Y!z%%!s$$2S4ug01Adg01CCf0!yl%!#K/$!#^$&PO2Q4t!#@T+!$54$O2S4vO2S4wQ4u!#F}$O2i2Z1rpB012!{$$xO2S4yO2S4zO2S4{O2S4|O2S4}!xF$_!w91Q!w4+!yS'p!x-%~!sN6!x-,!w]%50!xS<!y+'O3S51!sL6!xO+!xx%52Q4oQ10Q10!s/$6!|P$!s8'!se+2{!s5$6O2S53O1Q4qQ10Q53!x]$0g007d!xJ&16Q42O4S54g00:0!x`,!#<g&O6S55Q53O4Q4s!sl$4Q!s7&p,1pg01EY!y$053Q2}!tM%!#nO%!y5%g01GT!sP$f0f!yH+!#L-/0O3S56!#L1+!#5%%!#P\$Ef1Q1Tg01JK!sl%2O2S57O1O2!#[d%:!w_&!#d@+56g01KaQ57f1O2S58!#oA$!s~$4wQ1NQ58Q1KQ57O1S59!sp+[!#69,W!sD&:!#:|$5:Q4U!tA/6Q59Q4tQ2Pg01P8S5;Q5:!td$!t8$!wl+!ux$QVS5<!u5$!#f5/2~Q1B!#N6&P!{c%O4f0!|K1SLf0Q3SO2!v]'3[!#^q$4Z!{J,[2v3!{K$[!tq%!t==2<O2O4g01SjS5=Q31Q2~!tX'@!wX,O2!|t%2PO2S5>Q2!uQ+!u@AP!u;%Q5=Q5>!s8-!wF'21Q5>!vr&>Q!$1d%J!u?'!s$7i2\3bpm!uT$\O2i2]2ip!s4$]O2i2^2!sB&^O2S5?O2S5@O2S5AO2S5BO2S5CO2S5DQ2uQ4}Q3OQ4`Q4|!s5$!s/$3OQ4iQ4{!s8$!s/$3OQ4kQ4z!s8$!s/$3OQ4lQ4y!s8$!s/$3OQ4nQ4x!s8$nQ4xfvffO1Q2up,8R!#{l%f=O!~<%CQ1E!$20,!yN$Q5;!#=L%!{2$S5EQ1E!#5p+!#T#$O!#=p+5FO2S5G!yt$^Q!#9{%E!#Te,a!sW1!#QS&S5HQ1DQ4v!w4&!#6z+`!$6p+!#6z&O2S5IO2S5JO2S5KQ3OQ5GQ5JQ2u!s/&3OQ5HQ5I!s8$!s/$4SQ5EQ5F!s8$Eg003IS5LQ2uf6O2S5Mi2_3H4!#\7$_Q5FQ5!#pU$_f3O6i2`3H4!#\N$`i2a3H44!s3$af0O!#\q$_i2b3H4!s3%b!s=%212ai2c3H4!#sa$cS5Ni2d3H4!{m%di2e3H4!$#}$e!sq+ci2f3H40!s3$f!s=+ei2g3H39!s3$g!s=+fi2h3H3!tk%h!s=+gi2i3H3!#^L$i!s=+hQ5D!y,$_Q5C!y,$!s/$3OQ4~Q5!#D5$!s/$3OQ50Q5A!vN$!s/$3OQ51Q5@!s8$!s/$3OQ52Q5?!s8$!s/$5!#s|$d!uH3!uA3!u:3!u33!u+3p,4SITEO6i2j3H3!wC%jQ4h!u0$]Q4g!u0$!s/$4SQ4}Q!|Z~!|Z'xfh!|Z4?O1Q!zPX!z-'`!z:-`!z:%k3H4!x6%k!s+$b!v6+`!s+$_!z++b!s+$dS5!#xE$!$>W$c!sU+!w]Ij!w]2!wm,j!yS~5?Q!u+{!yS+!s5$i!s+$h!sE/7X_freshO6i2l3H3!sO%li2m3H3!#dc$mf1O5i2n3H3!s]%n!tD2mQ4b!zK'a!zK'a!s8$^Q4`!s8$!s/$4SQ4fQ!#Hy-!zl~!zl-!#8H&Q!#5L$0O2S5P!#4E$!u7$!}jt!yC~5?!uE+f=f:!uN/1O2S5Q!#6z$!uT~h!yk1n!#49~!#49MQ!xA&!ue%!|XYn!u{2!v3,n!xA~5?!u;+f?!xA+Q!#5,-!uJy!~|An!~|/!s8$l!s+$m!sH-B!~g1p,4R_scO6i2o3H3!#>%$oi2p3H3!#>%$p!sS,i2q3H3!#>%$q!s=+pi2r3H2!#>%$r!s=+qi2s3H!#u8%s!s=+ri2t3H!#uU%t!s=+si2u3H!#ur%u!s=+ti2v3H!#v7%v!s=+ui2w3H2!#<H$w!s=+vi2x3H2!#5[$x!s=+wi2y3H2!uE%yf2O5i2z3H2!uc%zi2{3H2!uL%{f2!s[&xi2|3H1!uL%|!s=+yi2}3H1!u5%}!s=+{i2~3H1!u5%~f4!s=&|i303H1!s3$30f4O5i313H1!v3$31i323H1!tf$32!s[+}i332H!sZ%3f6!s<&~!s+$Vf:!s6%30i343H1!uy$34f>O5i353H1!uK$35i363H1!v$$36p,4E_mc!s`&2i373H1!ug$37p,5E_ctxO5i382H!uf$38i392H!tt%9p,7R_alignO5i3:2H!us$3:i3;2H!uh$3;p,:!#?<&1!u$&33i3<2H!to%<!sk$masksO5i3=2H!tv%=i3>2H!tu%>!zJ$aiO5i3?2H!v5%?i3@2H!tz%@!sG$li!v0&VQ1<Q3NO1ef3O3i3A2NE!sN$Af0O1i3B1si3C1e!$8A$3B!#xa$13C1112Qi3D1dpB213D!st$P!s+$Uo").
Qed.

Lemma C_known_res q v : 12 <= snd q mod 16 -> known st q v -> known st' q v.
Proof. intros R K. apply C_known_out; [| exact K]. intros [_ H]. exact (res_excl _ _ (proj2 R_align) R H). Qed.

Lemma blk_clear k x i : In k BL -> s_slots st !! bslot k = Some (x, i) -> fst (bslot k) = fst p ->
  snd (bslot k) + get_stride (MR st x) - IB <= snd p \/ snd p + 12 <= snd (bslot k) - IB.
Proof.
  intros Hk Hs Hf. destruct (is_valid _ _ _ IS _ _ _ Hs) as ([bx Hx] & Hi & Es).
  destruct SITE as [(Hml & P0 & HO & _)|(Hml & HP & _ & _ & _ & pm & ip & bpm & Hps & Hpm & Hfp & Hip & Ep & _)].
  - exfalso. destruct (ir_orph _ _ _ IR _ HO) as (r' & _ & _ & NG). destruct Hx as [a Hxx].
    rewrite (NG bx) in Hxx; [discriminate|]. rewrite (slot_start'_eq _ _ _ IM _ _ _ (ex_intro _ a Hxx)) in Es. rewrite Es in Hf. exact Hf.
  - destruct Hpm as [aipm Hpm']. rewrite (slot_start'_eq _ _ _ IM _ _ _ Hx) in Es.
    assert (NH : s_groups st !! (fst bpm, sstart (MR st pm) ip) = None) by (rewrite <- Ep; exact p_free).
    assert (Hf2 : fst bx = fst bpm) by (rewrite Es, Ep in Hf; cbn in Hf; exact Hf).
    pose proof (is_part _ _ _ IS _ _ _ i (proj2 (hosts_ok _ _ _ IG _ _ Hx) ) Hi) as P5 || pose proof I as P5.
    destruct (hosts_ok _ _ _ IG _ _ Hx) as (ax & Hbx & GOx).
    pose proof (is_part _ _ _ IS _ _ _ i Hbx Hi) as Q5. cbn zeta in Q5. rewrite (slot_start'_eq _ _ _ IM _ _ _ Hx), <- Es in Q5. unfold one5 in Q5.
    assert (U : In (bslot k) (map bslot BL)) by (apply in_map; exact Hk).
    assert (NH2 : s_groups st !! (fst bx, sstart (MR st x) i) = None).
    { rewrite <- Es. apply none_of. intros Hh. destruct Q5 as (_ & _ & _ & _ & _ & _ & _ & _ & nCD & _). apply nCD. split; [exact U| exact Hh]. }
    assert (NE : x <> pm \/ i <> ip).
    { destruct (aptr_eq_dec x pm) as [->|]; [right| left; congruence]. intros ->.
      pose proof (is_part _ _ _ IS _ _ _ ip Hpm' Hip) as P. cbn zeta in P. rewrite (slot_start'_eq _ _ _ IM _ _ _ (ex_intro _ aipm Hpm')), <- Ep, HP in P.
      unfold one5 in P. destruct P as (_ & _ & _ & _ & _ & _ & _ & _ & _ & nCE & _). apply nCE. split; [| reflexivity].
      pose proof (hosts_inj _ _ _ IM _ _ _ Hx (ex_intro _ aipm Hpm')) as Ebx. rewrite Ebx in Es. rewrite Ep, <- Es. exact U. }
    pose proof (@sep_ext _ _ _ _ IM IG IS pm bpm ip (ex_intro _ aipm Hpm') Hip NH x bx i Hx Hf2 Hi NE NH2) as D.
    rewrite !sstart_succ in D. rewrite Es. cbn [snd]. rewrite Ep. cbn [snd].
    pose proof (stride_ge _ _ _ IG _ _ (ex_intro _ aipm Hpm')) as [SGp _]. unfold IB, UNIT in *. clear - D SGp. lia.
Qed.

Theorem INVL_create : INVL X' st' L BL LS.
Proof.
  destruct E_ctx as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15).
  destruct R_masks as (W1 & W2 & W3 & W4 & W5 & W6). destruct R_stride16 as [SP SM]. destruct R_align as [P0 P16].
  assert (XO : forall rid, x_orph X' = Some rid -> x_orph X = Some rid /\ m_maplen mr' = 0).
  { intros rid Ho. destruct SITE as [(_ & _ & _ & HO' & _)|(Hml & _ & _ & HO' & _)]; [rewrite HO' in Ho; discriminate| rewrite HO' in Ho; auto]. }
  split; [| split; [| split; [| split; [| split; [| split]]]]].
  -   destruct IR; constructor; rewrite ?E_regions, ?E_next_rid, ?E_reserved, ?F6, ?F7, ?F10, ?F15; try assumption.
    + eapply Permutation_trans; [exact ir_metas|]. erewrite map_ext; [apply Permutation_refl|]. intros [rid r]; cbn. rewrite C_frontier. reflexivity.
    + intros rid r H1 H2. rewrite C_frontier. exact (ir_metalen rid r H1 H2).
    + intros rid r H1 H2. rewrite C_frontier. exact (ir_brkfront rid r H1 H2).
    + intros rid Ho. destruct (XO rid Ho) as [Ho' Hml]. destruct (ir_orph rid Ho') as (r & Hr & K & NG). exists r. split; [exact Hr|]. split; [exact K|].
      intros b Hb. rewrite C_groups. destruct (aptr_eqb_spec b p) as [->|NE]; [| exact (NG b Hb)]. exfalso.
      destruct SITE as [(Hml' & _)|(_ & _ & _ & _ & HO0 & _)]; [exact (Hml' Hml)| rewrite HO0 in Ho'; discriminate].
  -   destruct IA; constructor; rewrite ?E_regions, ?E_areas, ?E_secret, ?F1, ?F2, ?F3, ?F4, ?F5, ?F6, ?F7, ?F8, ?F9, ?F10, ?F11, ?F12, ?F13, ?F14; try assumption.
    + destruct ia_ctx as (_ & C2 & C3 & C4). split; [exact E_mc|]. auto.
    + intros a ar Ha. destruct (ia_areas a ar Ha) as ((r & ? & ? & ? & ? & ?) & ? & ? & ?). split; [| auto]. exists r. rewrite C_frontier. auto.
    + intros x mr Hx. assert (K : s_metas st' !! x <> None) by congruence. apply C_keys in K. destruct (s_metas st !! x) as [mr0|] eqn:E; [| congruence]. exact (ia_metas x mr0 E).
    + destruct ia_avail as [A1 A2]. split; [exact A1|]. intros Hc. destruct (A2 Hc) as (a & T & E & Hk). exists a. split; [exact T|]. split; [exact E|].
      intros k Hk2. destruct (s_metas st' !! mslot a k) eqn:E2; [| reflexivity]. exfalso.
      assert (K : s_metas st' !! mslot a k <> None) by congruence. apply C_keys in K. apply K. apply Hk. exact Hk2.
    + intros sc0 Hsc0. rewrite (E_usage sc0 Hsc0), (ia_usage sc0 Hsc0), gcnt_C. rewrite Z.eqb_sym. destruct (sc' =? sc0); lia.
  -   destruct IM as [Q1 Q2 Q3 Q4 Q5] eqn:EIM; constructor.
    + intros x Hx. destruct (aptr_eq_dec x m) as [E|NE]; [subst x; rewrite C_MR_m, R_mem in Hx; discriminate|]. rewrite (C_MR_other x NE) in Hx |- *. exact (Q1 x Hx).
    + intros x b Hx. rewrite X_zomb. destruct (aptr_eq_dec x m) as [E|NE].
      * subst x. rewrite C_MR_m, R_mem in Hx. inversion Hx. subst b. left. apply C_hosts. left. auto.
      * rewrite (C_MR_other x NE) in Hx. destruct (Q2 x b Hx) as [H|H]; [left; apply C_hosts_old; exact H| right; exact H].
    + intros b h. rewrite C_groups. destruct (aptr_eqb_spec b p) as [->|NE].
      * intros E. inversion E. subst h. exists m. cbn. rewrite C_MR_m, R_mem. fold last'. auto.
      * intros Hb. destruct (Q3 b h Hb) as (x & Ex & Hmem & Hai). exists x.
        assert (NEx : x <> m) by (intros ->; rewrite MRm in Hmem; discriminate). rewrite (C_MR_other x NEx). auto.
    + intros x Hx. destruct (X_idle x Hx) as [Hx' NE]. destruct (Q4 x Hx') as [E NI]. split; [| exact NI]. rewrite E_metas, lookup_insert_ne by congruence. exact E.
    + intros z Hz. rewrite X_zomb, X_nozomb in Hz. destruct Hz.
  -   destruct IL as [L1 L2 L3 L4 L5 L6 L7 L9]; constructor; try assumption.
    + intros h. rewrite C_get_head. apply L1.
    + intros h. pose proof (L2 h) as D. destruct (LS h) as [|a l] eqn:E; [exact I|]. cbn [dll] in D |- *.
      eapply linked_ext; [| | exact D]; intros x Hx; rewrite C_MR_other; try reflexivity; intros ->; apply (m_unlisted h); rewrite E.
      * apply In_removelast in Hx. apply in_app_iff in Hx. cbn in Hx |- *. tauto.
      * apply In_tl in Hx. apply in_app_iff in Hx. cbn in Hx |- *. tauto.
    + intros x. destruct (aptr_eqb_spec x m) as [->|NE].
      * rewrite C_MR_m, R_next, R_prev. split; [| reflexivity]. split; [intros [h H]; exfalso; exact (m_unlisted h H)| intros H; exfalso; apply H; reflexivity].
      * rewrite (C_MR_other x NE). apply L5.
    + intros x Hx. destruct (aptr_eqb_spec x m) as [->|NE]; [exfalso; exact (m_unlisted _ Hx)|]. rewrite (C_MR_other x NE). apply L6. exact Hx.
    + intros sc x Hx. destruct (L7 sc x Hx) as (A1 & [b Hb] & A3).
      destruct (aptr_eqb_spec x m) as [->|NE]; [exfalso; exact (m_unlisted _ Hx)|]. rewrite (C_MR_other x NE).
      split; [exact A1|]. split; [exists b; apply C_hosts_old; exact Hb| exact A3].
  -   destruct IG as [G1 G2 G3 G4 G5] eqn:EIG. constructor.
    + intros x b aix. rewrite C_groups. destruct (aptr_eqb_spec b p) as [->|NEb].
      *
        intros E. inversion E. subst x aix. constructor; rewrite ?C_MR_m, ?E_regions; fold sc' last' stride'.
        -- apply C_keys. rewrite m_meta0. discriminate.
        -- exact R_li.
        -- exact R_ai.
        -- destruct R_sc as [A|(A1 & A2 & A3)]; [left; exact A| right]. split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. intros [h H]. exact (m_unlisted h H).
        -- exact R_freeable.
        -- exact R_maplen.
        -- exact (conj W1 (conj W2 (conj W3 (conj W4 (conj W5 W6))))).
        -- intros NF Hlt. exfalso. destruct X_fresh as [XF|[X63 _]]; [exact (NF XF)|]. destruct R_sc as [[A _]|(_ & L0 & _)]; unfold sc' in *; lia.
        -- intros NF Hsc NI. exfalso. destruct X_fresh as [XF|[X63 _]]; [exact (NF XF)| unfold sc' in *; lia].
        -- intros NF sc Hin Hnh. exfalso. exact (m_unlisted _ Hin).
        -- exact R_stride.
        -- intros NF Hsc LT. exfalso. destruct X_fresh as [XF|[X63 _]]; [exact (NF XF)| unfold sc' in *; lia].
        -- exact (conj P0 P16).
        -- intros Hml. destruct SITE as [(_ & B0 & _ & _ & _ & r & Hr & Hk & Hlen & Hend)|(Hml0 & _)]; [| exfalso; exact (Hml Hml0)].
           split; [exact B0|]. exists r. split; [exact Hr|]. split; [exact Hk|]. split; [exact Hlen|].
           unfold gend, cnt_of. rewrite sstart'. fold last' cnt. exact Hend.
        -- intros Hml. destruct SITE as [(Hml1 & _)|(_ & _ & _ & _ & _ & pm & ip & bpm & Hs & Hpm & Hf & Hip & Ep & FIT & Hsc & Hstr & _)]; [exfalso; exact (Hml1 Hml)|].
           exists pm, ip. rewrite (C_MR_hosted _ _ Hpm). split; [rewrite C_slots_old; [exact Hs| exact p_not_new]|].
           rewrite (hosts_gbase _ _ _ IM _ _ Hpm). split; [exact Hf|]. split; [| split; [exact Hsc| exact Hstr]].
           unfold gend, cnt_of. rewrite sstart'. fold last' cnt. exact FIT.
        -- exact R_full0.
      *
        intros Hb. pose proof (G1 x b aix Hb) as GO. assert (Hx : hosts st b x) by (exists aix; exact Hb).
        pose proof (C_hosts_old_ne _ _ Hx) as NEx. assert (NF : x_fresh X <> Some x) by (rewrite X_fresh_old; discriminate).
        assert (NF' : x_fresh X' <> Some x) by (destruct X_fresh as [XF|[_ XF]]; rewrite XF; [congruence| rewrite X_fresh_old; discriminate]).
        destruct GO; constructor; rewrite ?(C_MR_other x NEx), ?E_regions; try assumption.
        -- apply C_keys. exact g_present.
        -- intros _. exact (g_partial NF).
        -- intros _. exact (g_unlisted NF).
        -- intros _. exact (g_rest NF).
        -- intros _. exact (g_under NF).
        -- intros Hml. destruct (g_nest Hml) as (px & ix & Hs & REST). exists px, ix.
           destruct (is_valid _ _ _ IS _ _ _ Hs) as ([bpx Hpx] & _ & _). rewrite (C_MR_hosted _ _ Hpx).
           split; [rewrite C_slots_old; [exact Hs| exact (old_slot_not_new _ _ _ Hs)]| exact REST].
    + intros b aix. rewrite C_groups. destruct (aptr_eqb_spec b p) as [->|NEb]; [discriminate| exact (G2 b aix)].
    + intros m1 m2 b1 b2 ai1 ai2. rewrite !C_groups.
      destruct (aptr_eqb_spec b1 p) as [->|N1]; destruct (aptr_eqb_spec b2 p) as [->|N2].
      * intros E1 E2. inversion E1. inversion E2. subst. reflexivity.
      * intros E1 H2. inversion E1. subst m1 ai1. rewrite C_MR_m, (C_MR_hosted _ _ (ex_intro _ ai2 H2)). fold last' sc'. intros P1 P2 Esc.
        exfalso. pose proof (g_partial _ _ _ _ _ _ (G1 _ _ _ H2) ltac:(rewrite X_fresh_old; discriminate) P2) as IN. rewrite <- Esc, (NOPART P1) in IN. exact IN.
      * intros H1 E2. inversion E2. subst m2 ai2. rewrite C_MR_m, (C_MR_hosted _ _ (ex_intro _ ai1 H1)). fold last' sc'. intros P1 P2 Esc.
        exfalso. pose proof (g_partial _ _ _ _ _ _ (G1 _ _ _ H1) ltac:(rewrite X_fresh_old; discriminate) P1) as IN. rewrite Esc, (NOPART P2) in IN. exact IN.
      * intros H1 H2. rewrite (C_MR_hosted _ _ (ex_intro _ ai1 H1)), (C_MR_hosted _ _ (ex_intro _ ai2 H2)). exact (G3 m1 m2 b1 b2 ai1 ai2 H1 H2).
    + intros rid r Hr Hk Ho. rewrite E_regions in Hr.
      destruct (N.eq_dec rid (fst p)) as [->|NE].
      * destruct SITE as [(Hml & B0 & HO & _)|(Hml & _ & _ & HO' & HO & _)].
        -- exists m. split; [apply C_hosts; left; split; [destruct p; cbn in B0 |- *; subst; reflexivity| reflexivity]|]. rewrite C_MR_m. exact Hml.
        -- destruct (G4 (fst p) r Hr Hk ltac:(rewrite HO; discriminate)) as (x & Hx & Hmlx). exists x. split; [apply C_hosts_old; exact Hx| rewrite (C_MR_hosted _ _ Hx); exact Hmlx].
      * assert (Ho0 : x_orph X <> Some rid).
        { destruct SITE as [(_ & _ & HO & _)|(_ & _ & _ & HO' & HO & _)]; [rewrite HO; congruence| rewrite HO; discriminate]. }
        destruct (G4 rid r Hr Hk Ho0) as (x & Hx & Hmlx). exists x. split; [apply C_hosts_old; exact Hx| rewrite (C_MR_hosted _ _ Hx); exact Hmlx].
    + intros b h. rewrite C_groups, E_regions. destruct (aptr_eqb_spec b p) as [->|NEb]; [| exact (G5 b h)]. intros _.
      destruct SITE as [(_ & _ & _ & _ & _ & r & Hr & Hk & _)|(_ & _ & _ & _ & _ & pm & ip & bpm & Hs & Hpm & Hf & _)]; [exists r; auto|].
      destruct Hpm as [a Hpm]. destruct (G5 _ _ Hpm) as (r & Hr & Hk). exists r. rewrite <- Hf. auto.
  -   destruct IS as [S1' S2 S3 S4 S5 S6] eqn:EIS. constructor.
    + intros s x i Hs. destruct (C_slots s) as [[Es NS]|(j & Hj & -> & Es)].
      * rewrite Es in Hs. destruct (S1' s x i Hs) as ([b Hb] & Hi & E). rewrite (C_MR_hosted _ _ Hb). split; [exists b; apply C_hosts_old; exact Hb| auto].
      * rewrite Es in Hs. inversion Hs. subst x i. rewrite C_MR_m. fold last'. split; [exists p; apply C_hosts; left; auto|]. split; [lia|]. rewrite slot'. reflexivity.
    + intros b x i Hx Hi. apply C_hosts in Hx as [[-> ->]|[NEb Hx]].
      * rewrite C_MR_m in Hi |- *. rewrite slot'. apply C_slots_new. fold last' in Hi. lia.
      * rewrite (C_MR_hosted _ _ Hx) in Hi |- *. rewrite C_slots_old; [exact (S2 b x i Hx Hi)|].
        apply (old_hosts_not_new_slot b x i Hx Hi) || (intros N; destruct N as (j & Hj & E); exact (old_slot_not_new _ _ _ (S2 b x i Hx Hi) (ex_intro _ j (conj Hj E)))).
    + intros b x aix i. rewrite C_groups. destruct (aptr_eqb_spec b p) as [->|NEb].
      * intros E Hi. inversion E. subst x aix. rewrite C_MR_m in Hi |- *. cbn zeta. rewrite slot', C_groups. fold last' in Hi.
        pose proof (X_part i Hi) as P5.
        eapply one5_iff_create; [exact P5| |]; cbn.
        -- intros Hin. apply in_map_iff in Hin as (k & Ek & Hk). apply (blk_not_new k Hk). exists i. split; [clear -Hi; lia| exact Ek].
        -- destruct (aptr_eqb_spec (fst p, snd p + UNIT + stride' * i) p) as [Eip|NE]; [exfalso; apply p_not_new; exists i; split; [clear -Hi; lia| symmetry; exact Eip]|].
           rewrite (new_not_group i ltac:(clear -Hi; lia)). intros H; apply H; reflexivity.
      * intros Hb Hi. assert (Hx : hosts st b x) by (exists aix; exact Hb).
        rewrite (C_MR_hosted _ _ Hx) in Hi |- *. cbn zeta. rewrite C_groups.
        pose proof (S3 b x aix i Hb Hi) as P5. cbn zeta in P5.
        set (s := slot_start' (MR st x) i) in *.
        assert (NSs : ~ nslot s) by (apply (old_slot_not_new s x i); exact (S2 b x i Hx Hi)).
        destruct (aptr_eqb_spec s p) as [Esp|NEsp].
        --
           destruct SITE as [(_ & B0 & _ & _ & HPX & _)|(_ & HPX & HPX' & _)].
           ++ exfalso. rewrite Esp in *. pose proof (S2 b x i Hx Hi) as Hs. fold s in Hs. rewrite Esp in Hs.
              destruct (S1' _ _ _ Hs) as ([bb Hbb] & _ & Eps). rewrite (slot_start'_eq _ _ _ IM _ _ _ Hbb) in Eps.
              pose proof (sstart0 _ _ _ IM _ _ Hbb). pose proof (sstart_mono _ _ _ IG _ _ 0 i Hbb ltac:(lia)).
              destruct (hosts_ok _ _ _ IG _ _ Hbb) as (a0 & _ & GO0). pose proof (g_align _ _ _ _ _ _ GO0) as [A00 _].
              apply (f_equal snd) in Eps. cbn in Eps. unfold UNIT in *. clear - B0 Eps H H0 A00. lia.
           ++ rewrite Esp in P5 |- *. rewrite HPX in P5. rewrite HPX'.
              revert P5. unfold one5. clear. intros P5.
              assert (NN : ~ (@None aptr = Some p)) by discriminate. assert (SS : Some (mkGhdr (Some m) ai) <> None) by discriminate.
              tauto.
        -- eapply one5_iff; [reflexivity| reflexivity| reflexivity| reflexivity| | exact P5].
           split.
           ++ intros HPs. exfalso. destruct SITE as [(_ & _ & _ & _ & HPX & _)|(_ & HPX & _)]; rewrite HPX in HPs; [discriminate| inversion HPs; exact (NEsp (eq_sym H0))].
           ++ intros HPs. exfalso. destruct (X_pend' _ HPs) as (j & Hj & Ej). apply NSs. exists j. split; [fold last' in Hj; lia| exact Ej].
    + intros s Hs. destruct (X_pend' _ Hs) as (j & Hj & ->). rewrite C_slots_new; [discriminate| fold last' in Hj; lia].
    + exact S5.
    + intros k Hk. destruct (S6 k Hk) as (x & i & Hs & REST). exists x, i.
      destruct (is_valid _ _ _ IS _ _ _ Hs) as ([bx Hbx] & _). rewrite (C_MR_hosted _ _ Hbx).
      split; [rewrite C_slots_old; [exact Hs| exact (blk_not_new k Hk)]| exact REST].
  -   destruct ISH as [D1 D2 D3 D4 D5 D6] eqn:EISH.
    assert (REGp : exists r, s_regions st !! fst p = Some r /\ r_kind r = RKGroup).
    { destruct SITE as [(_ & _ & _ & _ & _ & r & Hr & Hk & _)|(_ & _ & _ & _ & _ & pm & ip & bpm & Hs & [a Hpm] & Hf & _)]; [exists r; auto|].
      destruct (ig_region _ _ _ IG _ _ Hpm) as (r & Hr & Hk). exists r. rewrite <- Hf. auto. }
    constructor.
    + intros rid sh. rewrite E_shadow, E_regions. unfold hdr_havoc, upd_shadow. cbn. destruct (N.eqb_spec rid (fst p)) as [->|NE].
      * intros _. exact REGp.
      * rewrite lookup_insert_ne by congruence. exact (D1 rid sh).
    + intros rid sh Hsh. rewrite E_tick. rewrite E_shadow in Hsh. exact (TKS_hdr_havoc st p D2 rid sh Hsh).
    + intros b x i Hx Hi. apply C_hosts in Hx as [[-> ->]|[NEb Hx]].
      * rewrite C_MR_m in Hi |- *. rewrite sstart'. apply C_known_out; [| apply SH_hdr0; unfold cnt_of in Hi; fold last' cnt in Hi; exact Hi].
        cbn. intros [_ H]. unfold IB, UNIT in H. destruct (Z.eq_dec i 0) as [->|NZ]; [lia|]. unfold cnt_of in Hi. assert (stride' * 1 <= stride' * i) by nia. lia.
      * rewrite (C_MR_hosted _ _ Hx) in Hi |- *. apply C_known_res; [cbn; rewrite (hdr0_res _ _ i Hx); lia| exact (D3 b x i Hx Hi)].
    + intros b x o Hx Ho. apply C_hosts in Hx as [[-> ->]|[NEb Hx]]; [apply C_unknown_hdr; exact Ho| apply C_unknown_any; exact (D4 b x o Hx Ho)].
    + intros b x px ix Hx Hml Hs. apply C_hosts in Hx as [[-> ->]|[NEb Hx]].
      *
        rewrite C_MR_m in Hml. rewrite (C_slots_old p p_not_new) in Hs.
        destruct SITE as [(Hml1 & _)|(_ & _ & _ & _ & _ & pm & ip & bpm & Hs0 & Hpm & Hf & Hip & Ep & _ & _ & _ & (v3 & K3 & E3 & R3) & K2 & K1 & Q)]; [exfalso; exact (Hml1 Hml)|].
        rewrite Hs0 in Hs. inversion Hs. subst px ix. rewrite (C_MR_hosted _ _ Hpm), (hosts_gbase _ _ _ IM _ _ Hpm). cbn zeta.
        split; [exists v3; split; [apply C_known_out; [cbn; lia| exact K3]| auto]|].
        split; [apply C_known_out; [cbn; lia| exact K2]|]. split; [apply C_known_out; [cbn; lia| exact K1]| exact Q].
      * rewrite (C_MR_hosted _ _ Hx) in Hml. rewrite (C_slots_old b (old_hosts_not_new _ _ Hx)) in Hs.
        destruct (is_valid _ _ _ IS _ _ _ Hs) as ([bpx Hpx] & _ & _). rewrite (C_MR_hosted _ _ Hpx).
        destruct (D5 b x px ix Hx Hml Hs) as ((v3 & K3 & E3 & R3) & K2 & K1 & Q). cbn zeta.
        destruct (hosts_ok _ _ _ IG _ _ Hx) as (ax & Hbx & GOx). pose proof (g_align _ _ _ _ _ _ GOx) as [A0 A16]. unfold UNIT in A16.
        assert (RS : forall d r, 0 <= r < 16 -> d = r - 16 -> 12 <= r -> 12 <= (snd b + d) mod 16).
        { intros d r Hr -> H12. pose proof (Z.div_mod (snd b) 16 ltac:(lia)) as Db. rewrite A16 in Db.
          replace (snd b + (r - 16)) with (r + (snd b / 16 - 1) * 16) by lia. rewrite Z_mod_plus_full, Z.mod_small by lia. exact H12. }
        split; [exists v3; split; [apply C_known_res; [cbn; replace (snd b - 3) with (snd b + (13 - 16)) by lia; apply (RS _ 13); lia| exact K3]| auto]|].
        split; [apply C_known_res; [cbn; replace (snd b - 2) with (snd b + (14 - 16)) by lia; apply (RS _ 14); lia| exact K2]|].
        split; [apply C_known_res; [cbn; replace (snd b - 1) with (snd b + (15 - 16)) by lia; apply (RS _ 15); lia| exact K1]| exact Q].
    + intros k x i Hk Hs. rewrite (C_slots_old _ (blk_not_new k Hk)) in Hs.
      destruct (is_valid _ _ _ IS _ _ _ Hs) as ([bx Hx] & Hi & Es). rewrite (C_MR_hosted _ _ Hx).
      pose proof (D6 k x i Hk Hs) as B. cbn zeta in B |- *. destruct B as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8).

      assert (OUT : forall o, snd (bslot k) - IB <= o < snd (bslot k) + get_stride (MR st x) - IB -> ~ (fst (bslot k) = fst p /\ snd p <= o < snd p + 12)).
      { intros o Ho [Hf Hin]. pose proof (blk_clear k x i Hk Hs Hf) as D. unfold IB in *. clear - Ho Hin D. lia. }
      destruct (is_blocks _ _ _ IS k Hk) as (x' & i' & Hs' & Hoff & Hn & Hfit). rewrite Hs in Hs'. inversion Hs'. subst x' i'.
      pose proof (stride_ge _ _ _ IG _ _ Hx) as [SG _]. unfold IB, UNIT in *.
      assert (K : forall o v, snd (bslot k) - 4 <= o < snd (bslot k) + get_stride (MR st x) - 4 -> known st (fst (bslot k), o) v -> known st' (fst (bslot k), o) v).
      { intros o v Ho Ko. apply C_known_out; [apply (OUT o Ho)| exact Ko]. }
      split; [apply K; [lia| exact A1]|]. split; [apply K; [lia| exact A2]|]. split; [apply K; [lia| exact A3]|]. split; [apply K; [lia| exact A4]|].
      split; [exact A5|]. split.
      * intros Hr. destruct (A6 Hr) as (B1 & B2 & B3 & B4 & B5 & B6). split; [apply K; [lia| exact B1]|]. split; [apply K; [lia| exact B2]|]. split; [apply K; [lia| exact B3]|].
        split; [apply K; [lia| exact B4]|]. split; [apply K; [lia| exact B5]| exact B6].
      * split; [intros Hr; apply K; [lia| apply A7; exact Hr]|]. intros a Ha. apply C_unknown_any. apply A8. exact Ha.
Qed.

End CREATE.
