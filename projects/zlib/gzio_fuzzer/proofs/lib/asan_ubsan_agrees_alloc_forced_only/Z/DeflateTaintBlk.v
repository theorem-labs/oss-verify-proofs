(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/DeflateTaintBlk.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and numbers changed; 2 of its 660 lines of code are new or changed and 2 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/Z/DeflateTaintBlk.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 4 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import FlushBlockModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import Trees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateOverlay.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflateRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeL1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeG.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflFast6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeFB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeI1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeI2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeLF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeL2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintBits.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintLz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintTally.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_DeflateTaintBlk () := KReplay.lz_vm "#%QhI99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<DeflateState5cstrm00!t1~=d!s3%_state00C!t9p=RefDeflSafeI12DCI47Corelib4Init5Logic3and!tH~!tH$DI!t,~2SV!u6s?!wk&TaintBlk3CFGI!t0}Rel3INV!z%s!vE'ateRel3dwf!t0{!xV'X00!yz82eq!s@/7Numbers7BinNums1Z!x/s!|t09ds_w_bitsK!tQ?2!sD=8positive01!sKG3!uC~<ds_hash!uF$C56Stdlib6ZArith6BinInt1Z2le!ub@1!tp~;ds_strategy!t5q6ZIface7Z_FIXEDC!|<~8df_wsize!zV~!zV%!t3$!x6;3pow!z0G2!v&~!v&$h!v&~!{=0!t6u!uC16df_lbs!uA~>ds_lit_buf!xJAsubC!#6+66eq_ind!{E~!{E%mask!{E~!{E%!t3u!z[6!u@~!z[0!uC~!uC$9!|x$hift!uD~=!|y+!t7$!z]<div!sC=add!yQ~9MIN_MATCH!~i~!~i$wsz!~i~>ds_windo!#85Bmul!u`~!u`$p!#5K~eCds_pending_buf!#7m~!|8+symen!zE~e:ds_sym_e!#73~el5df_w!xnr!#Aa&arr_len!#85~!{J+!vB~!vB$pl!u=~7ds_prev!u;~!u;$h!u;~!u;$hea!zl~!zl%bl!#63~!#3Q0!uB~l;df_strstar!#<`~!#M$%!t5%!#Nq<t!#8Q~6df_ins!~g~9ds_inser!u>~el7df_loo!#Cu~<ds!t1$a!|Y~!|Y+sl!#3x~5df_hw!vJ~=ds_high_water!uAy!#\L$5dx!uAt!t016sv_ai!#;r~;cs_avail_!t5~!#8U$strm!vK~17sv_aou!#65~<!vL+!t6t!xg2dx_op!uA~e:ds_opt!#Bit!w[2dx_sta!#PL~=!yr$atic!uC~!uC$5dx_m!#?O~?ds_match_length!t9~9MAX!#R/~!vP,p!#By~>!#GK%!vOx!#=~4p!#OE~!#E?0!#4x~!~]%!t8&!xn~18dx_pout0K!t3p!#tZ71!#FG;>pow_pos_nonneg!#ro74True00!sj<:pow!sf&K!sf19Datatypes4list02I4!sj&9micromega:ZM!s1';!t#%!uz$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol!#sb>1Z03!t6K2!vP<3nat!sEC1!vBN1!wbB1I!sFA!wV76VarMap1t!ug8!sD,1!sD@!y+7!sD,!tF75Tauto8GFormula08I!w5C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!u`8!t|35!sJF3!sJF4K!ulL1!{5>5PExpr!sI8!st13Op2!tg8!sp2!zs=!vb%!zH=6option!~-F!tZ$1!x:<8B!up&!sH6!|/-CZ!sT$Checker_soundK!#5Y62eq!|/?bool00K!sFA1!tZA=!tZ0C!{y<4find!wKE4!#40J5!sOK7!tCE5!#?K~5df_tl!tSE3!ySI5!spE7!#82=N02!#m8<leb!#IL~MIN_LOOKAHEAD!zT=prod!$6'~tBlk3fwkC!#:B;fstK!tmA!$-Zq9!tm&Lz:slide_hash!wn>t!wn~e?set_block_!#c;~tate<set!#dK~!#dK&!uI$!#NE$!t9~!t9$:set!#njw!#p|%8arr_blit!t+x6wrap32!#M#~!#Ro'!wP~!wP$>ds!{,~!{,/!xb$!#hev!t408set!#sEu!t25!#hat!#56+?!#56+_loop!#5;;6to_n!#\Tr>!#8U-Lz3fws!$5478!$54$_r!u}{@fill!$'=&high!t7~!t7,!w7$!}#~!yS$!#koy!#5U-fil!#\p~8WIN_INIT!t2q!#?j2Dfwk_!we~!xv0;!t7-!$P4~el3REL!#CE~!t2$WHI!wc~Blk3PBC!t0~Blk4SYMB!vE~Rel3HWI!#5673no!#:H~8ds_leve!}[~!$$~$ym_next!vd~Rel5iv_ss!t2~!t2'l!t2~!t2&w!t2~tRel6iv!$+0t!t337iv!$&}u!vM7m!vM~!u@$r_clean!u@~Rel5!t2%!~g76eq_sym!tN~Rel?!tN$_eq_fieldT!#T#<s!#qBr5Trees=tr_tally_dis!#5Or!#[3%Fast68ins_co!#sX~e=set!$2Yz!uC06st!$74u!vM0st_no!#36~!#<X$FREL!wX~!#Wl$!#:&wA!uA/TallyA!{20_r!#<Sr@!v[0its2Bx!uJ~!uJ%INV_!}Z~!t@5C!vd1shap!$ap~@set_dyn_dtree_fc!t:~!t:+l!t:~!t:&?set!$G-|!w}55td_pb!t4~!t4+!vUs!t4:d!#fc<eqb!#r273an!#hNs!#=H2Arel_!#9^}!t>4INV!t>1!#y>E:!sJ<!#zr$2!$x58or!#uI3!s@,1!s@<2!#u1'!wp&:!s,%_dec;Z_lt_le_dec!tC26Specif7sum!#vl$!#A3;4and!#lE~Ads_max_lazy!#eX$!tY<9andb_pr!#`,>leb_le!y,~RelD!zE'!$;H|!tA34r_g1!#7D~!uE~!uE6D!|g'!tA}:!tA&BlkC!%2I&fas!#j/':!uV|Blk5TallyG!tF6_rel!z|<8max_spec!$id=ax!#42E6!|/=of_na!$YA34Znat5Z2Nat2id!%,_9x!#{E~tBlk:!#bY$elds!$+f9x!#9Y~tRel@!~:'!#xMx!#FE3<!t>$!t:x!#3J3HWI4!t1~Rel:HWI4_!$w+u!wm4!#3G&!wm~!wm/=rel!#?\z!t;4:rel!#35%!$4sA!#{X~9!#y4%_!#7?q!$pm-ge!x#r!#mp,updat!$-1Bmi!#\o89False_in!#G0<8min!#7S$!{P~el7aeq!vFu!#_r3r_wi!#`~~Rel=!#6Y&!ykv!t:4!~~'!t:v!}f4@rel!#@X}!#~\1?!{?-!#Y^t!#p?3!ws~!ws'4r_m!#`^~7st_dist".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* gzio: every strategy 0 .. Z_FIXED (the kit had ds_strategy s = 0) *)
Definition CFG (s : deflate_state) : Prop := ds_w_bits s = 15 /\ ds_hash_bits s = 15 /\ 0 <= ds_strategy s <= Z_FIXED.

Lemma INV_of_DC c0 s : DC c0 s -> CFG s -> INV s.
Proof.
  ltac2:(KReplay.run1z (kr_t_DeflateTaintBlk ()) [] "#%'Qp%1p%2p%3p'2g0000g001Sg003>f1f0O2g004]S10g0058S11f1O1g006WS12f2f1!sH$88S13f2!s@$9ZS14f3O1pB1000f0Q11f3O1Q!sj$;>S15f4!sP$<`S16f4O1Q12f6f5O2Q13f6O1Q14f7!sg'!sm,5!sB%6f7!sY%9f8!sY%9!t+'>AS17g00>[S18g00?9S19f:!t<$@^S1:g00A<S1;Q!s%$g00AaS1<O1O1S1=O1S1>O1S1?O3Q10Q17Q!sl$BFS1@f:O1Q!s@&g00CnS1Ag00DJS1Bg00DhS1Cf:O1O2Q1AQ!s2%g00FOS1DO2O2O2Q14f;O1f!t#&Q19f<!sz,!s;'@f=!s;/AQ1BQ1Cf=!t$-!sG$!s{+!s`->!s`7>!s`->!s`+Q14f?!t[/@f@!sd7A!sd-A!sd+g00GlfBf;O2!vD+IQS1EfB!ul$K6S1FQ!w5$KSS1GQ!w&'HQ19fBO1O2O3g00L8fCf<!sk-M]S1IfCO1Q1FQ1HQ1@fC!sT+OEfDf=!sT-PhS1JfD!sT'g00RRS1KQ1@!s;%:!tF%2!sf&RoS1L!w@&EO1!s0$!us%EfF!sk'f0O2S1MO3i201zpB0120f2Q1?f8O6!sV,E!tq,?O2S1NO3Q!t'&@!ss%!t'+IfGO1Q1MO3!st/5!st,I!sW%!si0G!si0JfH!t>,Kf0!uQ1!s}/6!s},J!sk%!s[&Q1?!v/4SKfHfA!vo-U0S1O!t:%KQ1E!s0%!s[+3g00VUfIfB!sY-X:S1PfI!sY&I!s0%!sY0YbfJfC!sY-[HS1QfJ!y@$]1S1RQ1Kg00]NS1SQ1@!s@'kS1TO2!ss,Q1TO2!vB/K!vB0QfLO1Q!ss$Q1Sf0Q!sd8!vJ&0Q1?f:!vJ,Q!ss%!sc&!vJ$!sd7g00_PfLfE!uD-a3S1UfL!u&$b]S1V!w6$EfL!uw+c:fMfF!sY-d]S1WfMO1Q1VQ1J!s0%:Q1GQ!|9-XO1S1Y!si&fLfNfG!si-h2S1ZfN!si&KQ1J!s3%!u#,:Q1;!ss+[!sn&iXfOfH!sn-k:S1\!s1%lWS1]fO!sd%!u<'O!u<+n<fPfI!sa'Q!s\'o^S1^fP!s\%E!s/$3g011AfQfJ!sT312cS1_fQ!sT%I!s/$3g014FfRfK!sT45hS1`fR!t`+JfRO1Q!v3'17RfSfLO2!#4_'g019:S1afSO1O2g01:aS1bQ!s7%!{p'!w-+GQ!w&%c!vA%dO1S1eO2S1f!#59$1;=fTfM!t-1<`S1gfTO!#5l&!s2$Q1a!s9%!s]$>EfUfN!sF&Bg01?iS1hfU!tb&AQfVfO!sE&SQ1afVO1Q1hfV!w@1V!sw+C3fWfP!tV1DUS1ifW!sY%bQ!s2%!uY1!uG$jO1S1kO2S1l!st&F>fX!st%AQ1ifXO1Q1UfX!tl&G`fZfYfP!#8U,g01ICS1mg01JjS1nfY!vO%o!tI&oQ!vP+LMf[fZfQO3!sa+N1S1pQ1nfZO1!t2&OYf[fS!x\'g01Q<S1qf[O1Q1B!xH$Rbf\fT!sH-TFS1rf\!sH,Uof]fU!v21WQS1sf]!wb+!s2$g01Y<S1t!tp&Zaf^fV!s^1\CS1uf^!s^+!s2$Q!sY+]mf_fX!sY1_QS1vf_!sY%!s=,a;S1w!s='!xM%!sL$Q!s<,!{,$_!{,'2!t2&baf`!t2%!{g%wf`!ub&!s8'vfa!s8&!#AG$g01dFfag01ejS1x!xf$!z|$y!w[$BQ1HO2S1z!tj%!sB$!s?'fO2!#B9-S1{!sK'!sY$|g01fRS1}g01fnS1~!t&%f1O3pB0000i212HapB0121S20Q1|Q1}!si'!t'/!sF$1Q!tl&kO2S22Q!ta,k!ta,l!ta223!s|'!tL%k!tL,!tF'4!tF1l!tF35p-0p-0!v[$8g01gRS26g01h2S27g01h^S28g01iJS29!sI%j3S2:!s1&\S2;!s1%k=S2<!#6U%S2=g01k[S2>!sC%lDS2?g01lcS2@!sH%AO3Q!sE$Q2@O2S2BO3S2Cg01mBS2D!x]$mnS2EQ27O1O3S2Fg01nNS2G!s8$g01nnS2H!t-%oLS2IQ18O1f1Q!s;$!s+'!s<&2!s63g01ojS2JQ18f2O2S2KO4O4f2!sH'O4O4S2Lg020HS2M!s:$g020fS2Ng021JS2O!s;'25S2Pg022TS2QQ2Qg0234S2Rg023TS2SQ!sQ&Q2PQ!sG$Q!sB$48S2T!sB7f4O6S2UQ!s`=\S2V!sB:5@S2W!v4$25kS2X!xH$BO2S2Yg026NS2Zg0275S2[!sA$;Q1GQ1=!#3}$S2\O4g027XS2]O7S2^Q!tq:5O6S2_O7O7S2`g0288S2aQ2QO1Q2N!sX7Q!u$9Q!t{$Q!t[&<O2S2bg028ZS2cQ!u4&!#:&-!s%5j!u1$!s$-S2dO1S2eO1S2fO2S2gO4Q!uE%hQ!ts+hO8O8g029A!te,RO2S2ig029cf0f2g02:Ug02:oS2jg02;OS2!}D$7Q!s6%of0f2O2Q2kO3dg02<!u<%Bf1O3O4S2li224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!}s$5i264__x2!s4$6i274__p!sB%7i284__p!sB%8S2m!}}/Q10f!#6o+f!xF$nf3O!{N$o!#6%$f1Q2f!#66&f2!s3$!#3b-!~~$5!s+$6!s+$7!s+$8S2pf0!#7\+f!#7\$f!#7\,f!#7\'S2q!#3~&!sP$O2S2r!sU&Q1EffO1f6fPO6i297__arith!v#$9i2:7__sat20!s7$:i2;!s7&1!s7$;i2<!s7&2!s7$<i2=!s7&3!s7$=!#8a&EfaO!uc%eQ1yQ1{Q20Q21Q22Q23Q24Q!#5Z0!zL$6Q27Q28Q29!s5$!#4U$?!s%$@!yy%sO2S2t!sG'AQ2BO3O3Q2DO2!se4:!s+$=Q2tO3S2uQ2C!sP+!#55&O3S2vQ!#52%!#4p73Q2KO4f!sC<!s63JQ18f3O2S2w!#4z$xf3!#53+S2yO4S2zQ!#51%!}k<!#417Q2_!s@<!#38;6O6S2{!#38$|Q!#33_bQ2cg02=:S2}Q!#3D+G!#IB,2~O2S30!#3I,!#:8$3!}Q$!~m$!tR`30Q2cQ!#3a+32!su,!u2D!td-;!s%C>!#552!#5='33O2!tM+4O8O8O8Q2iQ2l!#3u$!#3i$!#3`$!#3X$!#3P&>4__x!#OK$>!#3V$!#3N$!{n310f!#F_+f2O2S35f4!~9$36!#3N'1Kf!#Oj,S37!#3]'3!},$S38!s6+33!#3m3!#3s6>!#3y/39f0Q2qQ!#3C2Q1O!#3J%MfPO8!#3A$!#36$!#3'$!~x%!~m1O!~m$33!~mK2F!}M,L!|=D`!{?e!y3'?!xL-:!s}+3:!xUK!xG/S3;!uK1!#8T+!#]b$!#8T%1?!#8TI3<!wY49!wR&YO6!wPI9!#Hz$?!#7?]!#7#%g02=]S3=!s1%>FS3>!sW$HO2Q!#E?$BO3O3S3?Q2DO2S3@!sp4u!#7S0;!s+$<!#Vh+!sp1!#7d3!y:,!#6QD!#5Sh>oS3A!s7$X!ub'S3BQ30O3S3C!#59I!#4dZGQ2e!#42$!vm$E!zg+F!#45L!#4,4S3G!x_3!#3m-VQ1Hf2O2O3Q!#3X-DO3S3H!#3[TI!#3[:U!{/&I!#3[LU!#3[$D!{1>Q2mQ2p!tB4I!t;&O!|DKI!#@]U!#?@3!#MB2x!#?E%O4S3J!{#~!{#+Q!#=O/=O2S3KQ!#=2kK!#=21L!#6=+4!z__Q!#:$5!x/$Q1P!x6&LfO!yKKP!#:$DQ3;Q!#6i5@!t;&U!yKK@!#6iQ!#;;~!#;;?:!#QG&!#CL$3MO1S3N!#;P,O!x9,O!#;PV!#;M:3N!#;M,3N!#;MH!w_4Q!w_&J!w_KQ!xr%N!w_~!w_k2dO1S3PO2S3Q!wU+R!wU,R!wUpP!wU/P!wUZJ!wU&N!wUKJ!wU%P!#?ydQ3=!s+$!#?o$Y!#>}7!#?iIX!#?dM!#P&-!s+%K!#O]-!s201Q2yO4S3S!#8?~!#8?'!#@;%!#8?$cO2S3T!yr'YO2!#8GiT!t8$!z],U!z],!#@$aV!#@$?f2!u<&!#?}+PO3S3WQ!#@$VX!{/9Q1W!{6&HfN!#9[JW!#@$D!{8X[!{8_;!#G{Q!za~!za6}!u]$TQ31O3!za'[!zaN!z4-!#;?U!#UgB3M!#Ug:!#;x$Y!#;s'!{W_!#HV@37!v0&Q3W!{X,Y!#U1T!{O;Z!{O&G!{OMZ!{O%Y!#B+?GQ!#Im<\!sm$]ffO1O2f6fF!#IuL!sa'a!{9$!|{Qv!#PI~!#PI5Q30!#P'Uh!ycyf!#O3%38!#5|TZ!x7A^!x7+E!x7S^!x7&!#M{Z!#MY~!#MY,3K!x7KL!x7jQ!w;6I!w;/_!w;+D!#LvL!sa'!w;FQ3VQ!#;e<!so%`!tR+C!#3DL!sa'!}x-g02?RfafZO2!xr>!wU$!#:Q$!~#,J!{C$O2S3[!#k#Z!xm@YQ2ZQ2b!#@u'\!#k::3O6S3!y8/3\!xjH7S3^!{D'!#f}&0O2S3_f!wj$n!}Y47S3`f0Q!$2f$!wT$fO2!s2&fBO3!wMC!#s,$a!wG%!xn=!w46!w&E3\!uvNS3aQ18Q3_!u\2S3bf0Q1h!uG$@O2!uGIh!uGF!yX7!#I2&1!#H~+!y`Z3\!#3RDZ!#pP,!#l3%c!#?'&7S3d!v],d!#3AHS3e!uP&10Q3_Q1Af0f1O!$Gp%2nQ1Af1f2O2!$,e/!#8;%S3ff0!y]+g!w7$A!yXE!$Gu'g!}|&1A!s2&!yn+!wO>!#7u21!#G-&3@!#Ei+!wf8!#w554!s65!~q$4O2!#_J$gf4Q!#w>$!~~[{!#w#T7O6!x>%h!#9s^g02A4!yO&3cO3S3iQ2Z!#Gb%3BQ3K!#GOLL!#GOH!t0&E!#FVYi2?4__x!s@%?!#@#>!zn$f4!#5J+3O2S3jf5!#uI$k!$%-$!zx%!#h^%3!{;%7!xM$!$&1%!sK$3f4!#9@$2!#@iK?!#GA?!#@l%h!s,%!#6W$6f?fPO9!#4:ES!{k&!#4A'!ti$!{uB!{x9!$%N8s!#O7%3?!#O03!#WE>!|0,wO4f4!$$s0!|6%!$6O+!#87Ch!#B5c!#5a,2~!#5a$l!#WAJ!#7#<!}G98O6!#X?blQ2cQ!#rMW!#8|^!}A,!}C&!#E%U!}?0i2@4__p!$#y$@!z;9!}5$f1f3!#9;$35!$]-$!}0$5!}D&4!#Yz,5!}D&!~&'5O2Q1Af5!{_$!}L:!}XP!s+$@!#A'%i!}M%lO2!}m2U!}t0i!}m&=f>fIfPO<!#:tKi!#:t,i!#Zs&!#:p>Q3^Q!#Br'mQ1nff!#Ux$m!#Bz$3mf<!#BvJ!se$a!~@%!#hw~!#hw_Y!#G6'n!{Meg02AWg02B>!z:$Bg02Ba!$>k$3!{c0!$&iTo!#ik:1BO3S3p!{D%Q1bf2!yg$!zj4!zX1!#Ro'q!#9%3q!z+&:!#ivD!y~+q!y~'b!s2&!tR&!y~>oQ!tJ6r!tJ&9!tJNr!tJ-r!tJH1!#J-V!#GP`!$E&-;!$Dm'S3r!#__+7S3s!#GZ+s!#K9Dt!sz$!#GQ'Q!ss$!#GR-!s8&!#KW0uf0Q1s!w-$8!#KWD!w++s!#3P,!s2$!t'&!xP>tQ!t;%u!t;$7!t;Nu!t;-u!t;IeQ!#Iw$DQ1C!t>$T!#IsMC!t>-!s2$!$jj%!#4dE!y_m]!yy?UO7!#T?U!#F/30f1!yH%!#M]$!#TB7!#Dx7f6O4!vmC!vj%wf!#Qs&!#Xs$!s6$!#4T%v!#XbA!vn6!#8VE!}5@\!#841w!#9'C!#A<9!s_,3nO8!#C]]!#N@<!xS2n!#AYQ7!vd,3p!#8n%2!w@&xQ3x!xY%!#8w&0Q3j!$B5$!#kS'!$]X+!#92@!$NJ-gO1Q1wfg!|N%VQ1J!s9%Y!t$%!s@$!sN&f5f6f7!#8$/!yX0i2A!$Mc%!z%%A!$\C$Q3v!yb'vfbO!$_O-!~n>aQ!#Yq$p!#@R'f;!#YvJp!#@G-OOi2B3H1!s\%Bi2C3H1!#aW$Ci2D3H17!s3$Di2E3H1!uT%Ei2F3H15!s3$Fi2G3H1!uK%Gi2H3H1!x2%Hi2I3H1!te%Ii2J3H1!$Py$Ji2K3H1!$Q?$Ki2L2H!tO%Li2M2H!tN%Mi2N2H!tM%Ni2O2H!tL%Oi2P2H!tK%Pi2Q2H!tJ%Qi2R2H!tI%Ri2S2H!tH%Si2T2H!tG%Ti2U2H!tF%Ui2V1H!s1$Vi2W2E!t,%W!s+%i2X2E!t3%Xi2Y2E!t3%Yi2Z2E!t3%Zi2[2E!t3%[i2\2E!t3%\!sD%!s>%!s8%i2]2C!#IA$]i2^2C!$Vd$^!%$x$n20010!s#$12!s/&!sF$Vi2_2C!$WF$_!sRE`1V!s1$`i2a1X!s1$ai2b1D!s1$b!sgC!t/Ec1s!s1$ci2d2c!s=%do").
Qed.

Definition PBC (B : Z -> Prop) (s : deflate_state) : Prop :=
  (ds_pending_out s = 0 /\ forall i, 0 <= i < ds_pending s -> B i)
  \/ (cs_avail_out (ds_strm s) = 0 /\ forall i, ds_pending_out s <= i < ds_pending_out s + ds_pending s -> B i).

Definition SYMB (B : Z -> Prop) (s : deflate_state) : Prop :=
  forall i, ds_lit_bufsize s <= i < ds_lit_bufsize s + ds_sym_next s -> B i.

Definition FREL (s1 s2 : deflate_state) : Prop :=
  exists W C B bnd ms pm,
    REL W C B bnd ms pm s1 s2
    /\ (forall i, i < WHI s1 -> W i)
    /\ bnd <= ds_strstart s1
    /\ PBC B s1 /\ SYMB B s1
    /\ HWI s1.

Definition FREL0 (s1 s2 : deflate_state) : Prop :=
  exists W C B bnd ms pm,
    REL W C B bnd ms pm s1 s2
    /\ (forall i, i < WHI s1 -> W i)
    /\ PBC B s1 /\ SYMB B s1
    /\ ds_level s1 = 0.

Definition DREL (s1 s2 : deflate_state) : Prop :=
  exists W C B bnd ms pm,
    REL W C B bnd ms pm s1 s2
    /\ (forall i, i < WHI s1 -> W i)
    /\ (ds_level s1 <> 0 -> bnd <= ds_strstart s1)
    /\ PBC B s1 /\ SYMB B s1
    /\ HWI s1.

Lemma DREL_FREL s1 s2 : DREL s1 s2 -> ds_level s1 <> 0 -> FREL s1 s2.
Proof. intros (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH) L. exists W, C, B, bnd, ms, pm. repeat (split; [auto|]). exact HH. Qed.
Lemma FREL_DREL s1 s2 : FREL s1 s2 -> DREL s1 s2.
Proof. intros (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH). exists W, C, B, bnd, ms, pm. repeat (split; [auto|]). exact HH. Qed.
Lemma DREL_FREL0 s1 s2 : DREL s1 s2 -> ds_level s1 = 0 -> FREL0 s1 s2.
Proof. intros (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH) L. exists W, C, B, bnd, ms, pm. repeat (split; [auto|]). exact L. Qed.
Lemma FREL0_DREL s1 s2 : FREL0 s1 s2 -> DREL s1 s2.
Proof.
  intros (W & C & B & bnd & ms & pm & R & HW & HP & HS & L). exists W, C, B, bnd, ms, pm. split; [exact R|]. split; [exact HW|].
  split; [intros X; exfalso; exact (X L)|]. split; [exact HP|]. split; [exact HS|]. unfold HWI. rewrite L. apply HWI4_lvl0.
Qed.

Lemma FREL_clean s1 s2 : FREL s1 s2 -> clean s1 = clean s2.
Proof. intros (W & C & B & bnd & ms & pm & R & _). exact (r_clean _ _ _ _ _ _ _ _ R). Qed.

Definition FLUSH_BLOCK_REL : Prop :=
  forall W C B bnd ms pm s1 s2 last,
    REL W C B bnd ms pm s1 s2 -> fb_entry s1 last -> fb_entry s2 last ->
    SYMB B s1 -> (forall i, i < WHI s1 -> W i) -> ds_block_start s1 <= ds_strstart s1 ->
    let s1' := tr_flush_block s1 (fb_buf s1) (fb_len s1) last in
    let s2' := tr_flush_block s2 (fb_buf s2) (fb_len s2) last in
    REL W C (Bx B 0 (ds_pending s1')) bnd ms pm s1' s2'.

Definition fwk (s : deflate_state) :=
  (ds_pending s, ds_pending_out s, ds_sym_next s, ds_lit_bufsize s, cs_avail_out (ds_strm s), ds_level s).

Lemma fwk_fws s : fwk (fst (fws s 32768)) = fwk s.
Proof. ltac2:(KReplay.run1z (kr_t_DeflateTaintBlk ()) [] "##92p%1p'2g001SS10g02C?g00]NS11g00@^g00KSS12Q!s%Lg00AaO1!s$AS13g00RRS14g00IQS15f0O1g02C\O2O2g019:S16f0O1O2g02:oS17Q17g00>AS18g02EES19Q!s%-g00>[S1:Q1:O2!s'7S1;g02EeS1<g02GGS1=Q10Q1:Q17!si$0!sM$f0g02GdS1>!s8%g02HDS1?!sL$0g02IgS1@Q16g02JDS1Ag02KoS1Bg02MWS1Cg02OBS1Df2g02PhS1E!sl$0lWS1Ff2O1g00DJS1GQ!s5%Q13g02RFS1HQ14Q13Q!s/&4g00a3S1I!s[%1?iS1Jf2O1O2Q16!s/%O1S1KO2O1O6O2S1L!sb%g02SbS1MQ1L!t-$!sG$2S1N!s~$6Q1N!s='2S1O!sW%ULS1PQ1O!s@-QO1S1Rg01<`S1SQ1Q!wU&W6S1TQ1QQ1RO2Q1Qn010!s#$20101O1!tS$1Q1K!tI'4Q!vl'f2Q1KO4!sX00O3O1Q1<!uH$3f0Q1@!tv%f1!t[&Q1Sf1!un%7!s%$8Q1;Q!x6$X\S1Ug02Z@S1V!wj%f0Q1TQ1AQ1BQ1CQ1Df3Q!wK$Q1Ff!t9$G!s0+!w3+!w<,Q1I!sB%Jf3!w2'!s/$!s&&6O2!sR'M!sk&!sB%!u'&!s9'S1W!s:&P!sM,2S1XQ!s?%X!vU1S1Yg02[dS1Zg02]LS1[g00M]S1\Q1YO1S1]!xt$2cS1^!s8$Q1]Q15!sC&_O4O2Q1ZQ1[Q1_!y{$o^S1`!sP&_Q!sH%!w/%3!w/%g02:US1a!vk%!yg%S1bQ1bi201bn0112001020000pB2120!wA+Q1UQ!w7'!ww$6!w801!w8,1!w8+1!w8>!sB$J!xT'!xi$!{D%c!{D,d!w>+Q1d!w?-S1e!{?'e!w/-f!wC%Q1f!s;-gO1S1hQ1SQ1g!t:%TQ1gQ1hO2Q1g!wY3i!vp'\Q1iO1S1jO1Q1^!s3$Q1j!wE$!s>$kO4O2S1l!sV'kO1Q1`Q1lO1Q1kQ!sF%!wC%1O1O3S1meQ!s&$!vn+?!sq&n!sM-!sF/!#4\'!|Y&Q1n!|w'c!|w+!|Y'!sd'!xJ'!vm$!x?-1!x?6=!#5G']lf0!sy%!su&0!su$i211spB0121o").
Qed.
Lemma fwk_read_buf s off n : fwk (fst (read_buf s (RB_window off) n)) = fwk s.
Proof. unfold read_buf. destruct (_ =? 0); [reflexivity|]. unfold fwk. dsr. destruct (ds_wrap s =? 1); [|destruct (ds_wrap s =? 2)]; dsr; reflexivity. Qed.
Lemma fwk_fill_window_insert f : forall s str, fwk (fill_window_insert f s str) = fwk s.
Proof.
  induction f as [|f IH]; intros s str; [reflexivity|]. rewrite fill_window_insert_step.
  destruct (negb _); [|reflexivity]. cbv zeta. destruct (_ <? _); [|rewrite IH]; unfold insert_string; reflexivity.
Qed.
Lemma fwk_fwr s more : fwk (fst (fwr s more)) = fwk s.
Proof.
  unfold fwr. destruct (_ =? 0); [reflexivity|].
  pose proof (fwk_read_buf s (ds_strstart s + ds_lookahead s) more) as E. destruct (read_buf s _ more) as [s' n]. cbn [fst] in *.
  destruct (Z.leb _ _); [rewrite fwk_fill_window_insert|]; unfold fwk in *; dsr; exact E.
Qed.
Lemma fwk_fill_window_loop f : forall s, fwk (fill_window_loop f s 32768) = fwk s.
Proof.
  induction f as [|f IH]; intros s; cbn [fill_window_loop]; [reflexivity|].
  rewrite fill_window_body_eq. pose proof (fwk_fws s) as E1. destruct (fws s 32768) as [s1 more]. cbn [fst] in E1.
  pose proof (fwk_fwr s1 more) as E2. destruct (fwr s1 more) as [s2 brk]. cbn [fst] in E2.
  destruct brk; [congruence|]. destruct (_ && _); [rewrite IH|]; congruence.
Qed.
Lemma fwk_fill_window s : ds_w_size s = 32768 -> fwk (fill_window s) = fwk s.
Proof.
  ltac2:(KReplay.run1z (kr_t_DeflateTaintBlk ()) [] "##IPp%1p'2g001SS10g00>AS11g00>[S12g00IQS13f0O1g00@^g00KSS14Q!s%Lg00AaO1!s$AS15O3g02_MQ12Q15!s+$1g02EES16Q!s%02Q12O!s'8S17g02EeS18g02_kS19g02aTS1:g01lDS1;Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%\g01lc!}VC!s$~!s$~!s$~!s$~!s$~!s$JS1<f2f0O3O1O1Q18f2O1O3i201zpB0120g00RoQ17Q18Q1:Q1<f1Q15O3S1=O1S1>!sA$1!sG'9!sJ&2!sJ&?O1O1f0O3i211p!sx$1g02IgS1@g01DUS1AQ1=O1g00a3S1B!s3$O2g02:oS1CQ1C!t+-CQ10f0!s-%Q1@Q1A!t=&3!t=&DO1S1Eg00]NS1Fg019:S1GQ1DO1g01?iS1H!s3$O2S1I!t4$c=S1Jg02OBS1KQ1Dg02dgS1LQ12g00lWS1M!sX$S1NQ1Ig02RFS1O!tQ$2Q1@g02fES1Pg00RRS1QQ1B!sU&RQ1IO2S1SO2Q1PQ1Sn010!s#$20001S1T!uk$DJS1UO5O2Q1FQ1IQ1TO2O2!uY-E!s?'PO2S1VO2S1WQ1JQ!t|$Q!tw$Q1N!sN$!te,Q1QQ1RQ1EO2S1X!s4$V!s4&YO2Q1XQ1Y!t^-101S1ZO1Q!tY%S1[!tC$AQ1[O1Q1Z!ta%D!sX1!s41!sE4!yd$!v&&\O3f!ww+?O1!t+$G!s1&H!s-$!ul+!x^7!ud%!xX$4!xX&]!uq'MQ1]O1S1^!s{']!s{&]!xU%_!v61PQ!wk&!s[$`Q1_O2S1a!wk&a!wk3b!v3+!t,$_Q1b!wf2A!sq&c!sG'!wn$dO2!u,'!tx+^Q1c!wk4`Q1cO2S1e!s4$d!s4&fO2Q1eQ1f!wk3g!wk-h!wk'hO1Q1g!tf%]!wk?!wZ&!t~$iO3f0g02:US1j!w7$\O2Q1W!wKG5!wK&k!wK-kO1!t[$kO1S1l!u^4B!sH&lO2S1m!s9$F!wx'k!wx&kO1!wN$O2!sN&nO2Q1mQ1n!u}3o!u}-p!u}'pO1Q1o!u}%k!uo8kO1!zH%!ug%iO2S1qQ1qi221bn0112201!sX%pB2122!s:7!sd'8!zv&!sJ9!#5h-=!#6Z$>O3eQ18f1O1g02giQ1<f1O2O6Q13f!#5}$6!s_+g02i\f1!#7<&1O1O3ei232HwpB0123i241s!s1$4o").
Qed.
Lemma fwk_fields s s' : fwk s' = fwk s ->
  ds_pending s' = ds_pending s /\ ds_pending_out s' = ds_pending_out s /\ ds_sym_next s' = ds_sym_next s
  /\ ds_lit_bufsize s' = ds_lit_bufsize s /\ cs_avail_out (ds_strm s') = cs_avail_out (ds_strm s) /\ ds_level s' = ds_level s.
Proof.
  intros E. unfold fwk in E.
  repeat match type of E with (_, _) = (_, _) => apply pair_equal_spec in E; destruct E as [E ?] end.
  repeat split; assumption.
Qed.

Lemma PBC_SYMB_transfer B s s' : fwk s' = fwk s -> PBC B s -> SYMB B s -> PBC B s' /\ SYMB B s'.
Proof.
  intros E P Q. pose proof (fwk_fields _ _ E) as (E1 & E2 & E3 & E4 & E5 & E6).
  unfold PBC, SYMB in *. rewrite E1, E2, E3, E4, E5. exact (conj P Q).
Qed.

Lemma st_fill_rel s1 s2 flush :
  FREL s1 s2 -> INV s1 -> INV s2 -> ds_level s1 <> 0 ->
  snd (st_fill s1 flush) = snd (st_fill s2 flush)
  /\ FREL (fst (st_fill s1 flush)) (fst (st_fill s2 flush))
  /\ INV (fst (st_fill s1 flush)) /\ INV (fst (st_fill s2 flush))
  /\ (ds_lookahead s1 < MIN_LOOKAHEAD -> Z.min (ds_strstart (fst (st_fill s1 flush)) + ds_lookahead (fst (st_fill s1 flush)) + 258) 65536 <= ds_high_water (fst (st_fill s1 flush)))
  /\ (MIN_LOOKAHEAD <= ds_lookahead s1 -> fst (st_fill s1 flush) = s1).
Proof.
  intros FR I1 I2 Hlv. pose proof FR as (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH).
  unfold st_fill. rel_fields R.
  destruct (Z.ltb_spec (ds_lookahead s1) MIN_LOOKAHEAD) as [L|L].
  2:{ cbn [fst snd]. split; [reflexivity|]. split; [exact FR|]. split; [exact I1|]. split; [exact I2|]. split; [intros; lia|reflexivity]. }
  pose proof (fill_window_rel _ _ _ _ _ _ _ _ R I1 I2 HW Hb) as (W' & C' & bnd' & HC' & HW' & Hb' & R').
  pose proof (fill_window_facts s1 I1) as (I1' & Elv & Ebs & Hhw & Hmin).
  pose proof (fill_window_facts s2 I2) as (I2' & _).
  pose proof (fwk_fill_window s1 (iv_wsize s1 I1)) as EK.
  pose proof (PBC_SYMB_transfer B _ _ EK HP HS) as [HP' HS'].
  set (t1 := fill_window s1) in *. clearbody t1. set (t2 := fill_window s2) in *. clearbody t2.
  assert (FR' : FREL t1 t2).
  { exists W', C', B, bnd', ms, pm. split; [exact R'|]. split; [exact HW'|]. split; [exact Hb'|]. split; [exact HP'|]. split; [exact HS'|].
    unfold HWI. apply HWI4_hw. exact Hmin. }
  rel_fields R'.
  destruct (_ && _); [|destruct (_ =? 0)]; cbn [fst snd];
    (split; [reflexivity|]); (split; [exact FR'|]); (split; [exact I1'|]); (split; [exact I2'|]); split; intros; try lia; exact Hmin.
Qed.

Definition HFREL (s1 s2 : deflate_state) (hh : Z) : Prop :=
  exists W C B bnd ms pm,
    REL W C B bnd ms pm s1 s2
    /\ (forall i, i < WHI s1 -> W i)
    /\ bnd <= ds_strstart s1
    /\ PBC B s1 /\ SYMB B s1
    /\ HWI s1
    /\ (hh <> 0 -> cv C bnd hh).

Lemma st_hash_rel s1 s2 :
  FREL s1 s2 -> INV s1 -> INV s2 ->
  snd (st_hash s1) = snd (st_hash s2)
  /\ HFREL (fst (st_hash s1)) (fst (st_hash s2)) (snd (st_hash s1))
  /\ INV (fst (st_hash s1)) /\ INV (fst (st_hash s2))
  /\ lz5 (fst (st_hash s1)) = lz5 s1 /\ fwk (fst (st_hash s1)) = fwk s1 /\ clean (fst (st_hash s1)) = set_ins_h (clean s1) (ds_ins_h (fst (st_hash s1))).
Proof.
  intros FR I1 I2. pose proof FR as (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH).
  pose proof (iv_ss s1 I1). pose proof (iv_sl s1 I1).
  unfold st_hash. rel_fields R.
  destruct (Z.leb_spec MIN_MATCH (ds_lookahead s1)) as [L|L].
  2:{ cbn [fst snd]. split; [reflexivity|]. split; [|split; [exact I1|]; split; [exact I2|]; split; [reflexivity|]; split; [reflexivity|destruct s1; reflexivity]].
      exists W, C, B, bnd, ms, pm. repeat (split; [assumption|]). intros X. exfalso. exact (X eq_refl). }
  unfold MIN_MATCH in L.
  pose proof (rel_bnd_up _ _ _ bnd (ds_strstart s1) _ _ _ _ R Hb) as R0.
  pose proof (insert_string_rel _ _ _ _ _ _ _ _ (ds_strstart s1) R0 I1 I2 ltac:(lia) ltac:(lia) ltac:(apply HW; unfold WHI; lia) ltac:(lia)) as (Eh & R1 & CV).
  pose proof (INV_insert_string s1 (ds_strstart s1) I1) as I1'. pose proof (INV_insert_string s2 (ds_strstart s1) I2) as I2'.
  split; [exact Eh|]. split.
  - exists W, (fun p => C p \/ p = Z.land (ds_strstart s1) 32767), B, (ds_strstart s1), ms, pm.
    split; [exact R1|]. unfold insert_string. dsr. split; [exact HW|]. split; [lia|]. split; [exact HP|]. split; [exact HS|]. split; [exact HH|].
    intros _. eapply cv_mono; [exact CV|intros p Cp; left; exact Cp|lia].
  - split; [exact I1'|]. split; [exact I2'|]. unfold insert_string; dsr. split; [reflexivity|]. split; [reflexivity|]. reflexivity.
Qed.

Lemma fwk_clean s : fwk (clean s) = fwk s. Proof. reflexivity. Qed.

Lemma fwk_of_clean s t : clean t = clean s -> fwk t = fwk s.
Proof. intros E. rewrite <- (fwk_clean t), <- (fwk_clean s), E. reflexivity. Qed.

Lemma st_match_rel s1 s2 hh :
  HFREL s1 s2 hh -> INV s1 -> INV s2 -> ds_level s1 <> 0 -> 1 <= ds_lookahead s1 ->
  ds_strstart s1 + MIN_LOOKAHEAD <= 65536 -> 0 <= ds_prev_length s1 ->
  FREL (st_match s1 hh) (st_match s2 hh)
  /\ INV (st_match s1 hh) /\ INV (st_match s2 hh)
  /\ lz5 (st_match s1 hh) = lz5 s1 /\ fwk (st_match s1 hh) = fwk s1
  /\ (lm_cond s1 hh = true -> ds_match_length (st_match s1 hh) <= ds_lookahead s1)
  /\ (lm_cond s1 hh = false -> st_match s1 hh = s1).
Proof.
  intros HF I1 I2 Hlv Hlk Hss Hpl. pose proof HF as (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH & Hcv).
  pose proof (iv_ss s1 I1). pose proof (iv_sl s1 I1).
  unfold st_match, lm_cond. rel_fields R. unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in Hss |- *.
  destruct (Z.eqb_spec hh NIL) as [Hh0|Hh0]; cbn [negb andb].
  { split; [exists W, C, B, bnd, ms, pm; repeat (split; [assumption|]); exact HH|].
    split; [exact I1|]. split; [exact I2|]. split; [reflexivity|]. split; [reflexivity|]. split; [intros X; discriminate X|reflexivity]. }
  destruct (Z.leb_spec (wrap32 (ds_strstart s1 - hh)) (ds_w_size s1 - (258 + 3 + 1))) as [Hd|Hd].
  2:{ split; [exists W, C, B, bnd, ms, pm; repeat (split; [assumption|]); exact HH|].
      split; [exact I1|]. split; [exact I2|]. split; [reflexivity|]. split; [reflexivity|]. split; [intros X; discriminate X|reflexivity]. }
  unfold NIL in Hh0.
  assert (HW2 : forall i, 0 <= i <= ds_strstart s1 + 258 -> W i).
  { intros i Hi. apply HW. unfold WHI. eapply HWI4_use; [exact HH|exact Hlv|lia|lia|lia]. }
  pose proof (longest_match_rel _ _ _ _ _ _ _ _ hh R I1 I2 HW2 ltac:(lia) Hb (Hcv Hh0) Hh0 Hpl) as LM.
  cbv zeta in LM. destruct LM as (Er & ms' & Hms & R' & J1 & J2 & L5 & CL & Hrng & Hg & Hle).
  destruct (longest_match s1 hh) as [t1 ml]. destruct (longest_match s2 hh) as [t2 ml2]. cbn [fst snd] in *. subst ml2.
  pose proof (lz5_eq _ _ L5) as (Ess & Elk & Ehw & Elv & Ebs). pose proof (fwk_of_clean _ _ CL) as FK.
  split.
  - exists W, C, B, bnd, ms', pm. split; [apply rel_set_match_length; [exact R'|exact Hg]|].
    unfold WHI in *. dsr. rewrite Ess, Elk, Ehw. split; [exact HW|]. split; [exact Hb|].
    pose proof (PBC_SYMB_transfer B s1 (set_match_length t1 ml) ltac:(exact FK) HP HS) as [HP' HS'].
    split; [exact HP'|]. split; [exact HS'|]. unfold HWI in *. dsr. rewrite Elv, Elk, Ess, Ehw. exact HH.
  - split; [apply INV_set_match_length; [lia|exact J1]|]. split; [apply INV_set_match_length; [lia|exact J2]|].
    split; [exact L5|]. split; [exact FK|]. split; [intros _; dsr; exact Hle|intros X; discriminate X].
Qed.

Section Tally.

  Lemma deflate_fast_insert_rel f : forall W C B bnd ms pm s1 s2,
    REL W C B bnd ms pm s1 s2 -> INV s1 -> INV s2 ->
    bnd <= ds_strstart s1 ->
    (forall i, 0 <= i <= ds_strstart s1 + ds_match_length s1 + 2 -> W i) ->
    ds_strstart s1 + ds_match_length s1 + ds_lookahead s1 <= 65536 - 1 -> 3 <= ds_lookahead s1 ->
    1 <= ds_match_length s1 <= Z.of_nat f ->
    let t1 := deflate_fast_insert f s1 in let t2 := deflate_fast_insert f s2 in
    exists C', (forall p, C p -> C' p)
      /\ REL W C' B (ds_strstart t1) ms pm t1 t2
      /\ INV t1 /\ INV t2
      /\ ds_strstart t1 = ds_strstart s1 + ds_match_length s1 /\ ds_match_length t1 = 0
      /\ fwk t1 = fwk s1 /\ ds_lookahead t1 = ds_lookahead s1 /\ ds_high_water t1 = ds_high_water s1 /\ ds_block_start t1 = ds_block_start s1
      /\ ds_prev_length t1 = ds_prev_length s1.
  Proof.
    induction f as [|f IH]; intros W C B bnd ms pm s1 s2 R I1 I2 Hb HW Hsl Hlk3 Hml; [cbn in Hml; lia|].
    cbn [deflate_fast_insert]. rel_fields R.
    pose proof (iv_ss s1 I1). pose proof (iv_ins s1 I1). pose proof (iv_look s1 I1). pose proof (iv_ml s1 I1).
    pose proof (rel_set_strstart _ _ _ _ _ _ _ _ (ds_strstart s1 + 1) R) as R1.
    pose proof (INV_set_strstart s1 (ds_strstart s1 + 1) ltac:(lia) ltac:(lia) ltac:(lia) I1) as I11.
    pose proof (INV_set_strstart s2 (ds_strstart s1 + 1) ltac:(lia) ltac:(rel_fields R; lia) ltac:(rel_fields R; lia) I2) as I21.
    pose proof (rel_bnd_up _ _ _ bnd (ds_strstart s1 + 1) _ _ _ _ R1 ltac:(lia)) as R1'.
    dsr.
    pose proof (insert_string_rel _ _ _ _ _ _ _ _ (ds_strstart s1 + 1) R1' I11 I21 ltac:(lia) ltac:(lia) ltac:(apply HW; lia) ltac:(lia)) as (Eh & R2 & _).
    pose proof (INV_insert_string _ (ds_strstart s1 + 1) I11) as I12. pose proof (INV_insert_string _ (ds_strstart s1 + 1) I21) as I22.
    destruct (insert_string (set_strstart s1 _) _) as [u1 h1] eqn:Eu1. destruct (insert_string (set_strstart s2 _) _) as [u2 h2] eqn:Eu2. cbn [fst snd] in *.
    assert (Fu : ds_strstart u1 = ds_strstart s1 + 1 /\ ds_match_length u1 = ds_match_length s1 /\ ds_lookahead u1 = ds_lookahead s1
                 /\ fwk u1 = fwk s1 /\ ds_high_water u1 = ds_high_water s1 /\ ds_block_start u1 = ds_block_start s1 /\ ds_prev_length u1 = ds_prev_length s1).
    { apply (f_equal fst) in Eu1. cbn [fst] in Eu1. subst u1. unfold insert_string. dsr. repeat split; reflexivity. }
    destruct Fu as (Ess & Eml & Elk & Efw & Ehw & Ebs & Epl).
    pose proof (rel_set_match_length _ _ _ _ _ _ _ _ (ds_match_length u1 - 1) R2 ltac:(intros Hm; apply (r_g1 _ _ _ _ _ _ _ _ R2); lia)) as R3.
    pose proof (INV_set_match_length u1 (ds_match_length u1 - 1) ltac:(lia) I12) as I13.
    pose proof (INV_set_match_length u2 (ds_match_length u1 - 1) ltac:(lia) I22) as I23.
    rel_fields R2. dsr. rewrite Eml.
    destruct (Z.eqb_spec (ds_match_length s1 - 1) 0) as [Z0|Z0]; cbn [negb].
    - exists (fun p => C p \/ p = Z.land (ds_strstart s1 + 1) 32767). split; [auto|]. dsr. rewrite Ess.
      split; [rewrite <- Eml; exact R3|]. split; [rewrite <- Eml; exact I13|]. split; [rewrite <- Eml; exact I23|].
      rewrite Elk, Ehw, Ebs, Epl. repeat split; try lia. unfold fwk in *. dsr. exact Efw.
    - destruct (IH _ _ _ _ _ _ _ _ R3 I13 I23 ltac:(dsr; lia) ltac:(dsr; rewrite Ess; intros i Hi; apply HW; lia) ltac:(dsr; lia) ltac:(dsr; lia) ltac:(dsr; lia))
        as (C' & HC' & R4 & J1 & J2 & Ess' & Eml' & Efw' & Elk' & Ehw' & Ebs' & Epl').
      cbv zeta. rewrite <- Eml. exists C'. split; [intros p Cp; apply HC'; left; exact Cp|].
      split; [exact R4|]. split; [exact J1|]. split; [exact J2|].
      revert Ess' Eml' Efw' Elk' Ehw' Ebs' Epl'. dsr. rewrite Ess, Eml, Elk, Ehw, Ebs, Epl. unfold fwk in *. dsr. rewrite Efw. intros. repeat split; try assumption; lia.
  Qed.

  Lemma st_lit_rel W C B bnd ms pm s1 s2 :
    REL W C B bnd ms pm s1 s2 -> INV s1 -> INV s2 ->
    (forall i, i < WHI s1 -> W i) -> bnd <= ds_strstart s1 -> PBC B s1 -> SYMB B s1 -> HWI s1 ->
    1 <= ds_lookahead s1 -> 0 <= ds_sym_next s1 ->
    snd (st_lit s1) = snd (st_lit s2)
    /\ FREL (fst (st_lit s1)) (fst (st_lit s2)) /\ INV (fst (st_lit s1)) /\ INV (fst (st_lit s2))
    /\ fst (st_lit s1) = set_strstart (set_lookahead (set_dyn_ltree_fc (set_sym_next (set_pending_buf s1 (tl_pb s1 (arr_get (ds_window s1) (ds_strstart s1)))) (ds_sym_next s1 + 1 + 1 + 1)) (tl_fc s1 (arr_get (ds_window s1) (ds_strstart s1)))) (ds_lookahead s1 - 1)) (ds_strstart s1 + 1).
  Proof.
    intros R I1 I2 HW Hb HP HS HH Hlk Hsn.
    pose proof (iv_ss s1 I1). pose proof (iv_sl s1 I1). pose proof (iv_wl s1 I1). pose proof (iv_ins s1 I1).
    unfold st_lit.
    assert (EW : arr_get (ds_window s2) (ds_strstart s1) = arr_get (ds_window s1) (ds_strstart s1)).
    { symmetry. apply (aeq_get _ _ _ _ (r_win _ _ _ _ _ _ _ _ R)); [lia|apply HW; unfold WHI; lia]. }
    rel_fields R. rewrite EW. set (c := arr_get (ds_window s1) (ds_strstart s1)) in *.
    pose proof (tr_tally_lit_rel _ _ _ _ _ _ _ _ c R I1 I2) as [Eb R1].
    pose proof (INV_tr_tally_lit s1 c I1) as J1. pose proof (INV_tr_tally_lit s2 c I2) as J2.
    pose proof (tr_tally_lit_shape s1 c) as [Sh1 Sb1]. pose proof (tr_tally_lit_shape s2 c) as [Sh2 Sb2].
    destruct (tr_tally_lit s1 c) as [t1 b1]. destruct (tr_tally_lit s2 c) as [t2 b2]. cbn [fst snd] in *. subst t1 t2 b1 b2.
    rel_fields R. split; [reflexivity|]. dsr. rel_fields R.
    pose proof (tl_pb_len s1 c) as L1.
    split; [|split; [|split; [|reflexivity]]].
    - exists W, C, (Bx B (ds_lit_bufsize s1 + ds_sym_next s1) (ds_lit_bufsize s1 + ds_sym_next s1 + 3)), bnd, ms, pm.
      split; [apply rel_set_strstart, rel_set_lookahead; exact R1|].
      unfold WHI, PBC, SYMB, HWI, Bx in *. dsr. split; [intros i Hi; apply HW; lia|]. split; [lia|].
      split; [destruct HP as [[P1 P2]|[P1 P2]]; [left|right]; split; auto|].
      split; [intros i Hi; destruct (Z_lt_le_dec i (ds_lit_bufsize s1 + ds_sym_next s1)); [left; apply HS; lia|right; lia]|].
      eapply HWI4_shift; [exact HH|lia|lia|lia].
    - apply INV_set_strstart; dsr; try lia. apply INV_set_lookahead; dsr; try lia. exact J1.
    - pose proof (iv_ins s2 I2). pose proof (iv_sl s2 I2). pose proof (iv_look s2 I2). pose proof (iv_ss s2 I2).
      pose proof (rel_strstart _ _ _ _ _ _ _ _ R). pose proof (rel_lookahead _ _ _ _ _ _ _ _ R). pose proof (rel_insert _ _ _ _ _ _ _ _ R).
      apply INV_set_strstart; dsr; try lia. apply INV_set_lookahead; dsr; try lia. exact J2.
  Qed.

  Lemma st_dist_rel W C B bnd ms pm s1 s2 :
    REL W C B bnd ms pm s1 s2 -> INV s1 -> INV s2 ->
    (forall i, i < WHI s1 -> W i) -> bnd <= ds_strstart s1 -> PBC B s1 -> SYMB B s1 -> HWI s1 ->
    ds_level s1 <> 0 -> 0 <= ds_sym_next s1 ->
    MIN_MATCH <= ds_match_length s1 <= ds_lookahead s1 -> ds_strstart s1 + MIN_LOOKAHEAD <= 65536 ->
    snd (st_dist s1) = snd (st_dist s2)
    /\ FREL (fst (st_dist s1)) (fst (st_dist s2)) /\ INV (fst (st_dist s1)) /\ INV (fst (st_dist s2))
    /\ ds_strstart (fst (st_dist s1)) = ds_strstart s1 + ds_match_length s1
    /\ ds_lookahead (fst (st_dist s1)) = ds_lookahead s1 - ds_match_length s1
    /\ ds_match_length (fst (st_dist s1)) = 0
    /\ fwk (fst (st_dist s1)) = fwk (set_sym_next s1 (ds_sym_next s1 + 1 + 1 + 1))
    /\ ds_high_water (fst (st_dist s1)) = ds_high_water s1 /\ ds_block_start (fst (st_dist s1)) = ds_block_start s1
    /\ ds_prev_length (fst (st_dist s1)) = ds_prev_length s1.
  Proof.
    ltac2:(KReplay.run1z (kr_t_DeflateTaintBlk ()) [] "#6H%p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp'2p'3g00>[S10p-0pB1000Q!s2=g02:oS11Q11g001SS12Q12g02k@S13f7f6f5f4f3f2f1f0O8g009ZS14f2O1Q!s,'0g01:aS15f0g02ldS16f5O1O2S17f<f1O1!t>%i201ipB1120g00CnS18f8g019:S19!sX%g02nFS1:f:f6!s4$ohS1;f;f7O2g031KS1<f8O1g032mg00>AS1=!tP$33FS1>f9O1g00DJS1?O3O1Q18Q1?g034jS1@f:!t2%04]S1AQ18g00]kS1Bg01WQS1Cf;O1O2!s[$!s2$g01?iS1D!s>%!s@$g00]NS1EQ19f<O1g02C\!sz$@^S1Fg00KSS1GQ!s%Og00AaS1HO1O1S1IO1S1J!s2%KO1S1LO1!s$7S1M!v2$6Qf=f:!u+&?Q19f=!u\%385f>f;!s@&!u#$>O1Q1Df>!u\%!sf%9Yf?f<O2Q!vg&0k:S1N!s1%lWS1Of?!sU'3g03;=S1Pf@f=O2Q!vb$!v~$1<`S1Qf@!v]+!s2$Q19!s9%!t7$<bfAf>!tw,DfA!tw&>HfBf?!sw-Q1CfB!wQ-BO1Q1F!vI&<S1RQ!v4'S1S!t,&?lS1TfIfHfGfFfEfDfCfBfAO9!uO$2g03ARS1UfCO1Q1U!t,$3g03C6S1VQ10Q19fD!u%%C!yv$CRS1W!s?'fCf0!|#%:US1X!s=&0O1O2i211spB0121S1YO6O4!vh%!sp&!s~&O3g02_MS1Z!sA&E!|H$!uh$=!}4$3E@S1[Q12!s4$2EES1\!s4%Q!s/'O2S1]g03E]S1^fFg02RFS1_g00RRS1`Q19fF!zQ$SbS1afF!wA$1S1bQ1`Q1CfFO1Q1BO2!t[$GdS1c!t/'1!v@%G?S1dg03HcS1ef1!s]$Df1O1Q1Cf1!x8%S1f!v>$JLS1gQ!s3&KnS1h!s3$n010!s#$20000f0O4S1ii221xi236bflushn2001122000120121123S1jO3Q!uw'!ui+Q1]Q1^fEQ1_Q1`f0Q1afE!uN%!uK&E!uK+Q1i!t$9kO3O3Q1Ag03MRS1lg02GGS1m!t1'jO3S1nQ!s7,kO3S1o!zO&4Q1nO1!s1'o!s1&!xQ&!sB&E!wB&!w+&!t\%!sL+D!sL&!vl$!sL<C!sL&?!s<,\!s%10Q10O2S1p!s-&q!s-&r!s-&s!s-&tg02EeS1u!sx&ug03O5S1vfF!ty$!s%%@!tY%FQ1H!|y%!s05O2O1!tr-g01DUS1w!s}&w!u;$!sE/2ULS1x!sE&x!sE'!sa&\CS1y!sB&y!sB%!t0$!s$2i241z!|^$4Q!}P&!xS&C!}W%W!s:'fDf1!wx$!}F%C!}F%!}A'z!}A/!sa&!so$O3Q!}<&!{x&!}<,!z><G!z>%Q19fGO1Q1afG!zC0!s;$BO2S1{!zF>|O3S1}!t3<F!t34F!t3+f0!{KC~!{K&Q1l!{0-|O3S20!s7-~O3S21!{A+20O1S2!s4+!~I$!{D-20O!{D'!ta$C!un&!{D1!sL%!{D$!sL<C!sL&!{D-tQ1u!s<&uQ1vfG!z[0!sp$!z[NQ1w!ss&w!tM$!s@/x!s@&x!s@'!s=%y!s=&y!s=%!zD/S2!s5+!zJ%g00RoS24!s_$a!yO5!xEKf0!x@%!y>>25!x9-!x'/25O3S26!x'%!w{,6O1Q!t}3Q1b!tn${!#AS$P]fNfMfLfKfJ!#;j%1f0!#;n$O=!{f7^fHf1f0O3S27O!#7?-^!sb%O3S28!tv%3fNfMg03ROS29fLQ1Eg00PhS2:fHO1Q1@f!wv$S2;Q1EQ2;!x1$R!x4%1S2<O2O3!tg%!ua-!tC$!s4+8O3O8!zs&!tw4If2f1O3S2=!tw2H!s?'>!tw'OfNQ29fM!tW$:fI!tm%I!tm%?!s<$?Q!t`&!vK$!tR-=!t`0>O3O8!#3?DJf3f!}l>2@O!#;;<I!sbBA!~P72@O3S2B!s7-AO3S2C!~P,B!~B&4Q2C!~M3B!~M+J!~#%J!~M7B!~M+!sL<C!sL&!~M4B!~M+J!~M0J!~MW!ss$w!tM$!~M2!s@$x!s@'!~M+!s=$y!s=%O2!s$5f0!yv6Kf4f3!w2%!s<-J!s<'!yp%RfQQ29fP!yp&L!yp%L!yp%D!s<$D!yp'OfNfM!#7:,^fLf5f4!sq%!s<-K!s<'O8g03T1S2EfMf6f5fJO4Q14!sS0!s?$!sS$1Q!sN$7f6!sN97f6!sN%g03UcS2FfOf8f7!va,2!sW0!sC&S2GO3g03WWS2Hg03YCS2IQ1vg03ZoS2JfOg03\ZS2K!sX'O2!xP0O!xPCS2LO2g03^@S2MfOf7O!#IP$_fS2NfOf8!wj$3!wh3!tf&aLS2OQ2Lg00h2S2PfO!zS%!#3<+!uM1Pf9f8O3S2QO3Q2HQ!uC$Q2JfPQ2K!sD'!u92P!u9ERO2Q2MfP!t|%Q2NfPf9!u/:!tH$OQ2RQ2PfP!|R1!#3Y<Qf:f9!~u>SO!#3Y<P!sbBT!#3Y7SO3S2U!s7-TO3S2V!#3Y+U!#3Y+V!#3Y2U!#3Y'Q!#33$Q!#3Y6U!#3Y'!sL<C!sL&!#3Y3U!#3Y'Q!wt0Q!#3YV!ss$w!tM$!#3Y1!s@$x!s@'!#3Y'!s=$y!s=%!#3Y=!z;1Rf;f:!w2$!z8/RQ2K!sA+!z81R!uBEQ2MfRf:!z5'Rf;!z591^fSf<f;!tM%O!t50S!{GEWQ2PfS!s2%XO3Q2FfSf=f<!#3E:!sC&S2Y!ud2SQ2K!sD'O2Q2W!u9%Sf<!u9'Sf=!|H:!sr$X!~;=Tf>f=O3S2Z!tC2TQ2K!sD'!w%2T!urE[!tq%T!tf%Q2NfTf>!tq:Z!~;&[Q2PfT!~;KVf?f>!}W>\!~;>U!sbB]!~;8\O3S2^!s7-]O3S2_!~;,^!~;,_!~;3^!~;+!~V$CfV!~;7^!~;+!sL<C!sL&!~;4^!~;+V!wt0V!wtE`!~>7!sv$w!tP$!~>2!s@$x!s@'!~>+!s=$y!s=%!~>LVf@f?!~>4VQ2K!sA+2Q2`!ye%Vf?!ye'Vf@!}k<WfAf@!}k7W!v%CQ2PfW!w9'^fYfBfAO3!yL$!yX+!t=0!#IU$a!tM0ZfDfC!#@~+bfaQ29f`Q!#@~$\O1Q1@f\!w@%b!s<$b!#@~&_f^f]!v>+!#Ha$c!vN0[fEfD!#@x$!#@>-f2O3O1S2d!w%2f3O3S2e!v{0^Q2Kf^fGfF!~84^O!#6;G^fF!wN'^fG!wN8f4O3S2f!wH3_!wHG_O!~bFf5!}u<gO3S2h!~\<_fIfH!~\>i!~\8!s{$j!s7-iO3S2k!~\,jO1S2l!s4'k!~_3j!~_+`!~9%`O!~_6j!~_+!sL<C!sL&!~_4j!~_+`!w:0`O!#=tU!ss$w!tM$!~\2!s@$x!s@'!~\+!s=$y!s=%!~\7i253Sb1pB1125i263Sh!s3%6i272J!s2%7i282R!s2%8i292Eb!s2$9f0!}58Q!#eo&f1f0O!z1$m!}B0]!{M&!}B&efdQ29fc!}B&!zL$!zS$O2S2n!s<$n!}B'bfaf`!}2-!t8'2f1!t8%o!}O0^fHfG!}O5!s^,3f2O4!}\%p!#5_3!sK'4f3!t'%q!}i0aQ2KfafJfI!}i4a!}iIafI!}i'afJ!#699!tT'5f4!tT%r!}v3b!}vGb!zr'^fbfLfK!#6@?!tD,8f7O4O3Q2a!ws%lfkQ29fj!ws&f!ws%f!ws%s!s<$s!ws'ifhfg!vn69f8!sz%cO8Q!#5t'!#5g1gQ2KfgfQfP!v|4g!v|IgfP!v|'gfQ!v|0!#5Z4h!vbGhO!#5Z;!#nJ/Q1dQ1ef=!#3<%=!#3<$=!ti%S2tO1Q1gQ!s-%h!s-$!#n61<O4S2uO3Q2h!#5L5uO3S2vQ2j!#5>+vO1Q1AQ!#5A%!#56'!s=$EQ19f!~h$CfjO!#565!sL$!tx$!sL<C!sL&!#563!s<$uQ1v!y%%!vn+j!vnCS2w!#596!sv$w!tP$!#591!s@$x!s@'!#59'!s=$y!s=%!#598:3Sb2pB112:i2;3Sh!s3%;i2<2J!s2%<!#53$!#5,I;f:!z~%m!{z%ofnQ29fm!{z&iO!{z$i!u\%x!s<$x!{z'lfkfj!{z6<f;!sz%oO8Q!#4:'!#3x1jQ2KfjfTfS!#B`$w!{O%jfS!{O'jfT!{O1!#333k!{OGk!xo'Z!tT$!tQ-mQ2KfmfVfU!}M4m!xaEy!u#%mfU!u#'mfV!{{%z!v#$3ftfsQ29fr!vk&n!vk%n!sf%{!s<${!vk'qfpfof0f7O8Q14f!#lm,1fBf8!|I,!}K-2!{Q&2!{Q%2!}K'|O!}K%!s-$h!s-$!}K1S2}!so09!so&9!so%9!so'~!so&~!so&~!so430!}o,}O1S3!#Kh&30O!#@/1}O!}w'p!t5%p!}w7!sL$!t[$!sL<C!sL&!}w4!s<$!}w$p!x<0p!x<D32!}w7!sv$w!tP$!}w2!s@$x!s@'!}w+!s=$y!s=%!}w7!#?j$!#?d&=2t1pB012=Q13fsfrQ29fq!yC&!z@$!zG$O2S33Q1EQ33!yC'p!}^%zf6!#>K$!{</nQ2KfnfWfV!{<4n!u~E4!{<%n!{1%Q2NfnfW!u3$1!|P6!t:&XfW!t:$!sd,W!sd,X!ya$35!{z&vfuQ29ft!u]&!wa$!wh$O2S36!u]$6!u]'sfrf!#3<0pQ2KfpfYf!#Vp$3!#;e%p!t4%Q2NfpfYO2O2f0!|V6Df:!|V7!t00rQ2Kfrf[fZ!v]4r!v]E7!t^%rfZ!t^'rf[!uw%8!{=%Q38!{>$!s-$!s@%!}+$gQ!s-%h!s-$!|t-101S3:Q2}!|w+3:!uK%3!|o1!s=%!|o$!tx$Cfr!|o6!sL%!|o$!sL<C!sL&!|o3!s<%!|o$rQ37!|A6!sH%w!sz$!|A1!s@%x!s@'!|A'!s=%y!s=%O!|A;!#:r%i2>2t!#vU$>Q13fuftQ29f!#C1$:fo!yb%o!wQ%;!yb$;!yb'rfqfp!xX0oQ2Kfo!z{+!xX/o!xXE<!xX%o!{Q,o!zC&35!}K5!t:&!zv+!sd+!zv+o!zv%O!|u%1f9!#=L'f0Q2OQ37Q2P!wr%S3=O3S3>!{?,1f;!{?DsQ2Kfsf\f[!ue4s!ueE?!u#%s!{4%Q2Nfsf\!z}%@!{?'@!yf$!s-$!s@%AO!{?%!s-$h!s-$!{?3B!}?C!t~'!|i,!tP+r!tP'C!tP'C!tP&C!tP'D!tP&D!tP&D!tP5E!|f,!#w6+3EO!|k2!#w6+!vL$Cfs!|k7!#w6+!sL<C!sL&!|k4!#w6+sQ3?!|k7!#vc%s!|k5!#vc%s!|k2!#vc%s!|k9S3F!|n&5i2?2b!#:'$?!yj&9!#BL2qO!#BLEq!yE%GO!#BO$1Q3=!s+$!zk01!zkDtQ2Kftf]f\!zk4t!tUCS3H!yA%t!y6%Q2Nftf]!uh%I!yA'I!yA&!$#X$3JO2S3K!yD&K!yD&K!yD5L!|nC!u%'!|@,!tS+s!tS'M!tS'M!tS&M!zn'N!tP&N!tP&N!tP5O!zn,LO!zn+OO!zn2!sB$!zn$!vO$Cft!zn7!sL$!zn$!sL<C!sL&!zn4!s<$!zn$tQ3H!zn7!sH$w!sz$!zn2!s@$x!s@'!zn+!s=$y!s=%O!#8[::i2@2b!#8U$@!yj%Q3=Q3!#ys%iS3P!s<&2OQ3?Q2P!}<%S3QQ3QO3Q3FQ1Tfyfxfwfvfuft!#?O$!$E6&Q1U!}t%U!#:K&X!ss'HQ2P!vA&2i2A3EQCpB212AQ29fw!#9}%!sb$@!tB'RQ1EQ3R!#9}%!$Ns-g03bDfzfyf0!tW%Q3IQ3MQ3Jf4O:Q13!sB1KQ1e!sE%O2O8g03d4S3S!zA0uQ2Kfuf^f]!|D4uO!|DDT!zo%u!zd%Q2Nfuf^!zU%U!zo'U!y<$!s-$O2S3VO!$Iz&!s1+EQ19!tc0vQ2Kfvf_f^!tc4v!tcE!#t9%v!tX%Q2Nfvf_!tc%X!zz'Q!s1%C!s-$O2S3YO!$M&$!#<t2wQ2Kfwf`f_!tY4w!tYEZ!tY%w!tN%Q2Nfwf`!tY%[O1Q14!~p3xQ2Kfxfaf`!t=4xO!#[=Gx!t/%Q2Nfxfa!t:%\!uk'\!uk&\!sV%!$TJ&!s+/f0!$B1&`Q1C!w6%BO2S3]O!$P4%f^Q3]O3S3^eS3_Q3^!sW'!$;/&!v7$afw!t3$1S3`!s`+`Q3`O3S3aeS3bQ3ap-0!s`$!s%0g01mnS3cg01h2S3dO1g01nNS3eQ!s3'nS3fQ10Q!s+$g01oLS3gQ10O1f2!s;,jS3hQ10f5O2S3if3Q!sJ&O4S3jO4S3kf1Q!so-Q!sU%4O2S3lf6!sU,f6!sG06O2S3m!sG/S3nO4O4g020HS3o!s<$g020fS3pg021JS3q!s;'25S3rg022TS3sQ3sg0234S3tg03edS3uQ!sQ&Q3rQ!sG'4\S3v!s?63fHS3wg025@S3x!$HT$A4S3y!t{$!s+,g0275S3z!w#$G!$<n,3{O2S3|g025kS3}!sF$!z},~O3Q!s'+S40g028ZS41Q!sp&RQ1IO1S42O2S43!uv$7XS44O7S45Q!u$6Q3wQ!tv$Q!tq4Q!tl0G!to'46O1S47O2S48Q!t_1Q!tW/46!u%$49O4Q44O7O6S4:g0288S4;Q3sO1Q3p!t^6tg023TS4<!sB:48S4=!sB7f8O6S4>!u\9t!u\'!uJ+!vp%4?g026NS4@!sA'HO2S4A!u'&S4BO7Q!t~+!t$@!wr%?O2S4CQ4@g02=:S4DQ10Q4AQ4?O3S4E!s~+FO8O8g029A!sz,tO2S4Gg029cS4Hf0f!$Mc$1g02;OS4IO2S4J!#;]$g02;of0f2O2Q4IO3dg02<[!tP%f1O3S4KO4S4Li2B4__ffpB212Bi2C8__varmap!s8$Ci2D5__wit!s5$Di2E4__x!#Ds$Ei2F4__x!#=<$Fi2G4__x3!s4$Gi2H4__x4!s4$Hi2I4__x5!s4$Ii2J4__x6!s4$Ji2K4__p!sz%K!#3g7!#>%+!#6^&f!#7\-4M!#7s74Nf3O2S4O!s_04!sH/P!s_9Qf5O2S4RO3Q1Af7Q18f2f!s@$SO!$^O'`f2!t-%TO2S4U!#7?112E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$Kf0Q18Q2<Q1CfyO!#H-%x!#?C$xO1Q2Pfy!s4%!s,$!sK$Q1DfyO1f6fmO9i2L7__arith!wi$Li2M5heq_d!s5$Mi2N!s5$l!s5$NQ!#8N$!#7r<!#70$gRS4VQ3dg01h^S4Wg01iJS4X!sD%k[S4Y!s1%lDS4ZQ4Zg01lcS4[!~a%\O2S4]Q!sV$Q!sQ$Q4ZQ!sD$2S4^!s9'[O2S4_O3S4`O3S4ag01mBS4bO2S4cQ!tO$Q!s/S3cQ3dO1!#wT$!s$'S4dQ!#:'%!#950!#9y0Q3mf4!#8r,4eO4S4f!#9j2if7!#9`,3!#9`/7O2S4g!sG/S4hO4O4Q!#9[%!#5'9Q4:Q!#5M@!#3dAyQ!#3N-iQ4@!#3x&MO2S4j!#3_'k!t6C!#6X8!#53F2<O2S4lQ!#6'+R!|a+m!tO+nQ!#7F99O6S4o!#6NK!uh+!#6A$?Q4mO3O3Q4@Q!ue-pO8O8O8Q4GQ4L!#5<$!#50$!#5#$!#4w$!#4o$!#4g$!#4_$!#4W$!#4O&O4__x7!s4$O!#4U?!#4X63!#3`-q!#3w8rf4O2S4s!s_05!sH/t!s_9uf6O2S4vO3!#Hg$f1f2O2S4w!xf&xQ1A!#3h$!t0%yf9!#4p%!tg$`f4f5O2!#Gq%S4z!#E54!#4zKO!#5$-!#4X/!#5+NQ19!#53%jfmO;!#5&$!#4y$!#4p$!$Lh$4Q1eQ3X!#R6%v!sl%v!v2%{!#_H$eQ3[!sF&w!sF%!#F^$2Q12!#I<2!#JS%!#I<&!#I}+!#Hi'w!#Hi$!sw&!uB$Cfx!sw-Tp+01@f~f}f|f{fz!#Q2$!#P~-!uT$U!s[$3!$dZ&@fz!v#-W!s:'fy!#w{%!#Hv$@!$dZ/4|!$dZ-!sa&!so$O!$dZ'@f{O!$^1$!#Kx3{Q2Kf{fefdO3O2S4}!z0,!#Dz-4~!z0850!v9%{fdO2S5!xJ$Nf{feO2S5!v?,|!v?%|!sZ%3O2S54O!#=y$4Q!$_}%!ur&0Q13p+01Cp+01Bf8!vf,4Q54O8!s[%f6!uK&f0O6!sX&Bp+01Af7!w;&3!u`3zQ2Kfzfdfc!#NZ3!v<$!uU5!u_/5!u_%zfc!xr'zfd!xr-!si$Cf{!sT%6O2O8!uP,!wD'!~l3Q1@f}!tJE7Q2Pf}!|H%OQ50Q2P!vj%O!#B=$4f9Q1@f|O1f1O6!t59|!t5E8!s~+!t5$!s5$!uF$O3!uA,|!wk/Ep+01Df:!wE,!wu$!w=0~Q2Kf~fgff!w=4~!tbE9!w=%~ff!w='~fg!s1%!t2-}Q2Kf}!t2'S5:Q!zW'}ffO2S5;!sb%}fgO2S5<O2!y_+=!wJ&f2!y_+D!z>$f9!uG,f~!t=7ffe!uI$5!#hv%}fe!ts'}!t~'!s\-|Q2Kf|!s\4|!s\,|!s\%!yP/}!}n+!vr6hfg!uf%=!uf+!v<$S5>!vJ'hO2S5?!#V%$!uf,~O1f3O6!s}05:Q!w4$!vJ$!vA$1Q!#\[-5=!x&/!v5$!x,E@O2Q!t[$5?O2S5A!|;%!sc+C!s0&O2S5B!#63%F!yo,p!~f+!wQ/f}O9S5C!#6H'!st+Uf~O1O3S5D!#XQ-!sa$O!#XT%5EO!#Wr&hQ5EO3S5FeQ5F!#XQ1!tB$O1Q1a!s0&O2O1S5G!sc+jQ5GO3S5HeQ5H!#><5!#EN%!#E=2!#WW3lf5!#DJ,5I!s51JO4S5K!#DZB!#Vq5Q!#TmB40Q41Q48!#AO&5LO6S5M!#D;Y!#CH97O6S5NQ!#Rs/4FO8S5O!#Ba_!#BM7=Q11Q!#OC$4Nf4O2O3S5PQ1Af6Q4SO2Q!#NRSKS5Q!#NO,!zP$!#5s$P!zW$O1!s0&DO1!{x&D!{;+!s0$D!s0&f6fwO8!#@K4!s+$!%/\&5!z^$ReQ!s&$CQ5D!#>T&9!{%+9!{R+W!s@-!{~%0Q!%-?1!sR+!sf'!#>N+!{G,!#B}$Ef0!}P,C!u;+!#vR%Q1M!$tH+!|g1B!|g+S!|&+iQ5SO3S5TeQ5T!|g6C!|g+C!|g'U!sc+kQ5UO3S5VeQ5V!#G}8!#N|3!#NR6!#`k-5W!#ar-O4S5X!|bC!{qF!#MPZ4nQ4>O7S5Y!{{,!#K]e!|$=!|'+s!|'$rf5O2S5ZO3S5[Q!#J1$4yf8O2Q!#Ig_!#Ia'p+01E!{e+E!|A-D!|A+E!|A+E!z++!sZ0!yB&EO1f7fufxO:!|M5!{@,f0O6i2P2H5!s@$P!|g-EQ19Q5AO1!|o$!#LG$5\eQ!s&$CQ5Df1!sT'4!sN$S5]eQ5]eO!sr%<!s+$!}s%:i2Q2R2!s2$Q!#F0%f0O6!tC14f!xa$Pg03fhS5^!#u]'g01_QS5_!#Fg$?O3S5`!we$!~a&f0O2S5aQ!%B&$1a;S5b!#B_%2S5cQ5^!ue$!$4O'!uT$2:!#Bq$@!#H+&df!s,$eQ15f1Q1EQ5d!#t8$!#~?$5f!xF-!$<x&!tl&N1S5gg01JjS5hfzO1!tv+i!tv,5_!#HF%2!tw$!t0$!s9$Q!t|,O2S5jQ!t93O2!sl,2:!sl4!s9%Q55!sh'k!sh2Q!vj%!vS%5c!v'+!uG5!t~%5j!sI;!w[-!u3'!u^%l!tp&!wL&Q5b!#H7%2S5m!wG&B!wG4}!wG%}!wG%nf1!uL%!wD%n!wD0o!wD:Q5gQ5h!v^$!tZ'p!w:0|!w:5|!w:%|!w:,qQ!t/3O2fs!uG$!uP$5m!u7+!tV<!s~%!#~:$!v&3!uX$O2p+0!%>Q$!wd6!sl+}!sl<~!#9M%!vm%D!vm3p!#:V&!#E;&O2S5r!vs1r!#\L$5s!up't!vvA}!vv+!vs0~!vs5~!vs%!tr&O2Q!t%3O2S5u!$g^%0!sX'!u_8!#4K%!vP'F!vP3g03gBS5v!vU/!sZ&!xq&w!sz8B!zP'x!va&G!va7C!va+C!va%y!va1y!zV+S5zO2S5{!tj/S5|O2S5}!vg2!uI'!to'~!vm/!tj&!vp2!s<&!u21O2S60Q!tA261O2S62Q3PQ5wQ5|f1!tF$xQ5v!u\,5z!%QE%2O3S6!#R^$P!s+$0O4O3i2R2P!#@;$Ri2S2P!#Lf$S!sY%n20!$0%$1012!s/$00!sh%f0!v`%!}+%5qp!|6D!yn$|!yn9}!yn5}!yn%!|P&!|R<!yp-!t/$~!t/8p!#;='!w03A!w0+A!t8/!z:8\S64Q5}Q!w9&~Q61!w9%60Q!vx5!vr%!vlM!sD-211000!s'$!uP$kg03h6f1Q5dO2g03h]S65!zX%5dO2Q5eO2Q!s8%2Q5nO2!ul$nf!#3;+Cf3!#7&1!}<$@!}n%S66f3O2S67Q15f3Q1EQ66!#7,,f0!s>%66O2!ys&Df4!sw+5rf4!vw%4Q!#3h$S68fwf!#F|3@O!#F|%69O!#F?&gQ69O3S6:eS6;Q6:!#G#5!~>$a!wj,1S6!%T1'fiQ6<O3S6=eS6>Q6=!#CX8!#Pn9!#o,8!s6&6Q3iO4O4f!sU96Q3l!#o#-!s=,mO4S6?O4O4S6@!#QDC!#kl>4?g02AWS6A!#kw,mO3S6B!#Q@&6C!#nPv4AQ4@Q4?!t4+DQ4>!#mr-!#SaL!$%MQ4m!$%,>3!#af$6!#~$&!$&S_!$+D'6F!s|%G!tI?!sK'H!v2+IO6!#KY+!w'96DQ6CO7!#Ku~0!#:A&!$$>$!#6r%8!#o1%6Jf7!|:&1Q4R!#p0/6!#\h,6K!#]#76Lf7O2S6M!$?D%8f3f4O2S6N!~M%1Ef3!#oi$O2!#6,'!s+/!#LzM5f7!#<|1!#^}0!s9$!#^}?6O!uv$!#MI$B!#=f'B!#M]'!#=z/f7!t:,f3f6f?!#MK6O2O3i2T2l!#7Q$Tf0O1Q67Q64!#5]+68Q!#4j$!#40M!~xci!}W$!#xf'6P!#SeZ!$1IA4mQ!#4+-!}g6?!$5E$6Q!$5R,6RO3!$3`&!#3<t6RQ41Q!~c,!}@HP!u^NiQ4l!u7-!}u~1!#\?'f1O2f!}u%f!#<v'f1Q4N!|m%!}z&5ZQ!}D,!}6%!}G$Sf5!#<r$5Q1EQ6S!#=U'!}Mc8!|4-7!|lCf7!}c-!|lG3!|d,i2U1l!%'U%100021112U!s'$!sS$1i2V2Hi!sW$V!s+$0O4Q1A!#M_1!#tu9cfb!#p^3zO!$DQGzfb!s1%N!#t}'!#tr$!sf$Cfz!sQ%S6TO!#LH9!#y;9!#vY&!#v'&{!#v'+{!#v'%56O2S6UO1S6!$gU$!#W6;!#G#$Q6T!#G$7Q!sj%W!#G%/6WQ!s|%!s~6O!#V{/!se&X!se1XQ1@!s@$!sj:S6YeQ6Ye!sm$:Q29f~!#ET%!#}M%!vX$S6Z!st$Z!$O#%S6[Q6TO2Q1;Q!s1&O2!sj&f6!|1%;!s/%!uu&:f7f!xJ$;!s/'!$XH/!#F%$g!s,%hf4!$pp36\!$Vq84}!wa%51O2Q5!wU,]!sv$Q!s-%h!s-$!sx3^!tT&4Q6\O!$VA&6!%>\&!wv$19!sB&EQ19!#~1/O!$VA0!sL$53!s<0C!sb&!$V12!s<%uQ1vf|Q58!$V15!sH%w!t8$!$V10!s@%x!s@'!s=%y!s=&y!s=%!xX%!s$/f0Q1:f9!#4,$;!%z&$!#tI/f;!~e$p+!$#Y,6f:!$'b-7O1Q1Uf6!tG%!sb$Gp!#u2F!sk-p!#JH&!#u7&O!$+U'!#kA+!#u4+W!s@-!td%0Q!%i}1!sR+!sf'O!%j'+p!#?4&0!z'/g03i=S6_g02C?S6`!#oC+g03i[S6ap!#o|'6`Q1B!#m\+!#oq/O2S6!#3z$1g!#3B1!sH$Q2K!s-$flfk!#5+2!ss+!#Aa@cO2Q2M!sl%k!t9$2N!sz&!s4$6bO2S6dO!{H%d!{H5e!|B&6_Q6`f0Q6!#na+!uR3C!#T%$S6f!uJ=C!uJ&C!uJ+6O!tq+C!tq0C!tq'fO2S6g!tq&g!tq5h!};,eO!};+hO!};2!sB$E!#P{%!wN2!}A3eO1Q6b!}A3!sh$!}A4!s<$uQ1!#S7$Q6c!}D7!sK$w!t>'!}G2!sC$x!sC-!}J+!s@$y!s@+!}M5pB!%rs,!wb+!s0&B!{h+!s@&!s;$!%s#-6a!$5K-!{}-!sg,!x_,!{}'!{E+!{}2!y:%!#nu,!sO%E!yB7!#oF/O2S6i!yJ=E!yJ&Efmfl!{n7E!{nEj!y{+E!ym&!y{%Efm!y{%iO2S6k!y{&k!y{5!uZ:f0!~B?!uR&mO!~BF!uR'!}i0!ty/D!ty'mO2S6n!ty&n!ty5!%};+6l!{v,!%};2!sB%E!#sX+!u&/!{v3lO1Q6i!{v3l!{v8l!{v/EQ6j!{v7l!{v+E!{v5l!{v+E!{v2l!{v+E!{vF!wU-!#}Y+W!s@-!s;$f2!$>C,D!{v:!sg-!s{'!#8u+!{8,!{v=F!{v+!#V_%p!yM3F!wI+!sH&q!yM=F!yM&Ffnfm!{y7!&$UCS6r!y~+F!yp&!y~%Ffn!y~%qO2S6s!y~&s!y~5t!u]-!uD,f0!u<1uO!~7F!u<&S6vQ!}a0!{Q$w!}d-nO2S6xO2Q6uO2S6y!tl&y!tl5z!{l,tO!{l+zO!{l2!sB$!{l'!wI2!{l3tO1Q6q!{l3!sh$!{l4!s<$!{l'FQ6r!{l7!sK$w!t>'!{l2!sC$x!sC-!{l+!s@$y!s@+!{lC!#5z+!#>t+W!s@-!s;$f3Q!$Fq1!sR+!sf'!{W,!yy,!{W=G!{W+G!#8O6G!w1+!sE$S6{O2O2S6|!yA9G!yA&Gfofn!{W7!&%QCS6}!yo+G!{I&!yl%Gfo!{W%{O2S6!%<P%6!%<P470!u]'|!}LC!ts&S71!$?%&p!|h'S7!|y/oO2S73!tK'7!#L&$Q7!#L'475!{6+70!{'&4Q75O!{61!sB%!{6'!w'2!{62!sR$6{!{62!sh%!{63!s<%!{6'GQ6}!{66!sK%w!t>'!{61!sC%x!sC-!{6'!s@%y!s@+!{6<!$CE&p!#6m,4!vK$!sG%f;!zY,!$L0$!$NV06v!}>$Q6wO2Q!#3L$qO2O1!t#0!{='3p+01!wl$Mf!va$!xI$!xV$I!xj6H!xj&Hfpfo!z_7H!z_D76!y@+H!zQ&!y=%Hfp!s4$!|K+H!xF+!s`&7O2!|C@!tb'!zK-G!t10G!t1&77!$I;,A!|j,!$Lp$!v2$!sd$LfB!v,,!uv%6~!tQ071!y;$Q!{U$!{I+!$HS,!t$&!s3$!$Mq5!t$$!vRE8!#]+%I!s?$!$O-&!v9+!$O1'D!wM,!$KZ$!tA'76!sV/!s80!|C'!u$/H!y5/!sL$OfE!v5,p+01K!wN3J!wN&Jfrfq!y27!&'oCS79!x#+Jfq!x#-Jfr!s4%!tA1I!tA&I!tA'S7:!xl/IfqO2S7;!sn+IfrO2S7!$O&-H!wL,!$LE$!uj$Op+01NfD!ue,!uY&!tO;qfp!uj$78!tL-p!u9-I!uG'!|`;!sh6H!sh0H!sh%!ys2IO!$OK5p!wV0sfr!{~3!vo+!v}&!$/r$1!v22JO1f4!$OQ17:Q!wm$!vt$!vh$1!#;X/K!#;X'KO!#;X5K!~3+!sE$!~P%1!$t'$!#_w$!zq$!sx/L!sx+L!sx7L!sx+L!sx'f0O3Q!%@^&!sr0N!sr+N!z0%=!su3N!su+!sH&>O2S7?!s{'!#>F+f1!#;f8O!w>&Ofwfv!{n7!&/5D7@!wo+Ofv!wo-Ofw!#5z0O!t|+O!s`%AO2S7BO!#<O$B!#<O4C!u3AN!u3&N!u3+!tZ-N!tZ0N!tZ&!tA%!%A$%7D!tA5!%A$+7!&9,&4Q7!%A$27!#u|&9!uN6!#=j2CO1Q7A!#=j2!sh$!#=j3!s<$!#=j&O!uF$!#=j4!sK$w!t>'!#=j1!sC$x!sC-!#=j'!s@$y!s@+O!#=j3i2W2EcpB112Wf!zO7M!zO+M!{C7M!u~+!%=J%O2S7FQ4IO3g03kHQ7=Q7?!zY+!t,$7=!sF$!s4'?!s4$O!#j{'1!tK,O!tK+!w+$!s]/!tV%7A!s<+!{_%!yJ7P!yJ&Pfxfw!{W7!&5SD7G!y{+P!ym&!y{%Pfx!{W1P!v/+P!s`%HO2O1S7I!}CC!tj'!t9-O!t90O!t9&!sx'J!zu,I!zu,J!zu3I!zu/!tl2!zu3IO1Q7H!zu3I!zu8I!zu/P!u,$!zu5I!zu+P!zu5I!zu+P!zu2I!zu+PO!#i~;!yA1Q!yA+Q!yA9!wh+R!uz+R!wh%K!sU+!#xq$!zE,!$8Y$!sC%4S!#p~$S7L!$'x$0O2S7M!sR,2f!tF'S7N!sR%Q7N!$'M$!{}$O!s;%g03kk!sf%f!$9?+0012!s-%0i2X1mpB012Xi2Y1n!s1$Y!tl&7L!}c$X!s+$Yf0!uQ0T!uQ+T!uQ%P!%Jz$8!|:$PO2Q!$[7%!sW'U!sW+!%@P$7QO2g03lKS7Rp+01\p+01[fQp+01Yp+01Xp+01W!{/6V!{/&Vf~f}!|s7!&/=D7S!{`+Vf}!{`-Vf~!|s1V!u,+V!s`%TO2S7U!te6U!te&U!te+!t4-U!t40U!t4&!ss%V!t<$C!u04S7Wf>!vp'W!vL$n>S7!v6$]p!vQ+p+01Zp!vT1!sr$!tc%!$<Z1WO!$<Z%7YO!$;r&~Q7YO3S7ZeS7[Q7Z!$<Z5XO!$<Z&X!~+$1S7\!sf'p+01AQ7\O3S7]eS7^Q7]!$%I2!$<WF4!$fL+!%+^,!$<W4hQ10f3O2S7_f2!%+b,!s[0S7`!$foV!$9-W46O2S7a!$8t1S7bQ41Q43!$:2G!sS&!$gp'7cO6S7d!$=[wlQ4@Q!%;t+7e!$hH:6O6S7fO7S7g!tW+7e!$/[[!$/O4!#Om2f!{e0h!}r9if!|X$OQ7if3O2O3S7jQ1!$$`$<f!sI$kf5O2S7l!s:&2O2S7m!$/RK!$_i/ZO!#g%&Z!tM%n!#P;%Y!$/G'!sI$@!s0+!s]'fAp+01NO7!$/F4!~4&!}I+O2eO:i2Z2_!vH%ZO;!#N<%!#5m9g03oaS7oQ7U!~z$Q7oQ7V!s1$O8g041MS7p!#4S5W!#4S%Wp!#|W%!#6=5!&;QCS7q!#5/'W!#4y%!#5/$!s}%!#6@0W!v2+!u_$S7rO2S7s!#4A1!t&,tQ!#43$!#3N&!#3QB!~GE!|U\7f!$G5F!%7x%SO2S7u!$:|K!tA;eQ5N!$rG-!~?WC!~?$!%FC&!#4;$v!~M+w!sdA7vQ4@Q!u@-!$;,]Ki2[4__p!#`_$[S7x!x?6!}t$f5Q18f1!ve$!#ED$7m!$Ey$!$:o$?Q1`!%7[/7y!#?J$7y!sZ&!$:oQK!s+$[S7zf0Q7n!t3'!}s'O2S7{!~HQGp!~M$9!~M7!u;'7t!u+&t!u+&S7|eQ7|efO!&\T$7oQ7s!sM$O1Q!}yE!$/W$!}|7X!}|E!#j>+!}n-!~#-A!~#1X!ui+!%[3$7~O2S8!#?B,!tA0S81!#?b2X!#?b&82!#>z-@Q82O3S83eQ83!#?b5Y!#?b'YO!#?b$84!sf/BQ84O3S85eQ85Q7xQ!xA$!#7g'[!#7g'[!uw%!xW-!s8%!xJ,!s0%[!xT+[!ui+[O1!#d0$Hp+01O!xTA8!t6&8!{6'S86eQ86efA!xT+80!sM$O1!$5/%_p+01^p!#CbD!$521!v<$!s0$X!#LI$!$52,!zc,!sL$!$52,!s{%!$528Y!{A/O!$520!v/$!#rb%g02KoS87g043@S88g02]LS89!x_,\!y#1:O1S8;Q7o!{<6\!{<&!un$!#tP$!{<7\!{<D8<!{<+!sr$D!{<-!t'%!{<1\!ud+!&N6$8=O2S8>Q8:O2S8?O2S8@!#R4$Q8@O1S8A!t;/!{4$CQ87Q88Q!uq$f!%=E-8DO1!uf9[!uf&[!uf2!u5-[!u53[!u5,!tt%EQ8!sF$S8F!tq'!#~F/O2S8G!#6B%4Q8!#\a+8GO!#Tj,8B!sd%!v,8!#TR0D!u{&IQ8=!#Tk18@O!$iE%8J!#Tn/8!#\e/\!uY$!#Tn3!s}%K!#Tq%\!#Tq3!sF%L!#Tt%\!#Tt0!sC%M!#Tw%\!#sZ>g044mQ!zc/[!zc1NO1S8Op+0!#3y$`fVp!}O1!x>F!yo$C!z~7[!z~EP!xo1C!xo3D!z~1!#4Q/O2S8QO2S8RQ8NO2S8S!t|9Z!t|&Z!t|2!tK-Z!tK3Z!tK,8QO2!t/$!'?}$!#862!ta$!|$$T!#7N-CQ8TO3S8UeS8VQ8U!#895!z<$a!s0&!#89$W!si/EQ8WO3S8XeS8YQ8!sf%!#PuI!#P<$!%-W&!%8/-8ZO4f1Q5J!%UgD!#PBk1IO2S8[!#PB28\!#PBM!sS&!#PB&O6S8]!#EMB6D!sH+6D!$We\!w?35PQ6J!%_x$3O2S8^!$VWLf!#wf&]!#<o'^O!#<o&!s0$9!s0&p+01a!#v{$X!#Ml9!sP$Q19Q8SO1S8_O2S8`eQ8`e!tw$!$T'$8!$Q^$!#5J/8:!}<&!%jQ'8a!#3>%+01Xf!#@[3]!{K+b!z`2bO3S8ceS8dQ8c!{K6^!{K+^!{K'e!si/GQ8eO3S8feS8gQ8fg046iS8h!#5r%_O!#e<,!s3$D!s0&O2S8iO2S8j!$XJ&5!sZ-8i!t3'g047KS8k!sC2S8lQ8i!#j>'8Q8i!sH,!sb'Q8l!s;-3!#9Z$mQ!ss+`!tl/`!tl+`!#:,&n!%|v%!%ZH;!s%$!%ao%W!%c33!s%+\O1S8oO1S8pO1S8qO1S8rO2S8sQ!%d?&j3S8t!s1&\!%dR%=!#6e'u!s|&8qO2S8vO3S8w!t=08pO2S8x!s:1oO2S8yQ4_O3S8zO3S8{O3S8|O3Q4bO2S8}!u2&!s/Y4WQ8|!sp&~!sC'!s/R!%eB7!s$1!#_m8!s+%mf3!#_I%8O2S90O4f2Q3lO4S91f!sX8!sS$9O2S92f9!#_v,!s22!sS$4g!#6x/93!%e\Eg047hS94!#SMN!#]g9;O6S95!$v[BQ41!#7R%8[!#7U&JO2S96O3S97!#U9,!#TKU97!%e`0J!zM$98!#8@?!tj1!sS+!#Vf]!v?:<O6S99!#XDG!#:q,8[!#Vl%!uM%6FO2S9:Q3~O3O3S9;!#Xq%8aO2!$lnN!#cKE!tD$96Q9:O3S9<!vc'!$mpr!%Nf%!%{\&S9=!sVG!$yL'3{O1S9>O2S9?!#=C+9@!tv,!w6B6A!$|c,9AO8S9B!$n<iOi2\4__x!$1{$\i2]4__x9!s4$]!s+$K!s+$[!#7\D5^Q1Af!#QU$0!$yr$2f5O2S9C!#9L,9Cf8!#9D&f1!'2?$!sC$f;!#[I%E!%i~'!%k3-9DO2Q!#='&Q!#sd&f7f6O2S9!%VO&1Q2OQ6L!#4>$F!s3&:!#yv$5!%jv$!#v[%9G!#[xQ!%ju4\!s+$]!#\>-!#Vx%?!td%H!#<q+b!#;_-b!#;_'b!uR%IO2S9J!sQ-!#A?$a!s0+!sX0!#?i%b!#A]'b!#A]'bO1f1f6f2f5f<fIO?!#A]$i2^2z!%Gp$^!s+$P!#Ao05f1!#=Z+]!ty/]!tG+]!ty%KO2S9LO2S9MeQ!s&&!#Mt%!$q5%!x}$!#BI4Q8?!u1$!s-$O2S9NQ!#BB-c!%5r2S9OeQ9OeQ!#JL$!#Ig7!#Ij5!%Pdf!}F@6B!%t|09P!}~I!${d/!%ux,3~O3S9QO3S9R!s<'m!%y%$9S!%v9%!s<%j!#6Q$!#3H%!~\b!vi65[!z{$Ef1f3O2S9T!%Nf$9U!s=%!~/$Q7yO2S9V!%tU$!sM$W!#QF%!&'w,S9X!#eh3!|hD!#J$DD!s0+Cp!#J<2!#J7$O!%[#6!u5+Q8_!z?$SO1S9YO2Q1D!s3&ZO2Q9XO2S9[eQ9[!z3@!z04K!%':`!#:i$!&3+'9\!z]C!{#-9\!#O'l!#6R'0f!#H|$9]!y%&2<Q4T!x?O!x9EC!xC4f8fE!#v':2<Q9ZO2S9^eQ9^e!#br%8N!u,$!#eM$!z9%!#O/%8Q8:f0!#[=+!x=/!#sW~!#sW&!#{w,!&'@W~Q4@Q!#qj'!#qgGv!#qg/!#}7h7jQ7l!w#21`!&7M/9_!w6%9_Q9_O2!y;N!#|U/!xx0!#kZ'!yTD!~S%RO7S9`!yP5g048LQ8OO1S9ag048lQ8N!xy~!xyC7w!wat8Q1?!w?$!w=MQ!vI7O2O6!xW2!#5w$8Q9YQ9!&L0$9beQ9beOAg049JS9c!&Rs'122!s21A!#Ws%bf0O!'/?$!'yw'_1p!sL$_!sL$3!sL&fWQ8A!xD$!xg$Q8@Q88Q!#mE$8E!~5$O2S9d!'[7%4!#h>%!s1$9dO!#iE-AQ9N!#ge$!#hX2!sY$u!#?g$!#h-,8IQ1D!s<5KQ1w!s<5LQ1x!s<+!s9%MQ1y!s9&O!#hF3O2i2`2C'!x5$`O2Q!vUGc!vU3!vP3cf0fXQ19!#n6'!#],-!}S,eO1S9f!#g'8]!#g'%]p+!%&1&!#i%6!sx0!#i%79g!#g\'!sr$!#na$!#g\$!t'%O!#i%/]!}x+!#E%%hO2Q9eO2S9iO2S9jO1S9kp!#uk'Q9jQ88Q!u>;!#sA/!u>-!te-\!te3\!te,!tL+O2S9l!yu+9j!yu,l!yu/9k!#FM%9i!u>$!s-$!$Ew1C!se&?O3S9m!zB0!s?%u!s\%!#pi0!uo%n!s1$!sD3w!sD&o!s1$!sD3x!sD&p!s1$i!#p+0!sA%q!s1$i!zb;!z\%!sy$lQ87Q9jQ1E!ub$!xU,rO2S9s!sD$l!uz'lO!#sv09t!#OO%4Q9s!v`,t!v`0r!#J}1!xz,!uL/9nQ9!'3?%!vb3!t$$!#sX&]!xX$!v01!vF$!s|'!s>/p!#sH%]!vB-!v:$!s;+!v:5f0!}[9e!}[Cef0fZ!}[6!'F%/S9uO1S9v!{C9_!{C&!{p$Hp+01G!}[7!'F{CS9w!{t+!sr$GO!{t,!t'%O!}[0_!w_+!#h$$9xO2S9yQ9uO2S9zO2S9{O1S9|p!#v%'Q9{!}^$!uA:^!uA&^!uA2!th-^!th3^!th,!tO%}!tO$O2S9~!}a,{!z#,~!z#0|!ze'!%B1$!s-$!}a5!%n6&!yz1{!}^&z!}^5!sA$D!sA5w!sA&w!sA5x!sA&x!sA+!}U+!s>$y!s>&!z<5O!z0-f!z0$3!z0=ff1f[!z06!'Hw/S:0O1S:!$$$9`!wm&`p!$kq'!z07!'IqCS:2!xF+`!x5,!xF%!t'%!z01`!z0+`!sf%3O2Q:0O2S:4O2S:5O1S:6p+01bp+01aQ:5Q88Q!u>;!|H0!u>-!te-_!te3_!te,!tL+O2S:7!z&+:!$v?&4Q:7!z&/:6!z&&:4!z&%:4!z&6!se%!z&3!s<%u!sY%!z&1!sA%D!sA5w!sA&w!sA5x!sA&x!sA+!z&'!s>%y!s>&!z$:l!$-M-!wX&!'J%/S:8O1S:9!w>9a!w>&!~r$!s8$I!yV7!'J{CS::!wo+a!w^,!wo%!t'%!yV1a!yV+a!sf%;O2Q:8!x0%<!wd'<!u@1=O2S:>!uh&!uI;!{y0!uI-!tp-`!tp3`!tp,!tW0?!tW'?O!#<$0:@!#<$':>!y{,@!y{0=!#<$+!ue4A!yQ3<O1Q:;!z@3<!z@8!t@$!#<@&a!uP$!z/5!sa$w!tA'!z12!sC$x!sC-!z3+!s@$y!s@+!z55!#<O$+01hf0O1f5!#56<if4f^!#565c!xD1BO1S:C!x;9c!x;&cp!$t?'!z^7c!z^ED!xl+!sr$K!xl-!t'%!z^1c!ww+c!sf%EO2Q:BO2S:FO2S:GO1S:Hp+01ep+01dQ:G!zS$!u>:b!u>&b!u>2!te-b!te3b!te,!tL+O2S:I!#56+G!z9,I!z90H!zw'!%4c$!s-$!#564G!yt8!s<$u!sY%!zc2!sA$D!sA5w!sA&w!sA5x!sA&x!sA+!z%+!s>$y!s>&O!#568!y_$jf5f_!y_6d!y_1JO1S:K!wG9d!wG&dp!$}d'!y_7d!y_EL!wx+d!wg,!wx%!t'%!y_1d!y_+d!sf%MO2Q:JO2S:NO2S:OO1S:Pp+01fp+01eQ:O!y_$K!{wF!u>-!te-c!te3c!te,!tL+O2S:Q!y_,O!y_,Q!y_0P!y_'!$xn$!s-$!y_5O!y_8O!y_&N!y_5O!y_&N!y_5O!y_&N!y_5O!y_&N!y_2O!y_&N!y_7!si$!#;m6e!yT1RO1S:!$<19e!w<&!~J$!vr$M!yT7e!yTET!wm+e!w\,!wm%!t'%!yT1e!yT+e!sf%UO2Q:R!x-%V!wb'!$gp0:WO2S:X!#;m&S!{wF!uI-!tp-d!tp3d!tp,!tW0Y!tW'YO!#;m1Z!#;m+X!yy,Z!yy0W!#;m+!ue2!yL3VO1Q:U!z;3V!z;8!t=$!#;j&e!uM$!z&5!sa$w!t>'!z+2!sC$x!sC-!z-+!s@$y!s@+!z03!#;j$3p+01lf7fa!#4h5f!wx1[O1S:!$EC9f!wo&!~}$!%0n$!z:7f!z:E]!xH+f!x7,!xH%!t'%!z:1f!wS+!'eB$:^O2Q:!'M=$:_!$=8$hp+01gQ:_!z%$\!|LF!u8-!t_-e!t_3e!t_,!tF-!#b-+!vm1!'eu/S:`O1S:a!t[9g!t[&gp!%7I'!vm7!'foCS:b!u4+g!t{,!u4%!t'%!vm1g!vm+g!sf%cO2Q:`O2S:dO2S:!%]4+88Q!u4;!x{0!u4-!t[-f!t[3f!t[,!tB+!$W2$!{T+9Q:!%^?'Q:!#:Q$!s-$!#894!%]}7!s<%u!sY%!}k2!sA$D!sA5w!sA&w!sA5x!sA&x!sA+!}1+!%^2$!s>&O!#896!y34!'k-/S:fO1S:g!v}9h!v}&!{=$Q!vV%!y36!'l$CS:h!wV+h!wE,!wV%!t'%!y31h!y3+h!sf%iO2Q:fO2S:jO2S:k!y30g!{AF!u4-!t[-g!t[3g!t[,!tB+!y35k!y3,!'kv$!s-$!y35k!y38k!y3&j!y35k!y3&j!y35k!y3&!'k^4!sA%x!sA+!y3+k!y3&!'k`5!sg$!#>D6i!y41lO1S:m!v~9i!v~&ip+01R!vW%!y46i!y4En!wW+i!wF,!wW%!t'%!y41i!y4+!'lP$:oO2Q:lO2O2S:p!w`'!'dm/S:qO2S:r!#>D&m!{WF!uI-!tp-h!tp3h!tp,!tW0s!tW'sO!#>D1!#h5+:r!{/+:!#h5/:q!sd%!ue6!yJ3pO1Q:o!z93p!z98!t=$!#>D&i!uM$!z$5!sa$w!t>'!z&2!sC$x!sC-!z++!s@$y!s@+!z-1O!#>D%!#4<3!'tT/S:u!$aj:j!w`&jp+01S!w9%!z'6!'uKC!x6+j!w},!x6%!t$%!z$1j!wA+!~>%2Q:uO!~o,!uD4!'r9/S:vO1S:w!uGFT!tJ%!uG6!'s3CS:x!uJ1S!uJ3T!uJ1k!uJ+k!sf%yO2Q:vO!#5>488Q!u4;k!u4&k!u42!t[-k!t[3k!t[,!tB+S:zO2S:{O!#6O'!#id%:!#id6:!#id7!s<%u!sY%!|'2!#id%!sA4w!sA&w!sA5x!sA&x!sA+!{I+!#id%:z!#6O9!x~4!#sh/S:|O1S:}!vpFU!vI%!x~6l!x~E~!wI1T!wI3U!x~1l!x~+l!sf$;0O2Q:|!x~:!u4:l!u4&l!u42!t[-l!t[3l!t[,!tB+S;!tQ$2!x~+;!+r[$!s-$!x~4!sN%!x~3!s<%u!sY%!x~1!sA%D!sA5w!sA&w!sA5x!sA&x!sA+!x~'!s>%y!s>&!x|4!#<M6!'}8/S;3O1S;4!vq9m!vq&mp!%:/'!y#7!'~2D;5!wJ+m!w9,!wJ%!t'%!y#1m!y#+!'wm$;6O2Q;!$^,$;7!w^'7!u@18O2S;9!uh&!uI;!y<0!uI-!tp-l!tp3l!tp,!tW0:!tW':O!#<M0;;!}D+;9!{$&4Q;;!{3/;!&k\%!ue6!yH37O1Q;6!z737!z78!t=$!#<M&m!uM$!y~5!sa$w!t>'!z$2!sC$x!sC-!z&+!s@$y!s@+!z+/!s$%!#<M7!'|&/S;<!#<M:!z'0!%A9$!z'7!'|yC!z$1V!z$3W!z$1n!wA+n!sc&;!&B@$!#3~3!uJ/!'u=/S;=!uJ;o!uJ&op!$~~+!uJ6o!uJLo!u9,!uJ%!t$%!uJ1o!uJ+o!uJ'=O2S;>O2S;?O!#5-'>!sN$!s-$!#5-4?!yu8!s<$u!sY%!zd2!sA$D!sA5w!sA&w!sA5x!sA&x!sA+!z&+!s>$y!s>&O!#5-2!w]9!+tx$!w],@!w]:20!w]%20p!%'b'!w]6!su1!w]?!so%X!w],!t$&!w]0!su%!tv'!w]%@O2S;AO2S;B!w],!&:;$!s-$!w]5B!w]8B!w]&A!w]5B!w]&A!w]5B!w]&A!w]5B!w]&A!w]2B!w]&A!w]1!sc$!#9c5!+|;$!wX,CO1S;D!w[91!w[&1p!%/G'!w[71!w[CS;E!w^+1!wM,!w^%!t'%!w^11!w^+1!sf%FO2Q;CO2O2S;G!w\'!%zO/S;HO2S;I!#9c&D!y~F!uI-!tp-0!tp30!tp,!tW0J!tW'!%n;/O2S;KO!#9c'!%Z}+;KO!#9c-!#t+%!ue6!yF3GO1Q;F!z53!#tF7;!%Zx-21!uM$!y|5!#t5$!t>'!y~2!#t7$!sC-!z$+!#t9$!s@+O!#9c7!~f:2!wr1L!~f;2!wf&2p!%7T'!z172O!~fK2!x',!x<%!t$%!z-12!wG+2!~f'LO2S;MO!#EJ,!'{#%;M!~c6!ud23!ud1N!ud;3!ud&!%K_,!ud73!udL3!uS,!ud%!t$%!ud13!ud+3!ud'NO2S;OO2S;P!ym8!s<$uQ;O!#4|4!sA$D!sA5w!sA&w!sA5x!sA&x!sA+!yz+!s>$y!s>&O!#9Y6!w344!w31Q!w3;4!w3&4p!$HT&\!w374!w3L4!vz,!w3%!t$%!w314!w3+4!w3'QO2S;RO2S;S!w38S!w3&R!w35S!w3&R!w35S!w3&R!w35S!w3&R!w32S!w3&R!w3/!sa$!#9/65!w-1TO1S;U!w195!w1&5p!$Qu'!w175!w1CS;V!w4+5!v{,!w4%!t'%!w415!w4+!,Ni$;WO2Q;TO2O2S;X!~$'!%G}0;YO2S;Z!#9/&U!yTF!uI-!tp-4!tp34!tp,!tW0[!tW'!%:[/O2S;\O!#9/'!#xN&4Q;!&X#&!x#$;Y!#9/+!ue2!yD3XO1Q;W!#4Y1!ut%!z34!t=$!#9/&5!uM$!yz5!sa$w!t>'!y|2!sC$x!sC-!y~+!s@$y!s@+O!#9/=!~<46!wr1]!~<;6!wf&6p!$S+'!z176O!~<K6!x',!x<%!t$%!z-16!wG+6!~<'!xo$!w%7!uO2!#S11^!uO;7!uO&7p!$<2&_!uO77!uOL7!u>,!uO%!t$%!uO17!uO+7!uO'^O2S;_O2S;`!yB%;_!#4O4!%4O$!sA5w!sA&w!sA5x!sA&x!sA+!yO+!s>$y!s>&O!#8Z1!vs78!vs1a!vs;8!vs&8p!$Nj'!vs78!vsL8!vb,!vs%!t$%!vs18!vs+!+L^%Q;aO2S;bO2S;c!vs&b!vs5c!vs&b!vs5c!vs&b!vs5c!vs&b!vs2c!vs&b!vs,!s_$!#8B69!vn1dO1S;e!vq99!vq&!$|c$!ut%!vq69!vqCS;f!vt+9!vc,!vt%!$}h%!vt09!vt+9!sf%gO2Q;dO2O2S;h!#6i&!#{#0;iO2S;j!#8B&e!y<F!uI-!tp-8!tp38!tp,!tW0!$^b&;!#l&/O2S;lO!#8B'!$_H+;!$_H/;i!#8B+!ue2!yB3hO1Q;g!#8B2!ut$!#8B3!+ts'!x-%;f!#8B6!sa$w!t>'!yz2!sC$x!sC-!y|+!s@$y!s@+O!#8B:!}|7!#`K/S;m!}|;:!wf&:p!$<o&b!z17:O!}|K:!x',!x<%!t$%!z-1:!wG+:!}|'mO2S;nO!#h1&n!}y4!uW2;!uW1o!uW;;!uW&;p!$8g&c!uW7;!uWL;!uF,!uW%!t$%!uW1;!uW+!,gG&;oO2S;pO2S;qO!#4:$p!y@5!sA$w!sA5x!sA&x!sA+!y<+!s>$y!s>&O!#8,/!vV7!$Qa0;r!vV;<!vV&<p!$5<&d!vV7<!vVL<!vE,!vV%!t$%!vV1<!vV+<!vV'rO2S;sO2S;t!vV&s!vV5!&W&$!sA5x!sA&x!sA+!vV+!&V~$!s>&!vT+!#7h6=!vQ1uO1S;!$bm82=!vT&=p!$GO'!vT7=!vTCS;!$cF'!sr%e!vW-!t'%!vW1=!vW+=!sf%xO2Q;!$c\$;y!#67&y!u@1zO2S;{!#7h&v!xwF!uI-!tp-<!tp3<!tp,!tW0!$di&;!'sx/O2S;!+bm+;!$eO+;}O!#7h-z!#7h+!ue2!#7h2yO1Q;x!#7h2!ut$!#7h3!#{'%!#7h$=!uM$!yv5!sa$w!t>'!yx2!sC$x!sC-!yz+!s@$y!s@+O!#7h:!}_7>!wr1~!}_;>!wf&>p!$5}&f!z17>O!}_K>!x',!x<%!t$%!z-1>!wG+>!}_'~O2S<!,][%DQ<0!vd4!uW2!$]B/S<1!uW;?!uW&?p!$CO'!uW7?!uWL?!uF,!uW%!t$%!uW1?!uW+?!sc&<!tu$2O2S<3!x}$Q<!y@3xQ!sA%x!sA+!xy'!s>%y!s>&O!#3u&!v9:!'v</S<4!v9;@!v9&@p!$78&h!v97@!v9L@!v$,!v9%!t$%!v91!'wE'2!+eq%Q<4O2S<5O2S<6!v9&!#R<4!sA%x!sA+!v9+6!v9&!#R8%!#7-;A!v417O1S<8!v79A!v7&Ap!$0{&i!v77A!v7CS<!&WY'!sr%i!v:-!t'%!v:1!'&b'2A!sf%:O2Q<7O!yM$;!#5U%<!#@K0<<O2S<=!uh&!uI;!xZ0!uI-!tp-@!tp3@!tp,!tW0>!tW'!~t0O2S<!,|[&4Q<=O!#7-&<?O!#7-,<<!#7-+!ue2!#7-1!u^$<:!#7-1!ut%!#7-2!t=%!#7-&A!uM$!#3H3!sa%w!t>'!yv2!sC$x!sC-!yx+!s@$y!s@+O!#7-=!}B4B!wr1!#v};B!wf&Bp!$2-&j!z17BO!}BKB!x',!x<%!t$%!z-1!'2H'2!'^|%Q<@O2S<A!#7-$wQ<!vG5!uW2C!uW1B!uW;!'-t%2Cp!$+l&!'1F6!su1!uW@C!uF,!uW%!t$%!uW1C!uW+!'yh&<BO2S<CO2S<D!x`$Q<C!x^2!s>$y!s>&O2!ut?!'3E/S<E!ut;!'$r%2Dp!$&R&!''L62D!utLD!uc,!ut%!t$%!ut1!'&d'2D!ut'EO2S<FO2S<!$h~%<!$h~1!s>%y!s>+!#6L9!',F/S<HO1S<I!ur9!&{%%2Ep+01n!tu%!ur6!'-@D<J!uu+E!ud,!uu%!t'%!uu1!''W'2!',[$<KO2Q<HO2O2S<L!#4s&L!u@1MO2S<N!#6L&I!x=F!uI-!tp-D!tp3D!tp,!tW0O!tW'!&a0/O2S<PO!#6L'NO!#6L'PO!#6L-M!#6L+!ue2!#6L2LO1Q<K!#6L2!+p\7!t=%!#6L&E!uM$!#6L4!+p_$!t>'!#6L1!+pb$!sC-!yv+!+pe$!s@+O!#6L=!|}4!&+9/S<!#sp;!&y|%2Fp!$2,&!&{w62!--#E!x<&F!x',!x<%!t$%!z-1!'%q'2F!|}'QO2S<R!#6L$xQ<!#r^1!uT2!$&,0<S!uT;!&u&%2Gp!$%R&!&vl6!su1!uT@G!uC,!uT%!t$%!uT1G!uT+G!uT'SO2S<T!uT%yQ<T!uT$!uK2!&xB/S<U!uK;!&oQ%2Hp!$,i%20!uK7H!uKLH!u:,!uK%!t$%!uK1!&y<'2!sc'<UO2S<VO2S<WQ12!uE3!&w5/S<XO1S<Y!uHF2!tK%!uH6!&x/D<Z!uK11!uK32!uK1I!uK+!,#6$<[O2Q<!$:o%!%{;&19!'x%$!#3D&JO1!u\,!$/v/S<\!#3T$!#3;%f!#pk+!#37%!'pA$u!u}9L!u}&Lp!#y%%24!u}7L!xGL!so$4!uz-!t$%!uz1!&rV'2!&rV%!uS,!#8?1]O2S<^!}O/!'qh%!sq'!&k+'2M!sX%_!sQ,wf!%4`$p+02!$wV/xf!#Kv$p+02!$&A0f!$Cy'2!&eP%3p+02Wfbp+01MQ19f8O!{g$Sp+02Rf8!,Gm&9O1!s,&g049d!w59T!w5&Tp!#[2%2<!w57T!w5L!so$<!w5-!t$%!w51!&d&'2T!w53!t80O2S<`f;!,~T-0Q5bf;O1Q5bQ<!,_$15_!s@%_!s@41@!s@$1@!s@42:!s@$2:!st5gQ5hf;O1O1!'[I%!sH$!wc->!s{%>!sa&O!#:2'!t{0<!t{%!wE8!&cy%2Up!#XI%2=!wE7U!wELU!w4,!wE%!t$%!wE1!&gp'2U!wE3U!wE3a!w%4<!w%&!%5X2@!s@$1@!s@42:!s@$2:!s@4!w%%<!w%/a!w%3<!w%&!%68/!si$lQ87f!%8^%f!#df0<bO2S<cQ87f!#PO%f<!uP3dO!#Af'cO!#Af'!%Y?/<b!#5H+!&i>'2!,sd5!tM%!v~'!sQ?C!sQ%!#Az3!#yE%!#Az$V!xo3!&kWC!#BP4!t6%w!tT'!#BO/!sB%x!sB-!s?%y!s?%y!s?+O!#BM<5bf>!{@>!&Sk%2Wp!#Uq%2?!{@7!&^iC!{@+!so$!,tQ&!t$,O!{@0!&^i'2W!{@3!t80!vM35_f?!{=%!uC8X!uC&Xp!#Z$%2!&V062X!uCLX!u2,!uC%!t$%!uC1!&V,'2X!uC3!t80O2S<!%'12@!uF$1@Q!s@32:!s@$2:!s@4!}C%?!}C/e!}C3!s{$>!sa&O!#5D4_f@!ve>Y!ve&Yp!#V_%2A!ve7Y!veLY!vT,!ve%!t$%!ve1!&T<'2Y!ve3!%0i2<f!ve4!+=W$Q!s@32:!s@$2:!s@4!ve%@!ve/f!ve3@!ve&fO!$'Y4fA!#4_%!#b`1gO2S<hQ87f!&ST%f@!u43iO!#5$'!'_r&4Q<iO!#5$-g!#5$+!&X''2ZO!#5$4!tM$!vb'!sQ?Cf!+=~&!s;'!#5$$!tQ$!#5$&Z!xS3ZO!#5$T!t6$w!tT'!#5$0!sB$x!sB-!s?%y!s?%y!s?+O!#5$=_fB!z|>!&QW%2[p!#TM%2!&QW62!&QWC!z|+!so$!&P/,!t$&O!z|0!&QT'2[!z|3!$?41!zy4CO!zy$!uC8!%gY%2\p!#X\%2!&[t62\!uCL\!u2,!uC%!t$%!uC1!&Xj'2\!uC3!t80O2S<j!}#4C!}#&j!}#7C!}#/j!}#3!v%$>!sa&O!#4d11@!-YN$!vI:!%m<%2]p!#Tw%2!%m<62]!vIL]!v8,!vI%!t$%!vI1!%g='2]!vI3]!vI3k!vI4D!vI&k!vI7D!vI/k!vI3D!vI&kO!$$92f!ud%!-ft%!tO'S<lO2S<mQ87fD!sG&D!tp3nO!#4H'mO!#4H'!-bo&!#4H$l!#4H+!%{$'2!&OG$!#4H0!tM$!vF'!sQ?!-_X%!#4H3!tQ$!#4H&^!x73^O!#4HT!t6$w!tT'!#4H0!sB$x!sB-!#4H&!s?$y!s?+O!#4H<!-cl&!z`:!%`w%2_p!#U9&!%jA62!%jAC!z`+!so$!%hT,!t$&!z`1!%j>'2_!z`3!t80!vM32:fG!z]%!uC8!%\Y%2`p+02I!tF%!uC6`!uCL`!u2,!uC%!t$%!uC1!%eQ'2`!uC3!t80O2S<o!|c7G!|c/o!|c3GO!|c%oO!#}#3!-\N%!v,;!%b'%2ap+0!s8%!%b'62a!v,La!ut,!v,%!t$%!v,1!%_A'2a!v,3a!v,3p!v,7H!v,/p!v,3H!v,&!$8U%!#3h+I!#3G%!#^v1qO2S<rQ87f!$dt%fH!tT3sO!#3h'!%5e+<!%w#&!#3h$!%5e+2!&D2'2!-/w'!#3h,!tM$!v&'!sQ?Cf!'Ag7<!%5y-!-?-$!ws/!-1_C!#3h5!'B<'2!$Iq3f!'B;'2!$Ir0f!'B:'2b!#3hA2:fJ!zD>!%Xp%2cp!#_#&!%ai62!%aiC!zD+!so$!%`#,!t$&!zD1!%af'2c!zD3!t80!#O43!zA$K!zA-!uK8!%T\%2dp+0!#ab%!uK7d!uKLd!u:,!uK%!t$%!uK1!%]R'2d!uK3!t80O2S<t!|G3KO!|G%tO!#yb1!ui%L!uiC!%PD%2ep+0!tq%!%Yj62e!uiLe!uX,!sv%!t$%!ui1!%W$'2e!ui3e!ui3u!ui3L!ui&u!xR+lQ87!-is$19fM!sg/S<vO2S<wQ87f!#wX%fL!t03xO!#30'wO!#30'xO!#30-v!#30+!%T`'2fO!#304!tM$!u^'!sQ?C!sQ%!#303!tQ$!#30&f!wO3!%W#C!#305!t6$w!tT'!#300!sB$x!sB-!#30&!s?$y!s?+O!#30<!z$%N!z$C!%MN%2gp+02Pp+02!%Ui62!-=ZH!so+!%T1,!t$&!z$1!%Uf'2g!z$3!t80!vU$!y}0OO!y}$!uB8!%IG%2hp+02Q!tE%!uB6h!uBLh!u1,!uB%!t$%!uB1!%Qu'2h!uB3h!uB43Q3P!|$&!%h+%!-fe0S<yO2S<zQ87f!$#%%f!$#$3{O2S<|!{x'zO1S<}!s4'{O1S<~!|1-y!|1,!%Jz'2!%Ma$=0!|42!tY$!uN'!sT4!zc1Cf!$tA7<zO!|7-i!wB3!%P-D=2O2S=3O1S=4!|@2!$tf$!t`'!|@1!$tg$!sB-!|@'!$th$!s?+!|:/S=5O2S=6O2S=7g04;MS=8Q!/?f:!&@\,!sASQ1!s/%1Q11!s/,1AQ13!/@@-Q87!-\f%9!-\`0O2S=9Q87fU!sD&!#lm2=:!%aT%0!+J{%6Q87f!%h'%f!#e%42f7!+ly31AQ18f2Q19Q=9!w[%AQ1:f3Q=9!s3&;!s3+<!sJ&!s$'i2a2p!'Xo$aO2i2b2m!/9]$bO2i2c3bnd!s5$cO2i2d1B!s3$dO2i2e1C!s3$eO2i2f1W!s3$fp+02oQ!wT^!w9>p+034!w<-=:Q87fT!vK&!#u/2=;!vy4!uq%p+036!vd@:!vd1:!vd/:!vd&:!vd/!v^'!vX'!vQ'!vL'!vG%fz!v7D!utB3f~!ut,;Q87fS!ut&!-kY/S=<O2S==!uw5:!uw'5!uw@;!uw1;!uw/;!uw&;!uwMp+01e!ur%!uWB2f}p+01h!uZ'=Q87fR!uZ&R!xP3>!uW5;!uW'4!uW@=!uW,!t>$Q=!/E@&;!s6/<!sP&!u]A!#8[&=8!uN<1f|p+01g!u=&!uS%>Q87!-t;%9!-t50O2S=?!uS5=!uS'3!uS9!vC+9Q=>!uX1gQ=>!uX/!s6'<!sP&!uX9p+02k!uN,!uE+0f{p+01f!u/&p+02lf0Q=?Q<z!u,5>!u,'2!u,=Q!u,&?O1S=@!u0/fQ=?!u0/!s6'<!sS$!u03p+02jQ3P!$'M%ofz!z;%!wi%!uF$!sI%<zQ<{!tz5?!tz'1!tz=P!tz%<zO1S=AO2S=B!t},eQ<z!t}/!s6'<!sV$!t{'S=C!,AY'!sv%0!vy>!wM&?!#?d$4~!+$`+g04;gS=D!ub@fPfOQ<yfGO:Q!#?}$g04=VS=E!s]DfGO9O6!ty'!#?v/`!#?K+!zw1F!sR$!vu,8kQ1w!zV%EQ7hQ1DfR!v$'!y+>f0!u`$Q!+cn3!yB%?O3S=G!t9&!,2R,!t%&!#3L$!t#2O!#O73QO1O1S=H!sv&I!u1'8Q5_!}_$0O2S=JQ!,&~,RO1!t6-!t8<O2S=K!u}'!sx$2:!sx,L!sx+!s<%Q!-}S$!sx>S=Mg04?BS=NQ1>!uz%!/%=$4~Q!/#q%4!{r04!w}&=1!wW?!s%&!xF$k!xF/!$vV1!#9T-Of!x,E!s|,j!s|/j!yD3PQ1EQ=!,ug,S=QO2S=RQ1AQ!v`%=MQ!uk+f0Q=Q!ufA!#E@'!um4!&}Q$=O!#GR+!%e='2k!t_'S!uO@!tf;!sy,!%h\'2j!uE%TQ=Qf0!t{:5b!t{;!u>&kO1Q!tb>S=U!te,!|6%!{|3f!{wC!{]+!{O4f!{JC!u}4!ud$!u1&jO1O4S=VO2S=W!ur7_!ur1!uA5!}a$f0!}T&XQ!~L3!x#-!|C:Y!uY27M!uY'f1!sg1!u\?!u58=2!u-A!uV&!&_M&Q=YO2S=Z!t]0!,6c&2k!,6c6!xk$!tsGS=!&-`$=\Q!#3x'!#3j3!x;@Q=!+ov%!u[22:!wj=!t</!vv0!#PJ1!%p+D=]!tiV5g!,>f$2i!#7k$^!wU9!w8&XQ!vB%Q!#790!wB7!s<+Q!tf@S=_!ti;1>!{@@!ta%!#9~,!|<'1S=`!yC&!t{+=_Q=Nf0!|h5!tH23PQ!#3C3!z:$EQ=QQ=!-h~$2S=a!#@l>=F!sV$F!wb/bO2S=cQ!{C8i!{C'!}P7j!}P,g!#<y>=^!sj/!{y+j!{y8j!{y+j!{y/g!#<p8d!x]6j!x]8!vI&!zv/!%zECS=e!tP>S=f!#5o$!vG'=1Q=b!#XW,4S=gO2S=hO2S=iO2!v&$ap+02f!'NL3!|S%BO2S=jO!'Ma+2SQ=jO3S=keQ=k!'NI42lO!'NI%2l!vM$1S=l!sf/UQ=lO3S=meQ=mQ!'NA&2mO!$PZ,!s3$D!s0&O2S=n!,R8+5!sW-!s>$!xA%!z@+!s>'S=oQ=n!#jr'8Q=n!sH,!s]+=o!s;-!#wn$!sp+n!ta/n!ta+!%hb&10!u4,oO!#@i3!s9$!vj'!%gs/!xI1!#=\&!%gG'2!%gG%S=p!ul5oO1Q!s>$!ul2!s>'S=qQ=p!ul/p!sH,!ul,q!s;-!ul1!-nh$!uA0!s9%!uA&30!uAD3!%e''3!%e'%!vL%!s%A!'QV1!'Q'&Q8t!s+$uQ8xO3S=rQ8z!--|$bO2S=s!s^&!s/Y!'Rl+]!t6,4^!t-+!sqW!sn,]O3!ss$!sq2!'P[ES=t!'P^>!'P83:O2S=uf:!+108!,gI-!-7h-:Q90O4S=v!+2-4if:Q4gO4f:!s>092!t20!s2-!-7`F!'P}P!'2'@!-GC'2!#3#$w!,8a+!'M\74!'aC$!,D\'!s;%8Q4!w4$!yp$y!'2xG!tH&KO2S=zQ41Q!s^+!'QsY=yQ4@Q=w!tLH!tA&w!'QcM!w<n!w+/8[Q48O3S={!'SlM!sS+S=|!vM[{!vMN!tD&!vMO!'PEE=z!tK'!'Rrr!{#596!'iE2=}!,B0/S=~!szA!sV&G!uz'!,B]+9AO8S>0!'RSj!s+$\!s+$]i2g5__x1!,HX$gQ!#8I@!#;&&f!'E%&!-K}$`!-KI/>!s'$!#9f0f5f4O2S>3O2S>!+$O'f9Q>4!#;I,>4!'R|,9!'R|'!tD+9!,Bz$6O2S>5!sO+2Q>5O3S>6!sn,5f!,X[+2f9!sn&15f2f;O2Q!'R\qgf0f!#tt%32!'=K&31!s0+2!#?x&3!%n{'!s0%@!s0+9!s0&f3f8f2f4f7p+01ZO>!':K$i2h2z!,rA$hi2i2H!s2%i!s+$!'R25!#Ip%!'QI&3PQ=cQ=i!#Dg2iO!#Dg%>!,R-&0p+02QQ>7O3S>8eS>9Q>8!#Dj5jO!#Dj&!#H9$1S>:!si/SQ>:O3S>;eS><Q>;!y_3!+FQ?!s+%!+FW%5Q3iO4S>=!+F,/1!sL5!s6%l!-_I/>>!#;5F!~\g:!~\3>?!'^t0>@!szA!sV%!'^a'S>AO6S>B!'SdH9R!'bt+9R!tO&C!#3O&!'u=l!'S#%Q9_O2S>DQ1EQ>D!~Y/EO2!|]G!'M8&2k!|3'!#KT$@!s0+C!s0+!#Kr&p+01TO6S>F!'CG4!{H$dQ=hp+01[!s4$fQ=g!|R$g04@eS>G!#T$-!$%C+!#i'+!#N:&!#NJ2p+02`Q!{o%!{2$!'a?5!{5E7_!{0&!{,B5IO4S>H!zsv!#9U$!zO+!sSG!zL-IO6S>J!zL+!-5TbS>KQ!-4H2!#Q=$!y/MD!y//!wl$!'XM7!x$-!w}3!#L;78z!#Kz&>L!sE&!s/S!#JW7!#5B>l!,iY%!y3@3Q5W!#I4G!'Y9C!x7-!sH:!+Ry]!yJ,MQ4BO7S>N!#@W+4!s}VE!zv$!#4|&S>O!+INZ6A!+Tg,>!,]RA!#8244mQ9Q!#K^'E!'b{$!sA+4AO3S>Q!#F?,!#C5dQ!zn59]Q1=Q!,hF'4Q!#AD$RO3S>S!#]b&<f3O2S>TQ7OO2S>UQ5^!#VN%1`!,]r%>V!#jX$>W!#W\&?!s[%X!#qW&EQ1Ef5Q>!#]w0>VO2!s?$!sT%!/7c$!,^NY!#8TD9!~UBG!~Z-9!~ZN!#?eL4Q7_!#TS1!+_g;l!sO%hQ10f2O2S>Z!#?dZ>A!#>kF!#Jy'!#JI,!#M+B!+]S-!z[US>[!vf07j!+k&$1!#>5BS>\!x\Ew!#7w-!-:Y%!'ZF0;!#Wf$O4Q1>fP!,3~%!#}E$PO1O1S>]f1O6Q2:!sD$5O6Q!0%k$f9O6Q5_!s1$=O6Q5b!s1$AO6!$?'%fJO6!$@}%fKO6!$%$%fN!'[_%!#j\-Q=!&I<%=@Q1D!$,A,!#j\;!$+3$!,e%1<!-<0&!t+$!,c`/=?O1S>^O!#j@F!$ZF%!-;/+!su&!,c$$!sp%_!#iK/>_Q!t&%!#j==Q!#j:0!sn&`!sn1`Q1@!uu1!ss5!#i]$!uc&D!s-%=AQ1w!u%%!#nh'S>aeQ>aeQ=Ce!xS'!#]C&PQ<}Q=6g04BNS>bfPQ<y!#vg&!$,$$8Q1?Q4~!#oW'!#C4@!-pIC!+@b%!s=%>>!+1+-O4S>c!'dFd!#:IB!+h2/>!+_iZ>M!+^N0!tDF!#JT,!#:\a!,qP6!#Ja%?!-7l$AQ>Tf7O2S>e!x1&!#9k$3!#9k1!#9VY!'k%-!#910!#E<N!#KE/p+02^!#9e<!#3;-!uF$<yO2S>feQ>fe!zp4Q!$0q%!#xo+PfPfF!#Wl'1?Q1QfP!#Y8$8!s2&!t2&!}Z%!#T|0jO!#T|&g!#T9-RQ>gO3S>heQ>h!#Ty5kO!#Ty&k!#Ty&i!sf/TQ>iO3S>jeQ>j!+/';!#Gn'8{!#Gc%k!#G6&!s/R!#GcS!}m&7Q4gO4S>l!+Kp-!-{B->m!#G{7!s6&m!-{$/>n!#=QF!+8m:o!#<uF!+4|+!#cq`9!+<a,4?!+%z+!+97%>o!#OW&!#d2U5LQ9=O6S>p!#?GN!tZ%>o!+'72!#cBk!-zJ=!/-Z%0f6!|1%=Q10f7Q9V!$UV%1Q4vQ2OQ4uf7O2O3S>qQ18!-<N$1Ef4Q9D!#4%e!-y56!~+$T!~+%!$Pa$!#4$+!s0%m!#42'!&ha'!s0%!#|Y+!sh$f3fRp+01U!-yC6!s+$P!#492!#3B$!#4=$reQ>r!#4=4EQ4~!$>6%O!-^m0!$>%-!sO$=Q!#>G$M!#<_6!w\6!+3lv!+3?P>CQ!+2m'j!zQ-!+2bt!+2N,Q9V!#MP,!+2H$MO2!#M=t!#:v&!#:V?]!+2;8!#Fq8!u8$<y!sE&!u/&S>seQ>sefFQ14fPO1e!s-'O6Q3PQ<~Q=5Q1PfOfE!#:d1O!#:d,O!#:d$!,B/$2Q=Ep!$Kb>fQfPfH!+k~%!$LB+!sL$O3g04D=S>tp!$Rg4!|B$!sn$fRfQfI!si,!0Hq%!$JJ$3g04EjS>up!$Uz,Q!$XE$p+02n!sn$fSfRfJ!si,Q!$Fb$QfSO1O3Q>bfSQ=<!#=$2m!#=$'v!#<@-UQ>vO3S>weS>xQ>w!#='5n!#=''n!#='&y!si/WQ>yO3S>zeS>{Q>z!#=-D!$'&2sO3S>|!s='wQ4aO3S>}!#^:'!+Rs&!s/S!#=UL>lf7Q!#='/7_f2Q!#<iH!#9}C!#cD,!#<Mlm!+Ni&|!#<M%!#<J]7c!#U:@!,4C%!/J',?0!#Juf!-@,'?1!#a<|3|!t4+2Q4oO7S?3!#KMN!w6&!,&^%?4!st+5!#?/$!#?3~!#?3+=Q10f0f6!$mR&f7Q>!%cf&1Q>!#_h&7O2S?6O3S?7!#LM%4O2S?8!#_u+7O2f;O2S?9!#5i%4t!#?@9!#?Lb!$7`+!$7G&!#?V$W!#92'o!#z6'0O!$7d,!#z+%0!#92&!s0&fVO1f5f!+{j$p+0!$`G$dO=!#9B6!uQ$=<O2S?:eQ?:eQ!#56$!#4Q:!#_m>>=f2!#_b$1Q>HO4S?;!#H]Y5NQ6D!$0ME@!#FbN6Q!#?+h!z<8!,1G%!$Se%!+Du$f2Q4q!#>{S!#ES/V!#RX,!xt2@!x`1!sT&f6!xe$!+J4;QfSO1!x_&<eQ?<!x_0Q!|c9!s%'!#:81!+hu'8rO1S?=O2S?>!$>a3v!s/'xQ4`O3S??O3S?!0Pc$4bO2S?A!t#&!s/S!#:VF!+fC4!#PT%:Q92!$<2,4gf5Q=uO4!#:hd!#fg$H!#:hf!#;\$!-N`+!sr_6HQ41Q!+ajL!sr@E!sr$;!srJ!}^/!#=fV7!#I{/!#JcN?4Q4?!#Jc5!#:/q!$6X%!s+$gQ!|SA!#:5$1f9O3S?BQ?B!s8&;Q9E!#:T';!#r$$1`f7!#R8-!#:g'!,Iz-!sH-S?C!$QP7?Df:O2S?EQ2OQ?Df;!sq%8!se$!1<w$M!#Ic%EQ6K!,?/$M!#;6E!#;<T!$6D1Q1D!%$g$!#;6=D!#;@I!0`y%!#;G$4f5fR!#;K,aO@!#5i9EQ=<Q1D!0h-$!#ML$?FeQ?FefIQ14fS!#ML%SO1eO6i2j2H!#6\$ji2k2H!+Tp$k!s+$!$7D$P!#TW0!#le&4~Q1!$i|/!#a9&O2S?G!%1:1!$dl$!%0y1!$oQ'?H!s>'!&`/$7fQ!$rg$!%1',jQ=eO2O1S?I!%0O1!sm$w!tK'!%0O0!sB$x!sB-!s?%y!s?%y!s?+S?JO2S?KO2S?LO!$^46!$n#+!si$=QQ?GO3S?M!s:+f0!uY+!uG7=Q!uG$?IO3S?NQ?LO2S?O!t861?!t8&!t&-Q=T!t'$S?PQ!$a#$!sa9!$2a'!sh/!sZ%!uq&?!w9&Q!s@$N!u4/!vc/?K!u|'!t13x!t1=!s{4!sy,!t'/S?R!tE0!wf-?J!tE,!tG3y!tGI!t'-!t%,!t3/S?S!tJ,!xq,!tG<!$o+2!tG5!xW&cQ1s!sJ$cQ1r!s/'q!s/'p!s/'0!tI%!$x:$O4Q!0ve$O4Q2:!s/&=H!#yV$!sF&!s~N!$at+!$b0+O4S?TQ=eO4S?U!$aG+O4S?VQ=`O4S?W!$9Q%!s=&X!{+&!vh$!vL'!vJ,!vT3S?Y!vW9_!vWu!uW,f0!vZF!uA$!tm:!$oI'!tf_?T!tV$!tMV!$n;2!tTV?U!tK$!uiN^!t;T?V!w/%!t,G!$m02!t4D?W!t'$!sz9!02l%0Q=bQ=0O3S?!$mp,=1Q=!~&$[Q!ydei!|=+i!x3%2!xA$!s7-^!uy$!s7+S?\Q?\O3S?]Q!#5B1!$Bh/O3S?!$&R,!#6:,!%C[+S?_!|o0iO!%Ca/S?`O2S?aO2S?bO2S?cO2S?dO2!#ih>!#R52!#~oP!#E^>>CQ41Q4i!#ES'!$Hhl!uz$>EQ4wO3!#BjFQ!$Gn:?[Q?d!#cY%=1O2!s:$QQ?!,<|'?O2S?e!s=$]Q?b!s=$tQ?\!sQ&^Q?a!sQ'!x8+!sA%_Q?`!sA'!x1+!#{N'!w|+2!$+m/!$2H,!$2<VAQ!{_%!{Qd!%5x$=!y\$f!%yb$?f!#9Y$@!s0'2:!s0'!$1M$!s3$!sI$>!sS+!tDR=3!t:%=3!t:'!s0&2:!s0'!t:%!s3$!t:&!s?%O3Q?b!~u'S?geQ?ge!v0@u!tt$Q=!sa1e!%MJ%fHO6!%Mn%fI!$681C!s1$M!$6C:!x:'AQ<|Q=7O2S?heQ?hei2l3Flv!{>$li2m3Fao!s3$m!/7F&1110!/7F6i2n3Flb!s3$n!sSEo3Fs!,}9$o!sSEp3Fp!tU%p!sSEq2Fp!s2$q!sR?2!sR$r3K2!+j'$ri2s3K1!s3%si2t2R!0,0$ti2u3Epl!s3$ui2v3Eb!%MN$vi2w3Ehw!s3$wi2x3Elk!s3$xi2y3Ef!s@%yi2z3Em!sg%zi2{3Es!sg%{i2|2u!/Ob$|i2}2u!/PF$}!#6A&9Q<WO!'Lt&<!&:j$!s-$!&IM/Q88Q!&L9:!-?p%!%r\$2p!&L9'!&K`,!sA$!#^X$!%Y8$!sR%!s7$!&KG,O!&JY1!&Mv%<\!&O~:!-?O%!s3%3!sz%!%[15!1HvE!tw&J!tf,!tw%!t$%!s7$!$x\'!1J_$!s0&!u:%\O2S?i!#N?&?!%V{/!&v}3K!t]/S?j!uT;K!uT&!s'$4!tW%!uT6K!uTLK!uC,!uT%!t$%!uT1!-A]'2!-A]%Q?jO2S?k!uT%DQ?k!uT/!&iK&<]O1Q<^O!&gB&!%|+/!&ZJ3!%g-0?l!uy;M!uy&!u5$6p+025!uy7M!uyL!s'$5!uy-!t$%!x4%_O2Q?lO2S?m!u>%xQ?!'kZ1!u>2N!u>1n!u>;!-@k%!tA%7!tA%!u>6N!u>LN!u,,!s2%!t$%!x91!-E#'2N!x9'nO2S?o!uT%yQ?!%{c%!|I$Uf`p+01KQ!'Z~4!%bZ/S?pO1S?q!u`9!-;=%2Op!';u%27!u`7!-E`D?!-dn'!sr%7!uc-!t'%!uc1!-C>'2!-Ef$?sO2Q?pO2O2S?t!#~X$!%g4$Q?tQ88Q!u8;!wr0!u8-!t_-N!t_3N!t_,!tF-!0dL$!vj2!%fg0?!+-|:2!-@j%!#^P$9!t-%!vg6P!yILP!tr,!t~%!t$%!vd1P!vd+!$?Y&?!+-|'!uA4!%Vd/S?v!uAH:!tD%!uA6Q!uAQ9!uA3:!uA1Q!uA+Q!uA'!+-p-!&nw6!%[Z/S?wO1S?x!uJ9R!uJ&Rp!'<V%2:!uJ7!1LrCS?y!uM+R!u<,!uM%!t'%!uM1!-@s'2!-@s$?zO2Q?w!{N%{!tH$9Q?{!u@1|O2S?}!uh&!uI;Q!uI&Q!uI2!tp-Q!tp3Q!tp,!tW0!#cr%Q?!0%c/O2S@!$R%&4Q?!'6B&4Q@0O!%ww,?!'73%!ue6!#dU0!u^%?z!#dV0!ut&!%nR2?!0{{'!st$!uM$O!#d-0w!sa&w!t>'!#dK/!sC&x!sC-!#8e&!s@%y!s@+O2!s$3pB112r!s+$s!s+$t!s+$u!s+$v!s+$w!s+$x!s+$y!s+$z!s+${S@1eQ@1efEfAf=f9f5f1f0fQfMfIO:!#Dd$!#D]$!#F9B!#Dv$!sLHx!sLHy!sLHz!sLH{!sLHr!sLHs!sLHt!#IaD~3H!,4:%~!sS'0!sy?`!sL7!1FW$i301epB2130!{9%1Z!#RD$!#JI$!s+$A!#4J:1!&Qt/S@2!#6k91!&S}%!'|U$!/6R$!#4G51!&S}CS@3!~U'!sr%!&T$,!t'&!#4G/!-%>,Y!sf%4O2S@5Q@!#QC$@!+y#&@!'a'0@7O2S@8!uh,8!'<]:1!&Z7%!+'_$!uQ-!tx-X!tx3X!tx,@4O2!-+s$2S@9!t\'9!#4O2!%qW&4Q@8!#4O+:!#4O-@7!#4O'!um5!+t00D!uf%@!%zd0C!u|&!#4R2!t@%!+2m&Y!uP$!#4R3!sa%w!tA'!#4R0@!&mq'!sC'!#4R&!s@%y!s@+!#4R4S@<eQ@<ei312K2!zh$1i322K1!s2$2i332R3!s2$3!zf4CQ!-AU$!zo$Q7!%z:2@=O1O1Q@=O2S@!'83&@!'832@?!sx4!-Nm%Q7!%{R2@!&Yl$@@O2S@!&Y=%Q@A!sL3B!x=,?!x=,B!x=/19!sB&!xB'!-Q<2@C!xB3?O1Q7!#wF1!sk&!xB4?!xB/VQ7SO2O1S@D!xE3?!xE+!1[04!sC%x!sC-!xE+?!xE+!&fC9S@EeQ@E!/I2$lQ1g!wd$S@F!s1$VO1S@!--t+@F!vC,G!vC3FO1Q!v&5F!v&8F!v&8!sh$!up4F!up?F!up<F!upEHepB012WQ1!-U-$QO2Q@!#d>$WS@IeQ!s&&f0O!#Xg$W!#73&0!s2$012Z!#7x'!/mM52!sL'W!tf$1Q7Fg04G!v+$Tp!+LW'p!+Ur'p!+bT'p!+mL'p+01L!-9^1NO!-9^&M!ul%!05k,!$Me$!sL+!05k,!-sC%!05k7N!s\+!&yj%Z!sB,!%s;&AQ1lg04H4S@JQ@JQ7oQ87!#705!#DY%1Qfyfx!#9U6!#IBCS@K!#7['Q!-d-%!#7X$QfyO!#9O/!#I?'!-a7$S@L!t>&9!sD8MO2Q1?O2g04IYS@!,XB$O!sQ'@MO3S@OO2S@Pg04K6S@QQ@PQ@OQ!sQ31EQ@!,`2,O3O3O2S@RQ!v:A!-hc+!v:'!ua-P!ua0P!ua&!uH&f!#>V&!-h/$@S!u@&!th0PO1Q@SO3S@TO2S@UQ@QQ@UQ@T!sL41EQ@S!u65!1uZ+@R!~J,V!~J/@M!vF$!s7-LQ@L!s7%!#gd1!sj%!#54&Q!ub$!#:P2!vo+!s0'!~A1!sE+x!sE-!~C&!sB+!s0'!#H&8!#vR$!-Bi,!#Q~'!|;%!-Bi,!}3%f1!-Bi6!#VB'!-i-&Z!sB,Q!|1-!xpB!#P&%1Rfzfy!|+7!#O|D@W!yI+R!y;&!yI%Rfz!s4$7K!{k/!-ip2@X!yQ7RO1Q@XO3S@YO2S@Z!yQ$ZQ@Y!sL41EQ@X!yQ5[Q!~uK!uo'!u>-Q!u>0Q!u>;f0O2S@\!u67!}v$\O3S@]O2S@^!u6$^Q@]!}q8\!u65!1s$+@[!{a,!1s$/@X!vA$!s7,7KQ7K!{a9[!{a/R!ub$!{a7R!{a+R!{a7R!{a+R!{a4R!{a+R!{a@@MQ!%N&%!sc%>!sc+?O3!s>-D!s>018g04LZS@!1ht'!yc,!sP'O2S@aQ1SO!$=z&!u?+2!vk&5!sc0S!zH+!1|^$@b!{</c!,v4+!sO$!s\0D!s\-dO2S@eO2Q15Q@c!tI$!%#U$I!uY0!+5y&g04M7!t\6!-pE2@f!t\/g!t\,T!t\/T!t\+!s\&hO2S@i!t\&g!t\-J!2Rn%341XpB013!0A<$!w72!+7o+8Q!w2%@d!vq4S!vq&!sb2T!sb5h!sb4!$mz%!uu4!-rc1!ur/j!ur,U!ur/U!ur+!-s>$@!'U+%5Q@j!uo&f0!tp0!2-_+!$d9/!#Gk$BO2S@!%m:'f}Q@lO3S@meS@nQ@m!-=E5WO!-=E&!''[$1S@oO!$d6+1@Q@oO3S@peS@qQ@p!%ko'!-X>$!u>'X!u>+!-Y4$@rO2S@s!%k:1!sM$@rO!%k:2!s>+S@tQ@!/42$1A!wJ$r!sH,!s]+@t!s;-!$7I$@u!ss,Y!tg/Y!tg+!#P>%vO2S@w!&B\$!v'$!s%1!%-9C5W!$d~06Q4eO!%Qzv!%QV%!-69'>@O6S@x!$NZ_!$a++!%Am,7uQ4l!%Rt&@y!$N>1S@z!$cLY>M!$T%D@Q7a!$0z&!$RC`7a!%E\/!sr+4>!$PLk!$cO9!-#~+!~l'!/y~$!~^/{!#3H'AQ>TQ6N!}Z+5!~+$f:!$NocKf0!#4B5!-SG2@|!te/}!0C4%Q@}!#3t%!$O0$!-ae<D!s{4!t7,!-ay$Np+01Of5!$|&/!%^A5!#7g,!#6k+k!#6k3!#6I$!#4m$!#40$@sQ@uQ!}z$g04MV!uf0!-u#2@~!-nz$A!1#|$!#4?+!s7'!#3Y%`!s7'SA1QA0!#41,1MQA!/?V&0QA1Q!,>v$O2Q!#=_1!v>0O2!u@/0p-!s%,!yY6!#4,+!$sT9!$`K'?=O1SA2O2SA3O3SA4!sP3?>O3SA5!$`U,!s/%y!$`^$A6O!s^$7!$`^&A8!%28+!s/%!s8G!sSP!s8>!u`>A2O1SA9O2O3SA:!sM&A3QA7!$bk+A;!t$4!s8X!seY!u3+!tm/!%{:,SA<!sb4!s8F!sSP!s8>!tm,!y;'A5!$y|$A=!tp+>!se4!s8X!seS!%}PE!s$w!%:D>mf9Q!-Ow&i!%PT34gf4!$hR$!0fd/!%}?~!%}?2!%X8-A!%|]$A?Q7uO3SA@Q6A!$eJ,!#;pEA@!#<f,!t]9!-PZB!#<a%!$f$'!%|1~!%|143|Q6AQA?!ujH4m!uj$?!ujE9!soG!$|l'O!0=@Y>IQ=~!%Ul-!#B8O!-R=9=O6!#BPG!/'ML!#D&[!tp:>!tpI43!#DBl!%%a,!#DB+!}5\4i!#GM$A!-Ql$m!z;H!sS&!|6-8!$o<~!-R3+i354__p3pB0135i364__p4!s4$6!#?xJ!#O$+EQ1E!%C>$!#B1%B!#Ax,f3QAB!#Al%!-S''3!#Ab+!%~a'5Q1Ef1f7O2SAC!sd/!-SL&f;!s:'f5!sc&1!$pT&?Df9O2Q?EO3Q1Af>Q18f4!//|'8!%DO$!#H;-fAQ18f6!2WO$Q18f9f!#yg&!uH'7!&$a$!#G;'A!t2%15QAD!#Vz&!$pgH!#H|N!-Si;pB1135!s+$6!%q50!-,Z$!%#T&!s819!-yR&!-3z$AE!#F8%1E!sA$S!#IQ,\!#IQ'!-R[/!#I[%!s0$!sp'f1f3!t8,!#Fe%]O1f2f4!/cy$!#kI$p+01Qf7OD!#Ih,!1OA$i!#ItD!$'B,!0`Q,!{#$P!sF=!x1&4~!#UN+RO1Q@!+[+%!s@$!#L@%!#hw$!#c:-SO!2P1$AF!#ea2!s=%Gg04N8SAHp+01Y!s[,!sN/g04O^SAIp+!/Jz9p!#t=5O9!#Yy%@!-pe'f1Q@bO3SAJeSAKQAJ!#Zw2TO!#Zw%AL!sZ+{QALO3SAMeSANQAM!#Zw5UO!#Zw&!'gn$1SAO!sf+}QAOO3SAPeSAQQAP!#Zt+VO!#}/2Dp!#}/'ARO2SAS!#Zt2VO1QARO!#Zt3!s>'SATQAR!#Mi,AR!sH,!s]+AT!s;-!#Zt$AU!ss,W!tg/W!tg+!/Al$AVO2SAW!#N#'!#4|;!#G@1!#K<5!+]N$AXO3QA6!#GM'Y!#Gz3X!s/&!%/j'=r!s/&4]Q4_!#EH'!sf%Z!#Fy&!so'!s8Q!seR!&FVFA[!#G37!/#-,4g!/Px@mf8!%q',8!s=&90!%ed0O4SA\!%D[e!#<n$8[!-j'$A]!#]5&A^!#>aB!%Xj-!#@Sf:O6SA_!u&A9:!#BH1SA`!tTZ!v:AC!#Af/SAa!sVB3Q4@Q8[!tf-b!#BA_!%5V$!#ad+Ac!suaC!tn0SAd!#cve8[Q!#c]4Ae!wVxlQ4@Q9:!t4+fQ95O7SA!-Y$C>dQ9A!#DI2!#DKq!-oRI=!$~{%Ef2f4O2SAhO3SAi!#Be%?6!%G|%8!#Z9$jQ1Af:Q18f6!/CV&Ak!#^z&?f8O2SAlQ18f8!0ij$SAm!#d%+MO3SA!/J}%!#DB$o!#CN%8!#CN+SAp!sv&2<f;O2f@O2SAqQ1AQAlQ15f8!2{F$!#C,O!#C3Z!-op0Cp!#mz4!#C$/!s8%!#BN$X!#BX'!sX$Qp!$?v2!$Cs-!#n|+!#@0,!st$f7f5f!sO$Fp!-EB&Ip!0#a&Lp+01MOB!#Bi,!#B]5i377heq_ss'pB2137p+01Nf1Q!#?i$!#?;$!#>Y$ASQAUQ!#<K&!yC3!$w12!%I{[!|e@?4!-xs0ArQ5NO7SAs!|e+9B!%I]u!#Dw$f1O!-x8$AtQ5[!&K+$3O!%I`W5Q?C!#Kb$!y%8!xm'f1f7f6f@!%IO/!#Gl72137Q15f1Q@eO2eO2O7!$04'AGQAFO3!#G#5TO1Q4!}2$u!#G?2!s>&vQ!#F|$Z!sX-!sJ/Q!#Fx$!/jy<p!#F}0!#Fx+f!#E\'2Q@fO3SAweSAxQAw!#Fx2U!#Fx'!%_A'f|QAyO3SAzeSA{QAz!#Fx5V!#Fx'V!#Fx&|!sf+~QA|O3SA}eSA~QA}!#Fx+WO1QAVO2SB0!#F_2!sA'!vv'WQAV!#FM-V!sN,!sK/!s;,!#FM$B1Q@t!#EzD!#Bx,!#ApD!#A5f!#@%D!#>cD!#>6D!#=aD!#=%D!#<5D?5QAr!#<5~!#<5KAiQAjQAkQAmQAnQAoQApQ!#:T$!#8o%Ef8!#Vv,B!#Qo%B2!#:l~!#:l;7nQ!/`a:Q!s0+C!s0+@!s0+!#vu+!#3O,ZO1O2f8f5!/a3,Ip!#V/&!#:B$p+01N!#:GBp!#:<'OQ4MQ!#3-$!~X%!}v%B0Q!|f-!wK3!#:=T!#9I,!sH:!%R>,ArO!%\Lt!#9\&Q4M!#9]\B2!#9]-!x?2!x''f1f8f7fA!#9]KQ4MQ@i!#9^3vQAu!$B^'!#9F-UO!3&#$B!&:S'!$Bk07U!1:c$!$>y2VO!3%>$B4O2SB5Q@QQB5QB4!sK3Q4PO3SB6O3O2SB7!t&1V!t&+SB8f0O2SB9!sp$9f!tt4!so&:!so%!,h-+B7O1SB<!s4'!,h1-f4f!$[l/7T!$S]'!$?`1B7!$SM5!u8'!#XB,!sE-!$SG&!$SQ7!sB+!$SS8SB!3:2$!$?T%g04QBSB>p!,T3'f!#?a$p!#=G'!$DP;!0'<+}f|O!$GA5!+F;CSB?!$E%'Uf|O!$E%+!0'{&7QO2SB@f!w@$A!wv&B!ta<!+LC%1T!ta+!t0-T!t00T!t00C!t0%D!t0&EQB3Q!00'$!v4;BAQ!sU$Q=D!sM@@QBCf3f=O:!#f,&!t0$!1kv&@!#i]+4Q@CO3SBGeQBG!/wp-!#?m+YO1Q@v!'#U3!s>,!xt%@wQ@v!#?j,@v!sN,!sK/!s;,!#ji$!#_6'ZO1Q@~O!$,s%!%lX4!#Z`$!#ZW`!&V-$!$6Q4!#YN82O6!#6JAKp-0QBFf!&EW-K!$@n%1p+01^Q4IO3f6O2!#5#,!#hX-!#9L0B000!#O-$B!#42$!so+X!so$!t5%eO;O:!-Eu%!xr;@JQBBQB3O2!s1$E!s1$O8!#5i&!#4m&B:O3SBH!#5c9s!0~M$!#5c2WO1f5O3SBIO2SBJ!st$JQBI!sK3Q4tO3O3SBKO2SBL!$OcA!086'p!0$z,!0$I,V!0$I/!sL%!|\%r!#L|$!tw%!tc%M!#6]$N!#66+LO1SBO!s4'N!#66-5f5!#66/rQ7r!#668LO!$Np,W!tl$!$Np6W!#6E'W!#6E6W!#6E'W!#6E3W!#6E'W!#6E4P!#6E-!x9&B6!x',!w&%BM!wX+f0!#96$Q!u~%!uv,QO1Q!su2B7Q1!yC%MQBKO2Q12Q!#7K$!,W7$fSp+!/u:/!x;?!$py/!/{<,!/zc,!sA$!/zc-!$q2,7~O2!#w~$!z:3XO1f6O3SBRO2SBS!tR,80!sW,BRO2!uz$SQBR!se3Q6KO3O3f2!|R+!uV:f1!4'E$4RnSBT!t8,@5f7O2SBU!#6U%V!t00YO1f7O3SBWO2SBX!tU$XQBW!sK3Q?CO3O3QBTQBVQBWQ7pQ!sy$!#7K&;!#7K'7Q@;O3SBYeSBZQBY!#QM2ZO!#QM%B[!sZ'p+01BQB[O3SB\eSB]QB\!#QP5[O!#QP&!+Cv$1SB^!si/DQB^O3SB_eSB`QB_!#8d+\O!#od,!s3$D!s0&O2SBaO2SBb!#9$2\O1QBaO!#qM3!s>'SBcQBa!#9:,Ba!sH,!s]+Bc!s;-!#Q~%dQ9L!uR$!#H5:!#m>/hQ10f!tv$e!&H\'7_!$5^0!&Hu+!s+$>Z!'5@/!$61O!/lT,!#jp]C!$'`G!sS%!02+/!#J'LSBf!vc-!$$q&5!vJ$!s0&2!%/i'!#P@$?O!#b<'!01L0!#J41SBg!/E:'^!#Ir'_!#Ir'_O1fFO4p!#IlF>b!}9$Q!{r%!{A%!z\%BbQ!xy'p!&:=CA=!#ua$Bh!s:&!s/S!&PEM!&P?+e!#te-jf2Q!2K`H!#t>K4mQ3|!&8t'SBi!#PKB!&81D!zs:!#r8H!$3X'!$5PD!&8lD!&7x,>d!#YBs!&7=CQ9TO3SBj!|&,4rf6O2SBk!s3&7!|,'9H!$1]$!#Fb$?8Q!&7-&!/]h+!#Y,i!/He/!/sf2Bl!}&9Qp!/392!}>,!#7z%_O1f=f5fFp!$Ra&!s[$S!&7-/!}[=Aoe!s&$!}[C!}^E>}!}^&m!}1'!s/R!}^8SBn!$#U<!}\1!}s+!/oeG!#z<F!#~k+Bo!{ZC!#~k\!&[ZG!#|h,!~f[fQA_!sd-!0$6$!}NpB!#cdC!}W$1QAhO3SBpQ?7!$=L%8!#y$$O2!}7%!/gx-!}0e!s+$[f0QB!/O@&!|g+!#^#'!}/2!|}A!sf,!}/0!}&K18Q1QQ@5!1ZA$SBqeQ!s&$!}9?Q!}3A??!}3&r!|^'!s/R!#;kT!&NN$!}5,lf3!}0h!#;k,7a!2]>$!#U]1!s}:!$hqg7a!&7p4!#DE+!2:$jOSBsQ!|0>0Q1E!0g[$O3Q>qQ18Q>Y!#en$!2\e`SBt!#CfB!{O,!#:K6!#9b+P!1aX/!{TAEf7Q1D!{Y$O!$&y%BueQBuefQQ14!s?$SBveQBveO6O!4+]%!4SJ%!#hW$p+01!%-Q&!}z-!$%o+!$%L+!$%8&O2!&\3&!,x+%!u:$p+!0IG>!&\=,p!#ng/[O1O3Q>up!,rd'!syF!&[],!sj&!s0&!0A`$>tp!,nr'!syF!&]>,p!#O4/]O!&]D$T!u:$d!s{K!sv,!$H8+!s0$!%ek$!#SR-9}f=O2SBw!#SR%x!#S,/!y-$O3SBy!#T~$!s],y!4Rk$?O2Q!sC$By!s_3Q1Ef=!%'I0QBTQBxQByQ7pQ!tA$!#Rq&E!z[7O2SBz!#T3'=QBzO3SB{eSB|QB{!#T32`O!#T3&}!#SH-HQB}O3SB~eSC0QB~!#T35aO!#T3&!+^=$1SC1!si/JQC1O3SC2eSC3QC2!#T3+bO1Q9IO2SC4!#Sr%9J!#Sc2!sJ,5Q9!0{U+8Q9I!sH,!#Sc'C!/{F,!#Sc%C6!ss,cO!#UL,c!y>+!+Y#%SC7Q10QBfQ!#OT,d!~l+e!~l+eO1fL!#OT&i383z10!~4$8i393H!s3&9!~S6>b!yI$Q!wI%!vp%!v3%C4QC6Q!tP$!#>e8!#Cw9!#9m&6!&aO53!&aOG!#Mzf!&^X[?2!2&q0!#M-+!$xlz!#Ln'5ZQBkO!&HV$?!1k7'8Q2<f6O2!$W~$8!#BJc!#LN/e!z1+!/5c$C8!y|9C!z-4!zr&eO1fCf5fLp!#jI&Y!$w}-38!z8<!u\%=O2SC9eQC9e!zBD!$NuM>|Q?@!$Mr&C:!sE&!s/S!'$VZ!#^%&90!'#x-!0>H'!#Lx3!$M0&3m!$M02!|9Do!#B%`!06`&47!xm%;Q41!#L1+!#L/Z_!#M?FC;!#M?K!&V-D!$2U,!#ME+!$23~!$23;B!3ld$0f8f3O3!$Fx'!$1i%!#X8+6Lf8O2Q9!-U@&!~E$8O2!#<v$8f5!#u:$!#X#m!$2-2C8!#C#/d!#:T$9!~\1!~fP!sp,f5f9f:!~t%Y!06C&!~oFQQ9}O1!~t%<eQC<!~tBQBsQ!#GP,!#;b9!tr,!#5M6!#4n+V!#GP-!txBEf=Q1D!t}$!#GP&C=eQC=efHQ14!s?$SC>eQC>!#GP'i3:2H!sw$3!t7%j!s+$!&V&1!#Gt$3PQ1l!03$$!#sj$!2C`'4!2Dc'!y~$9!4G3$!#uh&8QQ8QO3SC?Q!#vn3!si%!#vm&[Q8P!#AT$@!#vp4[O1!s0,O3SCAQ!#vs1!sH$x!sH-!&]O%!#vl%!sE$y!sE-CO2SCDO2SCEO!#w#&CFO2SCGO2Q!+_H~!+_HCf:f9!+Nk2!4v,$!+^O?f!+Zh/f!+Zg,!s2%<f!+ZeU!s-&fp+01a!+^%|1f!uu-9f8!uu4!+Zj&!+;x5!ux-!+aH/f!+aG,!s2%<f9!uxUp+01`!+]ba!-8U%!uX+!,Xe%!uX0!+`=&!'Kx5!uX-8!uX08!uX-!s2$<!sG%!uXIfV!+]=F!#O~%fY!u2&7!3uB$!u208!u2'f!u2?7!u2-Y!0~L';!s2'<!sG%!u2Ap+01^!+\k=!#Qw%fX!w}$!u#$6f5!u#47!u#'e!u#9!xc%19f6!u&-Xf!'ww&;!s2'<!sG%!u&9p+01]!+\?4!#Se%fWp!#Sb'f0f5f4!tt46!tt'd!tt=_Q!5'o&!tt&Wf!1gQ&;!s2'<!sG%!tt1p+01\!+\''!#UE%!0p,3f4f3!tf,7p+!0IP5!t[,^Q19f4!t[-!$@a%!t[$!s2&<!sG%!s$%f2!+CQ6!$#d&8HQ8!$>Y%SCH!tJD@|O2SCIQ!+CC6!#8O$!+CC9!0n]%2fX!'W~C!sq&O!'X$4!sn&f!+CL3!uD$!t60!t89O2SCJ!w0'!#Ba$:!s{7!s<+!0vy$!st8SCK!+Bm'!uq$8QQ@|!#<1,4SCLO2SCMO2SCNO2Q10Q!w%%Xf1Q!0ib$8gQ8fQ8jQ8mQ8nQ1!+?[+!#Wz$EQ:AQ:;O2SCO!$>>4aO1QC!$wh'!xJ,!s>'SCPQCO!#WW,CO!sH,!s]+CP!s;-!$>P1!0T2&!#WW&!0SQ/O!%lP,!s?2!sl$10!s%B!+;N9>>f2Q!+:V6!#MY/!&}C$!&}U'92!#N81:!$,7N!+:[v9>O1O2SCQ!+:[28[Q43O3Q=xO3SCR!$,lG!+;Y+!#Nv%SQ41Q!sc+O!+6mXCRQ4@QCQ!tQH!tA&!'oT-!#O,C!vum!ve%!+:-+!+9Ya!ujJ!#yc$!ujP!#RgB6AQCS!#Su2!+7Nx!s+$gQ!};A5!+6#-QAhQ>3O2SC!1#o'f8QCT!#3J-T!+5~,8!+5~'!sm+:Q>5O2Q!+6X0!+2F'f2!4gM$!#6k$2!s?$!+6Xt!#4l%dO1f!#P,&c!#R?/!#4c$d!#4c'!s0$@!s0+!#Rq&!+6X+fK!+6U&!s+$!%48A!#>?%!+6I,CIQC!0M_/!#87+]O1Q9KO2SCU!#8/2!sA'!#7P%9LQ9!,Bf%AQAE!s<,!sT+!#h?&V!#7i+^O!#h?,!0PC1O2SCW!#fm;!%c>96?!+$@A>m!#6qF!+4U-!sH9!33/,!sH:!1&z,!#\nE!$7E%?!#zX-!#fg~0Q5[Q>eQ8^Q!'\\%!3Ve&!{V^!#fK/!0~m1!#y&,!s0%`!{=+!08y/!x{&`!'V#$cf!'|@'1Z!#y0B!{2$JQCMfL!s1$KQCLfKQ!+6$&!%]G0!#wF+!#Vb,!#A]1p+01R!|#0CUQCVQ!zV$Q!+2P5!uaS!v='!u\&!$c^B!tY;!$@\E6!#hK%X!#gv&!s/R!#hKSlf7!+2`F!s6&i!'jL%O!'i[\!$'+E!$A:'4?O3SCY!+/`$6A!'@^-o!#<4D!+3tD!+3$D!+2S<!+1~HCY!+1h'!+1Zq!s+$!'iMD!%Jo+!1n>$!#|y'f6O2f7O2Q>SQ!+1`$!+1I$!+1?,!+MS$!+11$!+1$`!s+$!$@x,!%l{0!||0!tr/Q1MO2f1!}_C9!}i?=!}k';!}kYQ>[Q!+,[+!tS=w!#3&'!+,X/!#=p6!+,d,!++Q2!$_C-8>Q8HO!$Y45\O1Q8HO3SCZO2SC[Q@QQC[QCZ!sL4!#TL$!&/$2C!$UM'Q!s1%D!s-$!xO&!#V:D!tt1RQ@|!tt7[O1Q@|O3SC]O2SC^!tt$^QC]!sL5}!tg'_O1SC`O2SCaQ!+-x4C_O!+-x:C\O1SCbO!#UuH!sp$O!+-u5!sm%c!#Tw/CcQ!t#%!#Uf:Q!#Uc0!sk&d!sk1dQ1@!w+-!sp5!+-o%!uZ%D!s-%C`Q1w!t{%!+-o+CeeQCee!yR/16!t%&!x'<!vn%1:fVQC!&4n&;!s3+<!t2%!t0&!+/n5!#m_%CGf!#mz$!#md$CFf0!'2N+@|!x]&f!t?$!#m`5!uK&@O3SCgQCEO2SChO2SCiO2SCj!$^q&|!''|$C?QC!+V8&8Q!'+~'ChQ!'+s$!si$!sF$tQC@!sZ&AQC!3]W'!#Y<'!sA%BQCC!sA'!#n@'!'+s/!s8%!ur01AQCfQCjO2SCkeQCk!v;&pB213!&R/%!~4$!4'\$|!s+$}QB:!2B%$!$fN$!$y7&B8QB4O2SClQBHO2SCm!wP%!$xW'CmO1Q!$ve&SCneQCne!|F$l!$lU&g04VJp+!1|i<B5!sT+f0O;!&[^$33!}'0T!$|-$f1O6i3;3EW!u@%;i3<3EW!$1n$<i3=2Hr!s2$=i3>3!%=&&>!#6e%P!&\e-!#7'%O!&\y;!$mL@!26u+vfuO!$x_5!&u&CSCo!$hb'Nf!2W5$!$h_$!27\&7>O2SC!/}<&C!4cu$!s-$!}{%?O2SCq!vF+QCqO1!sP$q!#M&$SCr!wQ$rg04X7SCsQCrO1!sV-r!#6T+!4]Q/!#53&t!u{B!&zE%1M!u{+!uJ-M!uJ0M!uJ0u!tE'u!uJ&u!uJ0v!tr-v!uJ&v!uJ'w!uJ$wQCsQCw!uE0w!uE,w!uE7!,dB+C!2Yq+C!,dB/19!sB&!#>$&!2?C2Cy!#y;/D!sU%7>!s<0C!sk&!&U]2C!2Yt/N!vL$O1SC!&l70w!sN&w!tD'!$r#/!sC&x!sC-!s@%y!s@&y!s@+!#5u&!s$,SC{eQC{!&Xa'h!yd$SC|!s1$uO1SC!-~5+C|!vC,}!vC3|O1Q!v&5|!v&8|!v&8!sh$!up4|!up?|!up<|!upC!&X^%i3?1bn0113?01!4S7$!&XQ03!$'K$!3[N/!s+$Qi3@3J2!#3X$@!~C&E!#3X0Dp!2]2$!s:-!2ne'!sN/!yf$B!#4$;1!2]K/!}-6!-vJ%1Afif!-yU61!-vDDC!/yd+Af!-yU,1Af!-yR0!2yz,!-v>$D0O2SD1O1Q6aQD1!s~$!29G%D!s6&O2Q1g!s2$Q1h!s-$!2E81D2!u[E!-v\%1@!u[+5!2FW+@!u&0@!u&&5BO2SD3!ti&3!ti23!ti-3O1SD4!tl$!s1$5!to3!#`W&4QD!&|$&4QD6!{m2!sB%!#32&!vH47!|-2!sU$D!,g^0C!sk&!|-3!s<%!#32&AQC~O2O1SD8!|@2!sN%w!tD'!|@1!sC%x!sC-!|@'!s@%y!s@+!|@5SD9eQD9e!zS01df8O1Q1g!s,%hf8!xJ5:!sR+!v{$QD4Q!v~5!%8h+D:!v~,;!v~3:O1Q!ve5:!ve8!4nP7!sR%!vS4:!vS?:!vS<:!vSCe!~#%i3A3HS'pB013Ai3B3HP!s3%B!&e'<i3C3HSlpB213C!#3l$i3D2v!&nO$Di3E2v!#A+$Ei3F3J1!#49$F!wf2Q!452$3YO2SD<!wr$Q!s-%h!s-$!wO-101SD=!s`0!}:-!4[s&!4Z6&!4[E+!4Y`'u!4Y`%D>!#35$QD!/wQ%D!,]e%SD?!tP&?!tP&?!tP5!0iG+D!/$o+D@!xy3!sB$EQ19!47X/!y13=O1Q4!2gb2D!-VL7D!/$n'fvQ3!&Wk5!sH&w!t8$!y:2!-Ur$!s@'!y7+!-Up$!s=%!y45SDAeQDA!&{S$F!#9M&G2B!x9%GO!'FV$:f:f0f5O!4>s$5fCf8f>!s4&<!s+$8f8f3f1f!458&!sB%8f@f;f3f<!$&7%!xI%!56t?!4qQ%!-M<$C!6'H&SDB!w}&!2W>%D!2W>3f?O4SDCO3!t/B6!t/&!/[Z$!$-T&SDD!t/&!2W+%D!2W+3f5O4SDEO!$DL$!{H$!52f&DCO3SDF!s7-EO3SD!&r'+D!&r'+D!&r'2!sB%!y^$!+Dj$f!0-J6!sL%!u0$!sL<C!sL&!yn4!s<$!yn$mQ2!'0<6!sH%wf!0-T4!s@%xf!'Au1!s=%yf!0-N9!#@m&!'/:$;!y?/!s+$!1Y]$@!s+$>!#40$i3H1d!3F,%_!''4%3H13?f5f4fEf<f;!#[\%_!zD%!s+$6!z+/!t%-?!s+$=!#53,!s|3>f=f<f7f6!s|0!u#&!&spAP!tP/!sRE!#CE'!tv0!s^HU!}>$H!6,P%g04Y[!5vG/FfEfDQ7X!s;5!#cW%!%1v2Be!#hCY!2Fl<3O6!#gp,7e!#ek%!4Zq$4JQ4K!$]x%!#ew:!#eS'!#[E$<f0O!#e@$7k!#dN3!#q/'!-B{$D!5~+$!s6&f;O3!t+$LO:O:!'X&$!#G819fD!#Fe9!#4K/g04[>SDHf!/2U%!#3Y&DH!66{$!~b6!sR&SDI!s;0!sU$SD!2[Q+D!0#R+D!2[Q2!sB%!~j$!/4C$!sz$!~j4!-@w'!sL=C!sL&!~j4!0#a'fC!#Hs-f!/6RE!#3=4!-@m$!vC'!#3=-!-@k$f!/641!s=%y!s=%!#3=7i3I2H!#[b$Ii3J2H!'-e$Ji3K2H!#?`$Ki3L2H!#?`$Li3M2H!#Ye$Mi3N1H!s1$Ni3O3H!'Y1$3Oi3P3H!'YK$3Pi3Q3H!'\=$3Qi3R3H!']Y$3Ri3S2HH!s2$Si3T2HS!s2$Ti3U2H!~Q$3Ui3V2Hb!s2$Vi3W2HW!s2$Wi3X2I2!s2$Xi3Y2I1!s2$Yi3Z1R!s1$Zi3[2s!sI%[i3\2s!sI%!$+S$a!s+$!'^P$c!s+$!-&?$!#6E$fo").
Qed.
End Tally.

Lemma lzv_tfb s buf len last : lzv (tr_flush_block s buf len last) = lzv s.
Proof. rewrite (k_tr_flush_block lzv keeps_lzv). unfold tfb_X0. destruct (_ && _); [destruct s|]; reflexivity. Qed.

Lemma INV_transfer s t :
  INV s -> lzv t = lzv s ->
  arr_len (ds_pending_buf t) = arr_len (ds_pending_buf s) -> tree_lens t ->
  0 <= ds_pending t -> (ds_pending t = 0 -> ds_pending_out t = 0) ->
  0 <= cs_avail_in (ds_strm t) -> 0 <= cs_avail_out (ds_strm t) ->
  0 <= ds_opt_len t < 2 ^ 64 -> 0 <= ds_static_len t < 2 ^ 64 ->
  INV t.
Proof.
  intros I E L TL P PO AI AO OL SL. pose proof (lzv_fields _ _ E) as F. repeat match type of F with _ /\ _ => destruct F as [? F] end.
  destruct I; constructor; try assumption;
  repeat match goal with H : ?f t = ?f s |- context [?f t] => rewrite H end; try assumption.
  rewrite L; assumption.
Qed.

Definition lzm (s : deflate_state) :=
  (ds_strstart s, ds_lookahead s, ds_high_water s, ds_level s, ds_block_start s,
   (ds_match_length s, ds_prev_length s, ds_insert s, ds_match_available s, ds_lit_bufsize s)).
Lemma lzm_fields a b : lzm b = lzm a ->
  ds_strstart b = ds_strstart a /\ ds_lookahead b = ds_lookahead a /\ ds_high_water b = ds_high_water a /\ ds_level b = ds_level a
  /\ ds_block_start b = ds_block_start a /\ ds_match_length b = ds_match_length a /\ ds_prev_length b = ds_prev_length a
  /\ ds_insert b = ds_insert a /\ ds_match_available b = ds_match_available a /\ ds_lit_bufsize b = ds_lit_bufsize a.
Proof.
  intros E. unfold lzm in E.
  repeat match goal with H : (_, _) = (_, _) |- _ => apply pair_equal_spec in H; destruct H as [H ?] end.
  repeat split; assumption.
Qed.
Lemma lzm_of_lzv a b : lzv b = lzv a -> lzm b = lzm a.
Proof.
  intros E. pose proof (lzv_fields _ _ E) as F. repeat match type of F with _ /\ _ => destruct F as [? F] end.
  unfold lzm. repeat match goal with H : ?f b = ?f a |- context [?f b] => rewrite H end. reflexivity.
Qed.
Ltac lzm_rw E :=
  let F := fresh "LZM" in pose proof (lzm_fields _ _ E) as F; unfold lzm in *; dsr;
  repeat match type of F with _ /\ _ => let F1 := fresh "LZM" in destruct F as [F1 F]; rewrite ?F1 in * end;
  rewrite ?F in *.

Section Flush.
  Hypothesis HFB : FB_CALL.
  Hypothesis HFBR : FLUSH_BLOCK_REL.

  Lemma flush_block_only_rel s1 s2 last :
    FREL s1 s2 -> INV s1 -> INV s2 -> fb_entry s1 last -> fb_entry s2 last -> ds_block_start s1 <= ds_strstart s1 ->
    let t1 := flush_block_only s1 last in let t2 := flush_block_only s2 last in
    FREL t1 t2 /\ INV t1 /\ INV t2
    /\ lzm t1 = lzm (set_block_start s1 (ds_strstart s1))
    /\ ds_sym_next t1 = 0
    /\ (ds_pending t1 = 0 \/ cs_avail_out (ds_strm t1) = 0)
    /\ cs_avail_in (ds_strm t1) = cs_avail_in (ds_strm s1).
  Proof.
    intros FR I1 I2 FE1 FE2 Hbs. pose proof FR as (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH).
    rewrite !flush_block_only_eq'.
    pose proof (HFBR _ _ _ _ _ _ _ _ last R FE1 FE2 HS HW Hbs) as R8. cbv zeta in R8.
    pose proof (proj2 (HFB s1 last FE1)) as P1. pose proof (proj2 (HFB s2 last FE2)) as P2.
    pose proof (lzv_tfb s1 (fb_buf s1) (fb_len s1) last) as L1. pose proof (lzv_tfb s2 (fb_buf s2) (fb_len s2) last) as L2.
    set (s8 := tr_flush_block s1 _ _ _) in *. clearbody s8. set (s8' := tr_flush_block s2 _ _ _) in *. clearbody s8'.
    pose proof (fp_pending _ _ _ P1) as Hp8. pose proof (fp_pout _ _ _ P1) as Hpo8. pose proof (fp_sn _ _ _ P1) as Hsn8.
    destruct (fp_strm _ _ _ P1) as (dt1 & Est1 & _). destruct (fp_strm _ _ _ P2) as (dt2 & Est2 & _).
    pose proof (iv_lbs s1 I1) as LBS. pose proof (iv_bl s1 I1) as BL1.
    assert (J1 : INV s8).
    { eapply INV_transfer; [exact I1|exact L1|rewrite (fp_pbl _ _ _ P1); lia|exact (fp_tl _ _ _ P1)|lia|intros; exact Hpo8
        |rewrite Est1; dsr; exact (iv_ain s1 I1)|rewrite Est1; dsr; exact (iv_aout s1 I1)|rewrite (fp_optlen _ _ _ P1); lia|rewrite (fp_statlen _ _ _ P1); lia]. }
    assert (J2 : INV s8').
    { pose proof (fp_pending _ _ _ P2). pose proof (iv_lbs s2 I2).
      eapply INV_transfer; [exact I2|exact L2|rewrite (fp_pbl _ _ _ P2); pose proof (iv_bl s2 I2); lia|exact (fp_tl _ _ _ P2)|lia|intros; exact (fp_pout _ _ _ P2)
        |rewrite Est2; dsr; exact (iv_ain s2 I2)|rewrite Est2; dsr; exact (iv_aout s2 I2)|rewrite (fp_optlen _ _ _ P2); lia|rewrite (fp_statlen _ _ _ P2); lia]. }

    pose proof (rel_set_block_start _ _ _ _ _ _ _ _ (ds_strstart s8) R8) as R9. rel_fields R8.
    pose proof (INV_set_block_start s8 (ds_strstart s8) J1) as J1'. pose proof (INV_set_block_start s8' (ds_strstart s8) J2) as J2'.
    set (u1 := set_block_start s8 (ds_strstart s8)) in *. set (u2 := set_block_start s8' (ds_strstart s8)) in *.

    pose proof (bi_flush_pending_le u1) as BFL0.
    pose proof (flush_pending_rel _ _ _ _ _ _ _ _ R9 J1' J2' ltac:(subst u1; dsr; lia) ltac:(revert BFL0; subst u1; dsr; rewrite (fp_pbl _ _ _ P1); intros; lia)
                  ltac:(subst u1; dsr; rewrite Hpo8; intros i Hi; unfold Bx; right; lia) ltac:(left; subst u1; dsr; exact Hpo8)) as (R10 & K1 & K2).
    clear BFL0.
    pose proof (flush_pending_shape u1 ltac:(subst u1; dsr; exact (iv_aout _ J1)) ltac:(subst u1; dsr; lia) ltac:(subst u1; dsr; lia)) as SH.
    cbv zeta in SH. destruct SH as (po & st & E & Ei & En & Ea & Eo & El & Hlen & Hpo & _).
    rewrite E in *.
    pose proof (bi_flush_pending_le u1) as BFL.
    pose proof (k_bi_flush lzv true true keeps_lzv eq_refl u1) as L3.
    pose proof (k_bi_flush ds_sym_next true false keeps_sym_next eq_refl u1) as SN3.
    set (s9 := bi_flush u1) in *. clearbody s9.
    set (t2 := flush_pending u2) in *. clearbody t2.
    assert (Eu : lzv u1 = lzv (set_block_start s1 (ds_strstart s1)) /\ ds_pending u1 = ds_pending s8 /\ ds_pending_out u1 = 0 /\ ds_sym_next u1 = 0 /\ cs_avail_out (ds_strm u1) = cs_avail_out (ds_strm s1) /\ cs_avail_in (ds_strm u1) = cs_avail_in (ds_strm s1)).
    { subst u1. dsr. rewrite Est1. dsr. split; [|repeat split; try assumption; reflexivity].
      pose proof (lzv_fields _ _ L1) as F. repeat match type of F with _ /\ _ => destruct F as [? F] end.
      unfold lzv. dsr. repeat match goal with H : ?f s8 = ?f s1 |- context [?f s8] => rewrite H end. reflexivity. }
    clearbody u1 u2. destruct Eu as (Lu & Epu & Epou & Esnu & Eaou & Eaiu).
    rewrite Epou in *. rewrite Esnu in SN3.
    assert (LL : lzm s9 = lzm (set_block_start s1 (ds_strstart s1))) by (apply lzm_of_lzv; rewrite L3; exact Lu).
    split; [|split; [exact K1|]; split; [exact K2|]].
    2:{ lzm_rw LL. split; [reflexivity|]. split; [exact SN3|]. split; [|rewrite Ea; exact Eaiu].
        rewrite Eo. destruct Hpo as [[A1 A2]|[[A1 [A2 A3]]|[A1 A2]]]; [left; exact A1|right; lia|].
        destruct (Z.eq_dec (ds_pending s9) 0); [left; lia|right; lia]. }
    exists W, C, (Bx (Bx B 0 (ds_pending s8)) (ds_pending u1) (ds_pending s9)), bnd, ms, pm. split; [exact R10|].
    unfold WHI, PBC, SYMB, HWI, Bx in *. lzm_rw LL.
    split; [exact HW|]. split; [exact Hb|]. split.
    { rewrite Eo. destruct Hpo as [[A1 A2]|[[A1 [A2 A3]]|[A1 A2]]].
      - left. split; [exact A2|intros; lia].
      - right. split; [lia|]. intros i Hi. rewrite Epu in *. destruct (Z_lt_le_dec i (ds_pending s8)); [left; right; lia|right; lia].
      - left. split; [exact A2|]. intros i Hi. rewrite Epu in *. destruct (Z_lt_le_dec i (ds_pending s8)); [left; right; lia|right; lia]. }
    split; [rewrite SN3; intros; lia|]. exact HH.
  Qed.

  Lemma flush_block_rel s1 s2 last :
    FREL s1 s2 -> INV s1 -> INV s2 -> fb_entry s1 last -> fb_entry s2 last -> ds_block_start s1 <= ds_strstart s1 ->
    snd (flush_block s1 last) = snd (flush_block s2 last)
    /\ fst (flush_block s1 last) = flush_block_only s1 last /\ fst (flush_block s2 last) = flush_block_only s2 last
    /\ (snd (flush_block s1 last) = None -> ds_pending (flush_block_only s1 last) = 0 /\ cs_avail_out (ds_strm (flush_block_only s1 last)) <> 0).
  Proof.
    intros FR I1 I2 FE1 FE2 Hbs.
    pose proof (flush_block_only_rel s1 s2 last FR I1 I2 FE1 FE2 Hbs) as (FR' & _ & _ & _ & _ & Hpo & _).
    rewrite !flush_block_eq'. cbn [fst snd]. rewrite <- (clean_eq_fieldT ds_strm _ _ (FREL_clean _ _ FR') ltac:(reflexivity)).
    destruct (Z.eqb_spec (cs_avail_out (ds_strm (flush_block_only s1 last))) 0); (split; [reflexivity|]); (split; [reflexivity|]); (split; [reflexivity|]).
    - intros X; discriminate X.
    - intros _. split; [|assumption]. destruct Hpo; [assumption|contradiction].
  Qed.
End Flush.

Lemma st_tally_rel s1 s2 :
  FREL s1 s2 -> INV s1 -> INV s2 ->
  ds_level s1 <> 0 -> 1 <= ds_lookahead s1 -> 0 <= ds_sym_next s1 ->
  (MIN_MATCH <= ds_match_length s1 -> ds_match_length s1 <= ds_lookahead s1) -> ds_strstart s1 + MIN_LOOKAHEAD <= 65536 ->
  snd (st_tally s1) = snd (st_tally s2)
  /\ FREL (fst (st_tally s1)) (fst (st_tally s2)) /\ INV (fst (st_tally s1)) /\ INV (fst (st_tally s2)).
Proof.
  intros FR I1 I2 Hlv Hlk Hsn Hml Hss. pose proof FR as (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH).
  unfold st_tally. rel_fields R.
  destruct (Z.leb_spec MIN_MATCH (ds_match_length s1)) as [M|M].
  - pose proof (st_dist_rel _ _ _ _ _ _ _ _ R I1 I2 HW Hb HP HS HH Hlv Hsn ltac:(split; [exact M|apply Hml; exact M]) Hss) as (E & FR' & J1 & J2 & _).
    split; [exact E|]. split; [exact FR'|]. split; assumption.
  - pose proof (st_lit_rel _ _ _ _ _ _ _ _ R I1 I2 HW Hb HP HS HH Hlk Hsn) as (E & FR' & J1 & J2 & _).
    split; [exact E|]. split; [exact FR'|]. split; assumption.
Qed.

Section FastRel.
  Variable c0 : cstrm.
Variable s01 : deflate_state.
Variable s02 : deflate_state.
Variable flush : Z.
  Hypothesis HC0 : C0OK' c0.
  Hypothesis HFB : FB_CALL.
  Hypothesis HFBR : FLUSH_BLOCK_REL.

  Lemma dmode3_level s : dmode s = 3 -> ds_level s <> 0.
  Proof. unfold dmode. destruct (Z.eqb_spec (ds_level s) 0); [intros X; discriminate X|intros _; assumption]. Qed.

  Lemma fast_step_rel s1 s2 :
    FTI c0 s01 s1 -> FTI c0 s02 s2 -> FREL s1 s2 -> INV s1 -> INV s2 ->
    snd (st_body s1 flush) = snd (st_body s2 flush)
    /\ FREL (fst (st_body s1 flush)) (fst (st_body s2 flush))
    /\ INV (fst (st_body s1 flush)) /\ INV (fst (st_body s2 flush)).
  Proof.
    intros F1 F2 FR I1 I2.
    pose proof F1 as (HDC1 & HK1 & Hp1 & Hm1 & Hst1 & Ho1). pose proof F2 as (HDC2 & HK2 & Hp2 & Hm2 & Hst2 & Ho2).
    pose proof (dmode3_level _ Hm1) as Hlv.
    unfold st_body.

    pose proof (st_fill_rel s1 s2 flush FR I1 I2 Hlv) as (Ee & FRa & Ia1 & Ia2 & _).
    pose proof (fill_stage c0 s01 flush HC0 s1 F1) as FS1. cbv zeta in FS1. destruct FS1 as (Fa1 & _ & _ & _ & _ & Ews1 & Hnone1 & _ & _ & Hss1 & _).
    pose proof (fill_stage c0 s02 flush HC0 s2 F2) as FS2. cbv zeta in FS2. destruct FS2 as (Fa2 & _ & _ & _ & _ & Ews2 & Hnone2 & _).
    rewrite (iv_wsize s1 I1) in Hss1.
    destruct (st_fill s1 flush) as [a1 e1]. destruct (st_fill s2 flush) as [a2 e2]. cbn [fst snd] in *. subst e2.
    destruct e1 as [o|].
    { cbn [fst snd]. split; [reflexivity|]. split; [exact FRa|]. split; assumption. }
    destruct (Hnone1 eq_refl) as [Hlk1 _]. destruct (Hnone2 eq_refl) as [Hlk2 _].
    pose proof (FTI_facts _ _ _ Fa1) as (Da1 & Xa1 & Va1 & _ & _ & _ & Hpl1 & Hml1 & _ & Hn1 & Hsn1 & _).
    assert (Hlva : ds_level a1 <> 0) by (apply dmode3_level; exact (proj1 (proj2 (proj2 (proj2 Fa1))))).

    pose proof (st_hash_rel a1 a2 FRa Ia1 Ia2) as (Eh & HFR & Ib1 & Ib2 & L5b & Kb & CLb).
    pose proof (hash_stage c0 s01 a1 Fa1 Hlk1) as HS1. cbv zeta in HS1. destruct HS1 as [HR1 Hlm1].
    pose proof (hash_stage c0 s02 a2 Fa2 Hlk2) as HS2. cbv zeta in HS2. destruct HS2 as [HR2 Hlm2].
    destruct (st_hash a1) as [b1 hh]. destruct (st_hash a2) as [b2 hh2]. cbn [fst snd] in *. subst hh2.
    pose proof (lz5_eq _ _ L5b) as (Ess_b & Elk_b & Ehw_b & Elv_b & Ebs_b).
    assert (Epl_b : ds_prev_length b1 = ds_prev_length a1) by (apply (f_equal ds_prev_length) in CLb; exact CLb).
    assert (Eml_b : ds_match_length b1 = ds_match_length a1) by (apply (f_equal ds_match_length) in CLb; exact CLb).

    pose proof (st_match_rel b1 b2 hh HFR Ib1 Ib2 ltac:(rewrite Elv_b; exact Hlva) ltac:(rewrite Elk_b; exact Hlk1)
                  ltac:(rewrite Ess_b; exact Hss1) ltac:(rewrite Epl_b; lia)) as (FRc & Ic1 & Ic2 & L5c & Kc & Hle & Hid).
    pose proof (match_stage c0 s01 a1 b1 hh Fa1 Hlk1 HR1 Hlm1) as MR1.
    pose proof (match_stage c0 s02 a2 b2 hh Fa2 Hlk2 HR2 Hlm2) as MR2.
    pose proof (lz5_eq _ _ L5c) as (Ess_c & Elk_c & Ehw_c & Elv_c & Ebs_c).
    assert (Hmlc : MIN_MATCH <= ds_match_length (st_match b1 hh) -> ds_match_length (st_match b1 hh) <= ds_lookahead (st_match b1 hh)).
    { intros M. rewrite Elk_c. destruct (lm_cond b1 hh) eqn:Elm; [exact (Hle eq_refl)|]. rewrite (Hid eq_refl) in M |- *. rewrite Eml_b in M. exfalso. lia. }
    set (d1 := st_match b1 hh) in *. set (d2 := st_match b2 hh) in *.

    pose proof (fwk_fields _ _ Kc) as (_ & _ & Esn_c & _). pose proof (fwk_fields _ _ Kb) as (_ & _ & Esn_b & _).
    pose proof (st_tally_rel d1 d2 FRc Ic1 Ic2 ltac:(rewrite Elv_c, Elv_b; exact Hlva) ltac:(rewrite Elk_c, Elk_b; exact Hlk1)
                  ltac:(rewrite Esn_c, Esn_b; lia) Hmlc ltac:(rewrite Ess_c, Ess_b; exact Hss1)) as (Eb & FRe & Ie1 & Ie2).
    pose proof (tally_stage c0 s01 a1 b1 d1 Fa1 Hlk1 HR1 MR1) as TS1. cbv zeta in TS1. destruct TS1 as [(adv1 & TR1 & Had1 & Had1' & Had1'' & _) _].
    pose proof (tally_stage c0 s02 a2 b2 d2 Fa2 Hlk2 HR2 MR2) as TS2. cbv zeta in TS2. destruct TS2 as [(adv2 & TR2 & Had2 & Had2' & Had2'' & _) _].
    destruct (st_tally d1) as [e1 bf]. destruct (st_tally d2) as [e2 bf2]. cbn [fst snd] in *. subst bf2.

    unfold st_bflush. destruct bf.
    2:{ cbn [fst snd]. split; [reflexivity|]. split; [exact FRe|]. split; assumption. }
    destruct (Hnone1 eq_refl) as [_ Hslack1]. destruct (Hnone2 eq_refl) as [_ Hslack2].
    pose proof (trip_end c0 s01 HC0 a1 b1 d1 e1 adv1 Fa1 Hlk1 ltac:(rewrite Ews1; exact Hslack1) HR1 MR1 TR1 ltac:(lia) Had1'') as TE1.
    pose proof (trip_end c0 s02 HC0 a2 b2 d2 e2 adv2 Fa2 Hlk2 ltac:(rewrite Ews2; exact Hslack2) HR2 MR2 TR2 ltac:(lia) Had2'') as TE2.
    destruct TE1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & FE1 & _).
    destruct TE2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & FE2 & _).
    pose proof (fe_diff _ _ FE1) as Hdiff.
    pose proof (flush_block_rel HFB HFBR e1 e2 0 FRe Ie1 Ie2 FE1 FE2 ltac:(lia)) as (Er & Ef1 & Ef2 & _).
    pose proof (flush_block_only_rel HFB HFBR e1 e2 0 FRe Ie1 Ie2 FE1 FE2 ltac:(lia)) as (FRf & If1 & If2 & _).
    destruct (flush_block e1 0) as [f1 r1]. destruct (flush_block e2 0) as [f2 r2]. cbn [fst snd] in *. subst r2 f1 f2.
    destruct r1; cbn [fst snd]; (split; [reflexivity|]); (split; [exact FRf|]); split; assumption.
  Qed.

  Lemma fast_loop_rel fuel : forall s1 s2,
    FTI c0 s01 s1 -> FTI c0 s02 s2 -> FREL s1 s2 -> INV s1 -> INV s2 -> lz_meas s1 < Z.of_nat fuel ->
    let r1 := deflate_fast_loop fuel s1 flush in let r2 := deflate_fast_loop fuel s2 flush in
    snd r1 = snd r2 /\ FREL (fst r1) (fst r2) /\ INV (fst r1) /\ INV (fst r2)
    /\ (snd r1 = None -> FTI c0 s01 (fst r1) /\ FTI c0 s02 (fst r2) /\ ds_lookahead (fst r1) = 0).
  Proof.
    induction fuel as [|f IH]; intros s1 s2 F1 F2 FR I1 I2 Hmz; cbn [deflate_fast_loop].
    { exfalso. pose proof (FTI_facts _ _ _ F1) as (D & _ & V & _). pose proof (sv_ain _ _ V). pose proof (df_look _ D). unfold lz_meas in Hmz. cbn [Z.of_nat] in Hmz. lia. }
    rewrite (deflate_fast_body_eq s1 flush), (deflate_fast_body_eq s2 flush).
    pose proof (fast_step_rel s1 s2 F1 F2 FR I1 I2) as (Eo & FR' & I1' & I2').
    pose proof (fast_step c0 s01 flush HC0 HFB s1 F1) as [_ M1]. pose proof (fast_step c0 s02 flush HC0 HFB s2 F2) as [_ M2].
    destruct (st_body s1 flush) as [t1 o1]. destruct (st_body s2 flush) as [t2 o2]. cbn [fst snd] in *. subst o2.
    destruct o1 as [| |bs].
    - destruct M1 as [F1' Hm']. destruct M2 as [F2' _]. exact (IH t1 t2 F1' F2' FR' I1' I2' ltac:(lia)).
    - cbn [fst snd]. split; [reflexivity|]. split; [exact FR'|]. split; [exact I1'|]. split; [exact I2'|].
      intros _. split; [exact (proj1 M1)|]. split; [exact (proj1 M2)|exact (proj2 M1)].
    - cbn [fst snd]. split; [reflexivity|]. split; [exact FR'|]. split; [exact I1'|]. split; [exact I2'|]. intros X; discriminate X.
  Qed.

  Lemma FREL_set_insert s1 s2 v : FREL s1 s2 -> FREL (set_insert s1 v) (set_insert s2 v).
  Proof.
    intros (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH). exists W, C, B, bnd, ms, pm.
    split; [apply rel_set_insert; exact R|]. unfold WHI, PBC, SYMB, HWI in *. dsr. repeat (split; [assumption|]). exact HH.
  Qed.

  Lemma deflate_fast_rel :
    let s1 := s01 in let s2 := s02 in
    FTI c0 s1 s1 -> FTI c0 s2 s2 -> FREL s1 s2 -> INV s1 -> INV s2 -> 0 <= flush <= 5 ->
    let r1 := deflate_fast s1 flush in let r2 := deflate_fast s2 flush in
    snd r1 = snd r2 /\ FREL (fst r1) (fst r2) /\ INV (fst r1) /\ INV (fst r2).
  Proof.
    cbv zeta. set (s1 := s01). set (s2 := s02). intros F1 F2 FR I1 I2 Hfl. unfold deflate_fast.
    pose proof (FREL_clean _ _ FR) as EC.
    assert (Efuel : lz_fuel s2 = lz_fuel s1).
    { unfold lz_fuel. rewrite <- (clean_eq_fieldT ds_strm _ _ EC ltac:(reflexivity)), <- (clean_eq_fieldT ds_lookahead _ _ EC ltac:(reflexivity)). reflexivity. }
    rewrite Efuel.
    pose proof (FTI_facts _ _ _ F1) as (D1 & X1 & V1 & _). pose proof (FTI_facts _ _ _ F2) as (D2 & X2 & V2 & _).
    assert (Hmz : lz_meas s1 < Z.of_nat (lz_fuel s1)).
    { apply lz_fuel_meas. unfold lz_meas. pose proof (df_look _ D1). pose proof (sv_ain _ _ V1). lia. }
    pose proof (fast_loop_rel (lz_fuel s1) s1 s2 F1 F2 FR I1 I2 Hmz) as (Er & FRr & J1 & J2 & Hn).
    destruct (deflate_fast_loop _ s1 flush) as [t1 r1]. destruct (deflate_fast_loop _ s2 flush) as [t2 r2]. cbn [fst snd] in *. subst r2.
    destruct r1 as [bs|].
    { cbn [fst snd]. split; [reflexivity|]. split; [exact FRr|]. split; assumption. }
    destruct (Hn eq_refl) as (G1 & G2 & Hl0).
    pose proof (FTI_facts _ _ _ G1) as (Dt1 & Xt1 & Vt1 & Sw1 & _ & _ & _ & _ & _ & _ & _ & _ & Hss1 & _).
    pose proof (FTI_facts _ _ _ G2) as (Dt2 & Xt2 & Vt2 & Sw2 & _ & _ & _ & _ & _ & _ & _ & _ & Hss2 & _).
    pose proof G1 as (HDC1 & HK1 & Hp1 & Hm1 & Hst1 & _). pose proof G2 as (HDC2 & HK2 & Hp2 & Hm2 & Hst2 & _).

    pose proof (FREL_clean _ _ FRr) as ECt. rewrite <- (clean_eq_fieldT ds_strstart _ _ ECt ltac:(reflexivity)).
    set (v := if ds_strstart t1 <? MIN_MATCH - 1 then ds_strstart t1 else MIN_MATCH - 1).
    assert (Hv : 0 <= v <= ds_strstart t1 /\ v <= 2) by (subst v; unfold MIN_MATCH; destruct (Z.ltb_spec (ds_strstart t1) (3 - 1)); lia).
    pose proof (FREL_set_insert t1 t2 v FRr) as FRu.
    pose proof (INV_set_insert t1 v ltac:(lia) J1) as K1.
    pose proof (INV_set_insert t2 v ltac:(rewrite <- (clean_eq_fieldT ds_strstart _ _ ECt ltac:(reflexivity)); lia) J2) as K2.
    destruct (DD_set_insert t1 v Dt1 Xt1 ltac:(lia) ltac:(lia)) as [Du1 Xu1].
    destruct (DD_set_insert t2 v Dt2 Xt2 ltac:(rewrite <- (clean_eq_fieldT ds_strstart _ _ ECt ltac:(reflexivity)); lia) ltac:(lia)) as [Du2 Xu2].
    assert (DCu1 : DC c0 (set_insert t1 v)) by (split; [split; assumption|apply (SV_strm c0 t1); [reflexivity|exact Vt1]]).
    assert (DCu2 : DC c0 (set_insert t2 v)) by (split; [split; assumption|apply (SV_strm c0 t2); [reflexivity|exact Vt2]]).
    assert (FE : forall last, 0 <= last <= 1 -> fb_entry (set_insert t1 v) last /\ fb_entry (set_insert t2 v) last).
    { intros last Hl. split; (eapply DC_fb_entry; [exact (c0'_ok _ HC0)|eassumption|dsr; assumption|dsr; unfold dmode in *; dsr; congruence|exact Hl]). }
    set (u1 := set_insert t1 v) in *. set (u2 := set_insert t2 v) in *. clearbody u1 u2.
    unfold deflate_tail. pose proof (FREL_clean _ _ FRu) as ECu.
    destruct (Z.eqb_spec flush Z_FINISH).
    - destruct (FE 1 ltac:(lia)) as [FE1 FE2]. pose proof (fe_diff _ _ FE1).
      pose proof (flush_block_rel HFB HFBR u1 u2 1 FRu K1 K2 FE1 FE2 ltac:(lia)) as (Eb & Ef1 & Ef2 & _).
      pose proof (flush_block_only_rel HFB HFBR u1 u2 1 FRu K1 K2 FE1 FE2 ltac:(lia)) as (FRf & L1 & L2 & _).
      destruct (flush_block u1 1) as [f1 r1]. destruct (flush_block u2 1) as [f2 r2]. cbn [fst snd] in *. subst r2 f1 f2.
      destruct r1; cbn [fst snd]; (split; [reflexivity|]); (split; [exact FRf|]); split; assumption.
    - rewrite <- (clean_eq_fieldT ds_sym_next _ _ ECu ltac:(reflexivity)).
      destruct (Z.eqb_spec (ds_sym_next u1) 0); cbn [negb].
      + cbn [fst snd]. split; [reflexivity|]. split; [exact FRu|]. split; assumption.
      + destruct (FE 0 ltac:(lia)) as [FE1 FE2]. pose proof (fe_diff _ _ FE1).
        pose proof (flush_block_rel HFB HFBR u1 u2 0 FRu K1 K2 FE1 FE2 ltac:(lia)) as (Eb & Ef1 & Ef2 & _).
        pose proof (flush_block_only_rel HFB HFBR u1 u2 0 FRu K1 K2 FE1 FE2 ltac:(lia)) as (FRf & L1 & L2 & _).
        destruct (flush_block u1 0) as [f1 r1]. destruct (flush_block u2 0) as [f2 r2]. cbn [fst snd] in *. subst r2 f1 f2.
        destruct r1; cbn [fst snd]; (split; [reflexivity|]); (split; [exact FRf|]); split; assumption.
  Qed.
End FastRel.
