(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefDeflSafeI3.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 1 of its 389 lines of code is new or changed and 1 line of the source is left out. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import CompressModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import FlushBlockModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import BuildTreeModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import TrSmallModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import Trees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateOverlay.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflateRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeL1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeZ.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeG.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflFastM.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflFast1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeI1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeI2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefDeflSafeI3 () := KReplay.lz_vm "#$]OI99OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit1Z<DeflateState=d!s3%_state00I47Corelib4Init5Logic2eq!s@49Datatypes4prod!sF/7Numbers7BinNums1Z00C!u%`6ZIface3arr!soa=RefDeflSafeI28dx_core2C!vom8set_wrap!szn:set!wg$us!s|n9ds!s{u7ds!uttds_pending!s|n>!s|,_out!t$n;ds_bi_valid!u#zbuf!t$rlit_bufsizeC56Stdlib6ZArith6BinInt1Z2ltK!~C?1!tbn<FINISH_STATE!s~ods_lookaheadI!#3Rl12DX00K!#5z@!v?o=ds_good_match!t#nAds_max_lazy!t't=ds_nice!t#tC!u+&chain_lengt!t,b9!t,&LzCconfiguration_table!#9$nds_level!#<j73and00!}J>!tYsins_h!~F@2!sD=8positive!sKI3!#:mqinsert!s{rw_siz!w+o?!zj$tch!zfh!t~1MAX_MATCH!#9prrev!t}&!#DQ8or!#Ckb!tB0B!vB+avail!}%r=!uH'!#45$!|k;3pow!tDn:!uJ'es!tA=ad!#>sa>!tA&Overlay4nsym!vYrhigh_water!y|rwindo!|~g!#=205dmode!#4?F!#=8n9MIN!}B&!#8#7no!#ELrstrsta!#5Wb!#N'%6wrap32!zh=sub!xmr!~O%!u9f!zp1MIN_LOOKAHEAD!u%rblock!u%t!x;$ym_next!wG=mul!#31o7sym_okb!s{p9freq_hist!#6Hqopt_len!#51qstatic_len!#Y[m7tree_id!#XUi7arr_ge!voo!tp%fc!sytdl!syn8ds_dep!#Aho;!}{$_coun!vob!#9j-L15CHAINK!sxl!#Pp$1K!{Uo!s3%!#a1%!#;AnC!#WR0!#Ggr9ds_gzhead!#3Zqgzindex!tyrmethod!#4Wqlast_flush!t|rw_bit!#bFrw_mask!s{sind!#Hoo7!#J5%!syr!zgr<ds_hash!|ds!s~+!xnr!s~+!xqr=!u~+hif!#Gquategy!s}n?ds_dyn_l!#<Zt!t%1!#<bo!t%'d!u+}d!u+u=!#=l$!u&u!t#/!u$tl!#cI$od!#X:rd!t#w!#Lm$!t$w!#63%p!~2rheap!#JQq!s}+ma!#>tn:!#Of%en!#9/n9!#tG$!#sCp;ds_self_bl!#8'r!#[T%!t#q;!#a1&!s}uhead!s}rB!#Go1!t+q7!#;/$m!#Va<div!$'~<bool!#nY=3eq!#VIa!#RN%>Z_HUFFMAN_ONLY!szh5Z_RLE!u2=le!u2b!$,@0=DX!$,@$_same!#aF78eq_ind_rK!$0Q:!#N`n;sym!yh$!#VFc!#Q[08dx_pout0!s{o6dx_biv!#Z0m5cstrm!#Z-i4p!$3^p12DC!suqD!$$xoSV!#]_n!#=#c9SendModel4upd4!ssa5ZProg3blk!#5N;6option0!{Io22KV!wjiateRel3dwf!#w6c!to-G9dw!#Ze$sK!$$4;!#4Na7!u5&Ad!}_-CheckK!#9y@2K!wqC!$=7a9Tree!yx$9tree_lens!{gh:Z_DEFLATED!|_iZ_FIXED!$'E?3K!z#s!$7_oset!$;Ev:!s~&!#F|qset!$?Cu?!s}-!u$$!#@6:>pow_pos_nonneg!$&y74True!#C-=:pow!sf&C4!sJ&9micromega9SatDivModCZ_div!sP&!s,&!}P=list02I!sw5:ZM!s1';!tX%!vJ$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!spK!#4<<3nat!sEC1!u|N1!wDB1I!sFA!w876VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!w5C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!wX8!t|34K!t|L1!z#>5PExpr!{DF3Op2!xm?!uO$!t8F5!sIE!uuG5!u#I3!sqF3!x;<8B!sJ&!sH6!|0-CZ!sT$Checker_sound!#>~A1!sxA=!sx0!sR6!{@&4find!}uN3!vTD!#3X%5!sOK7!x=E3!wqI!y/F7!#?K=N!#BPb!#K807SV_strm".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Lemma DX_status_wrap : forall s s',
  dx_core2 s' = dx_core2 (set_wrap (set_status s (ds_status s')) (ds_wrap s')) ->
  ds_pending s' = ds_pending s -> ds_pending_out s' = ds_pending_out s -> ds_bi_valid s' = ds_bi_valid s ->
  ds_pending_buf s' = ds_pending_buf s -> ds_lit_bufsize s' = ds_lit_bufsize s ->
  (ds_wrap s' < 0 -> ds_status s' = FINISH_STATE) ->
  (ds_status s' = FINISH_STATE -> ds_lookahead s = 0) ->
  DX s -> DX s'.
Proof.
  ltac2:(KReplay.run1z (kr_t_RefDeflSafeI3 ()) [] "#$UKp%1p%2p%3p'2g0000S10Q10g001KS11g001eS12Q!s%Xg002ES13Q13O2S14!s-&5!s-&6!s-$!s'k!s%P6g002cS17O2Q!s'G!t5,!s:73O2O2g003lS18f0O1Q18g005AS19g006US1:f1g007kS1;f0O1!sU$9@S1<!s4%O1O3Q11Q13g00:SS1=f1O1Q1=f!sA1;iS1>f2O1Q1>f3!sA0=CS1?f3O1Q1?f4!sA+7g00>ZS1@f4O1Q1@f5!s\0@4S1Af5O1Q1Af6O1O3g00ANS1BQ1<f6O1g00AjS1CO2!sZ%Q1;f7!s=$BHS1DO3S1EpB1000Q1E!s}+C`S1Ff9O1Q1CO3!sF%g00E8S1G!s=%9Q1:f:Q1;f9O1O2Q1<!s/'0Q1Gf;Q1G!sK&<Q1;f;!sK'!s/$O1f1!t:$6g00FIS1HQ!yl$Q1HQ!y}$!s/$3!tZ%FiS1IfX!u&$HBS1JfXO1O4g00I_S1K!s4+K8S1L!s4+LWS1Mg00N3S1N!s<$!v:%OGS1Og00ObS1PQ1Cg00P>S1QfY!tp%BQ!s2%g00QRS1Rg00R0S1SQ!s%Og00RUS1TO1O1S1U!s,%VO1S1WO1S1!t\$S1Y!tc$!s$0S1ZO2O2Q1Pg00S:S1[fZ!tZ$TOS1\fZ!tr%OQ!u1'UdS1]f[!s=%PQ!s2%g00W?S1^!sp%!sS,XTS1_f\!sS+!s2$Q!sN%g00YnS1`!xp+ZHS1af]!xp&!yR'!s8&RQ!uR$3!t-1[fS1bf^!vf+!s2$g00]?!sX$SQ!v/'c!s6$WO1O2S1d!tu3]\S1ef_!tu+!s2$g00_2S1fg00_OS1gf_O1Q1cO2!vM,`aS1hf`!sR$b:S1if`!sj%!uH&cTS1jfa!u6$g00dfS1k!ta+lO3!tR$!tU&Q1_fb!u?+!s2$g00eKS1m!t?%BQ1]fbO1Q!s7%!|0+f`S1n!vL'j!sH%RQ1UO1S1oO!~<$!vh'c!|l0!sZ,!s>$o!t^&!t[%]fd!xh+!se'd!wO/!sO$!s3%g00g9S1pfe!v~%q!t-'PQ1m!sq1!yG$eO1Q1fQ1F!s0%!sx&!wZ'q!sO'cg00hPS1rg00i\S1sQ!t1%g00j9S1t!t=%O1S1u!w~&u!s}$sQ1\!sN&kSS1vO2!t2/!s$%!tp%!s0,!v&,d!z>+!up+!tv&C!ww1g00llS1w!tU%!s:$!s2$!tt&!uF+!xz&nFS1x!so-!y}$e!yi-!tY,BQ1<!sP'!#6B,fO1Q!#6=$y!sP'y!tq,g!xJ8xfg!v#$o]S1zQ1lQ1gfg!tk$!x[/gfh!u:+!s2$!vc$A!s0%!{X+!sX,f0O2S1{Q1Bf0Q1gfj!ue%g010:S1|fkf1!uD'i201jpB1120g011OS1}fj!zR'g012fS1~fkO!~S/g014<S20fl!s=+!{G-m!s;&O1!u8-!y2$nO1Q1wfn!zD$2!uG&2!z&%z!~o'kQ!#5c$O1S22Q1g!sU%Q1a!s/%!|i/15US23!uo/g016jS24!ts%87S25fpf1O2f0O3S26!}^%26Q!#6S$i211i!us$1i221t!s1$2Q!sz1Q!su'9JS27fq!su,8!su&8!su&!sp%!sk&!sh7:]S29fqO1!sf%:!sf&:!ur$YO1S2;!sn,!sh'!x5'RQ1V!ux%S2<!t&5<1S2=fsO1f1O3S2>!t&&>!tj,000!t$'!wu-r!wu+g01=HS2?fs!wv&sO!~\-S2@Q2@!z~3!t@$!#8^/>ft!{P2PQ1?!s;%R!xM$!#6a&O1S2A!zT$>Z!#>W%uQ1;ft!x_%<!s/%S2BfL!t'$6Q!#>S<Q1Ig01?kS2CQ1;Q!s+$!tB%@fu!uQ$AFS2DfuO1Q1>!s,%=!s,%<!sG&BeS2E!s2&D:S2F!s2&EPS2G!s2&FeS2H!s]%\!s9&H>S2I!s2&ISS2J!s2&JhS2K!sQ%i!s9&L=S2L!s2&MPS2M!sE%Q!s9&NcS2N!s2&P;S2O!s2&QSS2P!s2&RkS2!sV$Q1w!s,%]!s,%b!s,%a!s,%p!s,%t!s,%!u@$Q1_!s,%!tP$Q1!tv$Q1!t?'TDS2R!s9%!uD$Q1K!s@&U[S2S!s2&W6S2T!s2&XQS2U!s2&YlS2V!s2&[GS2W!s2&\`S2X!s2&^9S2Y!s2&_RS2Z!s2&`kS2[!tA$2=!s9&bES2!v~'cXS2]!s2&doS2^!sQ%9!ts%A!s,%x!sG&fFS2!u]&~!sN%0!s4%e!s,%[!sN&g\S2`!s9%?!s,%h!s@&i1S2a!s2&jHS2b!s2&kaS2c!s2&m8S2d!s2&nOS2e!s2&omS2ffuO1OrS2gO1Q1@Q!s-$2D!s-%1>!s-&=!s-&!{J$Q2E!sM&F!s-&G!s-&H!sM&\!s6&I!s-&J!s-&K!sF&i!s6&L!s-&M!s>&Q!s6&N!s-&O!s-&P!s-&!sF&1w!s-&]!s-&b!s-&a!s-&p!s-&t!s-&!tv&1_!s-&!tF&1!tf&1!t>'R!s6&!u-&1!t~&2S!s-&T!s-&U!s-&V!s-&W!s-&X!s-&Y!s-&Z!s-&[!s-&!ve&2!v>'!u6&2^!s-&9!tF&A!s-&x!s>&!u-'~!s6&0!s6&e!s-&!t-'`!s6&?!s-&h!s>&!v6&2!vF&2c!s-&d!s-&!sn&2f!s-$OrS2h!v=&hO1O4!v#$!s0&L!s0+M!vV$hO1S2iO1O3e!#5KFQ2B!t$&B!t$+B!t$+B!t$/BO1!s}$fK!#=-,Q!t@&j!#8}%j!#8}%e!sJ1BO1S2k!sJ&k!sJ'fJ!sI$[!sj$!zd$hO1!sb$!s<%B!s<&B!s<$fI!sz-]!tF&l!#>C%l!#K;%e!sJ1!tF$m!sJ&m!sJ'fH!sL-_!sp&n!sL&n!sp6_!sp&o!sJ&o!sp+GQ!#LO&!{T$!sp$p!#:n-2p!#LJ-e!sU1!s{$q!sU0q!sU0fF!tT-b!t-&r!vf&rQ!#LX$e!sJ1!s{$s!sJ&s!sJ'fE!sL-e!sp&t!uF&tQ1fg021@S2u!{L$!sD$vQ1lO2S2w!#DR'e!sj1!t8$x!sj&xQ1fQ1g!s<&y!sZ,fD!sY$h!xT&i!xT0h!xT&i!xT+C!#DR&21]S2z!s1%2=S2{Q2i!#GX%CQ!s?$Q2{Q2R!t|&|g022ZO!#J&'!sI-|g023!xN$cQ!sx'59!su$!yV$lQ1on010!s#$20000!s401!s4?S2}Q!#OQ5Q!#?--uO1Q1@fvO1Q2D!s,$1>!s,%=!s,%<!sB%E!s,%F!s,%G!s,%H!sI%\!s4%I!s,%J!s,%K!sB%i!s4%L!s,%M!s;%Q!s4%N!s,%O!s,%P!s,%!sB%1w!s,%]!s,%b!s,%a!s,%p!s,%t!s,%!ta%1_!s,%!t7%1!tS%1!t0&R!s4%!to%1!th%2S!s,%T!s,%U!s,%V!s,%W!s,%X!s,%Y!s,%Z!s,%[!s,%!v=%2!ur&!tv%2^!s,%9!t7%A!s,%x!s;%!to&~!s4%0!s4%e!s,%!sz&`!s4%?!s,%h!s;%!uk%2!uy%2c!s,%d!s,%!se%2ffv!#71$~O!#=/$~O!#=/$!s6$>!s-&=!s-&<!#>|$E!sM&F!s-&G!s-&H!sM&\!s6&I!s-&J!s-&K!sF&i!s6&L!s-&M!s>&Q!s6&N!s-&O!s-&P!s-&!sF&1w!s-&]!s-&b!s-&a!s-&p!s-&t!s-&!tv&1_!s-&!tF&1!tf&1!t>'R!s6&!u-&1!t~&2S!s-&T!s-&U!s-&V!s-&W!s-&X!s-&Y!s-&Z!s-&[!s-&!ve&2!v>'!u6&2^!s-&9!tF&A!s-&x!s>&!u-'~!s6&0!s6&e!s-&!t-'`!s6&?!s-&h!s>&!v6&2!vF&2c!s-&d!s-&!sn&2f!s-$OrS30O1S3!#Zt%3!#ZZ&!#Zk$Q!sC%2!#Zo/e!#MP'!#6$$33!#3E7!#L=$v!#3D%O2!yh&O2S34O1S35!t@&5!t@2!sC$6!t@1fB!#No+2}Q1oO3S37O!#[~+!tw&8!#N4,e!sY,33!sY&9!sY0!t8$:!sY/fAQ37!u<,3!#Xo-Q38!#\I7!zA$!#6%,!}K$@fwO1Q2D!s,$1>!s,%=!s,%<!sB%E!s,%F!s,%G!s,%H!sI%\!s4%I!s,%J!s,%K!sB%i!s4%L!s,%M!s;%Q!s4%N!s,%O!s,%P!s,%!sB%1w!s,%]!s,%b!s,%a!s,%p!s,%t!s,%!ta%1_!s,%!t7%1!tS%1!t0&R!s4%!to%1!th%2S!s,%T!s,%U!s,%V!s,%W!s,%X!s,%Y!s,%Z!s,%[!s,%!v=%2!ur&!tv%2^!s,%9!t7%A!s,%x!s;%!to&~!s4%0!s4%e!s,%!sz&`!s4%?!s,%h!s;%!uk%2!uy%2c!s,%d!s,%!se%2ffw!|'%;O1Q1@Q!s-$2D!s-%1>!s-&=!s-&!#;C&!sM&F!s-&G!s-&H!sM&\!s6&I!s-&J!s-&K!sF&i!s6&L!s-&M!s>&Q!s6&N!s-&O!s-&P!s-&!sF&1w!s-&]!s-&b!s-&a!s-&p!s-&t!s-&!tv&1_!s-&!tF&1!tf&1!t>'R!s6&!u-&1!t~&2S!s-&T!s-&U!s-&V!s-&W!s-&X!s-&Y!s-&Z!s-&[!s-&!ve&2!v>'!u6&2^!s-&9!tF&A!s-&x!s>&!u-'~!s6&0!s6&e!s-&!t-'`!s6&?!s-&h!s>&!v6&2!vF&2c!s-&d!s-&!sn&2f!s-$OrS3<O1S3=O2S3>!#gg/3!#kt,]Q3<O!#gd%!s1&!#ge03>!sQ'cQ1rQ1sQ3=!w[$<!sJ$1S3?!#Eg$3?!#gS'!so&!#gOGeQ39!#4r,6!#4r/:!#4r;!#7V$w!#4q%!#7V$!s/$S3@O1S3AO2S3B!um16!um0@!um,@!um6B!um4A!um$@!um'C!um&C!um-@!umMf@!#8p,CO3S3D!uo,1FQ30O!#_|$S3E!#:K0w!#95%F!tO&F!|:$!s9$GO!#8R/1x!s>&H!#jB,!t$&!#jC1e!#9s,!tC$I!t\14!t\+J!t\44O1S3K!t\&K!t\$!s9$L!t\5!sm'!tY'4!tY7fm!#ky$!#L/%!#kz-!u3&D!#;},!sP%B!sP54!sP1fl!sB,!t#%DO3Q3E!#>e1;!sr&!sC$J!sb'=!ws'vQ!#le$2wO2!#UI&!uQ$!s\%!sB%y!sB$f!#fs-w!v=%2w!#lx$!tP&!#OM42y!sO&y!sO'B!sO/f;!t=$!#h4+2uQ3H!#PF$3M!w6%|Q3<!#mF+!#mA$e!s]21g!wj&N!sZ+@!sZ4f:Q1}!tx$e!s/$BO1ef9!ui'~!we+!u},~!wO+3ef8!vR'0!sP520!sP/7Q1nQ3DO1S3!yq/sQ3GQ3FO2S3P!yt&P!#n:%22Q3MO2Q38!{'2nQ3IO1S3Q!sn1LQ3KO2S3R!sn&R!sn-NO2Q3:!z@16!#mj7Q25!vz&f0O3S3SO!#DC$S!#mf5e!sh=@!sh,T!sh&T!sh7f5!sj:7!tT0U!sj&U!tTN7!tT0V!sh&V!tT84!sg79!}@$!se%W!se&WQ!#ou-e!s]:4!s]'X!s]&X!s]1f!u#$!#p@3Q2=Q3<!#p<%3Y!sb&Y!#p<5e!sf=@!sf'Z!sf&Z!sf7f2Q3OQ2?Q30!zC&!#pc+3[Q3[!#4++3Q!sN$4!y{&!sN-\Q3\!#4&+!#I?'=!{r,!s9'>!#8:+!#4:1=!|3,!sS-4!sS1f!#qh%!t#%2A!#[0&?!sc%!s7$ONi236dx_bivpB0123i248dx_pout0!s8$4i258dx_chain!s8$5i26!sZ$lc!s6$6i278dx_depth!s8$7i286dx_tdl!s6$8i29!s6$f!sX%9i2:6dx_ext!s6$:i2;7dx_sta!s7%;i2<6dx_op!s6%<i2=7dx_his!s7%=i2>!sX$yms!s7$>i2?7dx_nsym!s7$?i2@5dx_s!u'%@i2A6dx_f!u;&Ai2B:dx_wrapneg!s:$Bi2C6!tU$!uq%Ci2D!t3$low!s7$Di2E:dx_not!s:+Ei2F7dx_fa!ti&Fi2G5dx_h!sF%Gi2H:dx_matche!t{%Hi2I5dx_p!ty%Ii2J5!sI$!s5$Ji2K!sD$!v[%Ki2L!sD$!s5%Li2M6dx_in!sr%Mi2N7!s6%!wC%Ni2O6dx_cf!uL%OfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OMn1!#_K&1M112O12N12M12L12K12J12I12H12G12F12E12D12C12B12A12@12?12>12=12<12;12:129128127126125124123Q1Gf0O1g025Vf1f;f:!{8${g0270S3]Q17Q1@f>O1!s0$!#8v$4Q13f0Q1fQ1Af>O1f2O2O!s>&Q1@f?O!#CL$Af?!sC'S3^O3i2P1!w,%PQ3]!sS$!sf$!s0$!t%,!si,f0!t%&!sd%Q1z!sd$Qg027N!sV0>!tA+>O1f1O2!$5[$Af=O1f7O6Q1@!s1$8O6!t93=!sa+=!sa'S3_!sF+!#TH/!sR$!t<%2D!tC%>!s,%=!s,%<!sB%E!s,%F!s,%G!s,%H!sI%\!s4%I!s,%J!s,%K!sB%i!s4%L!s,%M!s;%Q!s4%N!s,%O!s,%P!s,%!sB%1w!s,%]!s,%b!s,%a!s,%p!s,%t!s,%!ta%1_!s,%!t7%1!tS%1!t0&R!s4%!to%1!th%2S!s,%T!s,%U!s,%V!s,%W!s,%X!s,%Y!s,%Z!s,%[!s,%!v=%2!ur&!tv%2^!s,%9!t7%!xy&x!s;%!to&~!s4%0!s4%e!s,%!sz&`!s4%?!s,%h!s;%!uk%2!uy%2c!s,%d!s,%!se%2ff>!#NJ$`O!#TH$`O!#TH$!s6$>!s-&=!s-&<!xc$2E!sM&F!s-&G!s-&H!sM&\!s6&I!s-&J!s-&K!sF&i!s6&L!s-&M!s>&Q!s6&N!s-&O!s-&P!s-&!sF&1w!s-&]!s-&b!s-&a!s-&p!s-&t!s-&!tv&1_!s-&!tF&1!tf&1!t>'R!s6&!u-&1!t~&2S!s-&T!s-&U!s-&V!s-&W!s-&X!s-&Y!s-&Z!s-&[!s-&!ve&2!v>'!u6&2^!s-&9!tF&A!s-&x!s>&!u-'~!s6&0!s6&e!s-&!t-'`!s6&?!s-&h!s>&!v6&2!vF&2c!s-&d!s-&!sn&2f!s-$OrS3aO!~f&Q3a!#3J'!#GC'!~p/!#RF$>!~o&O2!y;&O2S3b!sk,b!sk4g027hS3cf=f1O2Q3cf3!sH%ei2R2HipB012R!s+$1!#5w&=f<O!#5w+f0!#?_0!#4?$!#?^'!#5t$!sa'>!sa0Q1=!sT+!ss&!sa5g029?f<f2O2Q1>f;!#60&=!s1$9!#6;'!s7%!tZ2<!tZ0S3deQ!s&$!t\%?!t\+Pf0Q2AO2!tA+:T!tA'?!t6$7O6!#Ad$!t3$2AO2S3eeQ3eef0O7i2S2XtpB212S!s+$2i2T1X!st$Ti2U2Hf!s2$Ui2V2H!#>G$Vi2W4Elb!#=M$Wi2X3Epb!s3$Xi2Y3Eb!#Ba$Yi2Z3Epo!s3$Zi2[2Ep!s2$[i2\1E!s1$\i2]2s'!s2$]i2^1!s{%^o").
Qed.

Lemma DC_set_status : forall c0 s st,
  DC c0 s -> (st = 42 \/ st = 57 \/ st = 113 \/ st = 666) ->
  (ds_wrap s < 0 -> st = FINISH_STATE) -> (st = FINISH_STATE -> ds_lookahead s = 0) ->
  DC c0 (set_status s st) /\ KV (set_status s st) = KV s /\ ds_strm (set_status s st) = ds_strm s.
Proof.
  intros c0 s st [[D X] V] Hst Hw Hf. split; [| split; reflexivity].
  split; [split|].
  - destruct D; constructor; unfold set_status; dsred; try assumption.
    unfold deflateStateCheck. dsred. unfold INIT_STATE, GZIP_STATE, BUSY_STATE, FINISH_STATE.
    destruct Hst as [-> | [-> | [-> | ->]]]; reflexivity.
  - apply (DX_status_wrap s (set_status s st)); unfold set_status, set_wrap; dsred.
    all: first [exact X | exact Hw | exact Hf | reflexivity | (destruct s; reflexivity)].
  - apply (SV_strm c0 s); [reflexivity | exact V].
Qed.

Lemma DC_set_wrap_neg : forall c0 s w,
  DC c0 s -> - 2 <= w <= 2 -> ds_status s = FINISH_STATE ->
  DC c0 (set_wrap s w) /\ KV (set_wrap s w) = KV s /\ ds_strm (set_wrap s w) = ds_strm s.
Proof.
  intros c0 s w [[D X] V] Hw Hst. split; [| split; reflexivity].
  split; [split|].
  - destruct D; constructor; unfold set_wrap; dsred; try assumption.
  - pose proof (dx_fin _ X) as Hf.
    assert (Hw' : w < 0 -> ds_status s = FINISH_STATE) by (intros _; exact Hst).
    apply (DX_status_wrap s (set_wrap s w)); unfold set_status, set_wrap; dsred.
    all: first [exact X | exact Hw' | exact Hf | reflexivity | (destruct s; reflexivity)].
  - apply (SV_strm c0 s); [reflexivity | exact V].
Qed.

Lemma DC_set_adler : forall c0 s a, DC c0 s -> 0 <= a < 2 ^ 64 ->
  DC c0 (set_strm s (cset_adler (ds_strm s) a)) /\ KV (set_strm s (cset_adler (ds_strm s) a)) = KV s.
Proof.
  intros c0 s a [DDs V] Ha. split; [| reflexivity]. split; [apply DD_set_strm; exact DDs|].
  destruct V; constructor; unfold set_strm, cset_adler; dsred; cbn; assumption.
Qed.

Lemma put_byte_status : forall s b, ds_status (put_byte s b) = ds_status s. Proof. reflexivity. Qed.
Lemma put_byte_wrap : forall s b, ds_wrap (put_byte s b) = ds_wrap s. Proof. reflexivity. Qed.
Lemma put_byte_lookahead : forall s b, ds_lookahead (put_byte s b) = ds_lookahead s. Proof. reflexivity. Qed.
Lemma putShortMSB_status : forall s b, ds_status (putShortMSB s b) = ds_status s. Proof. reflexivity. Qed.
Lemma putShortMSB_wrap : forall s b, ds_wrap (putShortMSB s b) = ds_wrap s. Proof. reflexivity. Qed.
Lemma putShortMSB_lookahead : forall s b, ds_lookahead (putShortMSB s b) = ds_lookahead s. Proof. reflexivity. Qed.

Definition PW (c0 : cstrm) (s : deflate_state) (n : Z) : Prop :=
  DC c0 s /\ ds_pending_out s = 0 /\ 0 <= ds_pending s <= n.

Lemma PW_put_byte : forall c0 s n b, PW c0 s n -> n + 1 <= 128 ->
  PW c0 (put_byte s b) (n + 1) /\ KV (put_byte s b) = KV s /\ ds_strm (put_byte s b) = ds_strm s.
Proof.
  intros c0 s n b (HDC & Hpo & Hp) Hn. pose proof HDC as [[D X] V]. pose proof (dwf_sizes s D) as (_ & _ & Sl & _).
  destruct (DC_put_byte c0 s b HDC ltac:(lia) ltac:(lia)) as (HDC' & E1 & E2 & E3 & E4 & E5).
  split; [| split; [exact E3 | exact E4]]. split; [exact HDC'|]. rewrite E1, E2. lia.
Qed.

Lemma PW_putShortMSB : forall c0 s n b, PW c0 s n -> n + 2 <= 128 ->
  PW c0 (putShortMSB s b) (n + 2) /\ KV (putShortMSB s b) = KV s /\ ds_strm (putShortMSB s b) = ds_strm s.
Proof.
  intros c0 s n b H Hn. unfold putShortMSB.
  destruct (PW_put_byte c0 s n (Z.shiftr b 8) H ltac:(lia)) as (H1 & K1 & S1).
  destruct (PW_put_byte c0 _ (n + 1) (Z.land b 255) H1 ltac:(lia)) as (H2 & K2 & S2).
  replace (n + 2) with (n + 1 + 1) by lia. split; [exact H2|]. rewrite K2, S2, K1, S1. split; reflexivity.
Qed.

Lemma PW_weaken : forall c0 s n m, PW c0 s n -> n <= m -> PW c0 s m.
Proof. intros c0 s n m (A & B & C) H. split; [exact A|]. split; [exact B | lia]. Qed.

Lemma PW_set_adler : forall c0 s n a, PW c0 s n -> 0 <= a < 2 ^ 64 ->
  PW c0 (set_strm s (cset_adler (ds_strm s) a)) n /\ KV (set_strm s (cset_adler (ds_strm s) a)) = KV s.
Proof.
  intros c0 s n a (A & B & C) Ha. destruct (DC_set_adler c0 s a A Ha) as [A' K]. split; [| exact K].
  split; [exact A'|]. unfold set_strm; dsred. split; [exact B | exact C].
Qed.

Lemma PW_set_status_busy : forall c0 s n, PW c0 s n -> ds_status s <> FINISH_STATE ->
  PW c0 (set_status s BUSY_STATE) n /\ KV (set_status s BUSY_STATE) = KV s.
Proof.
  intros c0 s n (A & B & C) Hst. pose proof A as [[D X] V].
  destruct (DC_set_status c0 s BUSY_STATE A ltac:(unfold BUSY_STATE; lia)
              ltac:(intros Hw; exfalso; exact (Hst (dx_wrapneg _ X Hw))) ltac:(unfold BUSY_STATE, FINISH_STATE; intros; lia)) as (A' & K & _).
  split; [| exact K]. split; [exact A'|]. unfold set_status; dsred. split; [exact B | exact C].
Qed.

Lemma adler32_init_range : 0 <= adler32_init < 2 ^ 64. Proof. unfold adler32_init. cbn. lia. Qed.
Lemma crc32_init_range : 0 <= crc32_init < 2 ^ 64. Proof. unfold crc32_init. cbn. lia. Qed.

Lemma zhdr_facts : forall c0 s, DC c0 s -> ds_pending s = 0 -> ds_status s = INIT_STATE ->
  let h := zhdr_st s in
  PW c0 h 6 /\ KV h = KV s /\ OUTLE s h /\ ds_status h = BUSY_STATE
  /\ cs_avail_in (ds_strm h) = cs_avail_in (ds_strm s) /\ ds_lookahead h = ds_lookahead s /\ ds_wrap h = ds_wrap s.
Proof.
  intros c0 s HDC Hp Hst h. subst h. pose proof HDC as [[D X] V].
  assert (P0 : PW c0 s 0) by (split; [exact HDC|]; split; [exact (dx_pout0 _ X Hp) | lia]).
  unfold zhdr_st. cbv zeta.
  match goal with |- context [putShortMSB s ?hd] => set (hdr := hd) end.
  destruct (PW_putShortMSB c0 s 0 hdr P0 ltac:(lia)) as (P1 & K1 & S1).
  set (s1 := putShortMSB s hdr) in *.
  assert (Hst1 : ds_status s1 = INIT_STATE) by (unfold s1; rewrite putShortMSB_status; exact Hst).
  set (s2 := if negb (ds_strstart s1 =? 0) then putShortMSB (putShortMSB s1 (wrap32 (Z.shiftr (cs_adler (ds_strm s1)) 16))) (Z.land (cs_adler (ds_strm s1)) 65535) else s1).
  assert (Hl1 : ds_lookahead s1 = ds_lookahead s /\ ds_wrap s1 = ds_wrap s) by (unfold s1; rewrite putShortMSB_lookahead, putShortMSB_wrap; split; reflexivity).
  assert (H2 : PW c0 s2 6 /\ KV s2 = KV s /\ ds_strm s2 = ds_strm s /\ ds_status s2 = INIT_STATE /\ ds_lookahead s2 = ds_lookahead s /\ ds_wrap s2 = ds_wrap s).
  { subst s2. destruct (negb (ds_strstart s1 =? 0)).
    - destruct (PW_putShortMSB c0 s1 2 (wrap32 (Z.shiftr (cs_adler (ds_strm s1)) 16)) P1 ltac:(lia)) as (P2 & K2 & S2).
      destruct (PW_putShortMSB c0 _ 4 (Z.land (cs_adler (ds_strm s1)) 65535) P2 ltac:(lia)) as (P3 & K3 & S3).
      split; [exact P3|]. rewrite K3, S3, K2, S2, K1, S1. split; [reflexivity|]. split; [reflexivity|].
      rewrite !putShortMSB_status, !putShortMSB_lookahead, !putShortMSB_wrap. split; [exact Hst1 | exact Hl1].
    - split; [apply (PW_weaken c0 s1 2 6 P1); lia|]. rewrite K1, S1. split; [reflexivity|]. split; [reflexivity|]. split; [exact Hst1 | exact Hl1]. }
  clearbody s2. destruct H2 as (P2 & K2 & S2 & Hst2 & Hl2 & Hw2).
  destruct (PW_set_adler c0 s2 6 adler32_init P2 adler32_init_range) as (P3 & K3).
  destruct (PW_set_status_busy c0 _ 6 P3 ltac:(unfold set_strm; dsred; rewrite Hst2; unfold INIT_STATE, FINISH_STATE; lia)) as (P4 & K4).
  split; [exact P4|]. split; [rewrite K4, K3, K2; reflexivity|].
  split; [unfold OUTLE, set_status, set_strm, cset_adler; dsred; cbn [cs_out_rev]; rewrite S2; exists nil; reflexivity|].
  split; [reflexivity|].
  unfold set_status, set_strm, cset_adler; dsred. cbn [cs_avail_in]. rewrite S2. split; [reflexivity|]. split; [exact Hl2 | exact Hw2].
Qed.

Lemma gzhdr_facts : forall c0 s, DC c0 s -> ds_pending s = 0 -> ds_status s = GZIP_STATE ->
  let h := gzhdr_st s in
  PW c0 h 10 /\ KV h = KV s /\ OUTLE s h /\ ds_status h = BUSY_STATE
  /\ cs_avail_in (ds_strm h) = cs_avail_in (ds_strm s) /\ ds_lookahead h = ds_lookahead s /\ ds_wrap h = ds_wrap s.
Proof.
  intros c0 s HDC Hp Hst h. subst h. pose proof HDC as [[D X] V].
  assert (P0 : PW c0 s 0) by (split; [exact HDC|]; split; [exact (dx_pout0 _ X Hp) | lia]).
  unfold gzhdr_st. cbv zeta.
  destruct (PW_set_adler c0 s 0 crc32_init P0 crc32_init_range) as (Q0 & J0).
  set (t0 := set_strm s (cset_adler (ds_strm s) crc32_init)) in *.
  set (t1 := put_byte t0 31). set (t2 := put_byte t1 139). set (t3 := put_byte t2 8). set (t4 := put_byte t3 0).
  set (t5 := put_byte t4 0). set (t6 := put_byte t5 0). set (t7 := put_byte t6 0). set (t8 := put_byte t7 0).
  match goal with |- context [put_byte t8 ?x] => set (xflv := x) end.
  set (t9 := put_byte t8 xflv). set (t10 := put_byte t9 OS_CODE).
  destruct (PW_put_byte c0 t0 0 31 Q0 ltac:(lia)) as (Q1 & J1 & S1). fold t1 in Q1, J1, S1.
  destruct (PW_put_byte c0 t1 1 139 Q1 ltac:(lia)) as (Q2 & J2 & S2). fold t2 in Q2, J2, S2.
  destruct (PW_put_byte c0 t2 2 8 Q2 ltac:(lia)) as (Q3 & J3 & S3). fold t3 in Q3, J3, S3.
  destruct (PW_put_byte c0 t3 3 0 Q3 ltac:(lia)) as (Q4 & J4 & S4). fold t4 in Q4, J4, S4.
  destruct (PW_put_byte c0 t4 4 0 Q4 ltac:(lia)) as (Q5 & J5 & S5). fold t5 in Q5, J5, S5.
  destruct (PW_put_byte c0 t5 5 0 Q5 ltac:(lia)) as (Q6 & J6 & S6). fold t6 in Q6, J6, S6.
  destruct (PW_put_byte c0 t6 6 0 Q6 ltac:(lia)) as (Q7 & J7 & S7). fold t7 in Q7, J7, S7.
  destruct (PW_put_byte c0 t7 7 0 Q7 ltac:(lia)) as (Q8 & J8 & S8). fold t8 in Q8, J8, S8.
  destruct (PW_put_byte c0 t8 8 xflv Q8 ltac:(lia)) as (Q9 & J9 & S9). fold t9 in Q9, J9, S9.
  destruct (PW_put_byte c0 t9 9 OS_CODE Q9 ltac:(lia)) as (Q10 & J10 & S10). fold t10 in Q10, J10, S10.
  assert (St10 : ds_status t10 = GZIP_STATE /\ ds_lookahead t10 = ds_lookahead s /\ ds_wrap t10 = ds_wrap s).
  { unfold t10. rewrite put_byte_status, put_byte_lookahead, put_byte_wrap. unfold t9. rewrite put_byte_status, put_byte_lookahead, put_byte_wrap.
    unfold t8. rewrite put_byte_status, put_byte_lookahead, put_byte_wrap. unfold t7. rewrite put_byte_status, put_byte_lookahead, put_byte_wrap.
    unfold t6. rewrite put_byte_status, put_byte_lookahead, put_byte_wrap. unfold t5. rewrite put_byte_status, put_byte_lookahead, put_byte_wrap.
    unfold t4. rewrite put_byte_status, put_byte_lookahead, put_byte_wrap. unfold t3. rewrite put_byte_status, put_byte_lookahead, put_byte_wrap.
    unfold t2. rewrite put_byte_status, put_byte_lookahead, put_byte_wrap. unfold t1. rewrite put_byte_status, put_byte_lookahead, put_byte_wrap.
    unfold t0. unfold set_strm; dsred. split; [exact Hst | split; reflexivity]. }
  destruct St10 as (St10 & Lk10 & Wr10).
  destruct (PW_set_status_busy c0 t10 10 Q10 ltac:(rewrite St10; unfold GZIP_STATE, FINISH_STATE; lia)) as (Q11 & J11).
  split; [exact Q11|].
  split; [rewrite J11, J10, J9, J8, J7, J6, J5, J4, J3, J2, J1, J0; reflexivity|].
  split; [unfold OUTLE; unfold set_status; dsred; rewrite S10, S9, S8, S7, S6, S5, S4, S3, S2, S1; unfold t0, set_strm, cset_adler; dsred; cbn [cs_out_rev]; exists nil; reflexivity|].
  split; [reflexivity|].
  unfold set_status; dsred. rewrite S10, S9, S8, S7, S6, S5, S4, S3, S2, S1. split; [unfold t0, set_strm, cset_adler; dsred; reflexivity|].
  split; [exact Lk10 | exact Wr10].
Qed.

Lemma trailer_facts : forall c0 s, DC c0 s -> ds_pending s = 0 ->
  let h := trailer_st s in
  PW c0 h 8 /\ KV h = KV s /\ OUTLE s h /\ ds_status h = ds_status s /\ ds_wrap h = ds_wrap s /\ ds_lookahead h = ds_lookahead s.
Proof.
  intros c0 s HDC Hp h. subst h. pose proof HDC as [[D X] V].
  assert (P0 : PW c0 s 0) by (split; [exact HDC|]; split; [exact (dx_pout0 _ X Hp) | lia]).
  unfold trailer_st. cbv zeta.
  destruct (ds_wrap s =? 2).
  - set (a := cs_adler (ds_strm s)). set (t := cs_total_in (ds_strm s)).
    set (t1 := put_byte s (Z.land a 255)). set (t2 := put_byte t1 (Z.land (Z.shiftr a 8) 255)).
    set (t3 := put_byte t2 (Z.land (Z.shiftr a 16) 255)). set (t4 := put_byte t3 (Z.land (Z.shiftr a 24) 255)).
    set (t5 := put_byte t4 (Z.land t 255)). set (t6 := put_byte t5 (Z.land (Z.shiftr t 8) 255)).
    set (t7 := put_byte t6 (Z.land (Z.shiftr t 16) 255)). set (t8 := put_byte t7 (Z.land (Z.shiftr t 24) 255)).
    destruct (PW_put_byte c0 s 0 (Z.land a 255) P0 ltac:(lia)) as (Q1 & J1 & S1). fold t1 in Q1, J1, S1.
    destruct (PW_put_byte c0 t1 1 (Z.land (Z.shiftr a 8) 255) Q1 ltac:(lia)) as (Q2 & J2 & S2). fold t2 in Q2, J2, S2.
    destruct (PW_put_byte c0 t2 2 (Z.land (Z.shiftr a 16) 255) Q2 ltac:(lia)) as (Q3 & J3 & S3). fold t3 in Q3, J3, S3.
    destruct (PW_put_byte c0 t3 3 (Z.land (Z.shiftr a 24) 255) Q3 ltac:(lia)) as (Q4 & J4 & S4). fold t4 in Q4, J4, S4.
    destruct (PW_put_byte c0 t4 4 (Z.land t 255) Q4 ltac:(lia)) as (Q5 & J5 & S5). fold t5 in Q5, J5, S5.
    destruct (PW_put_byte c0 t5 5 (Z.land (Z.shiftr t 8) 255) Q5 ltac:(lia)) as (Q6 & J6 & S6). fold t6 in Q6, J6, S6.
    destruct (PW_put_byte c0 t6 6 (Z.land (Z.shiftr t 16) 255) Q6 ltac:(lia)) as (Q7 & J7 & S7). fold t7 in Q7, J7, S7.
    destruct (PW_put_byte c0 t7 7 (Z.land (Z.shiftr t 24) 255) Q7 ltac:(lia)) as (Q8 & J8 & S8). fold t8 in Q8, J8, S8.
    split; [exact Q8|].
    split; [rewrite J8, J7, J6, J5, J4, J3, J2, J1; reflexivity|].
    split; [unfold OUTLE; rewrite S8, S7, S6, S5, S4, S3, S2, S1; exists nil; reflexivity|].
    unfold t8. rewrite put_byte_status, put_byte_wrap, put_byte_lookahead. unfold t7. rewrite put_byte_status, put_byte_wrap, put_byte_lookahead.
    unfold t6. rewrite put_byte_status, put_byte_wrap, put_byte_lookahead. unfold t5. rewrite put_byte_status, put_byte_wrap, put_byte_lookahead.
    unfold t4. rewrite put_byte_status, put_byte_wrap, put_byte_lookahead. unfold t3. rewrite put_byte_status, put_byte_wrap, put_byte_lookahead.
    unfold t2. rewrite put_byte_status, put_byte_wrap, put_byte_lookahead. unfold t1. rewrite put_byte_status, put_byte_wrap, put_byte_lookahead.
    repeat split; reflexivity.
  - set (a := cs_adler (ds_strm s)).
    set (t1 := putShortMSB s (wrap32 (Z.shiftr a 16))). set (t2 := putShortMSB t1 (Z.land a 65535)).
    destruct (PW_putShortMSB c0 s 0 (wrap32 (Z.shiftr a 16)) P0 ltac:(lia)) as (Q1 & J1 & S1). fold t1 in Q1, J1, S1.
    destruct (PW_putShortMSB c0 t1 2 (Z.land a 65535) Q1 ltac:(lia)) as (Q2 & J2 & S2). fold t2 in Q2, J2, S2.
    split; [apply (PW_weaken _ _ _ 8 Q2); lia|].
    split; [rewrite J2, J1; reflexivity|].
    split; [unfold OUTLE; rewrite S2, S1; exists nil; reflexivity|].
    unfold t2. rewrite putShortMSB_status, putShortMSB_wrap, putShortMSB_lookahead.
    unfold t1. rewrite putShortMSB_status, putShortMSB_wrap, putShortMSB_lookahead. repeat split; reflexivity.
Qed.

Lemma DC_upd4 : forall c0 s A P B V,
  DC c0 s -> ds_pending_out s = 0 ->
  arr_len A = arr_len (ds_pending_buf s) ->
  (forall i, 0 <= i < ds_lit_bufsize s * 4 -> 0 <= arr_get A i < 256) ->
  (forall i, ds_lit_bufsize s <= i -> arr_get A i = arr_get (ds_pending_buf s) i) ->
  0 <= P <= ds_lit_bufsize s -> 0 <= V <= 7 -> 0 <= B < 2 ^ 16 ->
  DC c0 (upd4 s A P B V) /\ KV (upd4 s A P B V) = KV s /\ ds_strm (upd4 s A P B V) = ds_strm s.
Proof.
  ltac2:(KReplay.run1z (kr_t_RefDeflSafeI3 ()) [] "#%<Cp%1p%2p%3p%4p'2p'3g02;gS10g0000g02=:g002ES11O1Q1!s%&g02>DS12f5f4O2g00OGS13g02?SS14f5O1g02@bS15f6f5!sH$1KS16!sa$0;iS17f6O1g00AjS18O3Q!sB&2B3S19Q11f6O2Q!s0$g00>ZS1:f7O1O2O3!tP$3g00ObS1;Q18f0O2S1<g00ANS1=f0g00o]S1>g00@4S1?f9!t9$QRS1@g00R0S1AQ1Ag00RUS1BO1O1S1CO1S1DO2O2O2Q13Q!t%$g016jS1EQ11f9f1O3S1FO2Q1=Q1FQ1@Q!sn$!s%1!sn$GO1S1HO1S1IO1S1J!t1%KO1S1LO2O2pB1000i201ipB1120!uK$;Q1?f:O1f0O2!v/%Q!tI%:f1O3!s2%Q1:f;O1f1O3O3!sm%!sh'!u&&f8O2Q1;f8!st&!uG0f7O2S1MQ1;f7Q!v+$dfS1NQ1NQ!v#'OO1S1P!s\19!uk$f9g00]?S1Q!ur'!sY&R!s6$!uf$SO2S1T!sd+2f>g02C@S1Uf=f<f;f:f9O5S1V!sG&6g001eS1WQ!s%&1Q11O2!s'$S1XQ!s?,Wg02DMS1Yg02EUS1ZQ1YO!sQ$!s0?O2S1[g02F7S1\Q1VO1Q1\f=O1!z2&0g01omS1]!sB&]!sB%!wk,!s+Gf0Q14f7O!zW%2GFS1^f8!z3$E8S1_f8O1Q15!ur$!xH+7f:O1Q!{c,!{T%f:!{^'!xX&!{Y,Q1<Q1=f0Q1>Q1?f=O1Q!zo4!yG&=!zj%`!zj&`Q!z5/!z03>!z06>!z01?!z0A<!z0%<!st&!yR1;!sC%;Q!yk3=!yk%=Q!yF0BQ1UfAf@f?f>f=O5S1a!yA'Q1[Q1\Q1a!x3%A!x3,Q1]!s=&]!s=%!x-Q!x4,^!w[%_f;!wx%=!uR%!wx'=!wx7=!wx/>!wx>@!wx>@!wx%b!wx&b!wx@A!wx6A!wx1B!wxA?!w[%?!st&!w_1>!sC%>!wx4@!wx%@!wx&g02HXfD!{;%3!sM'!~x%KO1S1cO1S1dg00TOS1efD!}Q%;Q!s2%!#6?9c!#3Z$fO1!s$%S1gO1S1h!tY+!t5%Lg01NcS1i!s}-i!s}/g!sc%j!s^2@Q1fO1S1kQ1?!sa-!s2$Q!t4-!#:-$1AFS1l!sB%>!sL+D!xQ%!#8s+RkS1m!st'=Q!s2%!t:$IO1S1n!xb%!xh-!sa%dQ1efE!v4-E!tR1!u`&Q1i!sL-!s2$Q!uN4!uF$!sL,?!sr3!yA%l!s=%>!sG+!uA1Q1m!sj'=!s2&Q!u4/!sO$2fGQ1UfFfEfDfCfBO5S1oO!}Z2oO!}Z$F!}Z2!s=$]!s=%O2O2f0!v&0G!v&-G!v&<H!v&-H!v&<!sL,!s2$!v&7H!v&+H!v&9H!v&-H!v&7!td-I!td-I!td<!sL,!s2$!td7I!td+I!td9I!td-I!td0!wf&KQ1UfJfIfHfGfFO5S1p!wf3p!wf%J!wf2!s=$]!s=%!wf1!uZ$K!uZ-K!uZ<L!uZ-L!uZ9L!uZ+L!uZ9L!uZ-L!uZ5!t<-M!t<-M!t<9M!t<+M!t<9M!t<-M!t<-!vn&OQ1UfNfMfLfKfJO5S1q!vn3q!vn%N!vn2!s=$]!s=%!vn1!u2$O!u2-O!u29P!u2+P!u29P!u2-P!u2-g02ImS1rQ12fRQ1UfQfPfOfNfMO5S1s!u73s!u7%QO1O3S1t!u:-!s@$]!s@'uO2Q1rQ14!s?&5fRQ!st%rQ1^!s;&_!s-&^fQ!s;$UfR!tM'O5S1vO1fFQ16g021]S1wg02JHS1xfzO1g02K`S1yO3g00f`S1z!tY$!#CV$g01jHS1{f{!sO$L@S1|!#Co$3O1Q!sQ3kaS1}f|O1Q!sL?m8S1~f}!sLBnOS20f~!sL3!wN%@Q1N!#Ip$21O1S22g01H>S23p+01@!xR'!s5+!sW'OO!sT$4!xb%!x_%ep+01AO1Q1QQ1R!sZ&!#=8$!#:3+ISS25p+01BO1g00i\S26!sa&B!t,&B!sY10b:S27p+01CO!yf%R!sW&C!sO'!uA+!#<u$!#J/&!tr%8g01P;S29p+01!#;|'!s5+Q1S!u;/ip+01E!u;,9!s6&!u;0QSS2:p+01FO1Q26!s\&F!u67Q1mp+01G!xc$1@S2;Q26g00_2S2<!t,&!sC$0eKS2=O2!si,Q2=!sn/?p+01H!th,6!sd&H!tE0!sW-lp+01!#78'!s3+D!uA0fFS2>p+01J!sO%26!sR&J!s}/!xe'!#MK$2?!t5/!#RG$1JhS2@p+01!#6g%!wn-K!v/1!sW&L=S2Ap+01!#6-%e!s2'!sO3MPS2Bp+01!#5A%i!s2'!sO0Q1!wX$N!tL+?!s5&!uh&g02LbS2Cp+01OO1!uw+BeS2Dp+01PO!#GG-g01EPS2Ep+01Q!x'$N4S2F!#4o,g00N3S2Gp+01R!ym+!s5'Q2!#7++!#BH%TDS2Hp+01S!sT+!s5'g02ODS2I!sY,g02PQS2J!#Qb,2Kg009@S2Lp+01T!sk+!s5'Q1R!tA20g9S2Mp+01U!sT%=Q!s5+!y]&1nO2S2N!s_3S:S2Op+01V!t5+!s5'!si&!s?$!sA%!sX$C`S2Pp+01W!sX+<!sQ&XO1Q!sB%X!y24XO1!tJ3j9S2Qp+0!#Rn&=Q!s5+Q!tx5P>S2Rp+01Z!sT+!s5'!sT6`aS2Sp+01[!sT+!s5'!v/'@Q1JO1S2TO2S2U!sg%!#M$3!u5']!u5%!t3-!#L6%!{r%^!#L9$S2V!t;&V!#M3:!t,-e!s`&!s}8!|@$_!s}'W!s}&W!#@]%!s}?i!s`&!s}8!|n$`!s}'X!s}&X!s}F!|x'`O!#P0;!}Q&a!t,'Y!t,&Y!v'6g00YnS2Z!#8L'7kS2[!t/+@!#8/&!s++!|&&\O1S2]!#8B&^O3Q!sj'Q!se1N!#8t&!#:a%_!s,%`!sXB!sN%O1S2a!#3~'!tf=!sY%]O1S2b!#:$&!sd%c!#B'$!vB+2Kg01FeS2d!vA&O!|J%!s5'Q1@Q!uS%e!vx27p+01b!sW%!{G,:SS2f!s@-!}=$!sR+Q!sB0!x%'b!x%-!st&!sw,=CS2gp+01c!sw+!s5'!#<%'!#5:+g\S2h!sT-=Q!s5+!#T$%O2g02PoQ1Up+01!u]$c!tS$!ug$!vo%5S2ifX!w+$wQ1xg02RAS2jg02SYS2kg02ToS2lg02VFS2m!so,O2!uF%!s,$a!s,%`O2S2nO1Q1yO3e!s{+Q2i!s:'fW!#Aj0Q1{Q!sX%!#Af+e!sI6i!sI2fV!sK3}!snE}!sn6U!sK3~!snE~!sn6T!sK220!snD20!sn6S!zk'2Q23!si$S2o!x{&oQ!#D4$e!sJ1iO1S2p!sJ&p!sJ'fR!|I&1e!sm&q!#@]&oO2!we'!sE%!sh$r!sE'p!sE$fQ!}1'5!u@%26Q2q!#BT-e!sG-i!sG&r!sG0fP!sI'7!v+&>!t0$qO2S2s!sh-7!v$&!sE%rO2S2tO3efO!u`'8Q29!u=&u!u`&u!{z&e!sJ1!uB$v!sJ&v!sJ'fN!ue'i!sm&w!ue'u!v+0i!sh&x!sE'v!u@%M!ty':!v+,w!v+8:!v+,x!v+1L!t3'm!sj&;!sL$<Q2uQ!#Ef7e!sW-i!sW0v!sW:fK!sY'?!u^&y!#FC,u!#F<0e!sR-!uk$z!sR-v!sR2fJ!sT'l!x:+2yQ1DO2S2{!ss-l!x:+2z!sE&|O3efI!v?'>!sf,6!si$!u;,?!vh0>!sp,6!ss$!sO3fH!tC'9!sW$@!t$$O2Q!ys/!sB,i!sB%!yp$G!sD1A!s`+q!s`4A!s`+rO3efF!sD1B!s`+w!s`4B!s`+xO3eg02WaS2}!#Jq/dO!#Jq/S2~Q1=Q18Q1RO2S30!#9y%!sV+e!sV1!sS'!#Kn0f!sK1!#i[0S31!#:v&!t1$2g02XIS33g02XeS34!sq0g!sq/S35f1O3pB0000i212HapB0121S36Q32Q3!#;x'!t^$35!tJ0!sN$7Q!uw%1nO2S38Q!uX+1n!uD+2N!u$39!t+&!tk%1n!tT,!tN':!tN0!sh0!sF$;g02YI!|M'!uQ$hO1!|T2S3<!s8$S3=!so&3!#ns$!sz$=!s1,;!so0j!so4!}E%!u;2>!uq&!s[%!y/$S3?!ux,!ss+!xE3!s>$k!x:%!sy1@!v60!sO%l!#D&$!v=1A!we6!sU+!wl5B!wl'SO2S3C!wl-S!tk,T!t\3D!wl1S!tU5E!tU1T!tF3F!vA'TO2S3G!v:-T!y4,U!tF3H!u|1T!tF5I!y41U!tF3J!tF'3p+01o!wa%K!tM-3p+020!wa5!s>$1!wa7L!tc1!sO$2!wa7M!wa7!sU'!wa5Np-0p-!#J:$!$&I/Z:S3Og02ZZS3Pg02[FS3Qg02\2S3R!sI%\[S3S!s1%]DQ11Q2J!{`+Tg02]eS3U!sF%^NS3VQ!s%'g02^mS3W!#H%%3XO1S3YO2S3ZO3Q!t,$Q!t$$Q3TQ!si$Q3XO2S3[O3!s6'WO2S3\O3O3g02_LS3]O2Q3OQ3PQ3Q!sj'Z!s/'[Q!sR%Q3]O2g02`8S3^Q3PO1!sh&`XS3_!s7$g02a8S3`!s^$!s+,g02aVS3aQ11f4O2S3bf5!sF'!s;$5O2f5g02b4S3cQ11O1O4S3dO4f2Q!s7+f!sT'3O2O4g02bRS3e!sC$g02c0S3fg02cTS3g!s;'d?S3hg02d^S3iQ3ig02e>S3jg02e^S3kQ!sQ&Q3hQ!sG$Q!sB$fBS3l!u-%fmS3m!xG$BO2S3ng02gPS3oQ!s<%2bO2S3p!t]$h7S3qO7Q1|Q3iO1Q3f!t,7Q!tD9Q!t?$Q3pQ3og02hWS3r!s7$!tK%A!y3+sg02i:S3t!s>$DO2S3uO3S3vO4Q!tMFg02i]S3w!tiV!t@$28O2S3xg02jAS3y!tn'GO2!tN&g02jhS3z!sp7f7O6S3{!vBF!tn]2O2S3|Q!ti,N!vY+}!vA'!tl:8O6S3~!tl/!t>@nQ3oQ!w>+O8!s$%g02kL!s],jO2S40g02knf0f2g027NS41Q1wg02l`S42O!#e\$wg02m@f0f2O2Q42O3dg02m!t8$18f1O3O4S43i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x2!s4$6i274__x3!s4$7i284__x4!s4$8i294__x5!s4$9i2:4__p!sl%:i2;4__p!sl%;!#5Y7!#BY$f0f4!#V4&f5Q1>f2!#ou028!~W$7O!#Um'2!s7$!$0B'f4Q1>f5!s\&!#7{-!s+2125!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;f0!t4$!#7x&Q24O2S44!s;$9!s;'1SO2S45!#e6-!#8M$!sJ-!si,1?!s0+9Q11!#9z$2p+01cfSf]faO;i2<7__arith!w\$<i2=6__sat5!s6$=i2>!s6%6!s6$>i2?!s6%7!s6$?i2@!s6%8!s6$@i2A!s6%9!s6$Ai2B7!s6$10!s7$Bi2C!s7&1!s7$Ci2D!s7&2!s7$Di2E!s7&3!s7$Ei2F!s7&4!s7$Fi2G!s7&!tt%Gi2H!s7&!tu%Hi2I!s7&!tv%I!#H@/1:!#H\'{!#H\21:!#H\'|O3efDQ2C!sT$e!s/$iO1efC!#KA&D!#Kj%8!#KU,D!#KU%8O3efB!s<'E!#O2%F!sP-E!#Nm%FO3efA!#\7+2G!#NS$46!#Dy$46!#i2%e!sJ1iO1S47!sJ&7!sJ'f@!sL-H!sp&!$<u$Q48Q!#iI$e!sJ1!sp$9!sJ&9!sJ'f?!#^Q'Q2L!sp&:!sL&:!#iS%e!sJ1!sp$!$6d$Q4;!sJ'f>!t>-M!sp&<!#A\$4<!#g<%e!sJ1!sp$!$7=$Q4=!sJ'f=!sL-O!sp&!$3&$Q4>Q4<!sp3O!sp&!$3k$Q4?Q4=!sp%<!sI'P!sm&@!s`$!s:+!s]$AO2ef;!uW$<Q4<Q4@!#PF$!sP%2<Q4=Q4A!#P>$2ef:!tH-Q!s}&B!u:&B!u^6Q!t5&C!sJ&C!u^+9!sL-R!sp&D!sL&D!sp6R!sp&E!sJ&E!sp+8!sL-S!sp&!$Dg%4FQ!#jo$e!sJ1!sp$G!sJ&G!sJ'f7!|/$!#k>4Q2jQ2kQ2lQ!#a1$e!#Qi$!#3q$!#a82S4HO1S4!yy$O!#kl5!ss3f!sx$!se%!sz4S4J!#i:%4K!t}&K!#i:5e!u/;!#cz$!t~%p!#d#0O5S4LO1S4M!tx<!sd%f!si7O5S4N!ti'O!ti&O!ti7f6!tk24I!t=8AQ!ub,P!sw&P!#l}5!ub3!u6%!su7!tn+Q!su&Q!su7f5!v[3iQ4HO!#nt9!ts-R!s|&R!tsF1iQ4L!sz=!tx+!#Pf%4S!sz7p+01T!xX6?!t~$!#or=!u'-!#PO%4T!y\J?!u-$!t&@!u3+U!t&&U!xu8!#oT/!}]&VQ!#pG04VQ!#o~04VQ!#oe,4VQ!#o5+e!sv1!~1$W!sv3W!sv3W!sv0W!sv/f!#p0+Q2d!tp&XO!#6U$XQ!#ou$e!sJ1!tD$Y!sJ&Y!sJ+2~Q31Q36Q37Q38Q39Q3:Q3;Q3=Q3>Q3?Q3@Q3AQ3BQ3CQ3DQ3EQ3FQ3GQ3HQ3IQ3JQ3KQ3LQ3MQ!#RH&!#Cs83OQ3Pg02nKQ!#R<&o7S4Z!s1&`!sM$DO2S4[!#Q7&VQ3YO1S4\O2S4]!#Qn+Z!#Py'!#Q='\!s/&!sv$Q!si0!s%$4\!#sm%2!sm+4]!sK-W!sA%!#Qw'O2Q!#Qt'Q!#Qm%!#Qb-Q3b!#Q'2!s=%df3!s=,O4Q!#Q1%!#L1t1kO2Q3yQ!#Kv,!#MI~Q18O2S4^!tA$s!tA&S4_!saBs!tq0!#RUbnQ3oQ4^!#QzH!ubX!uW&n!uW+`Q!#OR0!vunx!#Q5+21!#Rx'!#Q,:9O6!tVz!#Re-C!tVD:!tV1!t?94`!s@<!yHAg030I!xZ'sO3S4a!tl$!#X4$}Q3uO3!yc+!#SU+O8O8Q40Q4!#Kn$!#L,$!s2%!#Qb$!#QZ$6!#Q|$!#Qt$!#Ql$!#Qd$!#Q\$i2J4__p!#RJ$Ji2K4__p!sf%K!#51>!#9`%kf2O2f5!#9q,f2O2S4bQ1;f2f3O!#Ts&1f2!$5d%!sN'3O2S4c!$S8';Q28f8O2!$Xs$!s7%2!s7$=!t+/6!s3&M!sG$<f6!#S'$>f8!$$A,!#Rn=!#RzU!s+$J!s+$Kf0Q44Q45!#<X+2f!#Re+1!$&<+!#Rk$!sB/>!#Rp-!#=G';!s</h!#SQBp+020!t/,p+01Rp+01`p+01df?f]faO?!xr$<!s+$=!s+$>!s+$!s>%@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!#?A,!#{m$S4d!#?W-2f!s<&e!u~+4dQ!s4$2{O!#PN21!#|:$S4f!sj3!s<$g!sj,fQ!s4$2|!#?='!#=Sn!{3&!#;=%!#;;2a!zu$O2f1!#:}+S4h!#:~Y!#9-Dg030lg031!#hs$!#9y$RO2g0326Q1HO1!~g-S4i!#5pY4`!#9iDy!tM'P!#5s'S4j!#5[D!tAgS!tA+O7Q4i!#5H$!#5@F!#4I08f1O2S4kQ1=f1!$e/,4kQ1;f!uQ%S4l!z?&3Q!#4b%!$43,4cQ1=f3!$3o'!#3E:f0p+01op+01np+01^p+01_O!#[u$!}>w!|?+g!}'&m!|?%4m!$6A2Q2h!sI&!#zX%4n!uE+e!sr4!}3$!$1?%4o!sr8!sI$p!sr&p!sr,OZi2L5df_bi!wS$Li2M7df_pend!s7$Mi2N5df_lf!s5$Ni2O6df_st!x1%Oi2P!se$b!s5$Pi2Q5df_h!s5%Qi2R5df_p!s5%Ri2S5df_w!s5%Si2T!sS$w!s5$Ti2U5df_ih!s5$Ui2V5df_ms!s5$Vi2W5df_sl!s5$Wi2X7df_look!s7$Xi2Y6df_in!sV%Yi2Z;!tw$rstart!s;$Zi2[7df_wrap!s7$[i2\!sL&ategy!s;$\i2]8df_leve!t<%]i2^9df_metho!v6%^i2_9df_gzhea!s9%_i2`5df_t!s[%`i2a!v9$!s5%ai2b!ud$!s5%bi2c!v9$!s5%ci2d!v9$!s5%di2e9df_sym!wO'ei2f6!vj$!uW%fi2g6df_l!s6&gi2h9df_hshif!ue%hi2i8df_hmas!vD%ii2j!s8$size!s8$ji2k!s8$bit!so%ki2l6df_wsz!s6$li2m8df_w!sl+mi2n!s8$!sl+ni2o!s8$!sl+oi2p7!ut$k!x\%pi2q!s7&!xO%qi2r!s7&!wS%ri2s!s7&!y$%si2t!u|$tatu!s}%tfXfWfVfUfTfS!$Z1+!$]o&!$ag&!$fW&!$q=+!$w`&f8f7f6f5f4f3f2f1f0OYn1010!s#$1Y112t12s12r12q12p12o12n12m12l12k12j12i12h12g12f12e12d12c12b12a12`12_12^12]12\12[12Z12Y12X12W12V12U12T12S12R12Q12P12O12N12M12Lg025VfQQ1sQ41!$y--!s%LXQ11O2S4qQ!$yy'!s'f!tQO4qg002cS4rO2Q!s'F!t5,!s:711O2O2g003lfQ!#Bn$1Q1<fBQ2<Q1?fSO1!#8}$s!#>u/!#>]8!#>AD4_!#v$LyQ4a!#v$'!#;,M!#:f&2<f1f!#:>0!#:8,f4Q1?fVO1f3O!sr%<i2u!#p3$!#oi$ui2v!s6%!t@%vO!$vL/Q1:!#dB-fSfRO2fQO2fPO2fOO2S4tO1!ve%Q4t!vf%O!$v},SO1Q4sO3!#n9'g027hS4uQ4tf!wv$ufS!wC%vO3S4wei2w2H!#9=$!}v%!#KD$<Q4w!#^O4<!#[t&uQ1U!~%,O5!t&%v!$xE0!tQ&fOQ18O3fDi2x2_H!t3$x!#]E&f!uf0Q!u^'fNO2fMO2S4xO!${A07!sW0R!v;/fNO2!sT&!tU%!#q5'f!$g>%!sn01v!sS2!zK-!#NC%!#F&3aQ1!w:$!#YmZ!#RQ83O6Q!#Cw/4j!z\H:!#P:&3f1Q1;f0!$|$&4l!z]4:!#yl$18!vL$PfA!z`'!zV%!zL%Q1;Q2gQ!w;%P!#o`&g!v\&PO2efEO7O4g032TfR!#5L+0!$kp&2S4yfDO5O4Q1rQ1tQ1u!sG$[!$lS&2Q4yO4O4i2y3_H!#}c$yi2z2S!#<3$zf1f0O2n2!#8,%1012!#86%i2{1!yU%{i2|3_H!$5H$|!sX+1!sX3!sS%!z0%!sL?2!sy$}2HB!sR$}i2~2HV!s2$~i302HPpB0130i314HhiA!s4$1i323Hb!s3%2i335Hlen!s5%3i343Hpo!s3$4i352Vs!s2$5i361X!s1$6i371D!s1$7!tk'00!u99!sFCi381!t~$38i391!u=$39i3:1!u0%:i3;1!ti%;i3<1!t[%<i3=2c!si$3=o").
Qed.

Lemma arr_get_set_other' : forall (a : arr) i j v, i <> j -> arr_get (arr_set a i v) j = arr_get a j.
Proof. intros a i j v H. rewrite arr_get_set. destruct (Z.eqb_spec i j); [lia|]. cbn [andb]. reflexivity. Qed.

Local Ltac bytes_tac Hbb :=
  intros i Hi; rewrite !arr_get_set;
  repeat (destruct (_ && _); [apply wrap8_range|]); apply Hbb; exact Hi.

Lemma tr_align_facts : forall c0 s, DC c0 s -> ds_pending s = 0 ->
  let h := tr_align s in
  DC c0 h /\ KV h = KV s /\ ds_strm h = ds_strm s /\ 0 <= ds_pending h <= 3 /\ ds_pending_out h = 0 /\ dx_core2 h = dx_core2 s.
Proof.
  intros c0 s HDC Hp h. subst h. pose proof HDC as [[D X] V]. pose proof (dwf_sizes s D) as (_ & _ & Sl & _).
  pose proof (df_bi _ D) as [Hbv Hbb]. pose proof (dx_biv _ X) as Hbv7. pose proof (dx_pout0 _ X Hp) as Hpo.
  pose proof (df_bb _ D) as Hbytes. pose proof (df_bl _ D) as Hbl.
  pose proof (sb_nb_range s 2) as Hnb.
  assert (Hnb8 : 0 <= Z.shiftr (sb_nb s 2) 8 < 2 ^ 16).
  { rewrite Z.shiftr_div_pow2 by lia. split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
  destruct (Z_lt_le_dec (ds_bi_valid s) 6) as [C1|C1]; [| destruct (Z.eq_dec (ds_bi_valid s) 6) as [C2|C2]].
  - rewrite (tr_align_eq1 s Hbb) by lia.
    destruct (DC_upd4 c0 s (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (sb_nb s 2))) (ds_pending s + 1) (Z.shiftr (sb_nb s 2) 8) (ds_bi_valid s + 2)
                HDC Hpo ltac:(rewrite arr_len_set; reflexivity) ltac:(bytes_tac Hbytes)
                ltac:(intros i Hi; apply arr_get_set_other'; lia) ltac:(lia) ltac:(lia) Hnb8) as (A1 & A2 & A3).
    split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. unfold upd4; dsred. repeat split; try lia; reflexivity.
  - rewrite (tr_align_eq2 s Hbb C2).
    destruct (DC_upd4 c0 s (arr_set (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255))) (ds_pending s + 1) (wrap8 (Z.shiftr (wrap16 (sb_nb s 2)) 8)))
                (ds_pending s + 1 + 1) 0 0
                HDC Hpo ltac:(rewrite !arr_len_set; reflexivity) ltac:(bytes_tac Hbytes)
                ltac:(intros i Hi; rewrite !arr_get_set_other' by lia; reflexivity) ltac:(lia) ltac:(lia) ltac:(lia)) as (A1 & A2 & A3).
    split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. unfold upd4; dsred. repeat split; try lia; reflexivity.
  - rewrite (tr_align_eq3 s Hbb) by lia.
    destruct (DC_upd4 c0 s (arr_set (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255))) (ds_pending s + 1) (wrap8 (Z.shiftr (wrap16 (sb_nb s 2)) 8)))
                (ds_pending s + 1 + 1) 0 (ds_bi_valid s - 6)
                HDC Hpo ltac:(rewrite !arr_len_set; reflexivity) ltac:(bytes_tac Hbytes)
                ltac:(intros i Hi; rewrite !arr_get_set_other' by lia; reflexivity) ltac:(lia) ltac:(lia) ltac:(lia)) as (A1 & A2 & A3).
    split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. unfold upd4; dsred. repeat split; try lia; reflexivity.
Qed.

Lemma tsb0_facts : forall c0 s, DC c0 s -> ds_pending s = 0 ->
  let h := tr_stored_block s None 0 0 in
  DC c0 h /\ KV h = KV s /\ ds_strm h = ds_strm s /\ 0 <= ds_pending h <= 7 /\ ds_pending_out h = 0 /\ dx_core2 h = dx_core2 s
  /\ ds_bi_valid h = 0.
Proof.
  intros c0 s HDC Hp h. subst h. pose proof HDC as [[D X] V]. pose proof (dwf_sizes s D) as (_ & _ & Sl & _).
  pose proof (df_bi _ D) as [Hbv Hbb]. pose proof (dx_pout0 _ X Hp) as Hpo.
  pose proof (df_bb _ D) as Hbytes.
  rewrite (tr_stored_block_eq s None 0 0 Hbv Hbb). unfold tsb_tail. cbn [negb Z.eqb].
  pose proof (tsb_hP_range s) as HP.
  assert (HA : forall i, ds_pending s + 3 <= i -> arr_get (tsb_hA s 0) i = arr_get (ds_pending_buf s) i).
  { intros i Hi. unfold tsb_hA. destruct (_ <=? 5); [| destruct (_ <=? 13)]; rewrite !arr_get_set_other' by lia; reflexivity. }
  assert (HAb : forall i, 0 <= i < ds_lit_bufsize s * 4 -> 0 <= arr_get (tsb_hA s 0) i < 256).
  { unfold tsb_hA. destruct (_ <=? 5); [| destruct (_ <=? 13)]; bytes_tac Hbytes. }
  destruct (DC_upd4 c0 s (tsb_lenA (tsb_hA s 0) (tsb_hP s) 0) (tsb_hP s + 1 + 1 + 1 + 1 + 0) 0 0 HDC Hpo
              ltac:(unfold tsb_lenA; rewrite !arr_len_set; apply tsb_hA_len)
              ltac:(unfold tsb_lenA; bytes_tac HAb)
              ltac:(intros i Hi; unfold tsb_lenA; rewrite !arr_get_set_other' by lia; apply HA; lia)
              ltac:(lia) ltac:(lia) ltac:(lia)) as (A1 & A2 & A3).
  split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. unfold upd4; dsred. repeat split; try lia; reflexivity.
Qed.

Lemma clear_hash_eq : forall s,
  clear_hash s = set_head s (arr_fill (arr_set (ds_head s) (ds_hash_size s - 1) NIL) 0 (ds_hash_size s - 1) 0).
Proof. intros s. unfold clear_hash. dsred. reflexivity. Qed.

Lemma DC_clear_hash : forall c0 s, DC c0 s ->
  DC c0 (clear_hash s) /\ KV (clear_hash s) = KV s /\ ds_strm (clear_hash s) = ds_strm s
  /\ (forall h, 0 <= h < ds_hash_size s -> arr_get (ds_head (clear_hash s)) h = 0)
  /\ ds_pending (clear_hash s) = ds_pending s /\ ds_pending_out (clear_hash s) = ds_pending_out s
  /\ ds_lookahead (clear_hash s) = ds_lookahead s /\ ds_bi_valid (clear_hash s) = ds_bi_valid s
  /\ ds_match_available (clear_hash s) = ds_match_available s.
Proof.
  intros c0 s [[D X] V]. pose proof (dwf_sizes s D) as (_ & Sh & _). pose proof (df_hl _ D) as Hhl.
  assert (H0 : forall h, 0 <= h < ds_hash_size s -> arr_get (ds_head (clear_hash s)) h = 0).
  { intros h Hh. rewrite clear_hash_eq. dsred. rewrite arr_get_fill. unfold arr_inb. rewrite arr_len_set, Hhl.
    destruct (Z_lt_le_dec h (ds_hash_size s - 1)).
    - replace ((0 <=? h) && (h <? 0 + Z.max 0 (ds_hash_size s - 1)) && ((0 <=? h) && (h <? ds_hash_size s))) with true
        by (symmetry; rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt; lia). reflexivity.
    - replace ((0 <=? h) && (h <? 0 + Z.max 0 (ds_hash_size s - 1)) && ((0 <=? h) && (h <? ds_hash_size s))) with false
        by (symmetry; apply andb_false_iff; left; apply andb_false_iff; right; apply Z.ltb_ge; lia).
      replace h with (ds_hash_size s - 1) by lia. rewrite arr_get_set_same by (rewrite Hhl; lia). reflexivity. }
  rewrite clear_hash_eq in H0 |- *. unfold set_head in H0. cbn [ds_head] in H0. dsred.
  split; [| repeat split; reflexivity || (intros; apply H0; assumption)].
  split; [split|].
  - destruct D; constructor; dsred; try assumption.
    + rewrite arr_len_fill, arr_len_set. assumption.
    + intros i Hi. rewrite (H0 i Hi). lia.
  - destruct X; constructor; dsred; try assumption.
    intros Hm. apply CHAIN_heads0. dsred. exact H0.
  - apply (SV_strm c0 s); [reflexivity | exact V].
Qed.

Lemma DC_reset0 : forall c0 s, DC c0 s -> ds_lookahead s = 0 -> ds_match_available s = 0 ->
  (forall h, 0 <= h < ds_hash_size s -> arr_get (ds_head s) h = 0) ->
  let s' := set_insert (set_block_start (set_strstart s 0) 0) 0 in
  DC c0 s' /\ KV s' = KV s /\ ds_strm s' = ds_strm s /\ ds_pending s' = ds_pending s /\ ds_pending_out s' = ds_pending_out s
  /\ ds_lookahead s' = 0 /\ ds_bi_valid s' = ds_bi_valid s.
Proof.
  intros c0 s [[D X] V] Hl Hma0 H0 s'. subst s'.
  split; [| dsred; repeat split; try reflexivity; exact Hl].
  split; [split|].
  - destruct D; constructor; dsred; try assumption; try lia.
  - pose proof (dx_nsym _ X) as Xns. pose proof (dx_ma _ X) as Xma. pose proof (dwf_sizes s D) as (Sw & _).

    destruct X as [Xcfg Xinsh Xins Xml Xpl Xma' Xpm Xmatches Xhw Xfast Xnotslow Xslow Xst0 Xwrapneg Xfin Xsn Xnsym Xsyms Xhist Xopt
                   Xstat Xext Xtfc Xtdl Xdepth Xblc Xchain Xpout0 Xbiv];
      constructor; unfold dmode, nsym in *; dsred; try assumption;
      [ first [ solve [ clear - Sw; lia ] | lia ]
      | first [ solve [ clear - Xslow Hl Hma0; unfold MIN_MATCH in *; lia ] | lia ]
      | first [ solve [ clear - Xst0 Hl; lia ] | lia ]
      | first [ solve [ clear - Xns Xma; lia ] | lia ]
      | intros Hm; apply CHAIN_heads0; dsred; exact H0 ].
  - apply (SV_strm c0 s); [reflexivity | exact V].
Qed.

Lemma bdone_facts : forall c0 s flush, DC c0 s -> ds_pending s = 0 -> ds_match_available s = 0 ->
  let h := bdone_st s flush in
  DC c0 h /\ KV h = KV s /\ ds_strm h = ds_strm s /\ 0 <= ds_pending h <= 7 /\ ds_pending_out h = 0
  /\ (flush = Z_PARTIAL_FLUSH -> ds_pending (tr_align s) <= ds_lit_bufsize s * 4)
  /\ (flush <> Z_PARTIAL_FLUSH -> flush <> Z_BLOCK -> ds_pending (tr_stored_block s None 0 0) <= ds_lit_bufsize s * 4).
Proof.
  intros c0 s flush HDC Hp Hma0 h. subst h. pose proof HDC as [[D X] V]. pose proof (dwf_sizes s D) as (_ & _ & Sl & _).
  pose proof (dx_pout0 _ X Hp) as Hpo.
  destruct (tr_align_facts c0 s HDC Hp) as (A1 & A2 & A3 & A4 & A5 & A6).
  destruct (tsb0_facts c0 s HDC Hp) as (B1 & B2 & B3 & B4 & B5 & B6 & B7).
  assert (R1 : flush = Z_PARTIAL_FLUSH -> ds_pending (tr_align s) <= ds_lit_bufsize s * 4) by (intros; lia).
  assert (R2 : flush <> Z_PARTIAL_FLUSH -> flush <> Z_BLOCK -> ds_pending (tr_stored_block s None 0 0) <= ds_lit_bufsize s * 4) by (intros; lia).
  unfold bdone_st.
  destruct (Z.eqb_spec flush Z_PARTIAL_FLUSH) as [Ef|Ef].
  { split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [lia|]. split; [exact A5|]. split; [exact R1 | exact R2]. }
  destruct (negb (flush =? Z_BLOCK)) eqn:Eb.
  2:{ split; [exact HDC|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [exact Hpo|]. split; [exact R1 | exact R2]. }
  set (t := tr_stored_block s None 0 0) in *.
  destruct (flush =? Z_FULL_FLUSH).
  2:{ split; [exact B1|]. split; [exact B2|]. split; [exact B3|]. split; [exact B4|]. split; [exact B5|]. split; [exact R1 | exact R2]. }
  destruct (DC_clear_hash c0 t B1) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9).
  destruct (Z.eqb_spec (ds_lookahead (clear_hash t)) 0) as [El|El].
  - pose proof (KV_fields t (clear_hash t) C2) as (_ & Eh & _).
    pose proof (dx_core2_fields _ _ B6) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ema & _).
    destruct (DC_reset0 c0 (clear_hash t) C1 El ltac:(rewrite C9, Ema; exact Hma0) ltac:(rewrite Eh; exact C4)) as (E1 & E2 & E3 & E4 & E5 & E6 & E7).
    split; [exact E1|]. split; [rewrite E2, C2; exact B2|]. split; [rewrite E3, C3; exact B3|].
    split; [rewrite E4, C5; exact B4|]. split; [rewrite E5, C6; exact B5|]. split; [exact R1 | exact R2].
  - split; [exact C1|]. split; [rewrite C2; exact B2|]. split; [rewrite C3; exact B3|].
    split; [rewrite C5; exact B4|]. split; [rewrite C6; exact B5|]. split; [exact R1 | exact R2].
Qed.
