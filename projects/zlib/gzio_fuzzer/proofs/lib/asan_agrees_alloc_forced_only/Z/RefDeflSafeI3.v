(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefDeflSafeI3.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 1 of its 389 lines of code is new or changed and 1 line of the source is left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/Z/RefDeflSafeI3.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import CompressModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import FlushBlockModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import BuildTreeModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import BitsModel2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import TrSmallModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import Trees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import DeflateOverlay.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefDeflateRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefDeflSafeL1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefDeflSafeZ.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefDeflSafeG.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefDeflFastM.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefDeflFast1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefDeflSafeS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefDeflSafeI1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefDeflSafeI2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RefDeflSafeI3 () := KReplay.lz_vm "#$?TI99OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState=d!s3%_state00I47Corelib4Init5Logic2eq!s@49Datatypes4prod!sF/7Numbers7BinNums1Z00C!u3j6ZIface3arr!syk=RefDeflSafeI28dx_core2C!w5w8set_wrap!t+x:set!x7$us!t-x9ds!t,~e7ds!v:~ds_pending!t-x>!t-,_out!t2x;ds_bi_valid!u;~!u;%buf!t2|lit_bufsizeC56Stdlib6ZArith6BinInt1Z2ltK!#3Y>1!tlx<FINISH_STATE!t0yds_lookaheadI!#4rv12DX00K!#7V@!v]y=ds_good_match!t1xAds_max_lazy!t5~=ds_nice!t1~C!u@&chain_lengt!t7l9!t7&LzCconfiguration_table!#:zxds_level!#?&73and00!~L>!tc}ins_h!#3R?2!sD=8positive!sKI3!#<g{insert!t,|w_siz!wJy?!{N$tch!{Jr!u:1MAX_MATCH!#;`|rev!u9&!#GM8or!#Fgl!tL0B!v`+avail!}y|=!u\'!#5K$!}c;3pow!tNx:!u^'es!tK=ad!#A3k>!tK&Overlay4nsym!vw|high_water!z`|windo!~$q!#?@05dmode!#5_F!#?Fx9MIN!~D&!#9[7no!#HH|strsta!#7%l!#R%%6wrap32!{V=sub!yG|!#3[$!uMp!{^1MIN_LOOKAHEAD!u=|block!u=~!xm$ym_next!wo=mul!#4Gy7sym_okb!t,z9freq_hist!#7|{opt_len!#6[{static_len!#^ew7tree_id!#]_s7arr_ge!w?y!u+%fc!t'~dl!t'x8ds_dep!#DZy;ds_bl_coun!w?l!#;n-L15CHAINK!t&v!#U4$1K!|Wy!s3%!#g3%!#=YxC!#\R0!#K=|9ds_gzhead!#5+{gzindex!u5|method!#63{last_flush!u8|w_bit!#h\|w_mask!t,}ind!#LYy7!#N%%!t'|!{_|<ds_hash!}p}!t0+!yR|!t0+!yU|=!vD+hif!#K[~rategy!t/x?ds_dyn_l!#?-~!t31!#?6y!t3'd!u@~!u@+d!u@~!yn$bl_!u>~!t10!u<~l!#is$od!#]b|d!t1~!#Q1'!t2~!#7q+p!#3H{heap!#NY{!t/+ma!#A\x:!#TH%en!#;3x9!#|a$!#{Sz;ds_self_bl!#9}|!#aL%!t1{;!#g[&!t/~_head!t/|B!#KY1!t6{7!#=G$m!#\1<div!$5~<bool!#vA=3eq!#[gk!#WD%>Z_HUFFMAN_ONLY!t+r5Z_RLE!uF=le!uFl!$7J0=DX!$7J$_same!#gp78eq_ind_rK!$:o:!#R|x;sym!zB$!#[Zm!#V=08dx_pout0!t,y6dx_biv".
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
  ltac2:(KReplay.run1z (kr_t_RefDeflSafeI3 ()) [] "#$UKp%1p%2p%3p'2g0000S10Q10g001US11g001oS12Q!s%Xg002OS13Q13O2S14!s-&5!s-&6!s-$!s'k!s%P6g002mS17O2Q!s'G!t5,!s:73O2O2g004@S18f0O1Q18g005_S19g007=S1:f1g008]S1;f0O1!sU$:<S1<!s4%O1O3Q11Q13g00;YS1=f1O1Q1=f!sA1=9S1>f2O1Q1>f3!sA0>]S1?f3O1Q1?f4!sA+7g00@>S1@f4O1Q1@f5!s\0AbS1Af5O1Q1Af6O1O3g00CFS1BQ1<f6O1g00CbS1CO2!sZ%Q1;f7!s=$D@S1DO3S1EpB1000Q1E!s}+EbS1Ff9O1Q1CO3!sF%g00GDS1G!s=%9Q1:f:Q1;f9O1O2Q1<!s/'0Q1Gf;Q1G!sK&<Q1;f;!sK'!s/$O1f1!t:$6g00H_S1HQ!yl$Q1HQ!y}$!s/$3!tZ%I?S1IfX!u&$JbS1JfXO1O4g00LIS1K!s4+MlS1L!s4+OUS1Mg00Q;S1N!s<$!v:%RYS1Og00S4S1PQ1Cg00SPS1QfY!tp%BQ!s2%g00TnS1Rg00ULS1SQ!s%Og00V1S1TO1O1S1U!s,%VO1S1WO1S1!t\$S1Y!tc$!s$0S1ZO2O2Q1Pg00VVS1[fZ!tZ$X5S1\fZ!tr%OQ!u1'YTS1]f[!s=%PQ!s2%g00[9S1^!sp%!sS,\XS1_f\!sS+!s2$Q!sN%g00^<S1`!xp+^VS1af]!xp&!yR'!s8&RQ!uR$3!t-1`>S1bf^!vf+!s2$g00aa!sX$SQ!v/'c!s6$WO1O2S1d!tu3b>S1ef_!tu+!s2$g00c^S1fg00d;S1gf_O1Q1cO2!vM,eWS1hf`!sR$g:S1if`!sj%!uH&h^S1jfa!u6$g00j:S1k!ta+lO3!tR$!tU&Q1_fb!u?+!s2$g00j_S1m!t?%BQ1]fbO1Q!s7%!|0+l>S1n!vL'j!sH%RQ1UO1S1oO!~<$!vh'c!|l0!sZ,!s>$o!t^&!t[%]fd!xh+!se'd!wO/!sO$!s3%g00lWS1pfe!v~%q!t-'PQ1m!sq1!yG$eO1Q1fQ1F!s0%!sx&!wZ'q!sO'cg00n8S1rg00oNS1sQ!t1%g00okS1t!t=%O1S1u!w~&u!s}$sQ1\!sN%11OS1vO2!t2/!s$%!tp%!s0,!v&,d!z>+!up+!tv&C!ww1g0132S1w!tU%!s:$!s2$!tt&!uF+!xz%14VS1x!so-!y}$e!yi-!tY,BQ1<!sP'!#6B,fO1Q!#6=$y!sP'y!tq,g!xJ8xfg!v#$67S1zQ1lQ1gfg!tk$!x[/gfh!u:+!s2$!vc$A!s0%!{X+!sX,f0O2S1{Q1Bf0Q1gfj!ue%g016TS1|fkf1!uD'i201jpB1120g0183S1}fj!zR'g019TS1~fkO!~S/g01;4S20fl!s=+!{G-m!s;&O1!u8-!y2$nO1Q1wfn!zD$2!uG&2!z&%z!~o'kQ!#5c$O1S22Q1g!sU%Q1a!s/%!|i/1<WS23!uo/g01>6S24!ts%?MS25fpf1O2f0O3S26!}^%26Q!#6S$i211i!us$1i221t!s1$2Q!sz1Q!su'@jS27fq!su,8!su&8!su&!sp%!sk&!sh7BGS29fqO1!sf%:!sf&:!ur$YO1S2;!sn,!sh'!x5'RQ1V!ux%S2<!t&5CeS2=fsO1f1O3S2>!t&&>!tj,000!t$'!wu-r!wu+g01EFS2?fs!wv&sO!~\-S2@Q2@!z~3!t@$!#8^/>ft!{P2PQ1?!s;%R!xM$!#6a&O1S2A!zT$Fb!#>W%uQ1;ft!x_%<!s/%S2BfL!t'$6Q!#>S<Q1Ig01H=S2CQ1;Q!s+$!tB%@fu!uQ$IbS2DfuO1Q1>!s,%=!s,%<!sG&KKS2E!s2&LjS2F!s2&NJS2G!s2&OiS2H!s]%\!s9&QLS2I!s2&RkS2J!s2&TJS2K!sQ%i!s9&UiS2L!s2&WFS2M!sE%Q!s9&XcS2N!s2&ZES2O!s2&[gS2P!s2&]IS2!sV$Q1w!s,%]!s,%b!s,%a!s,%p!s,%t!s,%!u@$Q1_!s,%!tP$Q1!tv$Q1!t?'^lS2R!s9%!uD$Q1K!s@&`MS2S!s2&b2S2T!s2&cWS2U!s2&e<S2V!s2&faS2W!s2&hDS2X!s2&igS2Y!s2&kJS2Z!s2&lmS2[!tA$2=!s9&nQS2!v~'onS2!uZ$g021OS2^!sQ%9!ts%A!s,%x!sG&30S2!u]&~!sN%0!s4%e!s,%[!sN&4PS2`!s9%?!s,%h!s@&5oS2a!s2&7PS2b!s2&93S2c!s2&:TS2d!s2&<5S2e!s2&=]S2ffuO1OrS2gO1Q1@Q!s-$2D!s-%1>!s-&=!s-&!{J$Q2E!sM&F!s-&G!s-&H!sM&\!s6&I!s-&J!s-&K!sF&i!s6&L!s-&M!s>&Q!s6&N!s-&O!s-&P!s-&!sF&1w!s-&]!s-&b!s-&a!s-&p!s-&t!s-&!tv&1_!s-&!tF&1!tf&1!t>'R!s6&!u-&1!t~&2S!s-&T!s-&U!s-&V!s-&W!s-&X!s-&Y!s-&Z!s-&[!s-&!ve&2!v>'!u6&2^!s-&9!tF&A!s-&x!s>&!u-'~!s6&0!s6&e!s-&!t-'`!s6&?!s-&h!s>&!v6&2!vF&2c!s-&d!s-&!sn&2f!s-$OrS2h!v=&hO1O4!v#$!s0&L!s0+M!vV$hO1S2iO1O3e!#5KFQ2B!t$&B!t$+B!t$+B!t$/BO1!s}$fK!#=-,Q!t@&j!#8}%j!#8}%e!sJ1BO1S2k!sJ&k!sJ'fJ!sI$[!sj$!zd$hO1!sb$!s<%B!s<&B!s<$fI!sz-]!tF&l!#>C%l!#K;%e!sJ1!tF$m!sJ&m!sJ'fH!sL-_!sp&n!sL&n!sp6_!sp&o!sJ&o!sp+GQ!#LO&!{T$!sp$p!#:n-2p!#LJ-e!sU1!s{$q!sU0q!sU0fF!tT-b!t-&r!vf&rQ!#LX$e!sJ1!s{$s!sJ&s!sJ'fE!sL-e!sp&t!uF&tQ1fg02?:S2u!{L$!sD$vQ1lO2S2w!#DR'e!sj1!t8$x!sj&xQ1fQ1g!s<&y!sZ,fD!sY$h!xT&i!xT0h!xT&i!xT+C!#DR&2?WS2z!s1%@7S2{Q2i!#GX%CQ!s?$Q2{Q2R!t|&|g02@TO!#J&'!sI-|g02B2O2Q1cQ!sx'CG!su$!yV$lQ1on010!s#$20000!s401!s4?S2}Q!#OQ5Q!#?--uO1Q1@fvO1Q2D!s,$1>!s,%=!s,%<!sB%E!s,%F!s,%G!s,%H!sI%\!s4%I!s,%J!s,%K!sB%i!s4%L!s,%M!s;%Q!s4%N!s,%O!s,%P!s,%!sB%1w!s,%]!s,%b!s,%a!s,%p!s,%t!s,%!ta%1_!s,%!t7%1!tS%1!t0&R!s4%!to%1!th%2S!s,%T!s,%U!s,%V!s,%W!s,%X!s,%Y!s,%Z!s,%[!s,%!v=%2!ur&!tv%2^!s,%9!t7%A!s,%x!s;%!to&~!s4%0!s4%e!s,%!sz&`!s4%?!s,%h!s;%!uk%2!uy%2c!s,%d!s,%!se%2ffv!#71$~O!#=/$~O!#=/$!s6$>!s-&=!s-&<!#>|$E!sM&F!s-&G!s-&H!sM&\!s6&I!s-&J!s-&K!sF&i!s6&L!s-&M!s>&Q!s6&N!s-&O!s-&P!s-&!sF&1w!s-&]!s-&b!s-&a!s-&p!s-&t!s-&!tv&1_!s-&!tF&1!tf&1!t>'R!s6&!u-&1!t~&2S!s-&T!s-&U!s-&V!s-&W!s-&X!s-&Y!s-&Z!s-&[!s-&!ve&2!v>'!u6&2^!s-&9!tF&A!s-&x!s>&!u-'~!s6&0!s6&e!s-&!t-'`!s6&?!s-&h!s>&!v6&2!vF&2c!s-&d!s-&!sn&2f!s-$OrS30O1S3!#Zt%3!#ZZ&!#Zk$Q!sC%2!#Zo/e!#MP'!#6$$33!#3E7!#L=$v!#3D%O2!yh&O2S34O1S35!t@&5!t@2!sC$6!t@1fB!#No+2}Q1oO3S37O!#[~+!tw&8!#N4,e!sY,33!sY&9!sY0!t8$:!sY/fAQ37!u<,3!#Xo-Q38!#\I7!zA$!#6%,!}K$@fwO1Q2D!s,$1>!s,%=!s,%<!sB%E!s,%F!s,%G!s,%H!sI%\!s4%I!s,%J!s,%K!sB%i!s4%L!s,%M!s;%Q!s4%N!s,%O!s,%P!s,%!sB%1w!s,%]!s,%b!s,%a!s,%p!s,%t!s,%!ta%1_!s,%!t7%1!tS%1!t0&R!s4%!to%1!th%2S!s,%T!s,%U!s,%V!s,%W!s,%X!s,%Y!s,%Z!s,%[!s,%!v=%2!ur&!tv%2^!s,%9!t7%A!s,%x!s;%!to&~!s4%0!s4%e!s,%!sz&`!s4%?!s,%h!s;%!uk%2!uy%2c!s,%d!s,%!se%2ffw!|'%;O1Q1@Q!s-$2D!s-%1>!s-&=!s-&!#;C&!sM&F!s-&G!s-&H!sM&\!s6&I!s-&J!s-&K!sF&i!s6&L!s-&M!s>&Q!s6&N!s-&O!s-&P!s-&!sF&1w!s-&]!s-&b!s-&a!s-&p!s-&t!s-&!tv&1_!s-&!tF&1!tf&1!t>'R!s6&!u-&1!t~&2S!s-&T!s-&U!s-&V!s-&W!s-&X!s-&Y!s-&Z!s-&[!s-&!ve&2!v>'!u6&2^!s-&9!tF&A!s-&x!s>&!u-'~!s6&0!s6&e!s-&!t-'`!s6&?!s-&h!s>&!v6&2!vF&2c!s-&d!s-&!sn&2f!s-$OrS3<O1S3=O2S3>!#gg/3!#kt,]Q3<O!#gd%!s1&!#ge03>!sQ'cQ1rQ1sQ3=!w[$<!sJ$1S3?!#Eg$3?!#gS'!so&!#gOGeQ39!#4r,6!#4r/:!#4r;!#7V$w!#4q%!#7V$!s/$S3@O1S3AO2S3B!um16!um0@!um,@!um6B!um4A!um$@!um'C!um&C!um-@!umMf@!#8p,CO3S3D!uo,1FQ30O!#_|$S3E!#:K0w!#95%F!tO&F!|:$!s9$GO!#8R/1x!s>&H!#jB,!t$&!#jC1e!#9s,!tC$I!t\14!t\+J!t\44O1S3K!t\&K!t\$!s9$L!t\5!sm'!tY'4!tY7fm!#ky$!#L/%!#kz-!u3&D!#;},!sP%B!sP54!sP1fl!sB,!t#%DO3Q3E!#>e1;!sr&!sC$J!sb'=!ws'vQ!#le$2wO2!#UI&!uQ$!s\%!sB%y!sB$f!#fs-w!v=%2w!#lx$!tP&!#OM42y!sO&y!sO'B!sO/f;!t=$!#h4+2uQ3H!#PF$3M!w6%|Q3<!#mF+!#mA$e!s]21g!wj&N!sZ+@!sZ4f:Q1}!tx$e!s/$BO1ef9!ui'~!we+!u},~!wO+3ef8!vR'0!sP520!sP/7Q1nQ3DO1S3!yq/sQ3GQ3FO2S3P!yt&P!#n:%22Q3MO2Q38!{'2nQ3IO1S3Q!sn1LQ3KO2S3R!sn&R!sn-NO2Q3:!z@16!#mj7Q25!vz&f0O3S3SO!#DC$S!#mf5e!sh=@!sh,T!sh&T!sh7f5!sj:7!tT0U!sj&U!tTN7!tT0V!sh&V!tT84!sg79!}@$!se%W!se&WQ!#ou-e!s]:4!s]'X!s]&X!s]1f!u#$!#p@3Q2=Q3<!#p<%3Y!sb&Y!#p<5e!sf=@!sf'Z!sf&Z!sf7f2Q3OQ2?Q30!zC&!#pc+3[Q3[!#4++3Q!sN$4!y{&!sN-\Q3\!#4&+!#I?'=!{r,!s9'>!#8:+!#4:1=!|3,!sS-4!sS1f!#qh%!t#%2A!#[0&?!sc%!s7$ONi236dx_bivpB0123i248dx_pout0!s8$4i258dx_chain!s8$5i26!sZ$lc!s6$6i278dx_depth!s8$7i286dx_tdl!s6$8i29!s6$f!sX%9i2:6dx_ext!s6$:i2;7dx_sta!s7%;i2<6dx_op!s6%<i2=7dx_his!s7%=i2>!sX$yms!s7$>i2?7dx_nsym!s7$?i2@5dx_s!u'%@i2A6dx_f!u;&Ai2B:dx_wrapneg!s:$Bi2C6!tU$!uq%Ci2D!t3$low!s7$Di2E:dx_not!s:+Ei2F7dx_fa!ti&Fi2G5dx_h!sF%Gi2H:dx_matche!t{%Hi2I5dx_p!ty%Ii2J5!sI$!s5$Ji2K!sD$!v[%Ki2L!sD$!s5%Li2M6dx_in!sr%Mi2N7!s6%!wC%Ni2O6dx_cf!uL%OfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OMn1!#_K&1M112O12N12M12L12K12J12I12H12G12F12E12D12C12B12A12@12?12>12=12<12;12:129128127126125124123Q1Gf0O1g02Cdf1f;f:!{8${g02EHS3]Q17Q1@f>O1!s0$!#8v$4Q13f0Q1fQ1Af>O1f2O2O!s>&Q1@f?O!#CL$Af?!sC'S3^O3i2P1!w,%PQ3]!sS$!sf$!s0$!t%,!si,f0!t%&!sd%Q1z!sd$Qg02Ef!sV0>!tA+>O1f1O2!$5[$Af=O1f7O6Q1@!s1$8O6!t93=!sa+=!sa'S3_!sF+!#TH/!sR$!t<%2D!tC%>!s,%=!s,%<!sB%E!s,%F!s,%G!s,%H!sI%\!s4%I!s,%J!s,%K!sB%i!s4%L!s,%M!s;%Q!s4%N!s,%O!s,%P!s,%!sB%1w!s,%]!s,%b!s,%a!s,%p!s,%t!s,%!ta%1_!s,%!t7%1!tS%1!t0&R!s4%!to%1!th%2S!s,%T!s,%U!s,%V!s,%W!s,%X!s,%Y!s,%Z!s,%[!s,%!v=%2!ur&!tv%2^!s,%9!t7%!xy&x!s;%!to&~!s4%0!s4%e!s,%!sz&`!s4%?!s,%h!s;%!uk%2!uy%2c!s,%d!s,%!se%2ff>!#NJ$`O!#TH$`O!#TH$!s6$>!s-&=!s-&<!xc$2E!sM&F!s-&G!s-&H!sM&\!s6&I!s-&J!s-&K!sF&i!s6&L!s-&M!s>&Q!s6&N!s-&O!s-&P!s-&!sF&1w!s-&]!s-&b!s-&a!s-&p!s-&t!s-&!tv&1_!s-&!tF&1!tf&1!t>'R!s6&!u-&1!t~&2S!s-&T!s-&U!s-&V!s-&W!s-&X!s-&Y!s-&Z!s-&[!s-&!ve&2!v>'!u6&2^!s-&9!tF&A!s-&x!s>&!u-'~!s6&0!s6&e!s-&!t-'`!s6&?!s-&h!s>&!v6&2!vF&2c!s-&d!s-&!sn&2f!s-$OrS3aO!~f&Q3a!#3J'!#GC'!~p/!#RF$>!~o&O2!y;&O2S3b!sk,b!sk4g02F@S3cf=f1O2Q3cf3!sH%ei2R2HipB012R!s+$1!#5w&=f<O!#5w+f0!#?_0!#4?$!#?^'!#5t$!sa'>!sa0Q1=!sT+!ss&!sa5g02Gaf<f2O2Q1>f;!#60&=!s1$9!#6;'!s7%!tZ2<!tZ0S3deQ!s&$!t\%?!t\+Pf0Q2AO2!tA+I@!tA'?!t6$7O6!#Ad$!t3$2AO2S3eeQ3eef0O7i2S2XtpB212S!s+$2i2T1X!st$Ti2U2Hf!s2$Ui2V2H!#>G$Vi2W4Elb!#=M$Wi2X3Epb!s3$Xi2Y3Eb!#Ba$Yi2Z3Epo!s3$Zi2[2Ep!s2$[i2\1E!s1$\i2]2s'!s2$]i2^1!s{%^o").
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
  intros c0 s A P B V [[D X] Vs] Hpo HlenA HbA HhiA HP HV HB. pose proof (dwf_sizes s D) as (_ & _ & Sl & _).
  split; [| split; reflexivity].
  split; [split|].
  - destruct D; constructor; unfold upd4; dsred; try assumption; try lia.
  - apply (DX_core2_same s); [reflexivity | | | | exact X]; unfold upd4; dsred.
    + intros i Hi. unfold sym_buf_get; dsred. apply HhiA. lia.
    + intros _. exact Hpo.
    + lia.
  - apply (SV_strm c0 s); [reflexivity | exact Vs].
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
