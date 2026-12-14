(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefDeflSlow6.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import FlushBlockModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import TreesTab.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import Trees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefFlushBlk13.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflFastM.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflFast1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflFast3.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflFast6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSlow2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSlow3.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSlow5.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RefDeflSlow6 () := KReplay.lz_vm "#$RFI99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z!sD/4Init9Datatypes4bool!sF?prod00C56Stdlib6ZArith6BinInt1Z3lebC!u\}9MIN_MATCH!t3~<ds_lookahead!t6q9!t6&Lz=insert_string!uD~;ds_strstartK!xEA1!tU~3NIL!yl25Logic2eq00!|#q:!tG&Blk8loop_out00C!us<and!zs~e>ds_prev_length!tV=negb!|h=eq!sC>lt!u8~e@set_match!u:'!vL~set!vM%!t?$!t8~?!t8+!uK~!uK%?ds!v^~!v^1!t9+!~Q$!yI=subK!#8s>2!sD=8positive03!u@~A!u@$x_lazy!x{w6ZIface6wrap32!#:T~ds_w_size!t3~=MIN_LOOKAHEAD!#:U{longes!~l&!y8G1!sKG2!#5k;3orb!#;d~!#;d$ategy!ytx:Z_FILTERED!u=~7TOO_FAR!t1q5Trees=tr_tally_dist!{$~=!#;n&!yr$!#EY;6option!#>sr!{J,;block!#Go&!ugq!#@%,;flush_!t;$!vt~<set!#D/'!t6~C!#>b+available!vZ|C!#L\'low_!#Gq$!#;0;6to_na!zx~e=set!#JQ,!#<a;add!#<a?1K!vO{!#G-+3!t2~!t2'!#Jg~B!#@n'!y}z!#5L$<!#5L'lit!#8hw7arr_get!#?_~ds_window!#3g~cs!wQ%_ou!uC~e7!#=A$mC!#8Ey@!#76,!sC$K!#9V~!#9V&!|9sRefDeflSlow69st_decide!t3~5st_lm!t/}27prev_st!#DQ<f!sC?sndC!#Vv68eq_ind_r!sD86!sD%K!#WX:!w}zFast6@!#I@/_eq!x+~<!y9+!t6~ow6:!x3&!t4~ow68st_sre!#E|r!}q-fill!#6Qw!#JM+NO_FLUSHK!#G#B!#>l~!#>l&2!tTD!#S?q!tT-A!#Ck/body!}'~7st_fill!~P83an!#dL~!#_G%dyn_dtree_fc!t:~!t:+l!t:~!t:&!#KC$ym_nex!#>Z~!#`Y$ending_buf!}Rx7arr_s!#C7~!#gQ$!u={!t84lit_buf!#]/~!#YY&!xqx!w^&5wrap8!t%x6wrap16!#Pi<shiftr!{@~?ds!}c~!}c0=!#hj$_code_a!uJ~!uJ'!#5C~!#5C%6d!uE$!#9/xSlow36sdist2!t0~!t0%!#JG}37!t0$_!#c$~:!~d&e!#H]96eq_sym!|x=modulo!#Y5?3!#Yp<pow!#I|8f_equal2!#3Ew3arr!#KC;trans!xCyFast6:swap_pb_sn!#~6<list01I4!vV&9micromega:ZM!s1';!vk%!tl$!$+I>!sr$0K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula04!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!vt8!sI22!sIE!tbE3Op2!#r--!uq81!vX<8B!uJ&C!z,@CZ!sT$Checker_sou!#T63!$3v21!sxA=!sx0C!y]<4find!~gx4parrC5!#4j'!#4b%6IntDef!#g@$!sE?sub!sE>!#?l&!#3p67!#57%!ul69SatDivModCZ_mod_nonneg!s,&!#6J;2le!sB<>pow_pos!sjEt!$2'74True!$8m=:pow!t&C7div_mo!#9]83no!$%I=mul!sC=div!sC<=mod!un$bou!~{4!#PR,0!shAneg!sh%!sM+5!wp$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#8KA!~x7!#8K:3!#3%C5Psatz06!sOK4!#4F=3Pol!#4DE!sp&!#WP<3nat!sEC1!u|N2!taK5!sOK7!tLN1!#;/E8!#7qH5!#8cD7!#BO=N!v$8!tZ35!tZI3!sqF7!t~E4!sIE5!}U85False00!#6e>!#EY$!#7N>p!#pxs!#CX,39distm1_eq!tR?eq!$/W~;set_!#Nv%K!t5}7!t1$i!#_\~!t3'!u>~!u>-!$8n~8set_Fr!#jys!xf1ym_buf!#^?~ate4Freq".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition sl_lm_cond (s : deflate_state) (hh : Z) : bool :=
  negb (hh =? 0) && (ds_prev_length s <? ds_max_lazy_match s) && (wrap32 (ds_strstart s - hh) <=? ds_w_size s - 262).

Definition sl_filter (s : deflate_state) : bool :=
  (ds_match_length s <=? 5) && ((ds_strategy s =? 1) || ((ds_match_length s =? 3) && (4096 <? wrap32 (ds_strstart s - ds_match_start s)))).

Definition st_lm (s : deflate_state) (hh : Z) : deflate_state :=
  if sl_lm_cond s hh then
    let s1 := set_match_length (fst (longest_match s hh)) (snd (longest_match s hh)) in
    if sl_filter s1 then set_match_length s1 2 else s1
  else s.

Definition dist_cond (s : deflate_state) : bool := (3 <=? ds_prev_length s) && (ds_match_length s <=? ds_prev_length s).

Definition st_sdist (s : deflate_state) : deflate_state * bool :=
  let mi := wrap32 (ds_strstart s + ds_lookahead s - 3) in
  let '(s1, b) := tr_tally_dist s (wrap32 (ds_strstart s - 1 - ds_prev_match s)) (ds_prev_length s - 3) in
  let s2 := set_lookahead s1 (wrap32 (ds_lookahead s1 - (ds_prev_length s1 - 1))) in
  let s3 := set_prev_length s2 (ds_prev_length s2 - 2) in
  let s4 := deflate_slow_insert (Z.to_nat (ds_prev_length s3)) s3 mi in
  let s5 := set_match_available s4 0 in
  let s6 := set_match_length s5 2 in
  (set_strstart s6 (ds_strstart s6 + 1), b).

Definition st_slit (s : deflate_state) : deflate_state * loop_out :=
  let '(s1, b) := tr_tally_lit s (arr_get (ds_window s) (ds_strstart s - 1)) in
  let s2 := if b then flush_block_only s1 0 else s1 in
  let s3 := set_lookahead (set_strstart s2 (ds_strstart s2 + 1)) (ds_lookahead s2 - 1) in
  (s3, if cs_avail_out (ds_strm s3) =? 0 then LRet need_more else LCont).

Definition st_avail (s : deflate_state) : deflate_state * loop_out :=
  (set_lookahead (set_strstart (set_match_available s 1) (ds_strstart s + 1)) (ds_lookahead s - 1), LCont).

Definition st_decide (s4 : deflate_state) : deflate_state * loop_out :=
  if dist_cond s4 then st_bflush (fst (st_sdist s4)) (snd (st_sdist s4))
  else if negb (ds_match_available s4 =? 0) then st_slit s4
  else st_avail s4.

Definition st_srest (s1 : deflate_state) : deflate_state * loop_out :=
  st_decide (st_lm (prev_st (fst (st_hash s1))) (snd (st_hash s1))).

Lemma prev_st_eq : forall s,
  set_match_length (set_prev_match (set_prev_length s (ds_match_length s)) (ds_match_start (set_prev_length s (ds_match_length s)))) (MIN_MATCH - 1)
  = prev_st s.
Proof. intros s. unfold prev_st, MIN_MATCH. dsred. reflexivity. Qed.

Lemma st_decide_eq : forall s4 : deflate_state,
  (if (MIN_MATCH <=? ds_prev_length s4) && (ds_match_length s4 <=? ds_prev_length s4) then
    let max_insert := wrap32 (ds_strstart s4 + ds_lookahead s4 - MIN_MATCH) in
    let '(s0, bflush) := tr_tally_dist s4 (wrap32 (ds_strstart s4 - 1 - ds_prev_match s4)) (ds_prev_length s4 - MIN_MATCH) in
    let s5 := set_lookahead s0 (wrap32 (ds_lookahead s0 - (ds_prev_length s0 - 1))) in
    let s6 := set_prev_length s5 (ds_prev_length s5 - 2) in
    let s7 := deflate_slow_insert (Z.to_nat (ds_prev_length s6)) s6 max_insert in
    let s8 := set_match_available s7 0 in
    let s9 := set_match_length s8 (MIN_MATCH - 1) in
    let s10 := set_strstart s9 (ds_strstart s9 + 1) in
    if bflush then let '(s11, r) := flush_block s10 0 in match r with Some bs => (s11, LRet bs) | None => (s11, LCont) end
    else (s10, LCont)
   else if negb (ds_match_available s4 =? 0) then
    let '(s0, bflush) := tr_tally_lit s4 (arr_get (ds_window s4) (ds_strstart s4 - 1)) in
    let s5 := if bflush then flush_block_only s0 0 else s0 in
    let s6 := set_strstart s5 (ds_strstart s5 + 1) in
    let s7 := set_lookahead s6 (ds_lookahead s6 - 1) in
    if cs_avail_out (ds_strm s7) =? 0 then (s7, LRet need_more) else (s7, LCont)
   else
    let s0 := set_match_available s4 1 in
    let s5 := set_strstart s0 (ds_strstart s0 + 1) in
    let s6 := set_lookahead s5 (ds_lookahead s5 - 1) in (s6, LCont))
  = st_decide s4.
Proof.
  intros s4. unfold st_decide, dist_cond, st_sdist, st_slit, st_avail, st_bflush, MIN_MATCH.
  destruct (_ && _).
  - destruct (tr_tally_dist _ _ _) as [s5 b]. cbn [fst snd]. replace (3 - 1) with 2 by reflexivity.
    destruct b; [| reflexivity]. destruct (flush_block _ 0) as [s11 [bs|]]; reflexivity.
  - destruct (negb _); [| dsred; reflexivity].
    destruct (tr_tally_lit _ _) as [s5 b]. dsred. destruct (cs_avail_out _ =? 0); reflexivity.
Qed.

Lemma deflate_slow_body_eq : forall s flush,
  deflate_slow_body s flush = match snd (st_fill s flush) with
                              | Some o => (fst (st_fill s flush), o)
                              | None => st_srest (fst (st_fill s flush))
                              end.
Proof.
  ltac2:(KReplay.run1z (kr_t_RefDeflSlow6 ()) [] "#%+Yp%1p%2p%3p%4p'2g0000S10g001[S11Q!s1$29S12g002YS13Q10Q11O2S14g0039S15g003VS16g005;S17f0O1O2g006cS18f0g008IS19!s>+:0S1:!so%!sD$:PS1;O4n010!s#$2!tU%<Q14Q!t@'g00;oS1=!s7%g00<IS1>O2S1?!sJ+Q1?f0Q12Q1?g00=mS1@Q15Q!th$>KS1A!sB$0Q1@Q1@g00@5S1Bg00@SS1Cf0Q1;O2O1g00A0S1DQ1Ag00AMS1Eg00C9S1Fg00DcS1Gf1g00FNS1Hf1O!v'$Ig00H9S1JQ1I!u\&IcS1K!tK%J@S1Lg00J^S1M!sW%NO2S1O!t<$KCS1PQ1OO1O2O2Q!vo$M0S1QQ1KQ19!s@$f0O2O1Q1Kg00NLS1RQ!sc&P1S1SO2!s`%!u~+0g00QZS1TQ1Of0O2!uo-5Q1HQ1Ef!sy$S1UO1S1VQ!tm$S@S1Wg00SeS1XQ!tx$1O1S1YO2S1Zg00TJS1[Q1Cg00TgS1\Q!se%]g00VNS1^O2!t1$CQ1VQ16O2Q1Dg00WnS1_Q!uE,UO1Q1J!s-$O2O1S1`!u6%O2Q1EQ1UQ1NO2Q1U!x~3ai201xi211si222mln20011!sD$121!s%$2Q1O!s^-100S1bO1S1c!vx$!ur$bO1Q1cO2O2S1d!vS'!yK&YQS1eQ1b!t}'!u$%!sX$LQ!x&'fg00[3S1g!s@$!w_&Q1c!uj$O3S1h!sv%f0!zl+\\S1ig00]>S1jO1!t;%^dS1kg00`IS1lQ!y}$b1S1mg00c`S1ng00eMS1oQ1AQ1Gg00emS1pf1!tk'7f1!tI&A!s0%!tq'O2!tw%q!sC%Q1q!sD&!xD'S1r!uv%s!s4%tQ1s!s|%g00gVS1u!un$!|<,Q1BQ1Cf2!|2&S1vQ!|0$!wx$FQ1Gf3Q1Hf3!tF%w!xN$wO1O2!x;$S1xO1Q1PQ1x!{K+!y#-xO1f2!ve+R!s7$Q!{<7Q1TQ1xf!s<$a!xl9x!xl3yO1Q17Q1y!t\%6!v:$3g00h3S1z!to+{Q!uj&{!vg1S1|Q1zO2S1}Q1iQ1j!xF&!#4n$>f2g00hQS1~f0O1O4!s?,1g00j5S20O4i231ri242bsn10112300021012400S21i253s11!uG00125123!sv+Q1|Q20O4S22i266bflushn01126!ub&1i272s0!v537126!zM%!x2%g00kYS23!{<&z!x=$24!{n2mGS25Q1bg00nhS26Q11g010ES27!s_&fO3O2S28!t&'Cg011jS29g013RS2:Q1pQ1l!y[%f0g0155f!t?%f1!u/-000S2;!wD&2;!wD22<!{P%Q2<!s@3=O1!u7&!vC,2=Q1~g016^S2>!wV0Q2=!v^$!y501S2?!vN9!w<+!u:%m!~q$!~`+2@!t~'@!td3A!t~'A!s@1!x'&B!tN1!t\3Ci282s2i299hash_head!to381!w&$8DS2Dg019iS2Eg01;JS2Fg01<mS2G!|@%f0O3S2HO1g01=JS2I!s=/J!{o%f0!s;%g01=gS2KQ10Q2F!#3U$0Q1=!xJ$!xP%!#<;%Q!#<60!~x&1!~x&!~u%f0!~N$!#>0$S2L!~P1f0O1f!#8J$2M!~R%!sW%SO2S2N!~T6f0f1!~S<f0!~R22OO1S2P!#8@'2OO1Q2P!s~/!uH%eQ2O!#88/!sP$!xV-QQ1g!s;$!#4L&2P!#83%!#800!~y%O1!s|$k!yI$E!yL$nQ!#6Z,Q!#6U:3!#6U&2R!v^&!t=$Pf2!#6,4f2O1f3!#6++!sQ%!#6'8f2f!}[$S!vX;2!vX3TO1!z|$T!#6+/Q!#6#+2U!{a'U!{a3V!sM%2!#4wA2V!}?'!#4j,!#4dBQ23!wc&z!uq%!x5-25Q2OQ26Q11Q27!x\&QO3O2Q!~=L2O!xe/W!uZ'W!uZ3X!~='X!~=6!~:AYQ2DQ2EQ2F!x1$!yi$O3i2:1dpB012:Q10g01>E!}%92E!{k%S2ZO1S2[!{D,ZO1Q2[!xm%!y}-!sN%\!t|$Z!x=-!y4$!{l2Ef1f!uV$]!{u1]!u\/!{r$]!{r,1A!sG&!{w&q!sz$Gf0!sC%!~1%r!tf%0!{q$o!s=&O1f0f4O!tS%mf0!yv&0Q1Ef0!y~&^!s6$lf0!uE%!st%!wQ/_!u9+f6!}<7!s}'!zNBf0!#7A%`!#:30i2;3s10pB212;i2<2s9!s2$<i2=2s8!s2$=i2>2s7!s2$>i2?2s6!s2$?i2@2s5!s2$@S2a!zC7i2A:max_insert!sQ$A!{X4Z!{X=Z!{X-!sM$KQ2\!v@-!{e$;Q10Q!vH&p!w_&7!vi5b!x|-CQ29Q2:!wm%!#<M0f0Q1~Q!#<G%!vN$!{G'00!vG%>!uu%!uo'c!}49mQ2Z!ym/!tq'!tV%2`!sk1d!s/$7!#4X0!|k3e!u2$!#:LF!#F7%!#;$$P!#N~%2f!#6c11!#Ei&S2g!#6f%!sW$!#6f9!|L&h!#6f:1!#6f2iO1S2j!}z,iO1Q2j!#:@7i!}I1i!x'/S2k!}L$i!#:@,j!#:@v4!#=u03!v[%!#Ie$2l!v[23O1f4!v[%m!v[&3!v[>3f4O2S2n!v[;3!v[3oO!#:C$o!#:C;p!#5Z&p!{Q3q!#:CIq!#:CZi!}i=i!}i-!x_$k!#:CQi!xh/r!uZ'r!uZ3s!#:C&sO!#:CPf0O3i2B1ppB012BQ2K!wl$!#PG$W!s%$X!s%1M!#Uz$O1O1S2t!s1,u!s_$!}F5L!sk$!s\$S2v!#Dy82!v^'2fO2S2wQ15Q!}</f0!y^62h!sp-ZQ1[Q1CQ1]!#3m-!#W@&2vO2!{-$L!uE4!s%$!u>,!uF,xQ!#WL+S2y!#WO&KQ2v!wZ/!z@$!#W_22{!~rI|O1S2}!~r,|O1Q2}!~r8|!~r1|!~r1~!~r$|!~r-}!uk$!~ru!wn&lO2S30!wn$!~O-f2!wn7nQ!v-:!~E331!~E%31!x,$!u7$!~E+2zO2S32!tj&32!{i233!~EI33!~E[|!~E=|!~E-!x2$~!~ER|!x;-34!uZ'4!uZ35!~E&35!~ER!}I0!}<2!|}5Q2u!x6'!#a{2Q!#Px&Q2hO3Q!#Po&!s4$O2S36O1S37Q1YO2!}H'\Q36!t}/!}M&37!}M+2x!#[a+!sR%J!s-$O!#L{%!tY%EQ36Q1rO2Q36!|~1!|g438O1S39!|g+38O1Q39!|g738!|g0!sP$!wR-:Q1g!s;$!|g'39!|gn!|P5!wAIn!wA0n!wA%;O1S3<!wA3;!wA7<!wA9;!wA&;!wA6;!wA&;!wA2!}z4=!}z&=!}z<>!{F'>!{F3?!}zJ?!}zZ!xL%!}z838!}z,!yE%:!}zQ38!yN/!#[u&3!#[u23!#[u&3A!}zRO3i2C1zpB012C!#7=/!uJ+!#Ym&!#YZ/!yh02!#=95!~n-!{5,!#7a$S!#7a:!#VE23BO1S3C!}$,BO1Q3C!}$8B!}$1B!}$1D!}$$B!}$-C!}$jf!#E^34f5O2S3E!u\;4!u\3F!{C&F!{C<G!xg'G!xg3H!{CJH!{C[B!{C=B!{C-!w`$D!{CRB!wi/I!uZ'I!uZ3J!{C'JO!#:?hf0!#5_?S!#5_/S!#5_$KO1S3L!#5_2KO!#5_5L!#5_8!sR$J!s-$!#5_3K!#5_%K!#5_1!{x4MO1S3N!{x,MO1Q3N!{x8M!{x1M!{x1O!{x$M!{x-N!{xn!v|=3E!v|/3E!v|%PO1S3Q!v|3P!v|7Q!v|9P!v|&P!v|6P!v|&P!v|2!}@4R!}@&R!}@<S!zd'S!zd3T!}@JT!}@[M!}@=M!}@-!y$$O!}@RM!y1/!#eq&3!#eq23V!}@'V!}@RO3f!#Mr$!$&h+!#9&<!#6M+f0!#6C9S3WO1S3X!{o,WO1Q3X!{o8W!{o1!#ec/S3Y!{o$W!{o-X!{of!u:-2!u:<Z!z,&Z!z,<[!wQ'[!wQ3\!z,J\!z,[W!z,=W!z,-!w>$Y!z,RW!wG/]!uZ']!uZ3^!z,'^O!#8Gh!#4A0HQ2JO2S3_O1S3`!#4'2_O!#4'5`!#4'8!sR$J!s-$!#4'3_!#4'%_!#4'0S3aO1S3b!{$,aO1Q3b!{$8a!{$1a!{$1c!{$$a!{$-b!#TVn!#7i2f2!#7h,f2!#7g$dO1S3e!vb3d!vb7e!vb9d!vb&d!vb6d!vb&d!vb3f!|P&f!|P<g!yt'g!yt3h!|PJh!|P[a!|P=a!|P-!xf$c!|PRa!xo/i!uZ'i!uZ3j!|P'jO!#7WU!xP$g01>aS3k!#7S9!y=$!#]`+rO!#]P53lO1S3m!{Q,lO1Q3m!{Q8l!{Q1l!{Q1n!{Q$l!{Q-m!{Qvf3f!v\$oO1S3p!{;3o!{;7p!{;9o!{;&o!{;1S3q!{>$o!{>&o!vO3r!{>&r!{><s!xb'!#es1S3t!{>Jt!{>[l!{>=l!{>-!xS$n!{>Rl!x\/u!uZ'u!uZ3v!{>'v!{>S!#Qb<2{O1S3w!zd+2{O1Q3w!zd72{!zd02!$7S/S3xQ1g!s;$!zd+w!zdk!yO+2z!yO8!$9]%3y!yO<z!vs'z!vs3{!yOJ{!#csZ{!yO<2{!#cs,!w>$x!#csQ{!wG/|!uZ'|!uZ3}!yO'}O!#?9v!#LT&!to&1f1f0O4S3~O3S40!#Lf,!s7$1O2S42O1S43!#3k142O!#3k443!#3k7!sR%J!s-$!#<$242!#3h$42!y?244O1S45!{S+44O1Q45!{S744!{S04!#gg/S46Q1g!s;$!{S'45!#?d~!vy,3f2O4S47!#P^-47O3O2S48O1S49!vs38!vs79!vs98!vs&8!vs68!vs&8!vs3:!}4%4:!}4;4!$?H&4!$?H24<!}4I4<!}4Z!w~%!}4844!}4,!xw%6!}4Q44!y$/=!uZ'=!uZ3>!}4&4>!}4RO3epB0122i2D2s4!s2$D!$PJ$!tq&B01!tq%:12CpB212BQ!#@C9!$'3$!yq%!$&m$!s9&!{b4!$LR+K!$'T%!u^/?Q1g!s_&1S4@!sK$!$+?$!{fc!$$v$7!$%O$!y^8A!w&'!#fo1S4B!y^JB!y^Yf1!y];f1!y\+!sK$4?!y[Pf!vz0C!uV'C!uV3D!yZ'D!yZC!$1T1O2i2E1b!uh$E01!s;%!y@$EQ1Sg01?;O6!#>\%2YQ2eO3eQ2DQ2ZO1g01@g!$:^$6i2F2s3!zA$F!$Ez%O1Q1Og01BO!s4$!sl+C!$<Z+!$#W&1O3e!sE5Q40O1Q4!#3q$3ei2G2hh!t1$G!s+$8!{R=i2H1y!u=$H!#@i&3!#6%&?Q1<Q1!#5s$Ff0Q1J!$G1$Q10Q!$:x%!#6g'@Q2RQ!$GI7!$Cl$!$G7:3O2Q1U!sr1!|h$0O1!#7#0!s8%!$Z<,!sJ&!$Z@$Q!$Z;,!s>%!t{&O!#6{+2^!$H3/!$8=&!{Q4!$H]6!~6-!tp%6!$>D&2!u#/!s9&O!$@S/!sA%!$b0%!$@N;f1Q!~d0!$5V%!$<f8!$<X7!t6%!|k80!|k,!sK$K!$?s4!||$!$;2:f0!#;A-0Q!$:nF!sH$D!s+$F!s+/!t13!$Oq%D5S4E!vB$3S4Fei2I2s1!z}$!z@$4FpB1!s2$DQ17!$JN'!uY$2!zy1iQ1>O1!#7c&!s:/O2S4G!#l-$4G!x8$DQ17g01EYS4Hf4O1O1S4I!t$&Cf3g01G=S4J!xA%:!t,/!sV%g01H]S4KQ1>!$?='2S4LO4S4M!t6'CQ4I!w_$S4N!sl8Q!sg$g01I?O2S4O!$UI+!t;3JcS4P!uB%4!{21!s41!sf1f4Q!s\+S4Q!w|1S4R!sN%!$[[2f0O4!~m12Q14!{d'7!#;O&8f1!#:}%!vB,1!$SQ$!tq2!zn'!$c6/Q!$bG2!#;1/}Q!}V83Q22!#9s@1!#9s+!$[^0Q28!#9L5!sU$!$X#A4S!s\69i2J5earlyi2K1o!$^Y$J0!$^Y%K01S4T!s]6J!w9+!#EU&!xX'RO!$=X-G!{802Q4Gf1!z}2Q4Hf5!zx%U!zx+4Q!zs;5O1Q!z^%V!z^-U!#>6$!sT9OO4S4W!sC:!yn,X!#FO2Y!zR@5Q!{07100O3!z8$4E!uu24RO3O1!w$%!sS$11!w$$!#\\$!v+-3O!$Fe&!$<x$!v%'!#31A!~y$4VQ!u-3S4ZQ!x3RZ!x3F!vl36!w_&!w\,!uD%6O!$L22!sZ2!we$[!sC:!we,\!#36>!w:<Z!w:>!#GH%!uz:M!uz=4V!t><M!t>3!|T$0O2Q4N!x0J[Q!ub3S4]!x0S]!x0V7!wT&!s@:!#7^8!v$<]!v$:!w@EW!w@>[!t><W!w@;f3!#3i'!#DR6!#8c,4UO2Q18!~z'19!s_+!#8i,!sD+!#8n4!#6`8!u^<X!u^>\!u^<X!vv;e!#IS6!s:7f1!#My$!v&@!#N?'18f3!#NT%!#;g-3!uwe!#6N03!~K/^!v9>Q!v9<^!v9P!uw%g01KEf2!$iQ$!tv8g01M0S4_!sK%S4`!tj>_!#j\$!tp<`!tp<i2L4REST!tj$Li2M5flus!#Lu$M!s+$1o").
Qed.

Lemma swap_pl_pm : forall s a b, set_prev_match (set_prev_length s a) b = set_prev_length (set_prev_match s b) a.
Proof. intros s a b. destruct s; reflexivity. Qed.
Lemma swap_str_ml : forall s a b, set_strstart (set_match_length s a) b = set_match_length (set_strstart s b) a.
Proof. intros s a b. destruct s; reflexivity. Qed.
Lemma swap_ma_str : forall s a b, set_strstart (set_match_available s a) b = set_match_available (set_strstart s b) a.
Proof. intros s a b. destruct s; reflexivity. Qed.
Lemma swap_ma_lk : forall s a b, set_lookahead (set_match_available s a) b = set_match_available (set_lookahead s b) a.
Proof. intros s a b. destruct s; reflexivity. Qed.

Lemma ins_str_same : forall X str, RefDeflSlow2.ins_str X str = RefDeflFast2.ins_str X str.
Proof. reflexivity. Qed.

Lemma hash_hi_eq : forall s1, 3 <= ds_lookahead s1 ->
  prev_st (fst (st_hash s1)) = hash_st s1 /\ snd (st_hash s1) = hash_hh s1.
Proof.
  intros s1 H. rewrite (st_hash_hi s1 H). cbn [fst snd]. split; [| reflexivity].
  unfold prev_st, hash_st. rewrite <- ins_str_same. rewrite swap_pl_pm. unfold RefDeflSlow2.ins_str. dsred. reflexivity.
Qed.

Lemma hash_lo_eq : forall s1, ds_lookahead s1 < 3 -> prev_st (fst (st_hash s1)) = prev_st s1 /\ snd (st_hash s1) = 0.
Proof. intros s1 H. rewrite (st_hash_lo s1 H). split; reflexivity. Qed.

Lemma st_lm_false : forall s hh, sl_lm_cond s hh = false -> st_lm s hh = s.
Proof. intros s hh H. unfold st_lm. rewrite H. reflexivity. Qed.

Lemma st_lm_true : forall s hh, sl_lm_cond s hh = true ->
  st_lm s hh = (let s1 := set_match_length (fst (longest_match s hh)) (snd (longest_match s hh)) in
                if sl_filter s1 then set_match_length s1 2 else s1).
Proof. intros s hh H. unfold st_lm. rewrite H. reflexivity. Qed.

Lemma sl_filter_eq : forall X ms ml,
  sl_filter (set_match_length (set_match_start X ms) ml)
  = ((ml <=? 5) && ((ds_strategy X =? 1) || ((ml =? 3) && (4096 <? wrap32 (ds_strstart X - ms)))))%bool.
Proof. intros. unfold sl_filter. dsred. reflexivity. Qed.

Lemma sdist_tally_eq : forall X,
  fst (tr_tally_dist X (wrap32 (ds_strstart X - 1 - ds_prev_match X)) (ds_prev_length X - 3)) = sdist2 (sdist1 X) (d_code (sdist_D X))
  /\ snd (tr_tally_dist X (wrap32 (ds_strstart X - 1 - ds_prev_match X)) (ds_prev_length X - 3)) = Z.eqb (ds_sym_next X + 3) (ds_sym_end X).
Proof.
  ltac2:(KReplay.run1z (kr_t_RefDeflSlow6 ()) [] "#%6pp%1p%2p%3p%4p%5p%6p'2g0000S10g01NSg00;oS11Q!s6%nS12g01PZS13g01RFS14g01SnS15Q14Q!s+'f0g01UYS16g001[S17g01W6S18f0O1g00gVS19g01X`S1:!s:%1ZJS1;f0O1O2S1<g01\1S1=g01]LS1>g00M0S1?g00IcS1@Q1@g008IS1A!sz&J@S1Bg00J^S1CO1O2g00[3S1D!sz'EO1S1FO1S1GO1O4S1HO2S1IQ19Q1;Q1IO1Q1BQ!sb%O2S1JQ16Q17Q18Q1JO1!sN$:!s1&;!s-$O2Q!tp$^hS1KQ1GQ!tO$SeS1LQ!s%&CO1O1S1MO1S1NO1S1OO2S1PO1S1QO4O2S1R!tO'R!tO3S!tO-S!tO,S!tO&S!tO&!s%$@g00>KS1Tf0!sm$g00S@S1U!tP+VO2S1WO1S1XO1S1Y!tK%Z!tK'Z!tK3[!tK%g01_HS1\Q1[O1S1]!sV$9g00nhS1^!sG%a3S1_Q1XO3S1`!sl$L!s%1!uo$aO1!tX%bO1S1cO1S1dO2!tC,S1eQ1>!t-$^!ul$]Q1eO3!td-1!u&%f!th+b\S1gQ1fO1S1hg01dGS1i!sk$@!wT%!s`+S1jO1S1k!t01hQ1k!t07lg01eig01gK!vm%ig01hm!y_$!tx$mO3S1nQ11g0029S1og00@SS1p!vj$l!{6$jPS1q!s3$O2Q1p!w/%!su%!wR$rQ1q!zY'sO3S1tg01l6Q10Q12Q13Q!|b1Q14f0!sk/!vV,uO2Q!{3%v!sG2!z?,wO2S1xO2S1y!yl'H!sS$<!sp/zQ1QO4S1{O2S1|Q1rO2!sT'{!sT'!sp$}Q1YO4S1~O2S20!sJ'\!tG%9Q!xu&UQ1b!tM$21O2S22!wD1!sT%22!wH/S23O1S24O4S25O2S26!t&'g!wP,lRS27!so$@Q!~]%Q!~D'g01m2S28!uq-29!s=%PQ1w!t7$aO1S2:O2S2;!y1$2<!tf1!t8%2<!tf1=O1S2>O4S2?O2!wh'!we0Q1IQ1uO2S2@!w%1:!tq%!wm$QO4S2AO2S2B!sB$u!t2/CO2S2D!sc&2A!sc-2CO2!w9%2EO2S2FQ19Q2C!sc/GO2S2H!wQ2e!w97!|e1S2IO1S2JO4S2KO2S2L!w92k!v=7!|G5S2M!w/%mS2N!#9#$nKS2O!{7&26Q2LQ2?Q2MQ!sF$Q!sA&3Q20Q2HQ25Q2Kg01odS2P!sF$0!vy'|Q!z#%Q!zP%2Hg020BS2R!sA$rQ1~O3!s{&17!s+$4Q2QQ2FQ1rQ2G!t>1!sv$2DQ1~Q2EQ!t9%1|!t9'vQ!{c$2SQ1xO2Q2DQ2R!s<$xQ1{!t46SQ2BQ1xQ2C!t44vQ2@Q1{Q2A!t4'!s8$2@Q2Rf0!xi$HO3g01>aS2T!sb$@O2O6Q2T!t/$QO2Q11!s1%Q1QO3!s1$7g021hS2Ug022HS2VO1g0234S2WQ!s3'TS2X!sP%42S2YQ17f2O2f1g024PS2ZQ17!wx%[g024nS2\!s8$g025LS2]g0260S2^!s;'6[S2_g027:S2`Q2`g027ZS2ag028:S2b!t9%8eS2c!zw$c!s7%9HS2d!u&$!{>$eQ!s4&L!z7+fO3S2gg029kS2h!sC$!zT,iO3g02:NS2j!sy%Q2e!s/'fQ2iO3S2kO3O4g02;5S2lO7g02;UQ!u/&Q2aO2S2mg02<7f0f2!vv$og02<iS2n!v{&og02=If0f2O2Q2nO3dg02>5!u8$0h3S2of1O3O4S2pi204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123i244__x2!s4$4S2q!x;%!xO'9Q19f0f!uo$r!u|,!s<$Q19f!#8>-2sO2O3pB112!s+%4S2tf0Q1;f2O1Q1:f2!sN%ui257__arith!tb$5!t=/Q1:f1O1Q1;f!#:t$2v!tG0!sF+9!sI&!tQ/wO2O3Q2Tg02>TS2x!w8%!#@=&!tV%9!tY&!tg&O2S2yQ1=Q1>Q1?Q1@!#7e%2!t$/Q1D!sR'z!#7d${!zh%|!wv%!t8'2|Q2|!tP$p-1Q17O2S2}Q11!s4%Q17O3S2~Q2~!s[/!tm+5!tm+!s0$;f5!tA$30!tm65!tm35!#5G%1S31!tj$32Q32O3!vz36!t%%6!t%%3!vz46!vz+6!vz034O!st-=Q1K!ta37!ta37!s_%5!td%6Q1OO2O1S37Q37O3Q2P!uy3!v#'8!~>$?nS38Q1:f8!u%%8!su%9!v++g02@MS3:Q3:Q1A!sM%!tN/!sW&;!tN%<!v4%=Q38Q39!uP/>Q1=g02@lS3?Q3<!tv+@O4S3A!te&!s_%!t\&38!t_&!sm/BO2S3CQ!s]%DQ3Dg02ANS3E!~z$!u`%i261v!|+$6S3F!uv+3Ff!xS$3?!vs&!uK+9!uK39!xV,G!tx+HO1i271f!}}$7!u$->O3S3I!s7-CO3S3JQ2PQ3FQ3I!s%$JQ!tr%3Fi281i!tm$8S3K!sI$Kf0!vP$!ur$!t\$;!tR%S3L!ut/MO1!tL2O2S3NQ3NQ2TQ3KQ3NO2O6!t9+Q3NQ3>Q3Cf1O6O6!s@+!v1+JQ3@Q3@!#9m%3@O2O6O6i292H!#4]$9i2:2H!tD%:i2;2H0!s2$;i2<1H!s1$<f0O1pB2!s0DO:!tJ$UQ2VO1Q!#:R%Q!#:B$!uU$OQ!#:+%Q2]!#7q+_Q2`!s%$aQ2bQ!#9[&Q2eQ!#9-%wO2S3PO3Q!#8|+!sH+iO3!#8~$3QO4Q2lO7Q2mQ2!#7]$0!#7c$!#7Z$!#7R$Q!#7>,f0!t&$!#7H&!y9/!wY,R!#75&!#7+$!#LV$3S!#6r$O:!#=i+Y!#=i+YQ1Y!#=i&!v-5[!u|PgQ!uq2!#;o'k!uo$O3!unH!#::$!ta&!#4|'2r!ux'!#KF$2s!uq,!#:#2Q2u!#9_22v!v_,!#9G'2w!v]/T!#9C%Q!#5G'2{!}$+U!vQ+3UQ3UO3Q2qQ!#;6&4O1Q1:f4O1O2!#;$83!|W%3!wy1!sC/9!sF&!uL1Q2T!#9-44!sV&!t@$!tN&O2!#9'54!#3S24!#3S&!#5r$V!#:l03VQ3VO3Q2}Q!#:S<7!tK+!s0$;!#8D$Q1=Q36!s|%WQ3W!#9~4!#7{-!ux48!ux+8!ux4!#9x=!#6'<!w~+XQ3X!#9r?:!#8,%:!s0$1;f:!x|%Y!vn,!#7C':!t>3:!t>'S3Z!us%[Q38Q3Y!yn/\!#88%3Z!td+]O4!#65&[!tL-!#9]$!t40O2S3^Q3]O4S3_Q3_Q3EQ!#9?G;!tz3;!v:2!#7f2[Q3\O3S3`!s7-^O3S3a!#94&`!s%$a!tQ$!#8{5!t@$;!t6%!u7-!t53O2S3bQ3b!#8u&b!#8u1bQ3\Q3^!#8u:aQ3]Q3]!#8u&]!#8u$!#8o$!#8i$!#8c$!#8^P!{Q52|Q19Q2y!vc-3U!w}+!sD%!#E/&!zx$!#Do/S3c!sW&!|^@3!{g$3!#7v/!{O$3!{$,d!yB,!|='!#Dg&;!#DE0O2Q3d!t@$!}2+33!#5M-!#Cr%34!|q<=!|h$T!~:%V!tO%eO1S3fQ3f!|V73A!#B>&wO2S3g!sl&3:Q1T!~'%!sl&hO1S3i!uB,D!#B=03B!{Z1jQ3iO4S3kQ3k!{Z:!t5+9!t5-l!{?5AQ3gO3S3m!tI-jO3S3n!{?'!s@/gO3Q3n!{J6L!uY$!t'4O2S3o!sf+O2S3p!s}$KQ3o!s%$pQ3E!u2,Ki2=1apB112=S3q!sN$qf!#]Q'!s+%8!uI$3L!uY$GO1O4Q3MQ3HO4!tM1!wL'O1!|[$q!s4'!|`'!tD,!sN+3AQ3Df2!|j03F!tt$gQ3j!}+;nQ3iQ3i!}+'i!}+i!#Bd8!#BZZVO2O3S3r!#?g+3Q!#BO%s!#BOWVO2S3t!|@$R!~9/u!#?T&Q!#B;6!sN,v!st'!s9%!sA+3S3w!uon21!#>h$!#EH4!v6%d!sE%i!#B]I!u|22!#=<&!v1$!#jI/!#EE-!#_{$_!#3H+2!}K+O3S3x!xa&5S3y!#>X,!s\41!s\0z!tL$S3!#fs$9Q3z!tP2S3|O3S3}Q2TQ2OQ1\!#Td%3!#6j$!s8'!s?'3S40!#740!sH$5!sH%5!sH%1!tn?6!tn/42!v<-Q42!v=4S43Q2P!sj$!#d#&7!#=}%!t$-!#4s$7!t$04!up%45O3S46Q46!sh438Q44!v,347O3!}q&17!#O>$!s2%!s5+!#4{$!tM+3hO3S48!t<&9!#3e+!t<-O2S4:Q4:!{G'!t#'4:!#=P,17Q4:Q45Q47f0!~z+!~tN!w<'!tG'1O1Q3{O3S4;!s;2|O3S4<!#:U+!sC'!#<y%3x!{x'!s@3!sC%!wk3O3Q3w!wm&!v9,\f4!wp;4!wp0=!t<&S4>!#>i-!so538Q4=!y96?!x-/@Q4@!vp+i2>1y!w3$>Q!x40>!#Oh,!wx&S4A!t0$>O1S4B!s1$?O1S4C!z?'!s`&Q4B!s%$C!w~,!sA'i2?1x!s1$?S4D!s[1D!~B,!|>%!v885!v8-!v5&!yh+!ux%2TQ4DQ38O2S4E!yS/!t9+!u;$Q4?!#:$117Q4C!#6H2Q3v!z%+!y{>!y?&23Q2I!#AS-4;!wx-19Q4!#t3,O!}p+>!x;02!ur;!#5F/4F!zB+!xJ,GO1S4HQ4H!sz:38Q4F!y74!sh/IO1!y3-@1z!vR$@!va1@!~A0\f3!u$;3!wt5!tG-!~h+>Q1>!~Y1@Q1>O2S4J!x/0>Q4GQ4I!~\-!wI64Q2JO3Q3yQ3}Q3~Q!#76-41Q4!wd+!#s507!}w&!u:'3eO3S4K!u+6!s`;9Q4K!vz>!uz%!#P33\f8O1Q49!wx3!s<%!sg1S4L!#F\'!sI&!xC&8!#7M3MQ!sS54M!t48M!t43NO4!#G77!sb19!xd23l!xS&S4O!uo2!#FP0!uT-S4P!tq3O3S4Q!#G]%4P!s%$Q!#GR14O!sx8O2S4RQ4R!#O]%4R!#O]04RQ49Q4M!#EW94QQ4LQ4N!yt-!#EN_g01=g!t/$!#>#$EQ28!~h'2;O2S4S!u1$!#>a$!u=%g!#@+$iQ!#~4-!s9$D!#ny$Q29!se+TO1S4U!zL1!sg%4UO3S4V!x}/WO1!x|,!t5'f0!{43!s@/!x224O!#^u$@Q3vQ3wg02AkS4X!tv'!ty,!#5F+!u'+!uo'S4Y!u3$g02B\S4ZQ2oQ4YO2Q!s1%!uN%[!s4'7!t&03!t&33!t&1!sd$O2pB1000!s+%g02C8Q1wQ2:!tB$C`S4\Q2o!#Qg$!t4&:O2Q!s<%!tM%]!sh/!sK&1wO2S4^g02D<S4_g02DX!s~%f1!v5$000i2A2Ha!vA$AQ4^Q4_Q4[!sr+!s;$!vK+!#^v%!#^l%!xC$S4`!tO$!t@&4`O2Q!v%6A!#DN$D!#p|$!s`&a!u1&b!uu4E<S4c!sb,5!sb%5!ya1g02E]!#6=&;Q2oO3S4dO1S4e!s<&4aQ19g02F6S4fQ2;g02FSS4gQ!tI&O2Q4b!#H|%!tG%G0S4h!sE'Q4]g02GWS4i!uG67!tc%7!uG-j!uG&k!wb%4k!xK0g02H2S4lQ!sN&!x,$!u-$2S4mQ4i!s7'!t3-8!t3%8!t3-n!t3&o!w;%4o!sh$!t3/YS4pQ!sN&Q4d!v''g!s},9!s}%9!s}-q!sU%2o!v+-I?S4rQ!sA'!sp+!to/:!sp%:!sp-s!sU&s!sp'Q4gQ!s<'!se2;!se%;!xH1!t}$c!|U0<!|U3<!|U6Q!xh+!sa/=!sa3=!sa1S4tQ19Q!y8$!ty$t!y3'27!s3,!uC,h!s;'Q4]Q!y16!tC$>!tC3>!tC3u!x6&v!yC&v!yC0Q4lQ!sI&Q!y39!t5$?!t53?!t53w!t5&x!yE&x!yE0Q4pQ!sI&!y@7!t2$@!t23@!t23y!yR3Q4rQ!s<'!yM6!s}$A!s}3A!s}3z!sg&z!y_0z!y_6!sw$B!sw3BO!y9617!s%5g02IeS4{Q2Vg02JES4|g02K1S4}!sD%KZS4~!s1%LC!tI$!tt+50g02LdS51!sF%MMS52Q!s%'g02MlS53O1O1S54O1S55O1S56O2S57O3Q!t0$Q!sc$!sX$3!s{%8!s9'3O2S59O3O3g02NKS5:Q!tc'O!u1&O`!u<$!$Bt4!s%+c!#o?%!s$/2Q59O3S5;!tQ42Q56O1S5<O1S5=O2!sG1<O2S5>!s:'7Q!v6$Q50!sF'4O2S5?O3!s$'g02PIS5@!#6l${Q2VQ4|!se-!s/$!sk,8O3!tg$O3Q!ua'Q!tr6!}y%!sc3>!vo35O2Q!t[,Q!tT&!#\L%!s9$!#ww'XQ17!s+'YQ17f4O2f2!s2&6O2O4f1!sF05O2f3Q!$6j'O4Q!$6d+Q5S5A!#]>7!s=:!#]l@!#]c$oO2S5Bg02QYS5Cg02R@Q17Q3Pg02RcQ1aO1O3S5D!#]b%S5Eg01JcS5FQ2`!te$SAS5G!tNU!tC$SeS5HQ2f!#^h'!u$@fQ5CQ!tY+O7O8Q!tU&Q!v7Pg02TL!u$VDQ2jQ5B!tN'6S5I!tO+!#axDg02U0S5J!sq$!s+$!$:x%U!~T+K!$$D%!s>%MO2S5LO3!wq'!~|'!#b[,g02USS5M!tm'!$;q'!$O$&!sT%f!#bj'!vQ[Q5E!s_,!x\XQ5HQ2e!xWIe!xWjQ!wgP!w\&5KQ!w</9!w70Q!w23U!$JR+!sO%e!w27!ueC2j!{k,O8!s$%!$'<Fi2B4__x!s4%Bi2C4__x4!s4$Ci2D4__x5!s4$Di2E4__x!#O2$!#[L+!s%,!#?],f2O2Q4\f!#Je0Q4dg02V6!s4%S5N!#AL1f!#u=,f5!#;j/!#A?&f7O2f3!#A,-!tC-3!tC%3!tC1!t51f6f7!#CZ&!s{+8O2f4!s{-!sV$f4f5!s8'!s+8!$-<'!s+$B!s+$C!s+$D!s+$Ef0f2f9Q1DfDO1Q1AfDO1f1f8f6f7f=f>O:!#k%$i2F2r!wh%Fi2G2q!s2%Gi2H2H8!s2$Hi2I2H7!s2$Ii2J2H6!s2$Ji2K2H5!s2$Ki2L2H4!s2$Li2M1r!s1$Mi2N1q!s1$Ni2O2H3!s2$O!s+$9!s+$!tV%;!s+$<i2P6__sat!tT%Pi2Q!s6%!yT%Qi2R!s6%!$/`$Ri2S!s6%!s~%S!#C4&TQ27Q!#QX%S5O!#`V'!#H6-2!#H6$2!#A>$!#T;'5P!sL&2z!#U=25Q!#`w+ig02VSS5RQ38!$%{%3!sw%3!sw+g02W5!#Qk&S5SO2S5TO1S5UQ5UQ1iQ!sd+!sg-!#Rv>!si%V!#`g/T4dist!xc$T!{v+!s5%f0Q!tn/!#Q_3!sv&W!#Yy+iQ1i!#`M0TQ1i!#l$01iQ5TQ5V!#`J8S5X!wK'!uY%OO1S5YO3S5Z!#q/&g!#q/%5[!#Y&&!s8$!s?'3S5\!#q/3g!#RP$g!#q/%5!#RD&1iQ4bO!#Y`1!#Sd+!vl/6O!#Fz4!ss%^!#q/0g!#R#$i!v\0!s9$!#R:-!v\$O1S5_O3S5`Q5`!sf=!si-!t`/7!xN6O1S5a!#qOE!tm2!#Rt3!ss+bO!#q^1g!#q^%5cQ5c!#q^25c!x\15cQ5_Q5a!#q^_4V!#]+0!x~%d!#qL2!xt&iQ5P!#]J$!s=3Q!#Ex%!#q95g!{E%iQ5W!xB%e!w1-!sM7!wa1!$:[8!wa4O3S5f!sO,S5gQ5g!wq1>!ug$AQ38Q5eO1S5h!s1$fO1S5i!#pn25h!s%$iQ3EQ!#pT=!{c&!x`1!#[H4!tr'O!#pU0!#pJ<5eQ5f!#pJ45i!uY'!s-+!#pJP=!}?$!u2'!$cJ$Q4S!#bg0S5j!xo+4WQ19Q5d!sD,!#pa8!xy,!v#-!#7o4!v#'!t;/kO1S5lQ5l!sxC!s{-!y#/2!y#:!t2/m!#7@,!w+$!#p|?gf3O1Q5U!#pX=!#pD35kQ5m!#pD@!s_$5j!tj$5XQ5ZQ5[Q!#6P-5]Q5^!}0'!#gY0!#4f%4k!#gZ2!sO:!#6q$35!#6T5!sd/!#p=7gf8O1Q5b!wV3!s<%!#o/15n!#ij-8!wy0;!#6@5oQ!sX55o!t98o!t93p!#pBEg!#af$!zG1!#ay3!t]+q!#pT@!uk,S5r!u'3O3S5s!#pT%5r!s%$s!#pT15q!sx8O2S5tQ5t!#pT%5t!#pT05tQ5bQ5o!#pT95sQ5nQ5p!#pThQ1jg02WTQ1EO1O6O:O4!zA$0Q1l!$rZ3!$qe'8Q1vO1Q!$qZ%O2S5u!$qW/8Q5uO1Q!$qQ%O2Q25O2S5v!u}+Q5vO1S5wQ!$oW1!s8$!#o}32O3S5xeQ5xeQ1ne!#;b&!$ta%!|A'!s5$!s<'3!vQ$!$6ZY3sQ2jQ3r!$6%Q3uQ3t!$T,0!yk&!$Ot03T!#4q-!$cY+VO!$Bf,!$-h$c!sP/!sZ22!sZ4q!#F%$!s,$!#7O%og02Y9S5y!#9k%38!$Qb'!t#7!#62+zQ1q!#<\%!sc%!s]'VO2S5{!sD+S5|Q5|!#5c&o!#<Z&o!s5/f0Q1qf5!|o-5yQ5zO1S5}!s1${O1S5~!#9P&!sk'5}!s%$~!#6h,!sA&!s+$?S60!sV060!$KP'!t~%5!u]C!t^0yQ2TQ60Q5y!#H#1!t^+yQ5zQ5{!#=02oQ5~!v-&!s,'!z`+!$Ss$!#=:GteO4Q4i!}5%g01<mS6!}@%og00:0S62!s4'2YXS63Q63Q1[g02[?S6!#6S%g02\dS65Q1[Q64O2S66!$vx2!s8$!|r43S67g02^GS68!}]&65Q67Q68O2S69!$vz2!s8$!sl7:Q!%#a$6:!v,$!s-$O2O4S6;O3Q1m!zm&og01=JS6<!uJ%Q!sD%sO3O2e!u|+Q!uw'Q!ur-_lS6=Q6=Q14g02aPS6>Q14Q!s+'!}/%!~i$GO3S6?!|=%Q6!#n?/O2S6@!s=$@O1Q1PO3S6A!sP'A!sP3B!s=$BO1!%,0$6C!sP'C!sP3DQ64!w7$9g02c7S6EQ!s:'!vK04S6FQ68!vt$9Q6EQ!s5'!sL3G!vm'G!vm&G!s@'H!vm0Q!vh,H!vh+S6IeQ6I!vo6g00YQf0Q1FQ1WO3S6J!st;J!w^,i2U1X!{%$Uo").
Qed.

Lemma deflate_slow_insert_step : forall n s mi,
  deflate_slow_insert (S n) s mi = (let s' := insl_st s mi in if negb (ds_prev_length s' =? 0) then deflate_slow_insert n s' mi else s').
Proof.
  intros n s mi. cbn [deflate_slow_insert]. unfold insl_st. dsred.
  destruct (ds_strstart s + 1 <=? mi); [rewrite RefDeflSlow2.ins_str_eq; cbn [fst]|]; reflexivity.
Qed.

Lemma sdist_eq : forall X,
  3 <= ds_prev_length X -> ds_prev_length X - 1 <= ds_lookahead X -> ds_lookahead X < 2 ^ 31 -> 3 <= ds_strstart X + ds_lookahead X -> ds_strstart X + ds_lookahead X < 2 ^ 32 ->
  fst (st_sdist X) = exit_st (deflate_slow_insert (Z.to_nat (ds_prev_length X - 2))
                                (dist2_st (sdist2 (sdist1 X) (d_code (sdist_D X)))) (ds_strstart X + ds_lookahead X - 3))
  /\ snd (st_sdist X) = Z.eqb (ds_sym_next X + 3) (ds_sym_end X).
Proof.
  intros X Hpl3 Hpl Hlk Hsl Hsl2. unfold st_sdist.
  destruct (sdist_tally_eq X) as [E1 E2].
  destruct (tr_tally_dist X _ _) as [s1 b]. cbn [fst snd] in E1, E2 |- *. subst s1 b. split; [| reflexivity].
  assert (V : ds_lookahead (sdist2 (sdist1 X) (d_code (sdist_D X))) = ds_lookahead X
              /\ ds_prev_length (sdist2 (sdist1 X) (d_code (sdist_D X))) = ds_prev_length X
              /\ ds_strstart (sdist2 (sdist1 X) (d_code (sdist_D X))) = ds_strstart X).
  { unfold sdist2, sdist1. dsred. repeat split; reflexivity. }
  destruct V as (Vl & Vp & Vs). generalize dependent (sdist2 (sdist1 X) (d_code (sdist_D X))). intros T Vl Vp Vs.
  replace (wrap32 (ds_strstart X + ds_lookahead X - 3)) with (ds_strstart X + ds_lookahead X - 3)
    by (rewrite wrap32_mod; symmetry; apply Z.mod_small; lia).
  assert (ED : set_prev_length (set_lookahead T (wrap32 (ds_lookahead T - (ds_prev_length T - 1)))) (ds_prev_length (set_lookahead T (wrap32 (ds_lookahead T - (ds_prev_length T - 1)))) - 2) = dist2_st T).
  { unfold dist2_st. dsred. rewrite Vl, Vp. rewrite wrap32_mod, Z.mod_small by lia. f_equal. f_equal. lia. }
  rewrite ED. replace (ds_prev_length (dist2_st T)) with (ds_prev_length X - 2) by (unfold dist2_st; dsred; lia).
  generalize (deflate_slow_insert (Z.to_nat (ds_prev_length X - 2)) (dist2_st T) (ds_strstart X + ds_lookahead X - 3)); intros U.
  unfold exit_st. dsred. rewrite swap_str_ml. reflexivity.
Qed.

Lemma slit_tally_eq : forall X,
  fst (tr_tally_lit X (arr_get (ds_window X) (ds_strstart X - 1))) = slit1 X
  /\ snd (tr_tally_lit X (arr_get (ds_window X) (ds_strstart X - 1))) = Z.eqb (ds_sym_next X + 3) (ds_sym_end X).
Proof.
  intros X. unfold tr_tally_lit. cbv zeta. unfold set_Freq, Freq, sym_buf_set. cbn [tree_fc set_tree_fc fst snd].
  split; [| dsred; f_equal; lia].
  unfold slit1. cbv zeta. dsred. symmetry. mpeel.
Qed.

Lemma st_slit_eq : forall X,
  st_slit X = (let s2 := if Z.eqb (ds_sym_next X + 3) (ds_sym_end X) then flush_block_only (slit1 X) 0 else slit1 X in
               (ltail_st s2, if cs_avail_out (ds_strm (ltail_st s2)) =? 0 then LRet need_more else LCont)).
Proof.
  intros X. unfold st_slit. destruct (slit_tally_eq X) as [E1 E2].
  destruct (tr_tally_lit X _) as [s1 b]. cbn [fst snd] in E1, E2. subst s1 b. cbv zeta. unfold ltail_st. reflexivity.
Qed.

Lemma st_avail_eq : forall X, st_avail X = (avail0_st X, LCont).
Proof. intros X. unfold st_avail, avail0_st. rewrite swap_ma_str, swap_ma_lk. reflexivity. Qed.

Definition break1_st (X : deflate_state) : deflate_state := set_match_available (slit1 X) 0.

Lemma deflate_slow_eq : forall s flush,
  deflate_slow s flush
  = match snd (deflate_slow_loop (lz_fuel s) s flush) with
    | Some bs => (fst (deflate_slow_loop (lz_fuel s) s flush), bs)
    | None =>
        let s1 := fst (deflate_slow_loop (lz_fuel s) s flush) in
        let s2 := if negb (ds_match_available s1 =? 0) then break1_st s1 else s1 in
        deflate_tail (tail_st s2) flush
    end.
Proof.
  intros s flush. unfold deflate_slow, tail_st. destruct (deflate_slow_loop _ _ _) as [s1 [bs|]]; [reflexivity|]. cbn [fst snd].
  destruct (negb _); [| reflexivity].
  destruct (slit_tally_eq s1) as [E1 _]. destruct (tr_tally_lit s1 _) as [s' b]. cbn [fst] in E1. subst s'.
  unfold break1_st. reflexivity.
Qed.

Lemma sloop_step : forall f s flush,
  deflate_slow_loop (S f) s flush
  = match snd (deflate_slow_body s flush) with
    | LCont => deflate_slow_loop f (fst (deflate_slow_body s flush)) flush
    | LBreak => (fst (deflate_slow_body s flush), None)
    | LRet bs => (fst (deflate_slow_body s flush), Some bs)
    end.
Proof. intros f s flush. cbn [deflate_slow_loop]. destruct (deflate_slow_body s flush) as [s' o]. reflexivity. Qed.

Record strip_inv (s : deflate_state) : Prop := {
  si_str : 0 <= ds_strstart s;
  si_sl : ds_strstart s + ds_lookahead s <= 2 * ds_w_size s;
  si_look : 0 <= ds_lookahead s;
  si_ih : 0 <= ds_ins_h s < 2 ^ 31;
  si_hm : ds_hash_mask s = ds_hash_size s - 1;
  si_wm : ds_w_mask s = ds_w_size s - 1;
  si_hs : 0 <= ds_hash_shift s < 32;
  si_ml : 0 <= ds_match_length s <= 258;
  si_ms : 0 <= ds_match_start s < 2 ^ 32;
  si_pl : 0 <= ds_prev_length s <= 258;
  si_pm : 0 <= ds_prev_match s < 2 ^ 32;
  si_ma : 0 <= ds_match_available s <= 1;
  si_strat : 0 <= ds_strategy s <= 4;
  si_lazy : 0 <= ds_max_lazy_match s < 2 ^ 31;
  si_sn : 0 <= ds_sym_next s /\ ds_sym_next s + 3 <= 3 * ds_lit_bufsize s;
  si_se : 0 <= ds_sym_end s < 2 ^ 18;
  si_wb : forall j, 0 <= j < 2 * ds_w_size s -> 0 <= arr_get (ds_window s) j < 256;
  si_hb : forall j, 0 <= j < ds_hash_size s -> 0 <= arr_get (ds_head s) j < 65536;
  si_pb : forall j, 0 <= j < ds_w_size s -> 0 <= arr_get (ds_prev s) j < 65536;
  si_lfc : forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc s) i < 65536;
  si_dfc : forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_fc s) i < 65536 }.

Definition sdist_ok (ws : Z) (s4 : deflate_state) : Prop :=
  ds_prev_length s4 - 1 <= ds_lookahead s4 /\ 3 <= ds_strstart s4 + ds_lookahead s4 /\ sdist_D s4 < 32768
  /\ 0 <= ds_lookahead (fst (st_sdist s4)) <= 2 * ws
  /\ (snd (st_sdist s4) = true -> flush_ok (fst (st_sdist s4)) 0).

Definition slit_ok (ws : Z) (s4 : deflate_state) : Prop :=
  1 <= ds_strstart s4
  /\ (Z.eqb (ds_sym_next s4 + 3) (ds_sym_end s4) = true -> flush_ok (slit1 s4) 0)
  /\ let s2 := if Z.eqb (ds_sym_next s4 + 3) (ds_sym_end s4) then flush_block_only (slit1 s4) 0 else slit1 s4 in
     0 <= ds_strstart s2 /\ 1 <= ds_lookahead s2 /\ ds_strstart s2 + ds_lookahead s2 <= 2 * ws.

Definition sdec_ok (ws : Z) (s4 : deflate_state) : Prop :=
  strip_inv s4 /\ 1 <= ds_lookahead s4 <= 2 * ws
  /\ if dist_cond s4 then sdist_ok ws s4
     else if negb (ds_match_available s4 =? 0) then slit_ok ws s4 else True.

Definition shash_ok (ws : Z) (s1 : deflate_state) : Prop :=
  strip_inv s1 /\ 1 <= ds_lookahead s1 <= 2 * ws
  /\ (sl_lm_cond (prev_st (fst (st_hash s1))) (snd (st_hash s1)) = true -> lm_ok (prev_st (fst (st_hash s1))) (snd (st_hash s1)))
  /\ sdec_ok ws (st_lm (prev_st (fst (st_hash s1))) (snd (st_hash s1))).

Definition strip_ok (ws hs : Z) (s : deflate_state) (flush : Z) : Prop :=
  0 <= ds_lookahead s <= 2 * ws /\ (ds_lookahead s < MIN_LOOKAHEAD -> fw_wf ws hs s)
  /\ 0 <= ds_lookahead (fst (st_fill s flush)) <= 2 * ws
  /\ (snd (st_fill s flush) = None -> shash_ok ws (fst (st_fill s flush))).

Definition st_sbody (s : deflate_state) (flush : Z) : deflate_state * loop_out :=
  match snd (st_fill s flush) with Some o => (fst (st_fill s flush), o) | None => st_srest (fst (st_fill s flush)) end.

Fixpoint sloop_ok (ws hs : Z) (fuel : nat) (s : deflate_state) (flush : Z) : Prop :=
  match fuel with
  | O => False
  | S f => strip_ok ws hs s flush
           /\ match snd (st_sbody s flush) with
              | LCont => sloop_ok ws hs f (fst (st_sbody s flush)) flush
              | _ => True
              end
  end.

Lemma sloop_ok_S : forall ws hs f s flush,
  sloop_ok ws hs (S f) s flush
  = (strip_ok ws hs s flush /\ match snd (st_sbody s flush) with LCont => sloop_ok ws hs f (fst (st_sbody s flush)) flush | _ => True end).
Proof. reflexivity. Qed.

Definition stail_ok (ws : Z) (s : deflate_state) (flush : Z) : Prop :=
  strip_inv s /\ 0 <= ds_strstart s <= 2 * ws
  /\ (ds_match_available s <> 0 -> 1 <= ds_strstart s)
  /\ let s2 := if negb (ds_match_available s =? 0) then break1_st s else s in
     0 <= ds_strstart s2 <= 2 * ws /\ 0 <= ds_sym_next s2 < 2 ^ 18
     /\ (flush = Z_FINISH -> flush_ok (tail_st s2) 1)
     /\ (flush <> Z_FINISH -> ds_sym_next s2 <> 0 -> flush_ok (tail_st s2) 0).

Definition slow_safe (ds : deflate_state) (flush : Z) : Prop :=
  DWF ds /\ sloop_ok (ds_w_size ds) (ds_hash_size ds) (lz_fuel ds) ds flush
  /\ match snd (deflate_slow_loop (lz_fuel ds) ds flush) with
     | Some _ => True
     | None => stail_ok (ds_w_size ds) (fst (deflate_slow_loop (lz_fuel ds) ds flush)) flush
     end.

Lemma st_sbody_eq : forall s flush, deflate_slow_body s flush = st_sbody s flush.
Proof. intros. rewrite deflate_slow_body_eq. reflexivity. Qed.

Lemma sloop_step' : forall f s flush,
  deflate_slow_loop (S f) s flush
  = match snd (st_sbody s flush) with
    | LCont => deflate_slow_loop f (fst (st_sbody s flush)) flush
    | LBreak => (fst (st_sbody s flush), None)
    | LRet bs => (fst (st_sbody s flush), Some bs)
    end.
Proof. intros. rewrite sloop_step, st_sbody_eq. reflexivity. Qed.

Lemma shash_ok_hi : forall ws s1, shash_ok ws s1 -> 3 <= ds_lookahead s1 ->
  strip_inv s1 /\ 1 <= ds_lookahead s1 <= 2 * ws
  /\ (sl_lm_cond (hash_st s1) (hash_hh s1) = true -> lm_ok (hash_st s1) (hash_hh s1))
  /\ sdec_ok ws (st_lm (hash_st s1) (hash_hh s1)).
Proof.
  intros ws s1 (A & B & C & D) Hl. destruct (hash_hi_eq s1 Hl) as [E1 E2]. rewrite E1, E2 in C, D.
  exact (conj A (conj B (conj C D))).
Qed.

Lemma shash_ok_lo : forall ws s1, shash_ok ws s1 -> ds_lookahead s1 < 3 ->
  strip_inv s1 /\ 1 <= ds_lookahead s1 <= 2 * ws
  /\ (sl_lm_cond (prev_st s1) 0 = true -> lm_ok (prev_st s1) 0)
  /\ sdec_ok ws (st_lm (prev_st s1) 0).
Proof.
  intros ws s1 (A & B & C & D) Hl. destruct (hash_lo_eq s1 Hl) as [E1 E2]. rewrite E1, E2 in C, D.
  exact (conj A (conj B (conj C D))).
Qed.

Lemma st_srest_hi : forall s1, 3 <= ds_lookahead s1 -> st_srest s1 = st_decide (st_lm (hash_st s1) (hash_hh s1)).
Proof. intros s1 H. unfold st_srest. destruct (hash_hi_eq s1 H) as [E1 E2]. rewrite E1, E2. reflexivity. Qed.

Lemma st_srest_lo : forall s1, ds_lookahead s1 < 3 -> st_srest s1 = st_decide (st_lm (prev_st s1) 0).
Proof. intros s1 H. unfold st_srest. destruct (hash_lo_eq s1 H) as [E1 E2]. rewrite E1, E2. reflexivity. Qed.

Lemma sl_lm_cond_0 : forall s, sl_lm_cond s 0 = false.
Proof. reflexivity. Qed.
