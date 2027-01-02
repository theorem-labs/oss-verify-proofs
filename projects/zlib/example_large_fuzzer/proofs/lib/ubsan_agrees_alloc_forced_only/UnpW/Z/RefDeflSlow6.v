(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import FlushBlockModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import TreesTab.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import Trees.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefFlushBlk13.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflFastM.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefDeflFast1.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefDeflFast3.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefDeflFast6.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefDeflSlow2.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefDeflSlow3.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefDeflSlow5.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RefDeflSlow6 () := KReplay.lz_vm "##nVI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only1Z<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z!sD/4Init9Datatypes4bool!sF?prod00C56Stdlib6ZArith6BinInt1Z3lebC!u`~ate9MIN_MATCH!t7~tate<ds_lookahead!t:u9!t:&Lz=insert_string!uL~tate;ds_strstartK!xUA1!tY~tate3NIL!z$25Logic2eq00!|?u:!tK&Blk8loop_out00C!u{<and!{3~!{3$>ds_prev_length!tZ=negb!}+=eq!sC>lt!u<~!u<$@set_match!u>'!vT~ate>set!vU%!tC$!t<~tate?!t<+!uS~!uS,?ds!vj~!vj5!t=+!~q$!y]=subK!#9K>2!sD=8positive03!uD~tateA!uD$x_lazy!y3{6ZIface6wrap32!#;4~ate9ds_w_size!t7~tate=MIN_LOOKAHEAD!#;5~=longes!#38%!yLG1!sKG2!#6;;3orb!#<D~!#<D+ategy!z0|:Z_FILTERED!uE~tate7TOO_FAR!t5u5Trees=tr_tally_dist!{@~!{@$!#<R&!z-$!#FY;6option!#?_v!{b,;block!#Hs&!uou!#@q,;flush_!t?$!w$~tate<set!#E''!t:~tateC!#?R+available!vf~lkC!#Mp'low_!#Hy$!#;l;6to_na!{8~!{8%set!#Ka,!#=I;add!#=I?1K!vW~!#H2,3!t6~!t6/!#Kw~tateB!#Ab'!z9~!#5x$<!#5x'lit!#9H{7arr_get!#@S~!#@S&indow!#47~ate<cs!wa%_ou!uK~!uK$7!#>1$mC!#8}}@!#7j,!sC$K!#::~!#::-1C:!t8q4UnpW1Z<RefDeflSlow69st_decide!t<~!t<+5st_lm!t8~!t8'27prev_st!#Eh<f!sC?sndC!#Xe68eq_ind_r!sD86!sD%K!#YG:!x@~!x@$Fast6@!#Jd/_eq!xG~!xG+<!y]+!t?~!t?/:!xN&!t=~!t=/8st_sre!#GOv!~\-fill!#7L{!#L0+NO_FLUSHK!#HVB!#@'~!#@'-2!tXD2!#E6~kA!#E6/body!}_~!}_+7st_fill".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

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

(* [comment removed for export] *)
Definition st_sdist (s : deflate_state) : deflate_state * bool :=
  let mi := wrap32 (ds_strstart s + ds_lookahead s - 3) in
  let '(s1, b) := tr_tally_dist s (wrap32 (ds_strstart s - 1 - ds_prev_match s)) (ds_prev_length s - 3) in
  let s2 := set_lookahead s1 (wrap32 (ds_lookahead s1 - (ds_prev_length s1 - 1))) in
  let s3 := set_prev_length s2 (ds_prev_length s2 - 2) in
  let s4 := deflate_slow_insert (Z.to_nat (ds_prev_length s3)) s3 mi in
  let s5 := set_match_available s4 0 in
  let s6 := set_match_length s5 2 in
  (set_strstart s6 (ds_strstart s6 + 1), b).

(* [comment removed for export] *)
Definition st_slit (s : deflate_state) : deflate_state * loop_out :=
  let '(s1, b) := tr_tally_lit s (arr_get (ds_window s) (ds_strstart s - 1)) in
  let s2 := if b then flush_block_only s1 0 else s1 in
  let s3 := set_lookahead (set_strstart s2 (ds_strstart s2 + 1)) (ds_lookahead s2 - 1) in
  (s3, if cs_avail_out (ds_strm s3) =? 0 then LRet need_more else LCont).

(* [comment removed for export] *)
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
  ltac2:(KReplay.run1z (kr_t_RefDeflSlow6 ()) [] "#%+Yp%1p%2p%3p%4p'2g0000S10g001_S11Q!s1$2=S12g002]S13Q10Q11O2S14g003=S15g003ZS16g005CS17f0O1O2g006oS18f0g008YS19!s>+:DS1:!so%!sD$:dS1;O4n010!s#$2!tU%<Q14Q!t@'g00<GS1=!s7%g00<aS1>O2S1?!sJ+Q1?f0Q12Q1?g00>IS1@Q15Q!th$>gS1A!sB$0Q1@Q1@g00@US1Bg00A3S1Cf0Q1;O2O1g00APS1DQ1Ag00AmS1Eg00C]S1Fg00EKS1Gf1g00G:S1Hf1O!v'$Ig00HiS1JQ1I!u\&JWS1K!tK%K4S1Lg00KRS1M!sW%NO2S1O!t<$L7S1PQ1OO1O2O2Q!vo$MhS1QQ1KQ19!s@$f0O2O1Q1Kg00OHS1RQ!sc&Q1S1SO2!s`%!u~+0g00R^S1TQ1Of0O2!uo-5Q1HQ1Ef!sy$S1UO1S1VQ!tm$THS1Wg00TmS1XQ!tx$1O1S1YO2S1Zg00URS1[Q1Cg00UoS1\Q!se%]g00WZS1^O2!t1$CQ1VQ16O2Q1Dg00Y>S1_Q!uE,UO1Q1J!s-$O2O1S1`!u6%O2Q1EQ1UQ1NO2Q1U!x~3ai201xi211si222mln20011!sD$121!s%$2Q1O!s^-100S1bO1S1c!vx$!ur$bO1Q1cO2O2S1d!vS'!yK&ZeS1eQ1b!t}'!u$%!sX$LQ!x&'fg00\KS1g!s@$!w_&Q1c!uj$O3S1h!sv%f0!zl+^8S1ig00^ZS1jO1!t;%`DS1kg00amS1lQ!y}$cYS1mg00eLS1ng00g=S1oQ1AQ1Gg00g]S1pf1!tk'7f1!tI&A!s0%!tq'O2!tw%q!sC%Q1q!sD&!xD'S1r!uv%s!s4%tQ1s!s|%g00iJS1u!un$!|<,Q1BQ1Cf2!|2&S1vQ!|0$!wx$FQ1Gf3Q1Hf3!tF%w!xN$wO1O2!x;$S1xO1Q1PQ1x!{K+!y#-xO1f2!ve+R!s7$Q!{<7Q1TQ1xf!s<$a!xl9x!xl3yO1Q17Q1y!t\%6!v:$3g00igS1z!to+{Q!uj&{!vg1S1|Q1zO2S1}Q1iQ1j!xF&!#4n$>f2g00jES1~f0O1O4!s?,1g00kmS20O4i231ri242bsn10112300021012400S21i253s11!uG00125123!sv+Q1|Q20O4S22i266bflushn01126!ub&1i272s0!v537126!zM%!x2%g00mUS23!{<&z!x=$24!{n2oGS25Q1bg010lS26Q11g012MS27!s_&fO3O2S28!t&'Cg0146S29g015bS2:Q1pQ1l!y[%f0g017If!t?%f1!u/-000S2;!wD&2;!wD22<!{P%Q2<!s@3=O1!u7&!vC,2=Q1~g0196S2>!wV0Q2=!v^$!y501S2?!vN9!w<+!u:%m!~q$!~`+2@!t~'@!td3A!t~'A!s@1!x'&B!tN1!t\3Ci282s2i299hash_head!to381!w&$:`S2Dg01<NS2Eg01>8S2Fg01?dS2G!|@%f0O3S2HO1g01@AS2I!s=/J!{o%f0!s;%g01@^S2KQ10Q2F!#3U$0Q1=!xJ$!xP%!#<;%Q!#<60!~x&1!~x&!~u%f0!~N$!#>0$S2L!~P1f0O1f!#8J$2M!~R%!sW%SO2S2N!~T6f0f1!~S<f0!~R22OO1S2P!#8@'2OO1Q2P!s~/!uH%eQ2O!#88/!sP$!xV-QQ1g!s;$!#4L&2P!#83%!#800!~y%O1!s|$k!yI$E!yL$nQ!#6Z,Q!#6U:3!#6U&2R!v^&!t=$Pf2!#6,4f2O1f3!#6++!sQ%!#6'8f2f!}[$S!vX;2!vX3TO1!z|$T!#6+/Q!#6#+2U!{a'U!{a3V!sM%2!#4wA2V!}?'!#4j,!#4dBQ23!wc&z!uq%!x5-25Q2OQ26Q11Q27!x\&QO3O2Q!~=L2O!xe/W!uZ'W!uZ3X!~='X!~=6!~:AYQ2DQ2EQ2F!x1$!yi$O3i2:1dpB012:Q10g01A<!}%92E!{k%S2ZO1S2[!{D,ZO1Q2[!xm%!y}-!sN%\!t|$Z!x=-!y4$!{l2Ef1f!uV$]!{u1]!u\/!{r$]!{r,1A!sG&!{w&q!sz$Gf0!sC%!~1%r!tf%0!{q$o!s=&O1f0f4O!tS%mf0!yv&0Q1Ef0!y~&^!s6$lf0!uE%!st%!wQ/_!u9+f6!}<7!s}'!zNBf0!#7A%`!#:30i2;3s10pB212;i2<2s9!s2$<i2=2s8!s2$=i2>2s7!s2$>i2?2s6!s2$?i2@2s5!s2$@S2a!zC7i2A:max_insert!sQ$A!{X4Z!{X=Z!{X-!sM$KQ2\!v@-!{e$;Q10Q!vH&p!w_&7!vi5b!x|-CQ29Q2:!wm%!#<M0f0Q1~Q!#<G%!vN$!{G'00!vG%>!uu%!uo'c!}49mQ2Z!ym/!tq'!tV%2`!sk1d!s/$7!#4X0!|k3e!u2$!#:LF!#F7%!#;$$P!#N~%2f!#6c11!#Ei&S2g!#6f%!sW$!#6f9!|L&h!#6f:1!#6f2iO1S2j!}z,iO1Q2j!#:@7i!}I1i!x'/S2k!}L$i!#:@,j!#:@v4!#=u03!v[%!#Ie$2l!v[23O1f4!v[%m!v[&3!v[>3f4O2S2n!v[;3!v[3oO!#:C$o!#:C;p!#5Z&p!{Q3q!#:CIq!#:CZi!}i=i!}i-!x_$k!#:CQi!xh/r!uZ'r!uZ3s!#:C&sO!#:CPf0O3i2B1ppB012BQ2K!wl$!#PG$W!s%$X!s%1M!#Uz$O1O1S2t!s1,u!s_$!}F5L!sk$!s\$S2v!#Dy82!v^'2fO2S2wQ15Q!}</f0!y^62h!sp-ZQ1[Q1CQ1]!#3m-!#W@&2vO2!{-$L!uE4!s%$!u>,!uF,xQ!#WL+S2y!#WO&KQ2v!wZ/!z@$!#W_22{!~rI|O1S2}!~r,|O1Q2}!~r8|!~r1|!~r1~!~r$|!~r-}!uk$!~ru!wn&lO2S30!wn$!~O-f2!wn7nQ!v-:!~E331!~E%31!x,$!u7$!~E+2zO2S32!tj&32!{i233!~EI33!~E[|!~E=|!~E-!x2$~!~ER|!x;-34!uZ'4!uZ35!~E&35!~ER!}I0!}<2!|}5Q2u!x6'!#a{2Q!#Px&Q2hO3Q!#Po&!s4$O2S36O1S37Q1YO2!}H'\Q36!t}/!}M&37!}M+2x!#[a+!sR%J!s-$O!#L{%!tY%EQ36Q1rO2Q36!|~1!|g438O1S39!|g+38O1Q39!|g738!|g0!sP$!wR-:Q1g!s;$!|g'39!|gn!|P5!wAIn!wA0n!wA%;O1S3<!wA3;!wA7<!wA9;!wA&;!wA6;!wA&;!wA2!}z4=!}z&=!}z<>!{F'>!{F3?!}zJ?!}zZ!xL%!}z838!}z,!yE%:!}zQ38!yN/!#[u&3!#[u23!#[u&3A!}zRO3i2C1zpB012C!#7=/!uJ+!#Ym&!#YZ/!yh02!#=95!~n-!{5,!#7a$S!#7a:!#VE23BO1S3C!}$,BO1Q3C!}$8B!}$1B!}$1D!}$$B!}$-C!}$jf!#E^34f5O2S3E!u\;4!u\3F!{C&F!{C<G!xg'G!xg3H!{CJH!{C[B!{C=B!{C-!w`$D!{CRB!wi/I!uZ'I!uZ3J!{C'JO!#:?hf0!#5_?S!#5_/S!#5_$KO1S3L!#5_2KO!#5_5L!#5_8!sR$J!s-$!#5_3K!#5_%K!#5_1!{x4MO1S3N!{x,MO1Q3N!{x8M!{x1M!{x1O!{x$M!{x-N!{xn!v|=3E!v|/3E!v|%PO1S3Q!v|3P!v|7Q!v|9P!v|&P!v|6P!v|&P!v|2!}@4R!}@&R!}@<S!zd'S!zd3T!}@JT!}@[M!}@=M!}@-!y$$O!}@RM!y1/!#eq&3!#eq23V!}@'V!}@RO3f!#Mr$!$&h+!#9&<!#6M+f0!#6C9S3WO1S3X!{o,WO1Q3X!{o8W!{o1!#ec/S3Y!{o$W!{o-X!{of!u:-2!u:<Z!z,&Z!z,<[!wQ'[!wQ3\!z,J\!z,[W!z,=W!z,-!w>$Y!z,RW!wG/]!uZ']!uZ3^!z,'^O!#8Gh!#4A0HQ2JO2S3_O1S3`!#4'2_O!#4'5`!#4'8!sR$J!s-$!#4'3_!#4'%_!#4'0S3aO1S3b!{$,aO1Q3b!{$8a!{$1a!{$1c!{$$a!{$-b!#TVn!#7i2f2!#7h,f2!#7g$dO1S3e!vb3d!vb7e!vb9d!vb&d!vb6d!vb&d!vb3f!|P&f!|P<g!yt'g!yt3h!|PJh!|P[a!|P=a!|P-!xf$c!|PRa!xo/i!uZ'i!uZ3j!|P'jO!#7WU!xP$g01AXS3k!#7S9!y=$!#]`+rO!#]P53lO1S3m!{Q,lO1Q3m!{Q8l!{Q1l!{Q1n!{Q$l!{Q-m!{Qvf3f!v\$oO1S3p!{;3o!{;7p!{;9o!{;&o!{;1S3q!{>$o!{>&o!vO3r!{>&r!{><s!xb'!#es1S3t!{>Jt!{>[l!{>=l!{>-!xS$n!{>Rl!x\/u!uZ'u!uZ3v!{>'v!{>S!#Qb<2{O1S3w!zd+2{O1Q3w!zd72{!zd02!$7S/S3xQ1g!s;$!zd+w!zdk!yO+2z!yO8!$9]%3y!yO<z!vs'z!vs3{!yOJ{!#csZ{!yO<2{!#cs,!w>$x!#csQ{!wG/|!uZ'|!uZ3}!yO'}O!#?9v!#LT&!to&1f1f0O4S3~O3S40!#Lf,!s7$1O2S42O1S43!#3k142O!#3k443!#3k7!sR%J!s-$!#<$242!#3h$42!y?244O1S45!{S+44O1Q45!{S744!{S04!#gg/S46Q1g!s;$!{S'45!#?d~!vy,3f2O4S47!#P^-47O3O2S48O1S49!vs38!vs79!vs98!vs&8!vs68!vs&8!vs3:!}4%4:!}4;4!$?H&4!$?H24<!}4I4<!}4Z!w~%!}4844!}4,!xw%6!}4Q44!y$/=!uZ'=!uZ3>!}4&4>!}4RO3epB0122i2D2s4!s2$D!$PJ$!tq&B01!tq%:12CpB212BQ!#@C9!$'3$!yq%!$&m$!s9&!{b4!$LR+K!$'T%!u^/?Q1g!s_&1S4@!sK$!$+?$!{fc!$$v$7!$%O$!y^8A!w&'!#fo1S4B!y^JB!y^Yf1!y];f1!y\+!sK$4?!y[Pf!vz0C!uV'C!uV3D!yZ'D!yZC!$1T1O2i2E1b!uh$E01!s;%!y@$EQ1Sg01B2O6!#>\%2YQ2eO3eQ2DQ2ZO1g01Cg!$:^$6i2F2s3!zA$F!$Ez%O1Q1Og01EX!s4$!sl+C!$<Z+!$#W&1O3e!sE5Q40O1Q4!#3q$3ei2G2hh!t1$G!s+$8!{R=i2H1y!u=$H!#@i&3!#6%&?Q1<Q1!#5s$Ff0Q1J!$G1$Q10Q!$:x%!#6g'@Q2RQ!$GI7!$Cl$!$G7:3O2Q1U!sr1!|h$0O1!#7#0!s8%!$Z<,!sJ&!$Z@$Q!$Z;,!s>%!t{&O!#6{+2^!$H3/!$8=&!{Q4!$H]6!~6-!tp%6!$>D&2!u#/!s9&O!$@S/!sA%!$b0%!$@N;f1Q!~d0!$5V%!$<f8!$<X7!t6%!|k80!|k,!sK$K!$?s4!||$!$;2:f0!#;A-0Q!$:nF!sH$D!s+$F!s+/!t13!$Oq%GGS4E!vB$3S4Fei2I2s1!z}$!z@$4FpB1!s2$DQ17!$JN'!uY$2!zy1iQ1>O1!#7c&!s:/O2S4G!#l-$4G!x8$DQ17g01I4S4Hf4O1O1S4I!t$&Cf3g01J\S4J!xA%:!t,/!sV%g01L@S4KQ1>!$?='2S4LO4S4M!t6'CQ4I!w_$S4N!sl8Q!sg$g01LbO2S4O!$UI+!t;3NJS4P!uB%4!{21!s41!sf1f4Q!s\+S4Q!w|1S4R!sN%!$[[2f0O4!~m12Q14!{d'7!#;O&8f1!#:}%!vB,1!$SQ$!tq2!zn'!$c6/Q!$bG2!#;1/}Q!}V83Q22!#9s@1!#9s+!$[^0Q28!#9L5!sU$!$X#A4S!s\69i2J5earlyi2K1o!$^Y$J0!$^Y%K01S4T!s]6J!w9+!#EU&!xX'RO!$=X-G!{802Q4Gf1!z}2Q4Hf5!zx%U!zx+4Q!zs;5O1Q!z^%V!z^-U!#>6$!sT9OO4S4W!sC:!yn,X!#FO2Y!zR@5Q!{07100O3!z8$4E!uu24RO3O1!w$%!sS$11!w$$!#\\$!v+-3O!$Fe&!$<x$!v%'!#31A!~y$4VQ!u-3S4ZQ!x3RZ!x3F!vl36!w_&!w\,!uD%6O!$L22!sZ2!we$[!sC:!we,\!#36>!w:<Z!w:>!#GH%!uz:M!uz=4V!t><M!t>3!|T$0O2Q4N!x0J[Q!ub3S4]!x0S]!x0V7!wT&!s@:!#7^8!v$<]!v$:!w@EW!w@>[!t><W!w@;f3!#3i'!#DR6!#8c,4UO2Q18!~z'19!s_+!#8i,!sD+!#8n4!#6`8!u^<X!u^>\!u^<X!vv;e!#IS6!s:7f1!#My$!v&@!#N?'18f3!#NT%!#;g-3!uwe!#6N03!~K/^!v9>Q!v9<^!v9P!uw%g01Nlf2!$iQ$!tv8g01P[S4_!sK%S4`!tj>_!#j\$!tp<`!tp<i2L4REST!tj$Li2M5flus!#Lu$M!s+$1o").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma swap_pl_pm : forall s a b, set_prev_match (set_prev_length s a) b = set_prev_length (set_prev_match s b) a.
Proof. intros s a b. destruct s; reflexivity. Qed.
Lemma swap_str_ml : forall s a b, set_strstart (set_match_length s a) b = set_match_length (set_strstart s b) a.
Proof. intros s a b. destruct s; reflexivity. Qed.
Lemma swap_ma_str : forall s a b, set_strstart (set_match_available s a) b = set_match_available (set_strstart s b) a.
Proof. intros s a b. destruct s; reflexivity. Qed.
Lemma swap_ma_lk : forall s a b, set_lookahead (set_match_available s a) b = set_match_available (set_lookahead s b) a.
Proof. intros s a b. destruct s; reflexivity. Qed.

(* [comment removed for export] *)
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

(* [comment removed for export] *)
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

(* [comment removed for export] *)
Lemma sdist_tally_eq : forall X,
  fst (tr_tally_dist X (wrap32 (ds_strstart X - 1 - ds_prev_match X)) (ds_prev_length X - 3)) = sdist2 (sdist1 X) (d_code (sdist_D X))
  /\ snd (tr_tally_dist X (wrap32 (ds_strstart X - 1 - ds_prev_match X)) (ds_prev_length X - 3)) = Z.eqb (ds_sym_next X + 3) (ds_sym_end X).
Proof.
  intros X. unfold tr_tally_dist, LITERALS. cbv zeta.
  unfold set_Freq, Freq, sym_buf_set. cbn [tree_fc set_tree_fc fst snd].
  split; [| dsred; f_equal; lia].
  unfold sdist2, sdist1, sdist, sdist_D. cbv zeta. dsred. symmetry. mpeel.
Qed.

(* [comment removed for export] *)
Lemma deflate_slow_insert_step : forall n s mi,
  deflate_slow_insert (S n) s mi = (let s' := insl_st s mi in if negb (ds_prev_length s' =? 0) then deflate_slow_insert n s' mi else s').
Proof.
  intros n s mi. cbn [deflate_slow_insert]. unfold insl_st. dsred.
  destruct (ds_strstart s + 1 <=? mi); [rewrite RefDeflSlow2.ins_str_eq; cbn [fst]|]; reflexivity.
Qed.

(* [comment removed for export] *)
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

(* [comment removed for export] *)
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

(* [comment removed for export] *)
Lemma st_avail_eq : forall X, st_avail X = (avail0_st X, LCont).
Proof. intros X. unfold st_avail, avail0_st. rewrite swap_ma_str, swap_ma_lk. reflexivity. Qed.

(* [comment removed for export] *)

(* [comment removed for export] *)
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

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)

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

(* [comment removed for export] *)
Definition sdist_ok (ws : Z) (s4 : deflate_state) : Prop :=
  ds_prev_length s4 - 1 <= ds_lookahead s4 /\ 3 <= ds_strstart s4 + ds_lookahead s4 /\ sdist_D s4 < 32768
  /\ 0 <= ds_lookahead (fst (st_sdist s4)) <= 2 * ws
  /\ (snd (st_sdist s4) = true -> flush_ok (fst (st_sdist s4)) 0).

(* [comment removed for export] *)
Definition slit_ok (ws : Z) (s4 : deflate_state) : Prop :=
  1 <= ds_strstart s4
  /\ (Z.eqb (ds_sym_next s4 + 3) (ds_sym_end s4) = true -> flush_ok (slit1 s4) 0)
  /\ let s2 := if Z.eqb (ds_sym_next s4 + 3) (ds_sym_end s4) then flush_block_only (slit1 s4) 0 else slit1 s4 in
     0 <= ds_strstart s2 /\ 1 <= ds_lookahead s2 /\ ds_strstart s2 + ds_lookahead s2 <= 2 * ws.

(* [comment removed for export] *)
Definition sdec_ok (ws : Z) (s4 : deflate_state) : Prop :=
  strip_inv s4 /\ 1 <= ds_lookahead s4 <= 2 * ws
  /\ if dist_cond s4 then sdist_ok ws s4
     else if negb (ds_match_available s4 =? 0) then slit_ok ws s4 else True.

(* [comment removed for export] *)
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

(* [comment removed for export] *)
Definition stail_ok (ws : Z) (s : deflate_state) (flush : Z) : Prop :=
  strip_inv s /\ 0 <= ds_strstart s <= 2 * ws
  /\ (ds_match_available s <> 0 -> 1 <= ds_strstart s)
  /\ let s2 := if negb (ds_match_available s =? 0) then break1_st s else s in
     0 <= ds_strstart s2 <= 2 * ws /\ 0 <= ds_sym_next s2 < 2 ^ 18
     /\ (flush = Z_FINISH -> flush_ok (tail_st s2) 1)
     /\ (flush <> Z_FINISH -> ds_sym_next s2 <> 0 -> flush_ok (tail_st s2) 0).

(* [comment removed for export] *)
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

(* [comment removed for export] *)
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
