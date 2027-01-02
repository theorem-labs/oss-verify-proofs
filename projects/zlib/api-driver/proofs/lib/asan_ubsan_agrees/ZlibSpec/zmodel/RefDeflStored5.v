(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk
  TreeModel FillWinModel SendModel BitsModel AdlerModel ZChkAdl SymEx2Expr RefFlushPend1 RefDeflStored2 RefDeflStored3 RefDeflStored4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_c_RefDeflStored5 () := KReplay.lz_vm "##jeI47Corelib7Numbers7BinNums1Z00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00!tR,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!u1?1C!u1x>ds_block_start!t3y;ds_str!t0%!uw=!sB=3pow!v<@2!sD=8positive!sKI3!uyl>RefDeflStored24hdrb!v~y<cs_avail_ou!x1z7!x1%mC!{A78eq_ind_r!{_82eq!{y49Datatypes4prod!sF?bool!|F>3ltbK!t'A1K!t'A1C!sF<andb!tI=su!sC>add!wQl6ZIface6wrap32!}[z!y[+in!t0y:MAX_STORED!w8<3or!vr>eqb!wr=negb!w8s8Z_FINISH!t#s:Z_NO_FLUSH!{A>e!#37y?set!#8E~!#8E$8set!#3;$!t,k9!t,&Lz=flush_pending!vD~!t0&_buf!t4l5Trees?tr_stored!wQ%!#4T;6option02!zCs7arr_set!#?A|!v\w!#3Z0!t3,!v<s5wrap8!#>rF1!}y<6shiftr!sF<4lno!wE{cset_tota!#>U}!t3%!#?b~ate7cs_emit!xOs9!{e$lice!u-y9ds_window!u0s6wrap64!u,y<cs!yMv!#7a+8read_bufK!t&u6rb_dst!#Ia-!#Cy7!#6Il!#I\15sleft!t+{4slenK!#H3:1C4!#3m%4Bool!s'$<andb_false_!#45<8eqb_refl!|qt!#F0$_id!tJ<>pow_pos_nonneg!#Ja74True!#I{=:pow!sf&!xg=list02I!vB'9micromega:ZM!s1';!t#%!up$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK!{%=3nat!sEC1!u2N1!vRB1I!sFA!vF76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!w5C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!wX8!t|34K!t|L!su77EnvRing5PExpr!zRF3Op205!spE7!sIE1!#Z>=N!#76>!v[$!v;G5!uEI3!tzE4!xX<8B!t<&!sH6!|M-CZ!sT$Checker_sound!sXA=!sX0!sR6!{=&4find!#Y[75proj2!#E@<ltb_g!#@Xy;ds_bi_valid!#:zz:hdrb_!s@$!t1l:!u;&BlkC!#ez+!#N1$ody!uAz45sbrkB!t+z55tripB!u2}last".
Ltac2 kr_t_RefDeflStored5 () := KReplay.lz_vm "##pjC:9OSSVerify6Proofs4zlib:api_driver3libAasan_ub!s+#agrees8ZlibSpec6zmodel6ZIface3arrC47Corelib4Init5Logic8eq_ind_r!t@l<DeflateState>ds_block_start!t3y;ds_str!t0%56Stdlib6ZArith6BinInt1Z2leI!uw73and00K!sA+7Numbers7BinNums8positive02!sK=1Z02!tH<3pow!te>!v3m>Ref!v6#Stored24hdrb!w8y7!w8%m!t+y<cs_avail_out!w{29Datatypes4prod00!w==ltb!sC=sub!|rs6wrap32!{Jz!v2+in!uL=add!sC=eqbC!vk<neg!sD>and!sD=3orbK!sC;6option0!v5z:ds_pending!x=s5!x=#8!~wG1!w:<4lno!~>m9!up&Lz8read_buf!#3B{slen!t'{5sleft!#7472eq!#73-!s@21C4!w/&4Bool!s'$<!zZ#_false_r!wO<8eqb_refl!sH<>pow_pos_nonneg!sN<:!sN#!sJ%!{[<3nat02K!t{'9micromega=RingM!s4'5Psatz!sOM6!sO6:Z!sL+;!tx%!wo$!#:K-!~'3list01!sFB2I!sFA0!tZ66VarMap1!ur9!sD,1!sD@3I!sD?0I!vKC7Formula!tq87Env!sT#5PExpr!tv8!sI21!#>4=N!sgG7K!u$L1!stE4C!sI55Tauto8B!sm&C!y<@=Z!sT$CheckerC!w2<4find!sqAC!sq0_sound!#7+r9!#<C$_i!#:w<6ltb_ge!#F]75proj2!#EM|bi_val!tk?shiftr!#6Iz:hdrb_!s@$!t1l:!u[&BlkCd!s1%_s!t=$_body!uAz45sbrkBc!t+y55tripB!u2}lastK!#F%@1!tLl5T!s<#?tr!w^+lock!{Ly>!#B@+!#?Wo!~>&7arr_se!#P$y?set!u4x!#Bi+=flush!#E[s!u=09ds_window!#6]s!wE$lice!u0y7cs_emi!xMz>c!xN#!#P9'!t3y<cs_tota!t1q!#PB-64!#&=~!u2u!t308!t2#!#Ub|!}x$!#\0,K!#A5;G!#A|&4!sJF5!sJF8!#[6?1I!ufx=!#<`+ate00I!tR?0!#Hs<bool!#M`3!sF31!wzy:MAX_STORED!tOB2!#FL;5eKind!uV=uni!#KK8!se%4kind!#LS>!sf$1!#HiC3Op203!#U[F3!~ys8Z_FINISH!t#s:Z_NO_FLUSHK!#;Vt6rb_d!#PO5!#H^$4True!#O'7!#R#:0!#Sl@1!#RrM!x]J5!#W@8or!#W@:or!#Su3!s@,!#[c<8ltb_spec!{L<8Bool!w+#00!xsl!#F8039body_brkA!#HHz8!t0$eq!#HKl!#Kg=loopI!yG@0".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* [comment removed for export] *)
Definition tripB (s : deflate_state) : deflate_state :=
  let len := slen s in
  let left := sleft s in
  let s1 := tr_stored_block s None 0 (slast s) in
  let s2 := hdr4 s1 len in
  let s3 := flush_pending s2 in
  let '(s4, len') := if negb (left =? 0) then (awpost s3 (sL s), len - sL s) else (s3, len) in
  if negb (len' =? 0) then rbpost s4 len' else s4.

Lemma body_eqB : forall mb s,
  0 <= ds_block_start s <= ds_strstart s -> ds_strstart s < 2 ^ 32 ->
  hdrb s <= cs_avail_out (ds_strm s) ->
  deflate_stored_body s Z_FINISH mb = if sbrkB mb s then (s, 0, true) else (tripB s, slast s, false).
Proof.
  ltac2:(KReplay.run1z (kr_c_RefDeflStored5 ()) [] "#$Ump%1p%2p%3p%4p'2g0000S10g000NS11g0024S12g002OS13g002kS14g003IS15f0O1O2Q13Q!s2%g004nS16!s>%O2g006PS17Q16f1!sE$6lg007IS18g007gS19g008LS1:O1O1S1;Q18Q19!s%1!sB&<O1S1=!s2%>O1S1?O2S1@!tO$g0091S1Af2!t5$:NS1Bg00<1S1Cf2O1O1!t\$=OS1DQ10Q1Af3O1Q!ua$=mS1Eg00>GS1FQ1FQ11Q10O2S1Gg00>gS1HO2S1IQ1HQ1Ig00?GS1JQ1BQ1Cf4!t^%Kf0!t/$?dS1LQ1G!sR$L!sp%f4Q14O4g00@DS1MO4S1N!sr+@dS1OQ1J!s7$0Q1Jg00ABS1PQ!sz%S1Q!sA0_S1Rg00B<S1SQ1PQ16f4O1Q15!tX$2S1TO1S1Ug00CSS1V!tq-WO2S1Xg00E5S1YO2Q1SQ1XO1Q1Yn010!s#$2!xo%ZO2Q1QQ1Z!s?3[f5!u]$FVS1\Q1\Q1Og00G3S1]Q1[Q14!sD$GPS1^Q1]g00GnS1_Q1_O2S1`O1S1aO2Q1]Q1_g00IGO2S1bO2Q1^!sp%JbS1cQ1UQ1[!sN&P!s~$UO2Q1WO2O2S1d!yr%Q1N!wr+Q!wc&G!so$]!sg$4O2O1S1e!wM+g00K?S1fg00LeS1gg00NDS1hg00OeS1ig00QKS1jf4g00RjS1kQ10O1Q14!wG'OQ1`Q1dO2!zc$:!sB$!v@1O4S1lg00SLS1m!sZ$!s+3g00TdS1nQ1lO1Q1Pg00VIS1o!s6$S1p!t%$!{P$q!vj$WjS1rQ1[O1O4!v+$pQ!|J$Y@S1s!|%+tO2Q1rg00YeS1u!vQ$8Q1=O1S1vO2!sb/;!sP'ZES1w!t#$S1x!t+0!s|%2Q1rQ1u!y<$xO1Q!so'!vu%yg00ZcS1zg00\HS1{g00]mS1|Q1CQ1y!};$_KS1}!ui%`eS1~!s>$Q15!s-&!{;&!xN,[Q1U!vm-100S20O4O2S21!tk$BQ21O1Q20!xw$22g00bES23Q!{y$c\S24Q22!sH'!y<$S25Q1RQ15Q25!sa+!yl&!s3$4!y6+Q1yQ1[O!x@/101Q!~,4!s2$1!z$%f0!z#'26!zL-1g00e?S27f1g00f[S28f0O3Q1gf1Q1zQ1{Q1Cf1O!uM'!s3%O1S29f2!u,%:Q!uN$Q24Q2:O1!s=$!uH$i201xi211si221zn20011!z;$120121122f1!}n22;!{%1OQ1cQ!#3F'6!#3F$6O1O2S2<O1S2=!we-!tp'6!tp%>f!tn$?!sH-RQ2=Q!#3r$!sK&@O2S2AQ!#3m&2A!#3m62BO2Q2?Q2B!s?3C!~[+2CQ2=O2Q2@O!v7$!}0>g00h7S2DO4i233len!v901!s%$3!s[0!vE1!zQ%IQ!#750!uv$KQ1A!#6^%2E!uo01TQ1WO2S2F!uc,F!uc8GO2Q2EQ2G!s?3Hf5O2S2I!#5[$!w`$TQ2H!uy,HQ1T!#5V+2JO1S2K!#5W%!z[5!zC,!#5i0T!zh+L!sT-fQ1gQ1hQ1iQ1jf4Q!#5K7cg00hWS2Mf4!~7$j5S2N!v-%!tr'!s5$Q!sH%!tz+!#5}>2OQ!#5x9Q1nQ2O!|&&o!s1$S2PQ1q!#4A$2HO1S2Q!#4^$2PQ!#5R%Q1u!vH$v!uZ%R!sF,!#5H$Q1w!sa&SO1S2T!sF,!#5F42S!#5F'S2U!#5I%2V!}p'|Q1CQ2VO1Q1}!t~$~!s4&5!s-&!y6'!x$'!s-$!#502W!#50$X!#50&XO1Q2!xQ&Y!~[-Y!s>'!#4~%Z!#4~&Z!sW+!y<&2!zG$[!#5%-2VQ2H!#5%32;i242s4i254len'!#3J24125!u<&2J!x3>Q2D!t&0001S2\O3pB0122Q1DQ1HQ2!s+$1E!#=:&If0Q!#A6&!|z32EQ1Z!|6%!#?b32]f5O2Q!#?]&Q1]Q2]!{:$Q!#?;$!#?-'!|Q$UQ2]!z],]!#?%/2^!#?%?e!|-S`Q2^!{TB_!{T@_!{T,_O1S2`!{T,]!#=1&2`!{Q0]Q!#=p-2`!{N0]O1S2a!sC/!{K6aO!#=k12b!{H1b!{H0b!{H&b!{H0!vw&!s-$!{H3c!{H%d!{H'dO1Q2c!wH%e!{H-e!s>'!{H&f!{H'f!sW+!x3&!s3$!{E/bQ2]!#=HE!#;F7!#;'12>Q1A!#;K&gQ!#:;$g!#:;5h!ym,h!#:;K!|9%!#:/R2\O3i261b!|`$6Q!#L&%PQ16!#L,$5f3!u#%i!s?$!|s,!|h7!#:U+f0!#:T%j!#:T+jO!#:T6k!#:T%k!s?3l!}D5l!}D;f0Q2l!vT,lf0!}B-m!}B?26!}BVm!}BBn!}B@n!}B,nO1S2o!}B,l!|`+o!}B0l!}B1o!}B0lO1S2p!sC/!}B6p!}B4q!}B1q!}B0q!}B&q!}B0!vv%2lf0!}@3r!}@%s!}@'sO1Q2r!wF%t!}@-t!s>'!}@&u!}@'u!sW+!x0%!s3%!}@/qQ2l!}@Zf2!u;-g!zf0!|j%S2v!zf,v!zf8w!}d&w!s?3x!z6,xf2!}cpQ!#;231M!s+$!}=12I!|51H!|5&^!#Y4&bO2Q2K!{k>!#C7Qf0Q2J!{jBy!{j@y!{j,yO1S2z!{j%!#BT'z!{e%!#BD'z!{X%!#B4'z!{K-!#Aw+{!{91{!{90{!{9&{!#@d$!zn$|!zn'|!#AR,}!zn-}!#AR1~!zn'~!#AR+!#AG1{!#AG6!zf@f2!#9#&<!zf;Q2<!zg%30!zg+30!zg73!v1$gQ3!#Na232!zg+32Q2<!zh+S33!zkq6!#Bw:!zk/f0Q2D!zVrQ1M!zWD34!zW?34!zW+34O1S35!zW135!zW135!zW135!zW736!zW036!zW/!s4%5!s-%!zW&37!zW&37!zW,38!zW,38!zW139!zW&39!zW;36!zWTQ1MQ!y3v!#R]4BQ1Cf3O1O1S3:!#di%O2S3;!{j1i!#UZ%!sP&<O2S3=!{v,=!{v8>O2Q3;Q3>!s?3?f!w1$@!#IJ+2iQ3?!|4,?Q2iO2Q3<!w%%AO1S3BO2S3C!te$!#K:3!#em35Q14O4Q1MO4S3D!#b'<PQ16f5!xu$f5!up%E!#SS&3F!{j<5!#SS9Q3E!v}65O1O1Q1A!t0'G!vz03E!vz&!sM$S3HO2S3I!vz,I!vz8JO2Q3GQ3J!s?3K!vd,KQ3EO2Q3H!vd%L!yc<S3!vF$N!}V@N!}V,NO1S3O!#As'3KO1S3P!}>&O!#Av-3K!#Ss&3Q!sF,!#Ay+!sa%RO1S3S!sF,!#A|43RO!#Te'3T!~;'U!~;1U!~;0U!~;&!s-$!w6'!v2+KQ3E!}G00S3V!~`%W!~`'WO1Q3V!v[%X!~`-X!s>'!~`&Y!~`'Y!sW+!wF'VO2S3Z!~k0UQ3K!~kSc!zh&7!zh%7!y^%[!z&67!z&'!sJ&\!z&1[!z&&!sM$S3]O2S3^!z&,^!z&8_O2Q3\Q3_!s?3`!z&,`Q3[O2Q3]!#B^i!~9'3D!v:6!#^G4!}bW2M!~X$2N!}N%!#^,+!s<$M!s<&!|L%!#:v?a!|F@a!|F,aO1S3b!|F%!|>+b!|>%!|-+b!|-%!{v+b!{v-!{a,c!{a1c!{a0c!{a&c!zN%!{<$!#TY&3d!{<-!#TY,3e!{<2!#TY&3f!sW-gQ!{42c!{472;!#\e73M!#\F7O3f0g00kRS3hQ1IQ1NO2Q2L!wr$!#88'!#7g2!#8D%!x_76!x_533!#5R=iO4S3j!x2@j!x2,jO1S3k!#5R+!wT$l!wr&k!#5R/2!#4`'m!sF,!#5R,!sA$nO1S3o!sF,!#5R5n!#5R,p!xo'!#PS03!#PS/!s4%5!s-&!#5R'!#ER%!s-$!#5R2!#PU$3!#PU&3sO1Q3!#PU$3!#PU,3t!s>'!y<&!#PU&3u!sW+!u@$2!s3$S3v!yD0qQ32!#5RZ8!#5R$8!#5-$w!#5R58!#5R&!sJ&x!#5R0w!#5R%!sM$S3yO2S3z!#5R+z!#5R7{O2Q3xQ3{!s?3|!#5R+|Q3wO2Q3y!#5RZ!#59F!{WQ!#58'6!#58$6!#580!s<$M!s<&!#KR$!#58?}!|+@}!|+,}O1S3~!#58%!{|'~!#58%m!s6,;O2Q!{\+~!#58-!{G'40!{G040!{G/!s4%5!s-%!zz&4!#vp&41!zz,42!zz,42!zz143!zz&43!zz,!zo140!zo7!#55:i!xQ&O3f0Q!#4z%!#yX>Q3Z!#EB%!x]027Q3gQ28Q3Z!#yN:29!vW$`!~;-!#<o&`Q3[!~;1O2S44!uh%5!v+-5O1Q!s>$!v+$!zU62Q3g!up2!#7h'O2!uWIK!uW;c!uW$K!uW>3`!u&%6!u&-6O1!s>%!u&>c!u&=n0112601!s@%pB2126!s:-0!s:'!#S@23@!#[,%2D!#SA$3B!|A%!#K>33!#K>,47!#K>;2i!#K'&48!~5<3!#So:3A!}eA49!}e?49!}e+49O1S4:!#:k+?O1S4;!}M%4:!#:k/?!#9y&4<!sF,!#:k,!sa$=O1S4>!sF,!#:k44=O!#:k'4?!~J'@!~J1@!~J0@!~J&!s-$!{V+!#P1&?Q2i!#:k14A!~o%B!~o'BO1Q4A!ye%C!ye-C!s>'!~o&D!~o'D!sW+!|v$?!s3$S4E!~z0@Q3?!#U+UL!#8rXS4F!#Am0!z]&3CQ47!#97FQ!z%UcQ2Mf3!#98$3!#980!s<$M!s<&!#TV$!zQ@G!zQ@G!zQ,GO1S4H!zQ%!zI+H!zI%!z9+H!z9%!z%+H!z%-!yl,I!yl1I!yl0I!yl&I!xY%!yG$!#?2&4J!yG-K!yG-K!yG2L!yG'L!yG,!y<2I!y<7!#989!w@%3A!y6D!xw0S4MO3e!#hQ%3?Q1!uB$NQ2DO2g00klQ4NO1O!#5+<1OQ4NQ1^Q1M!#>O$!#59,47Q!z74!t>&`g00lLQ1_!t'%SQ2iO1g00lnQ2ig00nHQ1;Q1?O2Q17!yo$;O!$D?$4!s<0@O2pB1000!s+%!sH';O2S4Og00o0S4Pg00oL!sv%f1O3pB0000i272HapB0127Q4OQ4P!sc'!sz/127!xc$0g010!s'$PS4Qg011<g011hS4R!sC%2QS4S!s1%3:S4TQ!s%$g013YS4UO1O1S4V!yz%R!xJ$S!s+$VO2!s1'UO2O3O3g0148O2g014dQ4QO1!s9$5D!s2$g015d!t4%6BQ10f2O2f1g016`!}9$O4g017>!s2$g017\S4Wg018@S4X!s;'8kS4Yg019JS4ZQ4Zg019jS4[g01:JS4\Q!sQ&Q4YQ!sG$Q!sB%nS4]!tI%;YS4^!v5$:O2S4_g01<<S4`g01<c!sI%=FS4a!sI$;!uB$=iQ1>O1O3S4b!ts$>GS4cO7Q1kQ4ZO1Q4W!tF:>gS4d!sB7Q!ty9Q!tt$Q!tL&!{5$eg01?KS4fQ!u,&!$Ir%2S4gO4Q!tV$!ssAgQ4fQ4_!sS&!u,/!tiWeQ4fg01@2!s4$_Q4gO3S4h!tYIhQ4`Q4b!tY+O8O8g01@U!s[,[!w9$A7f0f!#BI$HQ1MO2!}z$Hg01Aif!yP$Q1MO3dg01BU!vK%f1O3O4i284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!|Y$;i2<4__x2!s4$<!|J%Q17f0!|f$Q1!}{&!tM%3f2f!#}|%!~;+Pf2f3O2S4i!~D%4i!s`$!~F1!}P$;!s+$<f0!$?L%!$?Z%f4f5O4i2=7__arith!tu$=i2>6__sat0!s6$>i2?!s6%!#C>$?O2O6Q1JQ!#i@-4jg01C4!vW%Q4jQ2DO3!tw$A!$M4$K!te'!s;&3O1Q3:!w1'Q1J!$=z-!sd$!sU%g01CO!t9/f0O4O6Q1uQ1Rg01Co!$'N$!$Qj$s!s+-:O1!s$-2Q1t!x[$EQ!sn$!#7N%g01G4f3Q1_f4O3!#7\$g01H\f4f3!#7?$!#>33g01J:f3O1g01KX!st$!#9#50O3ei2@2Hh!xO$@i2A3Hss!s3$Ai2B3Hb!s3%B!s+$1i2C2m!$,}$Co").
Qed.

Lemma slast_range : forall s, slast s = 0 \/ slast s = 1.
Proof.
  intros s. unfold slast. destruct (sall s); [right | left]; reflexivity.
Qed.


Section LoopB.
Variables (ws hs PBL ILEN OCAP : Z).
Variables (flush mb : Z).
Hypothesis Hflush : 0 <= flush <= 5.
Hypothesis Hmb : 0 <= mb < 2 ^ 18.
Hypothesis Hf4 : flush = Z_FINISH.
Local Notation outlen st := (Z.of_nat (length (cs_out_rev st))).

Definition tripB_ok (s : deflate_state) : Prop :=
  let len := slen s in
  let left := sleft s in
  let s1 := tr_stored_block s None 0 (slast s) in
  let s2 := hdr4 s1 len in
  let s3 := flush_pending s2 in
  let L := sL s in
  let s4 := (if negb (left =? 0) then awpost s3 L else s3) in
  let len' := (if negb (left =? 0) then len - L else len) in
  tripA_wf s /\ BINV PBL s /\ 4 <= ds_pending s1 <= PBL /\ fp_ok PBL OCAP s2
  /\ (left <> 0 -> winA_ok ws OCAP s3 L) /\ rdA_ok ILEN OCAP s4 len'.

Fixpoint loopB_ok (fuel : nat) (s : deflate_state) : Prop :=
  match fuel with
  | O => tripA_wf s /\ cs_avail_out (ds_strm s) < hdrb s
  | Datatypes.S f => tripA_wf s /\ (hdrb s <= cs_avail_out (ds_strm s) ->
      tripB_ok s /\ (sbrkB mb s = false -> slast s = 0 -> loopB_ok f (tripB s)))
  end.

Lemma loopB_model : forall fuel s,
  0 <= ds_block_start s <= ds_strstart s -> ds_strstart s < 2 ^ 32 ->
  deflate_stored_loop (Datatypes.S fuel) s Z_FINISH mb =
    (if cs_avail_out (ds_strm s) <? hdrb s then (s, 0)
     else if sbrkB mb s then (s, 0)
     else if slast s =? 0 then deflate_stored_loop fuel (tripB s) Z_FINISH mb else (tripB s, slast s)).
Proof.
  intros fuel s Hbs Hss. cbn [deflate_stored_loop].
  destruct (Z.ltb_spec (cs_avail_out (ds_strm s)) (hdrb s)) as [C|C].
  - rewrite (body_brkA Z_FINISH mb s C). reflexivity.
  - rewrite (body_eqB mb s Hbs Hss C). destruct (sbrkB mb s); reflexivity.
Qed.

End LoopB.
