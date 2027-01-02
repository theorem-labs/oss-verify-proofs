(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk
  TreeModel FillWinModel SendModel BitsModel AdlerModel ZChkAdl SymEx2Expr RefFlushPend1 RefDeflStored2 RefDeflStored3 RefDeflStored4.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_c_RefDeflStored5 () := KReplay.lz_vm "##hWI47Corelib7Numbers7BinNums1Z00I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00!tM,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!u+?1C!u+s>ds_block_start!t-t;ds_str!t'%!um=!sB=3pow!v2@2!sD=8positive!sKI3!utg>RefDeflStored24hdrb!vtt<cs_avail_ou!wzu7!wz%mC!{$78eq_ind_r!{F82eq!{`49Datatypes4prod!sF?bool!|,>3ltbK!t'A1K!t'A1C!sF<andb!tI=su!sC>add!wLg6ZIface6wrap32!}Bu!yL+in!t't:MAX_STORED!w%<3or!vc>eqb!wc=negb!w%n8Z_FINISH!szn:Z_NO_FLUSH!{$>e!~lu?set!#7k~e8set!~p%!t$f9!t$&Lz=flush_pending!v5y!t'&_buf!t/g5Trees?tr_stored!w=%!#3z;6option02!y}n7arr_set!#>Iw!vMr!#3$0!t-,!v,n5wrap8!#=uF1!}L<6shiftr!sF<4lno!w6vcset_tota!#=]x!t-%!#>e}cs_emit!x;n9!{B$lice!t|t9ds_window!t~n6wrap64!t{t<cs!y/q!#6s+8read_bufK!s}p6rb_dst!#H7-!#B^7!#5`g!#H215sleft!t#v4slenK!#Ff:1C4!#36%4Bool!s'$<andb_false_!#3V<8eqb_refl!|Io!#Dc$_id!tE<>pow_pos_nonneg!#I774True!#HQ=:pow!sf&!xX=list02I!v='9micromega:ZM!s1';!t#%!uk$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK!zr=3nat!sEC1!u2N1!vRB1I!sFA!vF76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!w5C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!wX8!t|34K!t|L!su77EnvRing5PExpr!zRF3Op205!spE7!sIE1!#X]=N!#7#>!v[$!v;G5!uEI3!tzE4!xX<8B!t<&!sH6!|M-CZ!sT$Checker_sound!sXA=!sX0!sR6!{=&4find!#X175proj2!#D\<ltb_g!#@0t;ds_bi_valid!#:ku:hdrb_!s@$!t+g:!u1&BlkC!#d$+!#M&$ody!u7u45sbrkB!t#u55tripB!u$xlast".
Ltac2 kr_t_RefDeflStored5 () := KReplay.lz_vm "##nHC:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel6ZIface3arrC47Corelib4Init5Logic8eq_ind_r!t;g<DeflateState>ds_block_start!t-t;ds_str!t'%56Stdlib6ZArith6BinInt1Z2leI!um73and00K!sA+7Numbers7BinNums8positive02!sK=1Z02!tH<3pow!te>!v-h>Ref!v1#Stored24hdrb!w-t7!w-%m!t#t<cs_avail_out!wl29Datatypes4prod00!w-=ltb!sC=sub!|Tn6wrap32!{1u!v$+in!uB=add!sC=eqbC!va<neg!sD>and!sD=3orbK!sC;6option0!v0u:ds_pending!x-n5!x-#8!~TG1!w0<4lno!}sh9!uf&Lz8read_buf!~rwslen!s~v5sleft!#6Z72eq!#6Y-!s@21C4!vx&4Bool!s'$<!zA#_false_r!w@<8eqb_refl!sH<>pow_pos_nonneg!sN<:!sN#!sJ%!{B<3nat02K!t{'9micromega=RingM!s4'5Psatz!sOM6!sO6:Z!sL+;!tx%!wj$!#9q-!}j3list01!sFB2I!sFA0!tZ66VarMap1!ur9!sD,1!sD@3I!sD?0I!vKC7Formula!tq87Env!sT#5PExpr!tv8!sI21!#=Z=N!sgG7K!u$L1!stE4C!sI55Tauto8B!sm&C!y<@=Z!sT$CheckerC!w2<4find!sqAC!sq0_sound!#6pm9!#;x$_i!#:Y<6ltb_ge!#Et75proj2!#Diwbi_val!tf?shiftr!#6:u:hdrb_!s@$!t+g:!uQ&BlkCd!s1%_s!t8$_body!u7u45sbrkBc!t#t55tripB!u$xlastK!#E;@1!tGg5T!s<#?tr!wJ+lock!{%t>!#AW+!#>xj!}i&7arr_se!#Not?set!u&s!#A{+=flush!#Dcn!u309ds_window!#5tn!w1$lice!t~t7cs_emi!x4u>c!x5#!#Nv'!t-t<cs_tota!t+l!#Nz-64!v-z!u$p!t-08!t,#!#T-w!}F$!#Z@,K!#?|;G!#@k&4!sJF5!sJF8!#YK?1I!uas=!#;^+ate00I!tM?0!#G]<bool!#LJ3!sF31!wpt:MAX_STORED!tJB2!#E1;5eKind!uQ=uni!#J08!se%4kind!#K8>!sf$1!#GNC3Op203!#T1F3!~[n8Z_FINISH!szn:Z_NO_FLUSHK!#:ho6rb_d!#N}5!#G9$4True!#MY7!#PU:0!#RB@1!#QHM!xNJ5!#Un8or!#Un:or!#RK3!s@,!#Z&<8ltb_spec!{=<8Bool!w+#00!xig!#E+039body_brkA!#G2u8!t'$eq!#G5g!#JB=loopI!y8@0".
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
  ltac2:(KReplay.run1z (kr_c_RefDeflStored5 ()) [] "#$Ump%1p%2p%3p%4p'2g0000S10g000NS11g001oS12g002JS13g002fS14g003DS15f0O1O2Q13Q!s2%g004dS16!s>%O2g006AS17Q16f1!sE$6]g007:S18g007XS19g008=S1:O1O1S1;Q18Q19!s%1!sB&<O1S1=!s2%>O1S1?O2S1@!tO$g008bS1Af2!t5$::S1Bg00;XS1Cf2O1O1!t\$=1S1DQ10Q1Af3O1Q!ua$=OS1Eg00=iS1FQ1FQ11Q10O2S1Gg00>IS1HO2S1IQ1HQ1Ig00>iS1JQ1BQ1Cf4!t^%Kf0!t/$?FS1LQ1G!sR$L!sp%f4Q14O4g00?fS1MO4S1N!sr+@FS1OQ1J!s7$0Q1Jg00@dS1PQ!sz%S1Q!sA/AAS1Rg00A^S1SQ1PQ16f4O1Q15!tX$2S1TO1S1Ug00C0S1V!tq-WO2S1Xg00DMS1YO2Q1SQ1XO1Q1Yn010!s#$2!xo%ZO2Q1QQ1Z!s?3[f5!u]$EiS1\Q1\Q1Og00FFS1]Q1[Q14!sD$FcS1^Q1]g00GAS1_Q1_O2S1`O1S1aO2Q1]Q1_g00HUO2S1bO2Q1^!sp%IkS1cQ1UQ1[!sN&P!s~$UO2Q1WO2O2S1d!yr%Q1N!wr+Q!wc&G!so$]!sg$4O2O1S1e!wM+g00JHS1fg00KiS1gg00MCS1hg00N_S1ig00P@S1jf4g00QZS1kQ10O1Q14!wG'OQ1`Q1dO2!zc$:!sB$!v@1O4S1lg00R<S1m!sZ$!s+3g00SOS1nQ1lO1Q1Pg00ToS1o!s6$S1p!t%$!{P$q!vj$VKS1rQ1[O1O4!v+$pQ!|J$W\S1s!|%+tO2Q1rg00XAS1u!vQ$8Q1=O1S1vO2!sb/;!sP+aS1w!t#$S1x!t+0!s|%2Q1rQ1u!y<$xO1Q!so'!vu%yg00Y?S1zg00Z_S1{g00\?S1|Q1CQ1y!};$]XS1}!ui%^mS1~!s>$Q15!s-&!{;&!xN,[Q1U!vm-100S20O4O2S21!tk$BQ21O1Q20!xw$22g00`HS23Q!{y$aZS24Q22!sH'!y<$S25Q1RQ15Q25!sa+!yl&!s3$4!y6+Q1yQ1[O!x@/101Q!~,4!s2$1!z$%f0!z#'26!zL-1g00c8S27f1g00dOS28f0O3Q1gf1Q1zQ1{Q1Cf1O!uM'!s3%O1S29f2!u,%:Q!uN$Q24Q2:O1!s=$!uH$i201xi211si221zn20011!z;$120121122f1!}n22;!{%1OQ1cQ!#3F'6!#3F$6O1O2S2<O1S2=!we-!tp'6!tp%>f!tn$?!sH-RQ2=Q!#3r$!sK&@O2S2AQ!#3m&2A!#3m62BO2Q2?Q2B!s?3C!~[+2CQ2=O2Q2@O!v7$!}0>g00efS2DO4i233len!v901!s%$3!s[0!vE1!zQ%IQ!#750!uv$KQ1A!#6^%2E!uo01TQ1WO2S2F!uc,F!uc8GO2Q2EQ2G!s?3Hf5O2S2I!#5[$!w`$TQ2H!uy,HQ1T!#5V+2JO1S2K!#5W%!z[5!zC,!#5i0T!zh+L!sT-fQ1gQ1hQ1iQ1jf4Q!#5K7cg00fFS2Mf4!~7$g_S2N!v-%!tr'!s5$Q!sH%!tz+!#5}>2OQ!#5x9Q1nQ2O!|&&o!s1$S2PQ1q!#4A$2HO1S2Q!#4^$2PQ!#5R%Q1u!vH$v!uZ%R!sF,!#5H$Q1w!sa&SO1S2T!sF,!#5F42S!#5F'S2U!#5I%2V!}p'|Q1CQ2VO1Q1}!t~$~!s4&5!s-&!y6'!x$'!s-$!#502W!#50$X!#50&XO1Q2!xQ&Y!~[-Y!s>'!#4~%Z!#4~&Z!sW+!y<&2!zG$[!#5%-2VQ2H!#5%32;i242s4i254len'!#3J24125!u<&2J!x3>Q2D!t&0001S2\O3pB0122Q1DQ1HQ2!s+$1E!#=:&If0Q!#A6&!|z32EQ1Z!|6%!#?b32]f5O2Q!#?]&Q1]Q2]!{:$Q!#?;$!#?-'!|Q$UQ2]!z],]!#?%/2^!#?%?e!|-S`Q2^!{TB_!{T@_!{T,_O1S2`!{T,]!#=1&2`!{Q0]Q!#=p-2`!{N0]O1S2a!sC/!{K6aO!#=k12b!{H1b!{H0b!{H&b!{H0!vw&!s-$!{H3c!{H%d!{H'dO1Q2c!wH%e!{H-e!s>'!{H&f!{H'f!sW+!x3&!s3$!{E/bQ2]!#=HE!#;F7!#;'12>Q1A!#;K&gQ!#:;$g!#:;5h!ym,h!#:;K!|9%!#:/R2\O3i261b!|`$6Q!#L&%PQ16!#L,$5f3!u#%i!s?$!|s,!|h7!#:U+f0!#:T%j!#:T+jO!#:T6k!#:T%k!s?3l!}D5l!}D;f0Q2l!vT,lf0!}B-m!}B?26!}BVm!}BBn!}B@n!}B,nO1S2o!}B,l!|`+o!}B0l!}B1o!}B0lO1S2p!sC/!}B6p!}B4q!}B1q!}B0q!}B&q!}B0!vv%2lf0!}@3r!}@%s!}@'sO1Q2r!wF%t!}@-t!s>'!}@&u!}@'u!sW+!x0%!s3%!}@/qQ2l!}@Zf2!u;-g!zf0!|j%S2v!zf,v!zf8w!}d&w!s?3x!z6,xf2!}cpQ!#;231M!s+$!}=12I!|51H!|5&^!#Y4&bO2Q2K!{k>!#C7Qf0Q2J!{jBy!{j@y!{j,yO1S2z!{j%!#BT'z!{e%!#BD'z!{X%!#B4'z!{K-!#Aw+{!{91{!{90{!{9&{!#@d$!zn$|!zn'|!#AR,}!zn-}!#AR1~!zn'~!#AR+!#AG1{!#AG6!zf@f2!#9#&<!zf;Q2<!zg%30!zg+30!zg73!v1$gQ3!#Na232!zg+32Q2<!zh+S33!zkq6!#Bw:!zk/f0Q2D!zVrQ1M!zWD34!zW?34!zW+34O1S35!zW135!zW135!zW135!zW736!zW036!zW/!s4%5!s-%!zW&37!zW&37!zW,38!zW,38!zW139!zW&39!zW;36!zWTQ1MQ!y3v!#R]4BQ1Cf3O1O1S3:!#di%O2S3;!{j1i!#UZ%!sP&<O2S3=!{v,=!{v8>O2Q3;Q3>!s?3?f!w1$@!#IJ+2iQ3?!|4,?Q2iO2Q3<!w%%AO1S3BO2S3C!te$!#K:3!#em35Q14O4Q1MO4S3D!#b'<PQ16f5!xu$f5!up%E!#SS&3F!{j<5!#SS9Q3E!v}65O1O1Q1A!t0'G!vz03E!vz&!sM$S3HO2S3I!vz,I!vz8JO2Q3GQ3J!s?3K!vd,KQ3EO2Q3H!vd%L!yc<S3!vF$N!}V@N!}V,NO1S3O!#As'3KO1S3P!}>&O!#Av-3K!#Ss&3Q!sF,!#Ay+!sa%RO1S3S!sF,!#A|43RO!#Te'3T!~;'U!~;1U!~;0U!~;&!s-$!w6'!v2+KQ3E!}G00S3V!~`%W!~`'WO1Q3V!v[%X!~`-X!s>'!~`&Y!~`'Y!sW+!wF'VO2S3Z!~k0UQ3K!~kSc!zh&7!zh%7!y^%[!z&67!z&'!sJ&\!z&1[!z&&!sM$S3]O2S3^!z&,^!z&8_O2Q3\Q3_!s?3`!z&,`Q3[O2Q3]!#B^i!~9'3D!v:6!#^G4!}bW2M!~X$2N!}N%!#^,+!s<$M!s<&!|L%!#:v?a!|F@a!|F,aO1S3b!|F%!|>+b!|>%!|-+b!|-%!{v+b!{v-!{a,c!{a1c!{a0c!{a&c!zN%!{<$!#TY&3d!{<-!#TY,3e!{<2!#TY&3f!sW-gQ!{42c!{472;!#\e73M!#\F7O3f0g00i7S3hQ1IQ1NO2Q2L!wr$!#88'!#7g2!#8D%!x_76!x_533!#5R=iO4S3j!x2@j!x2,jO1S3k!#5R+!wT$l!wr&k!#5R/2!#4`'m!sF,!#5R,!sA$nO1S3o!sF,!#5R5n!#5R,p!xo'!#PS03!#PS/!s4%5!s-&!#5R'!#ER%!s-$!#5R2!#PU$3!#PU&3sO1Q3!#PU$3!#PU,3t!s>'!y<&!#PU&3u!sW+!u@$2!s3$S3v!yD0qQ32!#5RZ8!#5R$8!#5-$w!#5R58!#5R&!sJ&x!#5R0w!#5R%!sM$S3yO2S3z!#5R+z!#5R7{O2Q3xQ3{!s?3|!#5R+|Q3wO2Q3y!#5RZ!#59F!{WQ!#58'6!#58$6!#580!s<$M!s<&!#KR$!#58?}!|+@}!|+,}O1S3~!#58%!{|'~!#58%m!s6,;O2Q!{\+~!#58-!{G'40!{G040!{G/!s4%5!s-%!zz&4!#vp&41!zz,42!zz,42!zz143!zz&43!zz,!zo140!zo7!#55:i!xQ&O3f0Q!#4z%!#yX>Q3Z!#EB%!x]027Q3gQ28Q3Z!#yN:29!vW$`!~;-!#<o&`Q3[!~;1O2S44!uh%5!v+-5O1Q!s>$!v+$!zU62Q3g!up2!#7h'O2!uWIK!uW;c!uW$K!uW>3`!u&%6!u&-6O1!s>%!u&>c!u&=n0112601!s@%pB2126!s:-0!s:'!#S@23@!#[,%2D!#SA$3B!|A%!#K>33!#K>,47!#K>;2i!#K'&48!~5<3!#So:3A!}eA49!}e?49!}e+49O1S4:!#:k+?O1S4;!}M%4:!#:k/?!#9y&4<!sF,!#:k,!sa$=O1S4>!sF,!#:k44=O!#:k'4?!~J'@!~J1@!~J0@!~J&!s-$!{V+!#P1&?Q2i!#:k14A!~o%B!~o'BO1Q4A!ye%C!ye-C!s>'!~o&D!~o'D!sW+!|v$?!s3$S4E!~z0@Q3?!#U+UL!#8rXS4F!#Am0!z]&3CQ47!#97FQ!z%UcQ2Mf3!#98$3!#980!s<$M!s<&!#TV$!zQ@G!zQ@G!zQ,GO1S4H!zQ%!zI+H!zI%!z9+H!z9%!z%+H!z%-!yl,I!yl1I!yl0I!yl&I!xY%!yG$!#?2&4J!yG-K!yG-K!yG2L!yG'L!yG,!y<2I!y<7!#989!w@%3A!y6D!xw0S4MO3e!#hQ%3?Q1!uB$NQ2DO2g00iQQ4NO1O!#5+<1OQ4NQ1^Q1M!#>O$!#59,47Q!z74!t>&`g00j1Q1_!t'%SQ2iO1g00jSQ2ig00khQ1;Q1?O2Q17!yo$;O!$D?$4!s<0@O2pB1000!s+%!sH';O2S4Og00lPS4Pg00ll!sv%f1O3pB0000i272HapB0127Q4OQ4P!sc'!sz/127!xc$0g00mPg00n0S4Qg00n\g00oHS4R!sC$101S4S!s1&ZS4TQ!s%$g0119S4UO1O1S4V!yz%R!xJ$S!s+$VO2!s1'UO2O3O3g011XO2g012DQ4QO1!s9$2d!s2$g013D!t4%3bQ10f2O2f1g014@!}9$O4g014^!s2$g015<S4Wg015`S4X!s;'6KS4Yg016jS4ZQ4Zg017JS4[g017jS4\Q!sQ&Q4YQ!sG$Q!sB$8NS4]!tI%99S!t2$Q1:O2S4_g019\S4`g01:C!sI%:fS4a!sI$;!uB$;IQ1>O1O3S4b!ts$;gS4cO7Q1kQ4ZO1Q4W!tF:<GS4d!sB7Q!ty9Q!tt$Q!tL&!{5$eg01<kS4fQ!u,&!$Ir%2S4gO4Q!tV$!ssAgQ4fQ4_!sS&!u,/!tiWeQ4fg01=!xw%_Q4gO3S4h!tYIhQ4`Q4b!tY+O8O8g01>5!s[,[!w9$>Wf0f!#BI$HQ1MO2!}z$Hg01?If!yP$Q1MO3dg01@5!vK%f1O3O4i284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!|Y$;i2<4__x2!s4$<!|J%Q17f0!|f$Q1!}{&!tM%3f2f!#}|%!~;+Pf2f3O2S4i!~D%4i!s`$!~F1!}P$;!s+$<f0!$?L%!$?Z%f4f5O4i2=7__arith!tu$=i2>6__sat0!s6$>i2?!s6%!#C>$?O2O6Q1JQ!#i@-4jg01@T!vW%Q4jQ2DO3!tw$A!$M4$K!te'!s;&3O1Q3:!w1'Q1J!$=z-!sd$!sU%g01@o!t9/f0O4O6Q1uQ1Rg01AO!$'N$!$Qj$s!s+-:O1!s$-2Q1t!x[$Bl!sn$!#7N%g01DJf3Q1_f4O3!#7\$g01Emf4f3!#7?$!#>33g01GFf3O1g01H_!st$!#9#50O3ei2@2Hh!xO$@i2A3Hss!s3$Ai2B3Hb!s3%B!s+$1i2C2m!$,}$Co").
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
