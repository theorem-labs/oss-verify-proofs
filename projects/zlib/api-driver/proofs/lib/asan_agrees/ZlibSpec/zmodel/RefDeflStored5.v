(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk
  TreeModel FillWinModel SendModel BitsModel AdlerModel ZChkAdl SymEx2Expr RefFlushPend1 RefDeflStored2 RefDeflStored3 RefDeflStored4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_c_RefDeflStored5 () := KReplay.lz_vm "##h1I47Corelib7Numbers7BinNums1Z00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00!tL,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!u'?1C!u'r>ds_block_start!t,s;ds_str!t&%!uk=!sB=3pow!v0@2!sD=8positive!sKI3!usf>RefDeflStored24hdrb!vrs<cs_avail_ou!wwt7!ww%mC!z{78eq_ind_r!{A82eq!{[49Datatypes4prod!sF?bool!|$>3ltbK!t'A1K!t'A1C!sF<andb!tI=su!sC>add!wKf6ZIface6wrap32!}=t!yI+in!t&s:MAX_STORED!v~<3or!v`>eqb!w`=negb!v~m8Z_FINISH!sym:Z_NO_FLUSH!z{>e!~et?set!#7a~8set!~i%!t#e9!t#&Lz=flush_pending!v2x!t&&_buf!t-f5Trees?tr_stored!w9%!#3p;6option02!ywm7arr_set!#>9v!vJq!~v1!t,,!v&m5wrap8!#=dF1!}C<6shiftr!sF<4lno!w3ucset_tota!#=Mw!t,%!#>T|cs_emit!x7m9!{;$lice!tzs9ds_window!t|m6wrap64!tys<cs!y%p!#6e+8read_bufK!s|o6rb_dst!#Gu-!#BG7!#5Sf!#Gp15sleft!s~u4slenK!#FM:1C4!#3'%4Bool!s'$<andb_false_!#3K<8eqb_refl!|An!#DJ$_id!tD<>pow_pos_nonneg!#Hu74True!#H7=:pow!sf&!xU=list02I!v<'9micromega:ZM!s1';!t#%!uj$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK!zo=3nat!sEC1!u2N1!vRB1I!sFA!vF76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!w5C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!wX8!t|34K!t|L!su77EnvRing5PExpr!zRF3Op205!spE7!sIE1!#X@=N!#6|>!v[$!v;G5!uEI3!tzE4!xX<8B!t<&!sH6!|M-CZ!sT$Checker_sound!sXA=!sX0!sR6!{=&4find!#Wo75proj2!#DP<ltb_g!#@$s;ds_bi_valid!#:ht:hdrb_!s@$!t'f:!u/&BlkC!#c^+!#Lo$ody!u5t45sbrkB!s~t55tripB!t~wlast".
Ltac2 kr_t_RefDeflStored5 () := KReplay.lz_vm "##mvC:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel6ZIface3arrC47Corelib4Init5Logic8eq_ind_r!t:f<DeflateState>ds_block_start!t,s;ds_str!t&%56Stdlib6ZArith6BinInt1Z2leI!uk73and00K!sA+7Numbers7BinNums8positive02!sK=1Z02!tH<3pow!te>!v,g>Ref!v0#Stored24hdrb!w+s7!w+%m!s~s<cs_avail_out!wi29Datatypes4prod00!w'=ltb!sC=sub!|Nm6wrap32!{+t!u~+in!u@=add!sC=eqbC!v_<neg!sD>and!sD=3orbK!sC;6option0!v/t:ds_pending!x'm5!x'#8!~MG1!w-<4lno!}lg9!ud&Lz8read_buf!~jvslen!s}u5sleft!#6P72eq!#6O-!s@21C4!vu&4Bool!s'$<!z<#_false_r!w=<8eqb_refl!sH<>pow_pos_nonneg!sN<:!sN#!sJ%!{=<3nat02K!t{'9micromega=RingM!s4'5Psatz!sOM6!sO6:Z!sL+;!tx%!wi$!#9g-!}e3list01!sFB2I!sFA0!tZ66VarMap1!ur9!sD,1!sD@3I!sD?0I!vKC7Formula!tq87Env!sT#5PExpr!tv8!sI21!#=P=N!sgG7K!u$L1!stE4C!sI55Tauto8B!sm&C!y<@=Z!sT$CheckerC!w2<4find!sqAC!sq0_sound!#6ll9!#;q$_i!#:S<6ltb_ge!#Eg75proj2!#D]vbi_val!te?shiftr!#67t:hdrb_!s@$!t'f:!uO&BlkCd!s1%_s!t7$_body!u5t45sbrkBc!s~s55tripB!t~wlastK!#E,@1!tFf5T!s<#?tr!wF+lock!zzs>!#AJ+!#>mi!}`&7arr_se!#NZs?set!u$r!#Am+=flush!#DSm!u109ds_window!#5gm!w,$lice!t|s7cs_emi!x/t>c!x0#!#N_'!t,s<cs_tota!t'k!#Nb-64!v'y!t~o!t,08!t+#!#Sjv!}<$!#Yx,K!#?g;G!#@V&4!sJF5!sJF8!#Y+?1I!u`r=!#;L+ate00I!tL?0!#GG<bool!#L43!sF31!wns:MAX_STORED!tIB2!#Dr;5eKind!uP=uni!#Iq8!se%4kind!#Jy>!sf$1!#G7C3Op203!#SoF3!~Um8Z_FINISH!sym:Z_NO_FLUSHK!#:Zn6rb_d!#Nc5!#Fx$4True!#M?7!#P;:0!#R$@1!#Q-M!xKJ5!#UT8or!#UT:or!#R13!s@,!#Ye<8ltb_spec!{:<8Bool!w+#00!xgf!#Dp039body_brkA!#Ftt8!t&$eq!#Fwf!#J%=loopI!y5@0".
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
  ltac2:(KReplay.run1z (kr_c_RefDeflStored5 ()) [] "#$Ump%1p%2p%3p%4p'2g0000S10g000NS11g001nS12g002IS13g002eS14g003CS15f0O1O2Q13Q!s2%g004bS16!s>%O2g006>S17Q16f1!sE$6Zg0077S18g007US19g008:S1:O1O1S1;Q18Q19!s%1!sB&<O1S1=!s2%>O1S1?O2S1@!tO$g008_S1Af2!t5$:6S1Bg00;SS1Cf2O1O1!t\$<kS1DQ10Q1Af3O1Q!ua$=IS1Eg00=cS1FQ1FQ11Q10O2S1Gg00>CS1HO2S1IQ1HQ1Ig00>cS1JQ1BQ1Cf4!t^%Kf0!t/$?@S1LQ1G!sR$L!sp%f4Q14O4g00?`S1MO4S1N!sr+@@S1OQ1J!s7$0Q1Jg00@^S1PQ!sz%S1Q!sA/A;S1Rg00AXS1SQ1PQ16f4O1Q15!tX$2S1TO1S1Ug00BiS1V!tq-WO2S1Xg00DES1YO2Q1SQ1XO1Q1Yn010!s#$2!xo%ZO2Q1QQ1Z!s?3[f5!u]$E`S1\Q1\Q1Og00F=S1]Q1[Q14!sD$FZS1^Q1]g00G8S1_Q1_O2S1`O1S1aO2Q1]Q1_g00HKO2S1bO2Q1^!sp%I`S1cQ1UQ1[!sN&P!s~$UO2Q1WO2O2S1d!yr%Q1N!wr+Q!wc&G!so$]!sg$4O2O1S1e!wM+g00J=S1fg00K]S1gg00M6S1hg00NQS1ig00P1S1jf4g00QJS1kQ10O1Q14!wG'OQ1`Q1dO2!zc$:!sB$!v@1O4S1lg00QlS1m!sZ$!s+3g00S>S1nQ1lO1Q1Pg00T]S1o!s6$S1p!t%$!{P$q!vj$V8S1rQ1[O1O4!v+$pQ!|J$WHS1s!|%+tO2Q1rg00WmS1u!vQ$8Q1=O1S1vO2!sb/;!sP'XMS1w!t#$S1x!t+0!s|%2Q1rQ1u!y<$xO1Q!so'!vu%yg00XkS1zg00ZJS1{g00[iS1|Q1CQ1y!};$]AS1}!ui%^US1~!s>$Q15!s-&!{;&!xN,[Q1U!vm-100S20O4O2S21!tk$BQ21O1Q20!xw$22g00_oS23Q!{y$a@S24Q22!sH'!y<$S25Q1RQ15Q25!sa+!yl&!s3$4!y6+Q1yQ1[O!x@/101Q!~,4!s2$1!z$%f0!z#'26!zL-1g00b]S27f1g00d3S28f0O3Q1gf1Q1zQ1{Q1Cf1O!uM'!s3%O1S29f2!u,%:Q!uN$Q24Q2:O1!s=$!uH$i201xi211si221zn20011!z;$120121122f1!}n22;!{%1OQ1cQ!#3F'6!#3F$6O1O2S2<O1S2=!we-!tp'6!tp%>f!tn$?!sH-RQ2=Q!#3r$!sK&@O2S2AQ!#3m&2A!#3m62BO2Q2?Q2B!s?3C!~[+2CQ2=O2Q2@O!v7$!}0>g00eIS2DO4i233len!v901!s%$3!s[0!vE1!zQ%IQ!#750!uv$KQ1A!#6^%2E!uo01TQ1WO2S2F!uc,F!uc8GO2Q2EQ2G!s?3Hf5O2S2I!#5[$!w`$TQ2H!uy,HQ1T!#5V+2JO1S2K!#5W%!z[5!zC,!#5i0T!zh+L!sT-fQ1gQ1hQ1iQ1jf4Q!#5K7cg00eiS2Mf4!~7$gAS2N!v-%!tr'!s5$Q!sH%!tz+!#5}>2OQ!#5x9Q1nQ2O!|&&o!s1$S2PQ1q!#4A$2HO1S2Q!#4^$2PQ!#5R%Q1u!vH$v!uZ%R!sF,!#5H$Q1w!sa&SO1S2T!sF,!#5F42S!#5F'S2U!#5I%2V!}p'|Q1CQ2VO1Q1}!t~$~!s4&5!s-&!y6'!x$'!s-$!#502W!#50$X!#50&XO1Q2!xQ&Y!~[-Y!s>'!#4~%Z!#4~&Z!sW+!y<&2!zG$[!#5%-2VQ2H!#5%32;i242s4i254len'!#3J24125!u<&2J!x3>Q2D!t&0001S2\O3pB0122Q1DQ1HQ2!s+$1E!#=:&If0Q!#A6&!|z32EQ1Z!|6%!#?b32]f5O2Q!#?]&Q1]Q2]!{:$Q!#?;$!#?-'!|Q$UQ2]!z],]!#?%/2^!#?%?e!|-S`Q2^!{TB_!{T@_!{T,_O1S2`!{T,]!#=1&2`!{Q0]Q!#=p-2`!{N0]O1S2a!sC/!{K6aO!#=k12b!{H1b!{H0b!{H&b!{H0!vw&!s-$!{H3c!{H%d!{H'dO1Q2c!wH%e!{H-e!s>'!{H&f!{H'f!sW+!x3&!s3$!{E/bQ2]!#=HE!#;F7!#;'12>Q1A!#;K&gQ!#:;$g!#:;5h!ym,h!#:;K!|9%!#:/R2\O3i261b!|`$6Q!#L&%PQ16!#L,$5f3!u#%i!s?$!|s,!|h7!#:U+f0!#:T%j!#:T+jO!#:T6k!#:T%k!s?3l!}D5l!}D;f0Q2l!vT,lf0!}B-m!}B?26!}BVm!}BBn!}B@n!}B,nO1S2o!}B,l!|`+o!}B0l!}B1o!}B0lO1S2p!sC/!}B6p!}B4q!}B1q!}B0q!}B&q!}B0!vv%2lf0!}@3r!}@%s!}@'sO1Q2r!wF%t!}@-t!s>'!}@&u!}@'u!sW+!x0%!s3%!}@/qQ2l!}@Zf2!u;-g!zf0!|j%S2v!zf,v!zf8w!}d&w!s?3x!z6,xf2!}cpQ!#;231M!s+$!}=12I!|51H!|5&^!#Y4&bO2Q2K!{k>!#C7Qf0Q2J!{jBy!{j@y!{j,yO1S2z!{j%!#BT'z!{e%!#BD'z!{X%!#B4'z!{K-!#Aw+{!{91{!{90{!{9&{!#@d$!zn$|!zn'|!#AR,}!zn-}!#AR1~!zn'~!#AR+!#AG1{!#AG6!zf@f2!#9#&<!zf;Q2<!zg%30!zg+30!zg73!v1$gQ3!#Na232!zg+32Q2<!zh+S33!zkq6!#Bw:!zk/f0Q2D!zVrQ1M!zWD34!zW?34!zW+34O1S35!zW135!zW135!zW135!zW736!zW036!zW/!s4%5!s-%!zW&37!zW&37!zW,38!zW,38!zW139!zW&39!zW;36!zWTQ1MQ!y3v!#R]4BQ1Cf3O1O1S3:!#di%O2S3;!{j1i!#UZ%!sP&<O2S3=!{v,=!{v8>O2Q3;Q3>!s?3?f!w1$@!#IJ+2iQ3?!|4,?Q2iO2Q3<!w%%AO1S3BO2S3C!te$!#K:3!#em35Q14O4Q1MO4S3D!#b'<PQ16f5!xu$f5!up%E!#SS&3F!{j<5!#SS9Q3E!v}65O1O1Q1A!t0'G!vz03E!vz&!sM$S3HO2S3I!vz,I!vz8JO2Q3GQ3J!s?3K!vd,KQ3EO2Q3H!vd%L!yc<S3!vF$N!}V@N!}V,NO1S3O!#As'3KO1S3P!}>&O!#Av-3K!#Ss&3Q!sF,!#Ay+!sa%RO1S3S!sF,!#A|43RO!#Te'3T!~;'U!~;1U!~;0U!~;&!s-$!w6'!v2+KQ3E!}G00S3V!~`%W!~`'WO1Q3V!v[%X!~`-X!s>'!~`&Y!~`'Y!sW+!wF'VO2S3Z!~k0UQ3K!~kSc!zh&7!zh%7!y^%[!z&67!z&'!sJ&\!z&1[!z&&!sM$S3]O2S3^!z&,^!z&8_O2Q3\Q3_!s?3`!z&,`Q3[O2Q3]!#B^i!~9'3D!v:6!#^G4!}bW2M!~X$2N!}N%!#^,+!s<$M!s<&!|L%!#:v?a!|F@a!|F,aO1S3b!|F%!|>+b!|>%!|-+b!|-%!{v+b!{v-!{a,c!{a1c!{a0c!{a&c!zN%!{<$!#TY&3d!{<-!#TY,3e!{<2!#TY&3f!sW-gQ!{42c!{472;!#\e73M!#\F7O3f0g00hXS3hQ1IQ1NO2Q2L!wr$!#88'!#7g2!#8D%!x_76!x_533!#5R=iO4S3j!x2@j!x2,jO1S3k!#5R+!wT$l!wr&k!#5R/2!#4`'m!sF,!#5R,!sA$nO1S3o!sF,!#5R5n!#5R,p!xo'!#PS03!#PS/!s4%5!s-&!#5R'!#ER%!s-$!#5R2!#PU$3!#PU&3sO1Q3!#PU$3!#PU,3t!s>'!y<&!#PU&3u!sW+!u@$2!s3$S3v!yD0qQ32!#5RZ8!#5R$8!#5-$w!#5R58!#5R&!sJ&x!#5R0w!#5R%!sM$S3yO2S3z!#5R+z!#5R7{O2Q3xQ3{!s?3|!#5R+|Q3wO2Q3y!#5RZ!#59F!{WQ!#58'6!#58$6!#580!s<$M!s<&!#KR$!#58?}!|+@}!|+,}O1S3~!#58%!{|'~!#58%m!s6,;O2Q!{\+~!#58-!{G'40!{G040!{G/!s4%5!s-%!zz&4!#vp&41!zz,42!zz,42!zz143!zz&43!zz,!zo140!zo7!#55:i!xQ&O3f0Q!#4z%!#yX>Q3Z!#EB%!x]027Q3gQ28Q3Z!#yN:29!vW$`!~;-!#<o&`Q3[!~;1O2S44!uh%5!v+-5O1Q!s>$!v+$!zU62Q3g!up2!#7h'O2!uWIK!uW;c!uW$K!uW>3`!u&%6!u&-6O1!s>%!u&>c!u&=n0112601!s@%pB2126!s:-0!s:'!#S@23@!#[,%2D!#SA$3B!|A%!#K>33!#K>,47!#K>;2i!#K'&48!~5<3!#So:3A!}eA49!}e?49!}e+49O1S4:!#:k+?O1S4;!}M%4:!#:k/?!#9y&4<!sF,!#:k,!sa$=O1S4>!sF,!#:k44=O!#:k'4?!~J'@!~J1@!~J0@!~J&!s-$!{V+!#P1&?Q2i!#:k14A!~o%B!~o'BO1Q4A!ye%C!ye-C!s>'!~o&D!~o'D!sW+!|v$?!s3$S4E!~z0@Q3?!#U+UL!#8rXS4F!#Am0!z]&3CQ47!#97FQ!z%UcQ2Mf3!#98$3!#980!s<$M!s<&!#TV$!zQ@G!zQ@G!zQ,GO1S4H!zQ%!zI+H!zI%!z9+H!z9%!z%+H!z%-!yl,I!yl1I!yl0I!yl&I!xY%!yG$!#?2&4J!yG-K!yG-K!yG2L!yG'L!yG,!y<2I!y<7!#989!w@%3A!y6D!xw0S4MO3e!#hQ%3?Q1!uB$NQ2DO2g00i2Q4NO1O!#5+<1OQ4NQ1^Q1M!#>O$!#59,47Q!z74!t>&`g00iRQ1_!t'%SQ2iO1g00j4Q2ig00kHQ1;Q1?O2Q17!yo$;O!$D?$4!s<0@O2pB1000!s+%!sH';O2S4Og00l0S4Pg00lL!sv%f1O3pB0000i272HapB0127Q4OQ4P!sc'!sz/127!xc$0g00m!s'$PS4Qg00n<g00nhS4R!sC%oQS4S!s1$10:S4TQ!s%$g010YS4UO1O1S4V!yz%R!xJ$S!s+$VO2!s1'UO2O3O3g0118O2g011dQ4QO1!s9$2D!s2$g012d!t4%3BQ10f2O2f1g013`!}9$O4g014>!s2$g014\S4Wg015@S4X!s;'5kS4Yg016JS4ZQ4Zg016jS4[g017JS4\Q!sQ&Q4YQ!sG$Q!sB%nS4]!tI%8YS4^!v5$:O2S4_g019<S4`g019c!sI%:FS4a!sI$;!uB$:iQ1>O1O3S4b!ts$;GS4cO7Q1kQ4ZO1Q4W!tF:;gS4d!sB7Q!ty9Q!tt$Q!tL&!{5$eg01<KS4fQ!u,&!$Ir%2S4gO4Q!tV$!ssAgQ4fQ4_!sS&!u,/!tiWeQ4fg01=2!s4$_Q4gO3S4h!tYIhQ4`Q4b!tY+O8O8g01=U!s[,[!w9$>7f0f!#BI$HQ1MO2!}z$Hg01>if!yP$Q1MO3dg01?U!vK%f1O3O4i284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!|Y$;i2<4__x2!s4$<!|J%Q17f0!|f$Q1!}{&!tM%3f2f!#}|%!~;+Pf2f3O2S4i!~D%4i!s`$!~F1!}P$;!s+$<f0!$?L%!$?Z%f4f5O4i2=7__arith!tu$=i2>6__sat0!s6$>i2?!s6%!#C>$?O2O6Q1JQ!#i@-4jg01@4!vW%Q4jQ2DO3!tw$A!$M4$K!te'!s;&3O1Q3:!w1'Q1J!$=z-!sd$!sU%g01@O!t9/f0O4O6Q1uQ1Rg01@o!$'N$!$Qj$s!s+-:O1!s$-2Q1t!x[$BK!sn$!#7N%g01Chf3Q1_f4O3!#7\$g01EJf4f3!#7?$!#>33g01Fbf3O1g01H:!st$!#9#50O3ei2@2Hh!xO$@i2A3Hss!s3$Ai2B3Hb!s3%B!s+$1i2C2m!$,}$Co").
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
