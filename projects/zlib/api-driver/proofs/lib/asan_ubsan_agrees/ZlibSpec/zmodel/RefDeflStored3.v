(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk
  TreeModel FillWinModel SendModel BitsModel AdlerModel ZChkAdl SymEx2Expr RefFlushPend1 RefDeflStored2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_c_RefDeflStored3 () := KReplay.lz_vm "##h'I47Corelib7Numbers7BinNums1Z00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!tR+4Init5Logic3notI!s?72eq00C!tgk6ZIface8Z_FINISH!tA83and00C56Stdlib6ZArith6BinInt1Z2leK!ve?1C!vex>ds_block_start!t3y;ds_str!t0%!uw=!sB=3pow!v<@2!sD=8positive!sKI3!uyl>RefDeflStored24hdrb!v~y<cs_avail_ou!x1z7!x1%m!|u88eq_ind_r!{_29Datatypes4prod00!sF=bool!|+>3ltbK!t'A1K!t'A1C!sF<andb!tI=su!sC>add!#3Mr6wrap32!}Az!yA+in!t0y:MAX_STORED!w8<3or!vr>eqb!wr=negb!w8s:Z_NO_FLUSH!z@>e!}tz?set!#7&~!#7&$8set!}x%!t,k9!t,&Lz=flush_pending!vD~!t0&_buf!t4l5Trees?tr_stored!wQ%!#3S;6option02!zCs7arr_set!#=~|!v\w!~Y1!t3,!v<s5wrap8!#=WF1!}y<6shiftr!sF<4lno!wE{cset_tota!#=:}!t3%!#>G~ate7cs_emit!xOs9!{e$lice!u-y9ds_window!u0s6wrap64!u,y<cs!yMv!#7a+8read_bufK!t&u6rb_dst!#HF-!#Bx72!#E'76eq_sym!}d<7eqb_neq!sc<indK!sB72eq!#Mdm!z}'!#C;$_id!u#<>pow_pos_nonneg!#P374True!#G-=:pow!sf&!vs=list02I4!sj&9micromega:ZM!s1';!t#%!up$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK!y5=3nat!sEC1!u2N1!vRB1I!sFA!vF76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!w5C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!wX8!t|34K!t|L!su77EnvRing5PExpr!zRF3Op205!spE7!sIE1!#W/=N!#5B>!v[$!v;G5!uEI3!tzE4!xX<8B!t<&!sH6!|M-CZ!sT$Checker_sound!sXA=!sX0!sR6!{=&4find!#7b75proj2!#CL<ltb_g!#>dy;ds_bi_vali!#U-l!#[O1:hdrb_!s@$!t1l:!u;&BlkC!#dG+!#L=$ody!uA{4sbrk!t'z35tripA".
Ltac2 kr_t_RefDeflStored3 () := KReplay.lz_vm "##mZC:9OSSVerify6Proofs4zlib:api_driver3libAasan_ub!s+#agrees8ZlibSpec6zmodel6ZIface3arrC47Corelib4Init5Logic8eq_ind_r!t@l<DeflateState7ds_strm!t+y<cs_avail_out!t1l>Ref!t4#Stored24hdrbC56Stdlib6ZArith6BinInt1Z2ltI!vv19Datatypes4prod00!sb<3ltbK!scA1!sc=sub!vty;!wz%start!t0y>ds_block_!t3q!{S&6wrap32!v<z!z2+in!wc=add!sC=eqbC!xe<neg!sD>and!sD=3or!yf=6option02!sH,7Numbers7BinNums1Z0!vSm5T!s<#?tr_s!|V$!x_%!yf}pending_buf!t3y:!t3,!va=8positive!w-?!sK,!~==6shiftr!sF<4lno!}Tz?set!vmx9!t4&Lz=flush!t3'!u=y9ds_window!#3fr9arr_slice!#;{ycs_emi!#6{zc!xN#!#;}t!#=03tota!t1q!#8--64!#&=~!u2u!t308!t2#!#AN|!}x$!#<Ov!}x,8read!~|#I!#E+62eq00K!s@;!#5L=ltb_lt!#F$75proj!#=kzds_bi_valid!t0l!#Dv1:hdrb_!s@$!t1l:!u;&BlkCd!s1%!#<]'ody!}/s5!}/#8!s|s7!#6M#etI!xIx=!v6,ate00I!#A5>0!#AS?1!#I`<bool!{X4!sF31!z{y:MAX_STORED!was8Z_FINISH!t#s:Z_NO_FLUSH!#A^F3K!#4pt6rb_dst!#C/-!w|82!#4<73not!#O{=e!#5m73an!#Ov?pow!sC<7eqb_neq!t\86eq_sym!sB<in!#KU<>pow_pos_nonneg!sN<:!sN#!sJ%!vP<3na!vo$!si&9micromega=RingM!s4'5Psatz!sOM6!sO6:Z!sL+;!tx%!y,$!x=?list01!sFB2I!sFA0!tZ66VarMap1!ur9!sD,1!sD@3I!sD?0I!vKC7Formula!tq87Env!sT#5PExpr!tv8!sI21!#5b=N!sgG7K!u$L1!stE4C!sI55Tauto8B!sm&C!y<@=Z!sT$CheckerC!w2<4f!|<#!sq@C!sq0_sound!#5xr9!#Wk$_id!#Ad@ge!#@?z4sbrkc!t'y35tripAK!xB<G!y1'4!sJF5!sJF8!yV<5eKind!~U=uni!~U9!se%4kind!#3]>!sf$1!{sD3Op2!~b#!#7i54True!~`8!#5\:0!#7I@1!#6OM!u0J5!ze<8!ze#spec!w%<8Bool!yB#00!#GA~!#GA&loop!{>{9body_brkA!t0{8!t0$eqAI!xQ@0".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* [comment removed for export] *)
Definition rbpost (s : deflate_state) (len : Z) : deflate_state :=
  let '(s, _) := read_buf s RB_next_out len in
  let st := ds_strm s in
  let st := cset_avail_out st (cs_avail_out st - len) in
  let st := cset_total_out st (wrap64 (cs_total_out st + len)) in
  set_strm s st.

(* [comment removed for export] *)
Definition sL (s : deflate_state) : Z := if slen s <? sleft s then slen s else sleft s.

(* [comment removed for export] *)
Definition tripA (s : deflate_state) : deflate_state :=
  let len := slen s in
  let left := sleft s in
  let s1 := tr_stored_block s None 0 0 in
  let s2 := hdr4 s1 len in
  let s3 := flush_pending s2 in
  let '(s4, len') := if negb (left =? 0) then (awpost s3 (sL s), len - sL s) else (s3, len) in
  if negb (len' =? 0) then rbpost s4 len' else s4.

Lemma body_brkA : forall flush mb s,
  cs_avail_out (ds_strm s) < hdrb s -> deflate_stored_body s flush mb = (s, 0, true).
Proof.
  intros flush mb s H. unfold deflate_stored_body. rewrite hdrb_model.
  rewrite (proj2 (Z.ltb_lt _ _) H). reflexivity.
Qed.

Lemma body_eqA : forall flush mb s,
  flush <> Z_FINISH -> 0 <= ds_block_start s <= ds_strstart s -> ds_strstart s < 2 ^ 32 ->
  hdrb s <= cs_avail_out (ds_strm s) ->
  deflate_stored_body s flush mb = if sbrk flush mb s then (s, 0, true) else (tripA s, 0, false).
Proof.
  ltac2:(KReplay.run1z (kr_c_RefDeflStored3 ()) [] "#$C>p%1p%2p%3p%4p'2g0000S10Q10g000NS11g0024S12g002MS13Q10f!s3$gS14O3O1g004@S15g004[S16g0057S17g005US18f1O1O2Q16Q!s2%g007:S19!s>%O2g008\S1:Q19f2!sE$98g009US1;g00:3S1<g00:XS1=O1O1S1>Q1;Q1<!s%1!sB&?O1S1@!s2%AO1S1BO2S1C!tO$g00;=S1Df!u+%<ZS1Eg00>=S1Ff3O!t^$g00?[S1GQ10Q1Df4O1!s0$3g00@9S1HQ1HQ11Q10O2S1Ig00@YS1JO2S1KQ1JQ1Kg00A9S1LQ1EQ1Ff5!tY%Mf0!t&$AVS1NQ1I!sR$N!sp%f5Q17O4g00B6S1OO4S1P!sr+BVS1QQ1L!s7$0Q1Lg00C4S1RQ!sz%S1S!sA0QS1Tg00CnS1UQ1RQ19f5O1Q18!tX$2S1VO1S1Wg00EES1X!tq-YO2S1Zg00FgS1[O2Q1UQ1ZO1Q1[n010!s#$2!y6%\O2Q1SQ1\!s?3]f6!u]$HHS1^Q1^Q1Qg00HeS1_Q1]Q17!sD$IBS1`Q1_f7Q14O2S1aO1S1bO2!s:$g00I`S1cO2S1dO2Q1`!sl%K;S1eQ1WQ1]!sP$!uT$]Q1WO2Q1YO2O2S1f!yi%Q1P!wn+Q!w_&I!so$_!sg$7O2O1S1g!wI+g00KXS1hg00M>S1ig00N]S1jg00P>S1kg00QdS1lf5g00SCS1mQ10O1Q17!wC'QQ1aQ1fO2!zZ$=!sB$!v<1O4S1ng00SeS1o!sZ$!s+3g00U=S1pQ1nO1Q1Rg00VbS1q!s6$S1r!t%$!{G$s!vf$XCS1tQ1]O1O4!v+$rQ!|A$YYS1u!{x+vO2Q1tg00Z>S1w!vQ$;Q1@O1S1xO2!sb/>!sP+^S1y!t#$S1z!t+0!s|%2Q1tQ1w!y8$zO1Q!so'!vu%{g00[<S1|g00\aS1}g00^FS1~Q1FQ1{!}2$_dS2!#3l%a>S21!s>$Q18!s-&!{7&!xN,]Q1W!vm-100S22O4O2S23!tk$EQ23O1Q22!xw$24g00b^S25Q!{u$d5S26Q24!sH'!y<$S27Q1TQ18Q27!sa+!yl&!s3$4!y6+Q1{Q1]O4!tQ01Q!~%4!s2$1!z$%f0!z#'28!zL-1g00eXS29f1g00g4S2:f0O3Q1if1Q1|Q1}Q1Ff1!xo$!#3J%1!x7$2;f!uS&<Q!uN$Q26Q2<O1f!uH+i201xi211si221zn20011!z;$120121122f1!}j22=!{%-_f9!}I%2>!s6$eQ!#3L'7!#3L$7O1O2S2?O1S2@!wo-!tz'7!tz%Af!tx$B!sH-TQ2@Q!#3x$!sK&CO2S2DQ!#3s&2D!#3s62EO2Q2BQ2E!s?3F!~e+2FQ2@O2Q2CO!x3&!}:<g00hPS2GO4i233len!vC01!s%$3!s[0!vO1!z[%KQ!#7;0!uv$MQ1D!#6d%2H!uo01VQ1YO2S2I!uc,I!uc8JO2Q2HQ2J!s?3Kf6O2S2LQ!#6V&Q1_Q2K!yy$S2MQ!#6=$!#6-'!x%$VQ2K!vB,KQ1V!#6%+2NO1S2O!#6+'!{05!zp,!#6>0V!{=+P!sT-hQ1iQ1jQ1kQ1lf5Q!#5x-7O4S2QQ!#5L9Q1pQ2Q!{V&q!s1$S2RQ1s!#3m$2KO1S2S!#42$2RQ!#4~%Q1w!uI$x!tY%T!sF,!#4t$Q1y!sa&UO1S2V!sF,!#4r42U!#4r'S2W!#4u%2X!}D'~Q1FQ2XO1Q20Q10Q21!s4%18!s-&!xX'!w%'!s-$!#4\2Y!#4\$Z!#4\&ZO1Q2!wR&[!~/-[!s>'!#4R%\!#4R&\!sW+!x=&2!yi$]!#4U-2XQ2K!#4U32=i242s4i254len'!~v3412!#?i$Q2GO4S2^!{X1S2_O3pB0122Q1GQ1JQ2!s+$13!#<J&Kf0Q!#@B&!|$32HQ1\!{<%!#>n32`f6O2!{91`!yu$!{68WQ2`!{6,`!#>9/2a!#>9?g!ziJ!#=c,2aO!#=c?2b!{8@b!{8,bO1S2c!{8,`!#<A&2c!{50`Q!#=$-2c!{20`O1S2d!sC/!{/6d!#<{22e!{+1e!{+0e!{+&e!{+0!vw&!s-$!{+3f!{+%g!{+'gO1Q2f!wH%h!{+-h!s>'!{+&i!{+'i!sW+!x3&!s3$!{%/eQ2`!#<XE!#:V-!#:L'!#:112AQ1D!#:Q&jQ!#9A$j!#9A5k!ym,k!#9AK!|<$!#95S2_O3i261b!|`$6Q!#K1%RQ19!#K4$8f4!u#%l!s?$!|s,!|h7!#9[+f0!#9Z%m!#9Z+m!#9Z7n!#9Z%n!s?3o!}D5o!}D;f0Q2o!vT,of0!}B-p!}B?28!}BVp!}BBq!}B@q!}B,qO1S2r!}B,o!|`+r!}B0o!}B1r!}B0oO1S2s!sC/!}B6s!}B4t!}B1t!}B0t!}B&t!}B0!vv%2of0!}@3u!}@%v!}@'vO1Q2u!wF%w!}@-w!s>'!}@&x!}@'x!sW+!x0%!s3%!}@/!v=$!}@Yf2!u;-j!zf0!|j%S2y!zf,y!zf8z!}d&z!s?3{!z6,{f2!}cpQ!#;2+g00i!#IG$_f6!#G<%|Q2!}e%0Q15!}R$!sE$1!wl%GO3Q12Q!#Xr%f1O3O1S2}pB1000!s@,1f0O3O1!se,2f1!se&!sQ%S2~Q2}!sF,3!u[%!sF+g00iL!tC%f0!uJ$!u8%!uP%000i271y!u<$7!s+$!u#%0Q2~pB1!s;$1120f0f7Q14f4O3i281HpB2128O4!tG&2GQ2|O3g00imQ!#>36!#G&6EQ1Ff6O1O1Q1D!s/$2S30!xn/!#5A%6!#5A$!sH&1!#J7%!s`$S32O2S33!y6+33!y6734O2Q30Q34!s?35f7O!#4v035!#4v%`f0!}]%_f8Q1c!yK%!#?G&31Q35!yr+35Q31O2Q3!#N4$36!|P&37!{j5f6!#Av$1OO4S38!#V{;31!#Gc&39!#5\;6!#5\6f0Q36!#5[@3:!#5[>3:!#5['3:O1S3;!#5['35O1S3<!#4|$3;!#5^-35!#G?&3=!sF,!#5a+!sa%>O1S3?!sF,!#5d43>!#5d'S3@!#5g%3A!#5g/3A!#5g-!s4$18!s-&!yV'!w[+5Q31!#5i13BO4O2S3C!zH&3CO1Q3B!w{%D!#5i+3D!s>'!x?&E!#5i%3E!sW+!xo'BO2S3F!#5l-3AQ35!#5lPf2!#F@&!{a$8!{a%8!{a%G!|O68!|O'!sJ&!#P\03G!|<&!sM$S3IO2S3J!|<,J!|<8KO2Q3HQ3K!s?3L!{X,LQ3GO2Q3I!#6Mk!#3/$37Q38!vB6!#Pr4!{}L7O4S3M!{W@M!{W,MO1S3N!{W%!{O+N!{O%!{?+N!{?%!{/+N!{/-!zr,O!zr1O!zr0O!zr&O!y_%!zM$P!zM'P!zM-Q!zM-Q!zM2R!zM'R!zM,!zB2O!zB72=!#O?@!wa1!#;,%6Q1QQ!#VU-2MQ1`Q2G!}v%dO2Q!#U|$S3!#h7$!#O^3!#5b37!#5b-T!#5b;2?!#5b%!x`<7!x`5U!x`@U!x`,UO1S3V!#59'1!#?s8Q2?!#?t$3W!|N,W!|N8X!#?t$3X!s?3Y!#D6&3V!#68/Y!#Dp/3V!#65/YO1S3Z!sC/!#625ZO!#Dp13[!z;1[!z;0[!z;&[!#6//YQ2?O2!s-%!#6/2\!z`%]!z`']O1Q3\!x\%^!z`-^!s>'!z`&_!z`'_!sW-`!u@$Y!s6$S3a!zn0[Q3Y!zn3S3b!#659!#W0'3c!#3iJf0Q3T!#3hA3b!|1Tf0g00jIS3dQ1KQ38O2Q39!{m1!{D3!{y&!{678!{65e!{6@e!{6,eO1S3f!#=I+L!yR+f!z40L!z41f!z40LO1S3g!sC/!z46g!z44h!z41h!z40h!z4&h!z40!#9@&LQ3G!z43i!z4%j!z4'jO1Q3i!y[%k!z4-k!s>'!z4&l!z4'l!sW+Q!#:T%i!#L$03hQ3L!z-5mQ!yg9!yNCm!yNDO3f0Q!y;%1!#m&>Q3a!#5K'!t0-29Q3`Q2:Q3a!#lx:2;!vM$!#>i39!#>i&9!#>i$n!#55/!#?W$9!wi$!sH'o!#>|%!s`$O2S3p!#5Q+p!#5Q7qO2Q3nQ3q!s?3r!x`-rQ3oO2!s-%!x`1O2S3s!x1%t!xM-tO1Q!s>$!xM$!w^62Q3`!#;%1!w7,2!w5IY!w5;[!w5$Y!w5>3r!u&%u!u&-uO1!s>%!u&>[!u&=n0112601!s@%pB2126!s:-0!s:'!#M|/3S!#Y>9!#kEJ!#E\%Q2GQ2N!#C\?S3v!#4>?v!#4>+vO1S3w!#4>$!#kd&3w!#49$!#kT&3w!#4+$!#kD&3w!#3w,!#k/'3x!#3e0x!#3e/x!#3e%!s<$!#jb$3y!#3@&y!#j1'S3z!wm-zO!#jb/3{!#3@&{!sW+Q!#jW03x!#jW61!#X:@G!#bT&?Q3Y!#Gl+!#<`%!#W;m!xw/!#kd2O3eQ1af0O6!#Tn$Q1UQ2lO1g00jcQ2lg00l=Q1>Q1BO2Q1:!y%$>O!$0_$7!s<0CO2!#V_$!#WX&6!sS'S3|g00leS3}g00mA!sv%f!#Ds$000i292HapB0129Q3|Q3}!sc'!sz/129!vY$0g00meg00nES3~g00o1g00o]S4!sC%10FS41!s1&oS42Q!s%$g011NS43O1O1S44!y\$!sX$Q!sS$Q44O2!s1'3O2O3O3g011mO2g012YQ3~O1!s9$39!s2$g013Y!t4%47Q10f2O2f1g014U!|K$O4g0153!s2$g015QS45g0165S46!s;'6`S47g017?S48Q48g017_S49g018?S4:Q!sQ&Q47Q!sG$Q!sB%cS4;!tI%9NS4<!v5$=O2S4=g01:1S4>g01:X!sI%;;S4?!sI$>!uB$;^Q1AO1O3S4@!ts$<<S4AO7Q1mQ48O1Q45!tF:<\S4B!sB7Q!ty9Q!tt$Q!tL&7O2S4Cg01=@S4DQ!u,&!$6:%2S4EO4Q!tV$!ssAEQ4DQ4=!sS&!u,/!tiWCQ4Dg01=g!s4$=Q4EO3S4F!tYIFQ4>Q4@!tY+O8O8g01>J!s[,9!w9$>lf0f!#9j$JQ1OO!#`Z$Jg01?^f!yP$Q1OO3dg01@!~~%7f1O3O4i2:4__ff!}S$:i2;8__varmap!s8$;i2<5__wit!s5$<i2=4__x1!|Y$=i2>4__x2!s4$>!|J%Q1:f0!|f$Q15!|t%!tM%6!#a~$!s>-Q1Rf2f3O2S4G!~D%4G!s`$!~F1!}P$=!s+$>f0!$'k%!$'y%f4f5O4i2?7__arith!tu$?i2@6__sat0!s6$@i2A!s6%!#:_$AO2O6Q1!$:b&4!}h%H!$;W%O2S4Ig01@i!#bH%4I!#dj%6!$%x%Q1M!tq'!s;&4O1Q4H!w='!t%$!$&M+!#dI/1ADQ!t9-f0O4O6Q1wQ1Tg01Ad!#ps$!$>>$u!s+-=O1!s$-2Q1v!xg$C!u5%!#=%%g01Dif4f6f5O!tW%Kg01FQf6f5f4O!#Dx5f4!#Rl+!sD5g01Gn!t`%!#KI70O3ei2B2Hh!xq$Bi2C3Hss!s3$Ci2D3Hb!s3%Di2E2Hf!s2$E!s+$1i2F2m!#sl$Fi2G5flus!sm%Go").
Qed.


Section LoopA.
Variables (ws hs PBL ILEN OCAP : Z).
Variables (flush mb : Z).
Hypothesis Hflush : 0 <= flush <= 5.
Hypothesis Hmb : 0 <= mb < 2 ^ 18.

Local Notation outlen st := (Z.of_nat (length (cs_out_rev st))).

(* [comment removed for export] *)
Definition winA_ok (s3 : deflate_state) (L : Z) : Prop :=
  0 <= ds_block_start s3 /\ ds_block_start s3 + L <= 2 * ws
  /\ (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window s3) j < 256)
  /\ outlen (ds_strm s3) + L <= OCAP
  /\ 0 <= cs_avail_out (ds_strm s3) < 2 ^ 32 /\ 0 <= cs_total_out (ds_strm s3) < 2 ^ 64.

Definition ckv (s : deflate_state) (bytes : list Z) : Z :=
  if ds_wrap s =? 1 then adler32_upd (cs_adler (ds_strm s)) bytes
  else if ds_wrap s =? 2 then crc32_upd (cs_adler (ds_strm s)) bytes
  else cs_adler (ds_strm s).

Definition ckpost (s : deflate_state) (bytes : list Z) : deflate_state :=
  set_strm s (cset_adler (ds_strm s) (ckv s bytes)).

(* [comment removed for export] *)
Definition rdA_ok (s4 : deflate_state) (len : Z) : Prop :=
  0 <= cs_avail_in (ds_strm s4) < 2 ^ 32 /\ 0 <= ds_bi_valid s4 <= 16 /\ 0 <= cs_avail_out (ds_strm s4) < 2 ^ 32
  /\ (len <> 0 ->
      len <= cs_avail_in (ds_strm s4) /\ 0 <= cs_next_in (ds_strm s4) /\ cs_next_in (ds_strm s4) + len <= ILEN
      /\ outlen (ds_strm s4) + len <= OCAP
      /\ (forall j, 0 <= j < ILEN -> 0 <= arr_get (cs_input (ds_strm s4)) j < 256)
      /\ 0 <= ds_wrap s4 <= 2 /\ (ds_wrap s4 = 1 -> adler_canon (cs_adler (ds_strm s4)))
      /\ (ds_wrap s4 = 2 -> 0 <= cs_adler (ds_strm s4) < 2 ^ 64)
      /\ 0 <= cs_total_in (ds_strm s4) < 2 ^ 64 /\ 0 <= cs_total_out (ds_strm s4) < 2 ^ 64
      /\ len <= cs_avail_out (ds_strm s4)).

(* [comment removed for export] *)
Definition tripA_ok (s : deflate_state) : Prop :=
  let len := slen s in
  let left := sleft s in
  let s1 := tr_stored_block s None 0 0 in
  let s2 := hdr4 s1 len in
  let s3 := flush_pending s2 in
  let L := sL s in
  let s4 := (if negb (left =? 0) then awpost s3 L else s3) in
  let len' := (if negb (left =? 0) then len - L else len) in
  tripA_wf s /\ BINV PBL s /\ 4 <= ds_pending s1 <= PBL /\ fp_ok PBL OCAP s2
  /\ (left <> 0 -> winA_ok s3 L) /\ rdA_ok s4 len'.

(* [comment removed for export] *)
Fixpoint loopA_ok (fuel : nat) (s : deflate_state) : Prop :=
  match fuel with
  | O => cs_avail_out (ds_strm s) < hdrb s
  | Datatypes.S f => hdrb s <= cs_avail_out (ds_strm s) -> tripA_ok s /\ (sbrk flush mb s = false -> loopA_ok f (tripA s))
  end.

Lemma loopA_model : forall fuel s,
  flush <> Z_FINISH -> 0 <= ds_block_start s <= ds_strstart s -> ds_strstart s < 2 ^ 32 ->
  deflate_stored_loop (Datatypes.S fuel) s flush mb =
    (if cs_avail_out (ds_strm s) <? hdrb s then (s, 0)
     else if sbrk flush mb s then (s, 0) else deflate_stored_loop fuel (tripA s) flush mb).
Proof.
  intros fuel s Hf4 Hbs Hss. cbn [deflate_stored_loop].
  destruct (Z.ltb_spec (cs_avail_out (ds_strm s)) (hdrb s)) as [C|C].
  - rewrite (body_brkA flush mb s C). reflexivity.
  - rewrite (body_eqA flush mb s Hf4 Hbs Hss C). destruct (sbrk flush mb s); reflexivity.
Qed.

End LoopA.
