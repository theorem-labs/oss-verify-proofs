(* r2 edition (the rename map; T-path imports re-pointed to their placed Tr2 homes) of tree T's                        md5               *)
(*            (J2-P,           ): the start-up's zero shadow outside its visible ranges, as AREP needs it. MainEntry's
   ashadow0 gives a zero byte at every shadow address of the two shadow bands that no visible range (asan_vis_app, 14
   page-aligned ranges: the mmaps, the res region's info page, the image, the stack) covers. [j_shad_zero] states it per
   application address x; the 31 classes' ashadow_avail follow (their regions lie in the res mmap, apart from every
   other visible range by the start-up's PDisj facts). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import MainExport MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require MainEntry.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import MState Mem Cells Step Frame Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AImg ABase ARep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_j2pBase A_j2pFldC A_j2pSym A_j2pRep2 A_j2pRep4 A_j2pRep5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_j2pLay A_j2pRep1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_A_j2pSh0 () := KReplay.lz_vm "##KAI47Corelib4Init9Datatypes4prod00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b2AS:MainExport4zexp00C46Stdlib5Lists4List2InC!t2]=MainFactsAsan<!sH$vis_app!uP25Logic2or00!s@9eq00K!v+A1K!v+n4!sso1!u0,7Numbers7BinNums1Z02!sD=8positive!sKI3!u'o2!w5<3nat!sEC1!ws=list!uFI!x@p3!wK@3!t~B1!zU83and!zp/!t#60C5!|e&6ZArith6BinInt1Z6moduloC!uZh2zvC!wW<fst!us@1!tr<3add!s~=sn!sC3!v5%6eq_indK!vQ<!t?>mul!sC<7div_mo!tC93not!s}=div!sC<=mod_pos_bound!sM<2l!t-=2le!t,Aneg!t,25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'!w#82eq!zl4!wz,:comparison!zY>7!sL%eC9!zZT6Common7RunDraw:atop_rang!ssW3Lib8RunConst4ATOPI!#:C&9micr!v;$:ZM!s1';!u>%!t'$00K!sRM3!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!spK2!u>N!sRO!y;=!#5I$!v^76VarMap1t!vP8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!v[C7!sQ'!#@f+!su35eKind!u|=uni!t\?4kind!x58!t|35!sJF4K!uHL1!yq>5PExpr!ysF3Op2!x38!sp2!#=~<!v>%!t8J5!sm<6option!yI8!vC37!t;I!v?F5!sIE3!yO<8B!t_&!sH6!||-CZ!sT$Checker_sou!z+?bool!#Fb>!sF$1!t@A=!t@0!sR6!|t&4f!{_5!#94$5False00".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs.
Local Notation mem := (word -> option byte).

Section JS0.
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.
  Hypothesis HAT : ATOP = bv_unsigned (en_sp en) - 8388608.

  (** every visible range is 8-aligned at both ends *)
  Lemma vis_al8 : forall bn, In bn asan_vis_app -> zv V (fst bn) mod 8 = 0 /\ (zv V (fst bn) + zv V (snd bn)) mod 8 = 0.
  Proof.
    ltac2:(KReplay.run1z (kr_t_A_j2pSh0 ()) [] "#'g;p%1p%2p%3p%4p%5p'2g0000g000PS10Q10O2S11g001]S12Q11f0g0024O3g003JS1!s-$dS14Q!sM$4>S15Q!s`$g004^S16g005kS17g0078S18g007VS19Q!s%Cg008;S1:O1O1S1;O1S1<O1!s$3S1=O1S1>O1S1?g008`S1@g009mS1AQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%Zg00:LS1B!$&l$CO1S1D!$'&2E!$'?4!s$~!s$>S1F!sKE!s$~!s$~!s$MS1GO1S1HO1S1IO!sWHJO1S1K!sPGL!sKE!s$~!s$$S1M!sKE!s$~!s$+S1N!sKE!s$~!s$>S1OO1S1P!sPGQ!sKE!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$nS1RO1O2Q1?O4S1Sf1O3Q!$j/$1g00:kS1TQ11Q!$is&Q16Q1?Q1@Q1Q!s^-UQ!sM<P!sM%7Q18!$j8CQ1=!td'VO1S1W!tt,X!s/'YO1S1ZO1O4S1[!tE=O!tE/XO1S1\!sZ%]!sZ=N!tyP9g00;KS1^!s7'^!sF1^!s8'!$lW%_O1!s$MS1`!t}%a!t}=M!wG-b!sM=L!sM-c!sM=K!us/WO1S1dO1S1eO4S1f!s]=J!t+-g!sM2g00<0S1hQ1h!sX-H!sX%6Q17g00==S1i!xf$S1jO1S1k!sK$IO1O2!wSO!s%1^Q!yG'!s$AS1l!u6-m!u]=G!y1Q!tS'^!y+1!s5%!x~&nO1!s$IS1o!xz%p!tn=F!tn%!wt$q!sM4e!u0U!s+2!s>+!u3&rO1!s$KS1s!u5%t!tf4!y0+!tl%!~R$uO1!uH$B!y=+!uX%EO1S1v!y'+iQ!~h%w!sM%!sp/i!sp&x!sp4kQ!sh-!ymV!s%8^!tX$!s$SS1y!{I$4S1zg00=[S1{Q1!s?$|O3S1}O3S1~O3S20O3S21O3S22O3S23O3S24O3S25O3S26O3S27O3S28O3S29O3S2:O3g00>;S2;Q14g00>VS2<g00?4S2=g00?TS2>p,1Vg00@]S2?!wW%f2O3O2S2@!v;$<O1S2AO2g00A:S2BO3Q14Q2<Q!si$AXS2CQ2@Q!so+B5S2D!so/O2Q2AO2Q2BO3O2f0Q14!xm$Sf2!to$BRS2E!s8%Q11Q!t{$!t-%!s{&Q!tg+0!tg%F!sw,!sR-CQ2F!sX+D!sX/!tP1i202bnpB0120S2GQ!v1$BnS2H!uO/CIS2IQ1>f0O2S2J!t@;JQ1>O2S2K!sG,g00CfS2LQ!s\&g00DG!s\'A!sI$S2MO1S2N!s<'!t7$1O2S2O!s|$IQ2Ag00D`S2PQ2O!sm$O2!tB$!s3'O3pB1!%$Z$E=S2Q!s@'g00EdS2RQ2B!s6$S2SQ2;g00F@S2T!s<$=!t?&2O2S2U!sL&VO2Q2RQ2V!t-&!t++F\S2WQ!sN&!sI$!u:$2S2XQ2;!s7'!sz'!wf$Y!sz&ZO2Q2TQ2Z!sW$!sz-GCS2[Q!sN&Q2M!u~'P!sl&4O2S2\!vq,!s_,iS2]Q!sA+M!wS-!s_$5O2S2^!sD&^!s_'!t#$!s<'!sT-6O2S2_!s>'f5g00HOS2`g00Hig00IO!vd'O2Q2SeO1S2a!uk$TQ2Bf0!v-$f0!sH&S2bg00J0S2cp,2rcO1!sQ&!#3in!s%8!sA>!s%/!#9`;S2d!sA;!s$Mg00K=S2e!ur&!xi&!s5'!u{~!u{&^Q!u<g!x7%f!y=$!s%$1Tg00LBS2gg00LnS2hg00MZS2i!#3?$NC!s-&l!sT$i!#;a$2g00OMS2j!s;$A!#9s%S2kO3Q!s;&!|Q$lO3Q2hQ!ss$!s?'DO2!s1'CO!#5y$P6!sI'kQ2l!s9%b!~d$2Q1{Q2gO1O3S2mg00QNS2n!s8$g00QnS2o!s^$o!tt%RLS2pQ2<!~Z%qf3g00RjS2rQ2<O1O4f1!sQ%Q!sL%!~+$sf3Q!sG+O4S2tg00SHS2u!s:$g00SfS2vg00TJS2w!s;'U5S2xg00UTS2yQ2yg00V4S2zg00VTQ!sN&Q2xQ!sD$Q!s?$W8S2{!sB;\S2|!u<%XGS2}!tt$!vc$~g00Xjg00YQS30!vW$:O2S31O4g00Z4S32O7Q!t#9Q!sz$Q31g00ZTQ!s}&AO2S33O4Q32O7O7S34g00[;S35Q2yO1Q2v!sr9v!u2:[]!sV9!ta@3g00\AS36Q2~!tY'6S37Q!tT+!se>g00\hS38!uE$!uK$1>O2S39Q!v@&;O2S3:O3S3;Q36g00]KS3!{X$!s[%33!sP'_O2S3=O3Q31O3S3>!tZ'8!tWHQ31Q!u9/S3?O8O8g00]n!s\,zO2S3@g00^Pf0f2Q2`g00_BS3Ag00_bS3BO2Q14Q!s6$`Bf0f2O2Q3BO3dg00`n!x{%f1O3O4S3Ci214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x3!s4$6S3DQ!~y+2bQ2Mg00aMS3E!#9`$S3F!#:1&Y!#=`'f4O2!}#$3G!#:0'!sK$f!#:|$S3H!s<%!s++124!s+$5!s+$6S3If0f4f:f3f2f9O5S3Ji277__arith!u;$7i282H4!s2$8i292H0!s2$9i2:1r!s1$:i2;1q!s1$;i2<2H3!s2$<i2=2H2!s2$=i2>2H1!s2$>!sf'?1H!s1$?Q2LQ!#@x'!#@K'CQ2O!yt&K!uj+Q2PQ3K!#<&'=!s3,!#='+Q!s;'Q2S!#<D'!#B7&U!sy&L!}D&M!#?c$3M!sm&!sk'WQ!sI&Q!#?v2CQ2Y!sk&N!sk&O!#:4$3O!#?w/Q2[Q!sI&!#?r0CQ2\!sh&P!sE&!#?s'Q2]Q!s<+M!#DC0^!s[&Q!sE%3Q!#?o-!s<'!sU,_!sU$!s<,a!yp$!#?'+!#:+,2mQ!#8+%Q2tQ!#7$%!#4=:34Q!#4_WQ!#3jIQ!#36%;Q39O3Q36Q!~{7!~N%Q3@Q3C!}F%!}:%!}1%!}%%!|y%!|q'R!|q0!|`+3NQ!|O-!|BESQ3J!|%%!{{%!{5%!{p%!{k%!{e%!{_%!{Y/!{T%O4i2@1z!td$@p,1VQ1RO1O!#Kh?Q1SO3O2S3T!yF,!y203T!#Ki2!sY&O!#Kj/ef3f0O6!tJ$?f0O1!#_s%2Q2:O3Q1!s{$11Q1Uf3!#`8'3Q29O3!#MW?4!tl%U!tl;U!#MW34!#O%>Uf4O3Q!#N|%UQ2GQ!#M[,!#H3$!vW%QO1S3VO2S3W!}A&X!tL6W!|F&!#J^%3Z!sJ%2LQ!s]&!#3|+3W!#3q0!s}'[O2Q3X!#3l1!sc'!#3l,3XO!#3V$X!sB$!#3V/!sU'!#3V,!sU%T!sU$!#3@2W!~c23[!#3,2!sH4XQ3W!{0,[!s:&!~Z93DQ!#8M$Q3V!#8N+\!{@_!vp$Y!vp3Y!vp1!wK']O2Q3Z!vp2Y!vp6Z!vp&Z!vp5Y!vp6!#P'%3Z!vp5!#O~23]!vp3!sH4ZQ3Y!vp,]!s:&!vp:RQ3SQ!vaaO4!~eAU!|w%!#Q'&!{Q4^!~e5U!~e75!~e84!~H%!~e,[f5!~e+5Q28!~eB6!tl%_!tl;_!~e46!~e?[f6!~e,[!~e>PO1S3`O2S3a!yt&b!tL6aQ1ZO2S3c!sJ&d!~e,a!zs3a!zs1!s}'eO2Q3b!zs2a!zs6b!zs&b!zs5a!zs6b!zs&b!zs5a!zQ3e!zs3!sH4bQ3a!zs,e!s:&!~eD`!~e,f!{&_!vp$c!vp3c!vp1!wK'gO2Q3d!vp2c!vp6d!vp&d!vp5c!vp6d!vp&d!vp5c!vN3g!vp3!sH4dQ3c!vp,g!s:&2!#B3~!#B3{!#Nu%ZO2!#B;l!uk-!#B8,!#GQ%ZO2!#B@NQ!z<a!#6@B[!#4R$h!xQ&!#3+3h!#6@4[!#6@67!#6@76!#5{$!#6@+]f7!#6@'7Q27!#6@A8!tl%i!tl;i!#6@38!#6@>]f8!#6@+]!#6@=OO1S3jO2S3k!}O&l!tL6kQ1\O2S3m!sJ&n!#6@+k!~N3k!~N1!s}'oO2Q3l!~N2k!~N6l!~N&l!~N5k!~N6l!~N&l!~N5k!~+3o!~N3!sH4lQ3k!zo,o!s:&!#6@Cj!#6@+p!{&_!vp$m!vp3m!vp1!wK'qO2Q3n!vp2m!vp6n!vp&n!vp5m!vp6n!vp&n!vp5m!vN3q!vp3!sH4nQ3m!vp,q!s:&!#6@~!#6@~Q2<!{q$!#6@~!#6@,\!#6@R!z<`!#6@B]!#4R$r!xQ&!#3+3r!#6@4]!#6@69!#6@78!#5{$!#6@+af9!#6@'9Q26!#6@A:!tl%s!tl;s!#6@3:!#6@>af:!#6@+a!#6@=NO1S3tO2S3u!}O&v!tL6uQ1`O2S3w!sJ&x!#6@+u!~N3u!~N1!s}'yO2Q3v!~N2u!~N6v!~N&v!~N5u!~N6v!~N&v!~N5u!~+3y!~N3!sH4vQ3u!zo,y!s:&!#6@Ct!#6@+z!{&_!vp$w!vp3w!vp1!wK'{O2Q3x!vp2w!vp6x!vp&x!vp5w!vp6x!vp&x!vp5w!vN3{!vp3!sH4xQ3w!vp,{!s:&!#6@~!#6@~Q2<!{q$!#6@~!#6@,`!#6@R!z<`!#6@Ba!#4R$|!xQ&!#3+3|!#6@4a!#6@6;!#6@7:!#5{$!#6@+bf;!#6@';Q25!#6@A<!tl%}!tl;}!#6@3<!#6@>bf<!#6@+b!#6@=MO1S3~O2S4!$%1$S41!tL540!#`[$4!t<%S43!#6@'!s]&!~N,40!~N0!s}+4O2Q41!~N1!sc+!~N-41!~N%41!~N4!sU+!~N-!sU%T!sU$!~N2!sU+!~+'44!~N2!sH51Q40!sH+4!s:'!#6@C~!#6@'45!{&_!vp$2!vp32!vp1!wK'6O2Q43!vp22!vp63!vp&3!vp52!vp63!vp&3!vp52!vN36!vp3!sH43Q4!tp,46!s:&2!#`[=!vaa!~eCb!|w$47!tv&!{Q47!~e5b!~e7=!~e8<!~H%!~e,cf=!~e+=Q24!~eB>!tl%8!tl;8!~e4>!~e?cf>!~e,c!~e>LO1S49O2S4:!yt&;!tL6:!~e&!$&4%4=!~e,:!zs3:!zs1!s}'>O2Q4;!zs2:!zs6;!zs&;!zs5:!zs6;!zs&;!zs5:!zQ3>!zs3!sH4;Q4:!zs,>!s:&!~eC49!~e,?!{&_!vp$<!vp3<!vp1!wK'@O2Q4=!vp2<!vp6=!vp&=!vp5<!vp6=!vp&=!vp5<!vN3@!vp3!sH4=Q4<!vp,@!s:&!~e@!va`!~eCc!|w%A!tv&!{Q4A!~e5c!~e7?!~e8>!~H%!~e,ff?!~e+?Q23!~eB@!tl%B!tl;B!~e4@!~e?ff@!~e,f!~e>KO1S4CO2S4D!yt&E!tL6DQ1dO2S4!$HI$S4G!~e,D!zs3D!zs1!s}'HO2Q4E!zs2D!zs6E!zs&E!zs5D!zs6E!zs&E!zs5D!zQ3H!zs3!sH4EQ4D!zs,H!s:&!~eDC!~e,I!{&_!vp$F!vp3F!vp1!wK'JO2Q4G!vp2F!vp6G!vp&G!vp5F!vp6G!vp&G!vp5F!vN3J!vp3!sH4GQ4F!vp,J!s:&2!#Mf~!#Mf~2<!{q&K!$/Zm4L!uq-!#Ml4d!#MlPS4MQ!zEa!#6IBf!#4[$!$63&!#353N!#6I4f!#6I6A!#6I7@!#6+$!#6I+gfA!#6I'AQ22!#6IA!t'$S4O!tl;O!#6I3B!#6I>gfB!#6I+g!#6I=JO1S4PO2S4!$82$S4R!tL6Q!#B0%S!sJ&T!#6I+Q!~W3Q!~W1!s}'UO2Q4R!~W2Q!~W6R!~W&R!~W5Q!~W6R!~W&R!~W5Q!~53U!~W3!sH4RQ4!$;@+4U!s:&!#6ICP!#6I+V!{&_!vp$S!vp3S!vp1!wK'WO2Q4T!vp2S!vp6T!vp&T!vp5S!vp6T!vp&T!vp5S!vN3W!vp3!sH4TQ4S!vp,W!s:&2!#B0>!va`!~eCg!|w%!$6B$!{Q6X!~e5g!~e7C!~e8B!~H%!~e,mfC!~e+CQ21!~eBD!tl%Y!tl;Y!~e4D!~e?mfD!~e,m!~e4C!yo&!~k'HO1S4ZO2!s:$j!s:%IO1S4[!t1$1lO2S4!$]_$S4]!tm6!$EQ%4!$3J$S4_!#3-+\!{<3\!{<1!s}'`O2Q4]!{<2\!{<6]!{<&]!{<5\!{<6]!{<&]!{<5!$`%24`!{<3!sH4]Q4\!{<,`!s:&2!#>_A!#>b0!$X4+Q2qf4!$Wf%4O2!$Wz-sf4!$Wp/4a!#?@~!#?@N!#?F&!$T_/jO2Q3=O3S4bO3!s;'lO2O3S4cQ36Q!$T^8r!#fk$1O3S4d!#@&di2A4__x!s:%A!wG1!#@81CQ2Y!{U%f4O2S4e!{N+f!z^+f5!$Rk%4g!#@^K!s+$A!#8l$[Q4Z!#8o%6S4h!#54^!|Y$^!|Y3^!|Y1!}4'iO2Q4_!|Y2^!|Y6_!|Y&_!|Y5^!|Y6_!|Y&_!|Y5^!|73i!|Y3!sH4_Q4!$il+4i!s:&!|YP!{{~!{{Q4c!$Pf'!{-g!z~E4f!$T7$!zXTQ!zFa!#<TBm!#:f$j!x[&!#8w3j!#<T4m!#<T6E!#<T7D!#<7$!#<T+pfE!#<T'EQ20!#<TAF!tl%k!tl;k!#<T3F!#<T>pfF!#<T+p!#H;=GO1S4lO2S4!$0o%4n!tL6mQ1oO2S4o!sJ&p!#<3+!$1n24!$1n0!s}+qO2Q4!$1n14!$1n54!$1n%4!$1n44!$1n5!sU%T!sU$!~X3!$1L24!$1n2!sH5nQ4!$1n+4q!s:&2!#H;Bl!#H;+r!{&_!vp$o!vp3o!vp1!wK'sO2Q4p!vp2o!vp6p!vp&p!vp5o!vp6p!vp&p!vp5o!vN3s!vp3!sH4pQ4o!vp,s!s:&2!#W^~!#W^~2<!{q$!#~F~!#~F,o!#~FQ!z<a!#6@Bp!#4R$t!xQ&!#3+3t!#6@4p!#6@6G!#6@7F!#5{$!#6@+qfG!#6@'GQ1~!#6@AH!tl%u!tl;u!#6@3H!#6@>qfH!#6@+q!#6@=FO1S4vO2S4!$0o%4x!tL6w!#^,%y!sJ&z!#6@+!$1n24!$1n0!s}+{O2Q4!$1n14!$1n54!$1n%4!$1n44!$1n5!sU%T!sU$!~N3!$1L24!$1n2!sH5xQ4!$1n+4{!s:&!#6@Cv!#6@+|!{&_!vp$y!vp3y!vp1!wK'}O2Q4z!vp2y!vp6z!vp&z!vp5y!vp6z!vp&z!vp5y!vN3}!vp3!sH4zQ4y!vp,}!s:&!vp94LQ4MQ!vaa!~eCq!|w%~!tv&!{Q4~!~e5q!~e7I!~e8H!~H%!~e,tfI!~e+IQ1}!~eBJ!tl$50!tl:50!~e4J!~e?tfJ!~e,t!~e31!$Z=$S5!$1q51dQ1sO2S5!t$%S5!$1q+!s]&!z_,1d!z_0!s}+4O2Q5!$1q1!sc+!z_-5!$1q%5!$1q4!sU+!z_-!sU%T!sU$!z_2!sU+!z='5!$1q2!sH51Q1d!sH+5!s:'2!#=y>!#Vr;2Q!%/l/!s2'S55!#>E~!#>EG4K!#V+6:!#U|&56!#>K^!v7'!#>B,!y'-f3!#UE%57!#>KEf0f4!#6M%4S58!~j_Q2LQ!{#&!zl,5!$5m0!{G+9O2Q5!$5m1!sc+!zl/!$5m%5!$5m4!sU+!zl/!$5m%5!$5m4!sU+!zJ+9!zl2!sH53Q5!tp,59!s:&!zlJ!zE~!zEK!#U,%K!#Ed&s!#Ed&!z?t52Q!z-HQ!yza!#9fBt!#7x$!$31&!#7x3:!#9f4t!#9f6K!#9f7J!#9I$!#9f+zfK!#9f'KQ1|!#9fAL!tl%;!tl;;!#9f3L!#9f>zfL!#9f+z!#j=<u!#ES$!%ST$!#Ed,EO1S5<!t-$1wO2S5!$3z$S5>!tj6!sw/x!sw3jQ!sn'yO2O2S5?!sp&@!#:f'!t'&!~x-=!~x1!tK'AO2Q5>!~x2=!~x6>!~x&>!~x5=!~x6>!~x&>!~x5=!~V3A!~x3!sH4>Q5=!~x,A!s:&2!#a,~!#a,{!#:E-!#3/%uO2!#:M%!#:[$9Q3=O3!#j2+wO2O3S5B!#aa~!#aa0!{2'f3O2Q2\!zr+CQ!#iMX5<!{'+!#iS'5D!#4J^!{L$?!{L3?!{L1!|#'EO2Q5@!{L2?!{L6@!{L&@!{L5?!{L6@!{L&@!{L5?!{&3E!{L3!sH4@Q5?!{L,E!s:&!{L~!{L~5B!{U=x!{U'!#rV-yO2!{Y$!{I~!{I15C!#6b-!{O$!#r/$yO2!#jCW!{6a!#<ZBz!#:l$!%`i:5!%`i3!sY&O!#<Z1M!#<Z7L!#<=$3E!#<@?N!tR%G!tR;G!#<@3N!#<@6n010!s#%i2B3Hi!%bJ$Bf0O1n21!sC'211000!s'$!sF01!sF~!sF~!sF~!sF~!sFO!s+$0o").
Qed.

  Lemma j_shad_zero : forall x, ABase.AIMG_HI <= x < 2 ^ 47 -> (x < 0x7fff7000 \/ 0x10007fff8000 <= x) ->
    (forall bn, In bn asan_vis_app -> ~ (zv V (fst bn) <= x < zv V (fst bn) + zv V (snd bn))) ->
    m (wa (shad x)) = Some (Z_to_bv 8 0).
  Proof.
    intros x H1 H2 NV. unfold ABase.AIMG_HI in H1. apply (j_sh0 _ _ _ _ _ _ J).
    - unfold MainEntry.ashadow, shad, ASHOFF. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia.
    - intros (bn & Hin & Hb). apply (NV bn Hin). destruct (vis_al8 bn Hin) as (A1 & A2).
      unfold shad, MainEntry.ASHOFF, ASHOFF in *. rewrite Z.shiftr_div_pow2 in Hb by lia. change (2 ^ 3) with 8 in Hb.
      clear - Hb A1 A2. Z.div_mod_to_equations. lia.
  Qed.

  (** an address inside the reserved space is in no visible range *)
  Lemma j_space_novis : forall U x, ABase.al_space_beg (jL (bv_unsigned (en_sp en)) V U) <= x ->
    x < ABase.al_space_beg (jL (bv_unsigned (en_sp en)) V U) + K_SPACE_SIZE ->
    forall bn, In bn asan_vis_app -> ~ (zv V (fst bn) <= x < zv V (fst bn) + zv V (snd bn)).
  Proof.
    intros U x H1 H2. rewrite (j_space en V U) in H1, H2. pose proof (j_v208 en inp w V m mo J) as (B208 & B209).
    unfold K_SPACE_SIZE in H2. change (2 ^ 37) with 137438953472 in H2.
    pose proof (j_V _ _ _ _ _ _ J 0%nat) as B0. pose proof (j_V _ _ _ _ _ _ J 10%nat) as B10.
    intros bn Hin. unfold asan_vis_app in Hin.
    repeat (destruct Hin as [<- | Hin];
            [ cbn [fst snd zv];
              lazymatch goal with
              | |- ~ (?A <= x < ?A + ?n) =>
                  first [ let D := fresh "D" in
                          jdisj V J (4096 * V 208%nat) 137439023104 A n D; clear - D H1 H2 B209; lia
                        | clear - H1 H2 B208 B209; lia ]
              end |]).
    (* the stack (its length is symbolic: up to 2^47) *)
    destruct Hin as [<- | Hin]; [| destruct Hin]. cbn [fst snd zv].
    pose proof (j_usp en inp w V m mo J) as (R & _). pose proof (j_Vsp _ _ _ _ _ _ J) as SP.
    pose proof (j_V _ _ _ _ _ _ J 6%nat) as B6.
    assert (B6' : 16 * V 6%nat <= 4095) by (rewrite (j_V6 _ _ _ _ _ _ J); Z.div_mod_to_equations; lia).
    let D := fresh "D" in
    jdisj V J (4096 * V 208%nat) 137439023104 (32768 * V 0%nat + 4096 * V 10%nat + -8388608) 140737496743936 D;
    clear - D H1 H2 B208 B209 R SP B6 B6'; lia.
  Qed.

  (** a zero, writable shadow over any 8-aligned piece of the reserved space *)
  Lemma j_azero_space : forall U Q n, let SB := ABase.al_space_beg (jL (bv_unsigned (en_sp en)) V U) in
    SB <= Q -> Q mod 8 = 0 -> 0 <= n -> Q + 8 * n <= SB + K_SPACE_SIZE -> ARep.azero m (shad Q) n.
  Proof.
    intros U Q n SB H1 H2 H3 H4.
    pose proof (j_space_rng en inp w V m mo J U) as (S1 & S2). fold SB in S1, S2.
    pose proof (j_space_ok en inp w V m mo J HAT U) as (_ & S3 & _). fold SB in S3.
    unfold K_SPACE_SIZE in H4. change (2 ^ 37) with 137438953472 in H4.
    assert (Z0 : forall i, 0 <= i < n -> m (wa (shad Q + i)) = Some (Z_to_bv 8 0)).
    { intros i Hi.
      replace (shad Q + i) with (shad (Q + 8 * i)).
      2:{ unfold shad. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
      apply j_shad_zero; [unfold ABase.AIMG_HI; lia | lia |].
      apply (j_space_novis U); fold SB; unfold K_SPACE_SIZE; lia. }
    split; [exact Z0|].
    split; [unfold shad, ASHOFF; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia|].
    split; [unfold shad, ASHOFF; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia|].
    intros i Hi. unfold wview. rewrite (Z0 i Hi). discriminate.
  Qed.

  Lemma j_ashadow_avail : forall U c, 1 <= c < K_NUM_CLASSES ->
    ARep.ashadow_avail (jL (bv_unsigned (en_sp en)) V U) (jst (jL (bv_unsigned (en_sp en)) V U)) m c.
  Proof.
    intros U c Hc. unfold K_NUM_CLASSES in Hc.
    pose proof (j_space_rng en inp w V m mo J U) as (S1 & S2).
    pose proof (j_space_ok en inp w V m mo J HAT U) as (SAL & _).
    unfold ARep.ashadow_avail, get_cls, jst, ainit. cbn [a_cls]. rewrite lookup_empty.
    cbn [default aclass0 c_mapped_user c_mapped_free_array].
    unfold ARep.afreearr, ARep.aregion, K_FREEARR_OFF, K_FREEARR_MAX, K_REGION, shlen. rewrite !Z.add_0_r.
    change (2 ^ 32) with 4294967296. rewrite !Z.sub_0_r. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    split; (apply (j_azero_space U); [lia | | Z.div_mod_to_equations; lia | unfold K_SPACE_SIZE; Z.div_mod_to_equations; lia]).
    - unfold K_ALIGN in SAL. Z.div_mod_to_equations. lia.
    - unfold K_ALIGN in SAL. Z.div_mod_to_equations. lia.
  Qed.
End JS0.
