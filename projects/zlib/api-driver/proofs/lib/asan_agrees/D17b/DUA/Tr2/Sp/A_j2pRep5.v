(* r2 edition (the rename map; T-path imports re-pointed to their placed Tr2 homes) of tree T's                         md5               *)
(*            (J2-P,           ): the heap representation at main's entry, part 5: ARep.awf at the initial state and
   the empty concrete state, and AHeapP.ablocks for the empty block list. The space's alignment and its place below
   ATOP come from the start-up's pure facts on V 208 / V 209 (the reserved mmap and its 64 KiB misalignment). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import MainExport MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import MState Mem Cells Step Frame Arr InitMem RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AImg ABase ARep AHeapP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_j2pBase A_j2pStk A_j2pFldC A_j2pRep1 A_j2pRep2 A_j2pRep4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_A_j2pRep5 () := KReplay.lz_vm "##`EC<9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr22Sp9A_j2pRep47j_spaceI47Corelib4Init5Logic2eq00!s@,7Numbers7BinNums1Z00!t[c5AsanW5ABase<al!t[%_beg!u\lBase2jLC45stdpp9bitvector;definitions;bv_unsignedK!ug=N02!sD=8positive!sKI3C4ELinuxProcessSemantics?!s<23Run5en_spC56Stdlib6ZArith6BinInt1Z3add!sC=mul!uJ>Z!t}/!xk$9Datatypes3nat!sEC1!t&@3C!yo78eq_ind_r!z583and00!uF<6moduloC9!y7USpec8AsanCtrl7K_ALIGN!u6@1!tU<2le!xUG1!tvd<K_SPACE_SIZE!std=!st'EXTRA!suV3Lib8RunConst4ATOP!#4?o6j_v208!szlFldC:pfact_findC:!s~Y2AS=MainFactsAsan?!sH$pure_factsK!t#]:MainExport5!tx$02!sti4zexp03!sso4!sso1!sso!vRp5!z>p5j_pfcK!#<Q:1I!#6_:4bool00K!sFA1C4!#4R%5Lists4List7existsbI!zVo0!v5p9!}M%eqbC!tsh8!sv%ok!}Bp3!#?po5j_Vsp!sysu!syr3j_V!#;?=t!#?R<pow!#>076!#>0$!s_<4la!sD?ones!sD<9land_ones!|7=list01I!|7'9micromega:ZM!s1';!s~%!v[$!#Fv-!sr80K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!sXA=!sX0C!xO<4f!{O?3sub!sC=div!sC<7div_mod!|n83no!}L==mod_pos_b!u\$!sM@neg!sM25!uS$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!z@<:comparison!#Ih=7!sL%e!#F+U6Common7RunDraw:atop_range!t<<>pow!vL$nonneg!#Ki74True!u$>:pow!sf&!#4BA2K!#4BL3!|JD5Psatz06!sOK4!}g>3Pol!}eF!sp&!u>O2!s{K5!sOK7!tLN1!#7`?3!sD@2!#7`E8!sJF7!#5\H1!yS<6option!t_8!#6p1!sIF3!sIE5!uLF!sJG3!upI5!},85False!#E]mBase4j_V6!u0F6!vCE4!#_,8or00".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Section JR5.
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.
  Hypothesis HAT : ATOP = bv_unsigned (en_sp en) - 8388608.
  Variable U : list (list Z).
  Let usp := bv_unsigned (en_sp en).
  Let L := jL usp V U.

  (** the space: 64 KiB-aligned, in HighMem, below the stack's 8 MiB floor *)
  Lemma j_space_ok : ABase.al_space_beg L mod K_ALIGN = 0 /\ (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.K_HIGH_MEM)) <= ABase.al_space_beg L
                     /\ ABase.al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= ATOP.
  Proof.
    ltac2:(KReplay.run1z (kr_t_A_j2pRep5 ()) [] "#$|0p%1p%2p%3p%4p'2g0000p,2enp,1Vp,1UO3g001ES10g001_S11g002=S12g003Vg004fg005Pg005nS13Q!s%1g006SS14O1O1S15O1S16O1S17!s7%8O1g0078!tB$O1O2S19!tI,!sC%jS1:Q1:g008GS1;g008dS1<Q!t:4Q18O1!s$,S1=O1S1>p,1Vg009BS1?Q!s%~!s%~!s%~!s%~!s%~!s%~!s%mg009aS1@!zK%AO1S1BO1S1C!s7%DO1S1EO1S1FO1S1GO1S1HO1S1IO1S1J!sK%KO1S1LO1S1MO1S1NO1S1O!sA%P!s,%Q!{Z/!s$~!s$~!s$~!s$zS1RO1S1SO2S1TQ1;g00:@S1UQ!#3z$Vp,1V!xs$!sM$WO1S1XO2S1YO2Q!#4i2!sX$Z!s|%[O1S1\O1S1]O2S1^O3g00:^S1_Q11Q1^Q11g00;<S1`Q10!s4&WS1af0g00<7S1bO2g00=@S1cO3Q1`g00=^S1dQ!#608!s%<g00>:S1eQ!s%QZO!v\FO1S1f!sC?gf0O2Q1dQ1:Q1:!uR$>_S1h!uR$?mS1i!s0$A<S1jp,2rcO1O2O2O2i201zpB0120g00BA!#:j%3inpp,1w!#9Q%mp,2mop,1JO7Q1`!s%$!v?%fO1S1kQ!xG%l!s<$S!s?$!uZ/3!uo7!s;8e!sPR!#;m%mO1S1n!v//o!vJ;!s$AS1pO2O2S1q!uZ'cQ1X!vy&X!uO$nO1S1r!sL%sO2!sN$qQ1sQ!yx'Q1a!z7$bO2Q!yj&!se$gQ1^O2S1t!wn+!sM$hO2Q1iO2Q!w`2S1uf0!t%%g00CUS1v!#=/%DmS1wg00FFg00GTS1xg00HaS1yg00InS1zQ1VO1g00K;S1{Q1WO1!xm$LHQ1yQ1zQ1>O1S1|Q1{!}#$O2S1}!s>$<!w-:!vm&S1~O1S20!s2$2!s'$2!s@$2!ub$!ue$S23g00MU!y`ES24g00NhS25g00OBS26g00ObS27O2S28Q10Q!s9$PBS29g00P^S2:g00QlS2;Q23O1Q1wO3Q27O3dO5g00SCS2<p,1VQ23O2Q!vQ%Q!vL$TRQ1}!~3Le!s2:3Q1\!yC+2=O1!s$ES2>Q1x!s%$y!w''[O1S2?O1!wH$@O1O2!sC$!wX%H!vo'zQ1U!tG,!t<'S2@O1S2A!s\%!#4SP!s%=eQ2@O1!s$SS2BO4S2CQ24Q!ww'Q29Q2:Q2;Q2C!wh2Q!wc'C!zN$U`!#3uF!|b%!|>%;Q2?!xA%!vS&;Q!#F-$!vT$S2D!vW%;!v6$7O1S2E!sD%DO1S2FO2S2GO2Q19O3g00W3!#5ER3!s%~!|Y&!s$^S2HQ19!#4\%9!u#o!y2AS2I!s=9JO1O2S2KO2S2L!#5t,9Q2EO2S2M!#38%N!#6F$2LQ2NQ1uf0!s1%g00XFS2O!wlCQ1DO8!#7W+2F!yt$YWS2PQ2Fg00Z3S2Q!v-'!#9&$2R!s6$8O1S2SO2S2TO2S2UO2Q!t>G@!t>-!zN/2P!s4+Q!sx%V!sxJH!u80D!sr$Q2D!sl&W!uH$ZP!#@O$ZlQ1Tg00[JQ2E!{n%1!#:N,a!|9$Yf0O2!se&!#:`%2XQ1cO2O2!#>/$f:!sR$TQ2QQ2R!wY$O2S2Yg00[h!s>$Eg00\KS2Zg00\kS2[O1g00]WS2\Q!s3&^7S2]Q11!s3%US2^!s3'_3S2_g00_WS2`!s;'`BS2ag00`aS2bQ2bg00aAS2cg00aaS2d!uW%bLS2e!uK$cO2S2fg00boS2gQ!s<%!yS%hO4g00cVS2iO7g00d6Q!t6&Q2!s]$jg00dXf0f2Q!#9C,eJf0f2O2!#4B$g00f6!t8%f1O3O4S2ki214__ffpB2121i228__varmap!s8$2i235__wit!s5$3!wz'EO2f0i247__arith!sD$4O3O6!wb5Q2Y!wc+l!wc&l!wc&Q1_!u|%fUS2m!~#&!#8B$n!xY,!#?P-]O2S2o!#?S+!#?H0!xL%!#=q%!#:m$5O1S2p!}^&!tA$>O2f0!#?_$!y3%!tT+g2S2q!}l&1>O2S2r!wG&s!tQ$dQ1;Q2E!#EW$<Q!#>`$t!sm'g00gOS2uQ!s\&g00h0S2v!u7&2E!~`&wO1S2x!s<'r!#8;&EQ2sO2Q1a!sf'S2yO2O3pB1000g00hIS2z!sC'Q2P!wP'S2{!|]-y!|]&y!{K&!se+i0S2|!se/!t_%2S2}Q1`!s7&!se$1dQ2y!|M+!se'WS2~!se,w!u6's!uL$!sM+j=S30!sM6yQ2r!sM'!s[$!s:$11Q2u!w4'Q!vI+1>!vI%31O1!s9'9!vF&1>Q2q!wg+3!{D$r!vF,Q2z!sv,!vA$!sN%3!vA-r!uv&r!sB$!uZ'Q2|!s`0!tR$!#7R$!s4$!s]$1d!s]$!v9-Q2~!s]+3!t|'32!v4-Q30!sH52rQ19!sH,2!s:'!v/'!v]%x!ut32E!ut&!xg$34O2Q2M!ut4!sc%!y+/M!ui&M!y+0!ui&!sU%!xt/M!ua&M!ua7!xH134!ua5!xj2M!ua04!s:'!ua%:Q1Y!#7B%!~;$35O2S36!#=hY2J!#=46!s$3S37O2S38!z0,37!z0&9!z0+36!w:&37Q2qQ36Q!s\%:!}[%!s6+;!wE,S3<Q2z!sA,=!zA&!s4%>!wV,3;!wV%3;!sB$!w#'S3?Q2|!sf,@!sJ$7!zG/37!sc%1dQ3;!wd0S3AQ2~!sc,BQ39!uA':!wj-S3CQ30!sN,D!sN-;Q36!sN,E!s_$!s=$!ws&!wj'F!}b-]!vX&GO1S3H!s<'T!}e']!zo$!s_'IO2Q35!vP/J!zr$!sF'K!}k'!s4$L!vP-5!vP&5!sB$!uk,M!{'$!sf'N!sf$!ta$2S3O!}t']!sf%1d!sf$!vS0P!{<$!sf'QQ3G!v''I!vS0R!{B$!sN'S!sN-5Q1T!sN,T!s_$!s=%1f5Q25g00jcS3Ug00kIS3V!uV'O2Q3LeS3WO1S3X!ua+!#@Z$Pf0!sK&S3Yf=Q25Q3UQ!sc%!yI%Q3>eO1S3Z!s`,8!s`%8!sH&S3[fE!s`0!~[%Q2{eS3\O!#B#+f@O2S3]Q2Pf@!sK&fM!s`0!#6$$Q33e!s]/H!t?%H!sE&fUQ!s}1P!sF%P!sz&g00k!#UP&!sK'!#O;l!s%93Q2!~pF!s$C!#WX-!u,$!u=,!u7~Q1e!#MAe!xa%5!#9>$O2!zu%p,3uspQ19O3S3^eQ3^g00m7Q2RQ2SO2S3_!}@&2R!uh&c!s?$!s<'T!|P'!{^'!#9a'RO2S3ag00m_S3bg00n;!s|%f1O3pB0000i252HapB0125S3cQ3aQ3b!sf'!t$/!sF$dp-0!s%/!u?$!s%<g00n_S3eQ2[g00o?S3fg00okS3g!sD$10TS3h!s1%1=S3i!s]$U!#MB$2S3jg011^S3k!s>$GO2S3lO3Q!sd$Q!s<&FO2S3m!s:1EO2S3nQ!t%$Q3j!s='AO2S3oO3!s$%g012GS3pQ!t['33S3q!s1&\S3!#>?$EO2!se'!}N$sO3S3t!t=1HO2S3u!s:'!tC+mO3S3v!s='n!sF4!sc%DO2S3w!uL3BO2S3x!s4'?!#ON%!u1'!u5&4ES3y!yh%ZQ2[O1O3Q!#M8'151S3z!sy$!s+,g015OS3{Q11f4O2f:Q!s2%7O2O4f:!sQ&!#Mo%!sD+9O2S3|O4O4f!st0!sE&5O2f3!s2&8O2S3}O4f2!sI06!t:-:O2S3~O4O4O4Q!#Nu'15mS40!#M`+aQ2b!s%$cQ!s=9g016QS41!sY82_!s=9d!uU$hg0175S42Q2fO4Q2iO7O6S43g017\S44Q2bO1!sj@g018>S4!}~%!#g6%2S46Q42g018aS47!sL%9DS48!tC%Q!sU&nO2O3Q!sb,!#M4$!#Ut$49!so%:O3!tg'8Q!t_'!u~<9gS4;!sB::KS4<!sB7f<O6!vFA!tq&!#5h'!tq&=!tq%>g01:oS4?!#R{%1>O2S4@!u,'7!u,B!s=<!x?V4@Q!x:1Q!x2GQ!wu$Q!wp$Q!wk%4@!uk-m!}$%Q4>!wSMQ!wN9!zNBfQ2g!y#,!w#'A!tC&Q!x-:=O6!w+]3!vAJ>!vA3!{-,4O2S4BO3S4CQ4A!vB~!vB32pO2S4D!v=B>O6S4E!v@F!wxc6O2S4F!t\B?O6O7S4G!t\C!wTA:!{N0!uPZ!tp:@O6S4H!~pG49O2S4IQ!#^V'1!wW$J!~Y5!ssAC!sh,2tO2S4K!yY+!s$3Q2jQ2k!#^W$!#^K$!#^B$i264__x1pB0126i274__x!#[I$7i284__x3!s4$8i294__x4!s4$9i2:4__x5!s4$:i2;4__x6!s4$;i2<4__x7!s4$<i2=4__x8!s4$=i2>4__x9!s4$>i2?5__x10!s5$?i2@4__p!t[%@i2A4__p!t[%Ai2B4__p!t[%Bi2C4__p!t[%Ci2D4__p!t[%D!#B?OQ2wg01;VS4L!#D&%4M!#E&$f2!#WL'f:O2f6!#W?,1`f;Q2Pf7!#Jh'1Q!sg'!sd&4!#[$'f;O2f9!sd0!#Jo%:O2f>O2Q!tA+;!tA,5O2f<!s[7!yR$NfA!#SK$4NfC!#G+&f<Q!#b$%fFQ1df:!yn$!#Fo%!s{$9O2!y@$!#Fk-!s+P126!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$Df0Q1lQ2VQ2WQ2PfV!#Dd$!uf%OO2fIfPfVfOfHQ2D!#kn+1SQ19fWfNf6fUf5f\f^f_fafjOH!#fA$i2E8__sat210!s8$Ei2F!s8'!{m%Fi2G7heq_us!#gK$Gi2H3H24!s3$Hi2I2H!sb%Ii2J2H5!s2$Ji2K3H!s{&Ki2L3H1!s@%Li2M3H2!s@%Mi2N2r3!s2$Ni2O2q!s2%Oi2P3H2!s3%Pi2Q3H!}F&Qi2R3H!}Y&R!sk'S3H19!s3$Si2T2r!sR%Ti2U2q!s2%Ui2V3H18!s3$Vi2W3H17!s3$Wi2X3H16!s3$X!tr'Y3H1!uY%Yi2Z2r!t?%Zi2[2q!s2%[i2\3H1!tr%\i2]3H1!t:%]i2^3H!v^&^!s+$Ki2_2H!tq%_i2`2r!uw%`i2a2q!s2%ai2b2H!tp%bi2c2H!to%ci2d2H!tn%d!s+$Ji2e2H!tm%ei2f1r!s1$fi2g1q!s1$gi2h2H!tj%hi2i2H!ti%ii2j2H!th%j!s+$Ii2k1!x}%kQ2Fg01<!#y2EO6Q1dQ2G!|;$Q2u!#ks&Q!#[Y+^!#[Y0!#l;%4OO2Q2o!#cJ1!sc'!#[H,2o!#Q4$2o!#[H/Q2|!sU,!#[7,!sU$1d!sU$!#cJ2!sU'!#Za&4O!#cJ2!sH32oQ1^!sH+4O!s:'1Q38Q3<Q3=Q3?Q3@Q3AQ3BQ3CQ3DQ!#_#13FQ3JQ3KQ3MQ3NQ3PQ3QQ3RQ3SQ!#[|0Q3XQ3YQ3ZQ3[fEQ3W!#X|$!#Z>&!#\&&_Q3`Q3cQ!#S#0Q!#7c@!s%%3eQ2[Q3f!#P7,sO3!s7-sQ3uO3Q!#Q`&Q3q!s+$r!sf$>O2S4P!sY$S4Q!sH'm!sK&4PQ3w!#P>$Q!#P9$O2!t?-s!s{-s!#Q70CO2Q3x!s_-!tv4!sN%J!#R~+IO2S4R!u1/!t_,!#RS$!#U6&20!#Fa$S!sa'NO2!#R`+!uU/<!sR&!sO'M!sO%!su$!se,L!#Ry+!uN'f!#Su9K!sg%x!tu9!sJ%PO2S4T!s:1OO2Q3l!t21!wW72?O2!x/&!sB-4P!tA&!sV5tO2S4U!t5'Q!v#44UQ4TO3!s4-R!#U[+!xC+!s$'!wl-u!to-!#WW'l!s/'!#W>-!tq+o!t$4S4V!sy&!s//!#Vm'!sV-!#Vw%Q!#Vr3Q3}f4!#UR%<O2!#Ur-~f6!#Vk&!#V\6|f5!sE,f3!#VP/;O2f7!sc/!#VK+!#Q$~!#Q$%!#Fv%]O2S4W!#Q31S4X!#G#I!#Q&4!#VF%YO3S4Z!#QT3WQ4>!#V9+3Q!#V+&[!#N;~!#N;+I!#K>'E!#U5~!#U53!w3%37O2S4\!#U@X!#Qw-!x%%VO2Q46O3S4]Q4[O3!w34\Q4:O3Q4I!v{~!v{-B!v{'!u?ABQ4?Q4WO!#Y\bX!vWP!s+%ZQ4]O3Q4WO3S4^!z\7DO3Q4B!vON!|-F2hQ4FO3S4_!vF$K!#R[JG!wsx!#Qd$HO2!#UW,5O2S4`!tf+H!tkE!w:M!zq-2?O2!#T0&=!#]0$!#3G1m!#;M$S4aQ4_!{9&`!vNIg01=E!tz\Z!tq'>!tf$2g!s?'a!s?'AO2O3S4b!{LI!sc%b!sc'B!s|+Z!{_M!#XKOA!#d:C!#X=$f!tNc!~iG6!vCI6!#Yw,rO2!th~!#63'k!{^&Y!tpIY!sS$!#[^5!tQW4B!#^;1!u=]g!u=&^!zLO!s+%^!sj'<Q2IO1S4c!}@%@!z_$g01=i!sN$`!zz'n!}J$!ux'!#]r6!#]zB!#]r$!#]j$!#]b$!#]Z$!#]R$!#]J$!#]B$!#]:$!#]2$!#]%&l5__x1!#]&$li2m!s5$!#]'$m!s+$@!s+$A!s+$B!s+$C!#L1TG!#\-'S4d!#Pr&;Q1>f2O!#\w&1]f<O2f:!#[\65O2f=O2Q39!#\w1!sb'V!#\@&!$1~'f=O2f7!ss73!$$w$3!#N[&!t`,:!#]l+6O!$N-$V!sj$2!#Pq$!tw+=O2f!$/@,!#\q+<!#\q%!t<,=O2S4e!#]]$!s:$2Hf:O2fE!#]n&!tE,2?!u[$!tO%>O2S4f!s5%2Ef?O2O2f;O3g01>L!t&$!ty':O2S4gQ2>!tp&!sr'>!sr+!sc$Q2AO2S4h!#\i%:Q4hQ2BO2Q4g!uX%`fIQ1df!$;R$!t}%4eQ1df=!#3G$!uK+k!tu%!s?$p!s?+0Q11f=Q!$[a1!t^$4f!vj&?!vj+S4i!tW+1:Q4iQ4cO!$C7$Q2mf@!|$%!$C?%1!#`]X!#`uxl!s+$m!s+$!#a%5f0Q4eQ2KQ2UQ2Pf=Q37O2f7f>f6fEQ2F!#`r-f=Q19Q1XQ1SfDf<f4fCf3fJfKfOfQfUfVfLfXfYOM!~H$!#[y$E!s+$F!#[E$!#\?$!s+$K!s+$Z!s+$[!s+$\!s+$]!s+$^!sJ-_!s+$`!s+$a!s+$b!s+$c!s+$d!sz-e!s+$!$JO$g!s+$!$It$i!s+$!#\q%!s+$ki2n3B6'!s3$n!$0A+p,3HATO6Q1uei2o2AL!sH$oi2p3B!#b@%pi2q2B!s2%qi2r2B!#^m$ri2s3M1!#51$si2t1R!s1$tf1f0O2n210100001012!s/$00!tZ'u2SP!s2$ui2v2DS!s2$v!tI'w4B20!#5v$wi2x4B20!#62$x!t$+1!t$9Q12p,1LO1f0O6i2y2SB!s?$yo").
Qed.

  (** the empty concrete state is well formed at the initial state *)
  Lemma j_awf : ARep.awf L (jst L) jX.
  Proof.
    pose proof j_space_ok as (S1 & S2 & S3).
    unfold ARep.awf, jst, ainit, get_cls. cbn [a_space_beg a_ptr_array a_cls a_live a_next jX ARep.x_cls ARep.x_busy
                                               ARep.xc_free ARep.xc_cache].
    repeat (match goal with |- _ /\ _ => split end); try reflexivity; try assumption.
    - intros c Hc. rewrite lookup_empty. cbn [default aclass0 c_mapped_user c_allocated_user c_num_freed
                                                c_mapped_free_array c_count].
      unfold ARep.busy_slots, ARep.ndist, max_count, get_cls. cbn [a_cinit a_cls jX ARep.x_busy filter map app].
      rewrite lookup_empty. cbn [default aclass0 c_allocated_user].
      unfold K_FREEARR_OFF, UWIN, K_FREEARR_MAX. rewrite ?Zmod_0_l.
      repeat (match goal with |- _ /\ _ => split end); try lia; try constructor.
      all: try (let kk := fresh "kk" in let HH := fresh "HH" in intros kk HH; inversion HH).
      all: try (match goal with H : In _ _ |- _ => inversion H end).
    - intros b Hb. inversion Hb.
    - intros p c n Hp. try rewrite lookup_empty in Hp. discriminate.
    - intros p ch Hp. try rewrite lookup_empty in Hp. discriminate.
    - intros b1 b2 Hb. inversion Hb.
    - intros NE. exfalso. apply NE. reflexivity.   (* mmap-port: awf's a_cinit conjunct; nothing is busy here *)
  Qed.

  Lemma j_ablocks : AHeapP.ablocks L (jst L) jX [].
  Proof.
    unfold AHeapP.ablocks. repeat (match goal with |- _ /\ _ => split end).
    - intros p A n H. inversion H.
    - intros cls A n H. inversion H.
    - constructor.
    - constructor.
  Qed.
End JR5.
