(*            (shared C5               , rules                ):                                ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                               11 border Require(s) re-pointed at the twin's D17b/ texts, 20 line(s) changed; nothing else differs *)
(*                    the BOTH edition of                   (the      tree's bytes): the path twin, and by hand
   the HOMES of two names: `CSAFEA` is Both.D6A.DeflSafeDefsA's (            's        of         re-homed out of
   DeflInstA; written by its whole path), `DSTORED_SAFEA` is Both.D6A.DStA6a_YW's (            's split by name).
   Every laid both statement it cites is the template's words. The template's header follows. *)
(*              (W4b part a,           ): DeflOblA.SAFEGA CSAFEA at alive call's run state with a header record
   (gzhead <> 0),         / unit-d's FG road at CSAFEA in place of U's CS6x. Every lemma on that road is generic in the
   block SAFE except the last steps, which are restated here:
   - FBSAFE6u_gz (       's gzk tactic) and CSAFEA_gz: CSAFEA reads no gzhead (       's arm transfers ZdGzk*U at
     FBSAFE6u; stored's transfer a Section hypothesis STAgz, with stored's SAFE STA, as in ZdSafeA0U);
   - BSEA (ZdDeflSafeG7U.BSE at CSAFEA) from ZdDeflBseU.BSE_gen;
   - SAFEGA_of_bse3 (ZdDeflFrG3U.SAFEG6x_of_bse3's proof over FrG3U's generic hcase_DIGc3 / HX_cases3);
   - NHA (unit-d's ZdDeflNh2U.NH_of over ZdDeflNhU.NH_core at CSAFEA).
   Model level, image free. NEW. *)
From Stdlib Require Import ZArith List Bool Lia Setoid.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees TreesTab TreeModel ScanModel SendModel CompressModel BuildTreeModel GenBitlenModel
  RefSendTree3 RefSendTree4 RefFlushBlk9 RefFlushBlk11 DeflateInvKeep OverlayFBS RefDeflFastOk FB6
  DeflateGzSw0 DeflateGzSw1 DeflateGzSw2 DeflateGzSw3 DeflateGzSw4 DeflateInv DeflInvCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateHdrpDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import Defl6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import Defl6g_M Defl6h_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Defl6x_G. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6x_T0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6u_E8M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require TFB6u_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflOblA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflSafeDefsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DflA6a_F. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_YW.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdGzkTac ZdGzkBtU ZdGzkFbU ZdGzkFbsU ZdGzkFb2U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvGU ZdDeflInvG3U ZdDeflInvG7U ZdDeflInvG8U
  ZdDeflInvG11U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdGzkHuffU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdGzkRleU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdGzkFastU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdGzkSlowU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflBseU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflSafeG2U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflFrG3U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflNhU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.DU.Zd Require ZdSafeA0U.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdSafeGAU () := KReplay.lz_vm "##n|I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z!sD/4Init9Datatypes6option00C!tt[2DU2Zd8ZdGzkTac7gzk_andC!ulk=RefFlushBlk117fb_safeC!vsx:set_gzheadC56Stdlib6ZArith6BinInt1Z2ltK!w2?1!tiy8ds_level!x9<4bool00!u/<3eqb!tjy<cs_data_typ!w`z7ds_strm!t+l6ZIface9Z_UNKNOWN!w}zset!u/q!t,0>cset!wBv5Trees@detec!t-}:build_treeK!yLytree_id01!t-~_id02!xMy=ds_l_max_cod!wDs9scan!wC$!u3}d!u3+!wG~_id03!v;rB!zY%bl!v?$_loopK!#6w:3nat02!sEA1!#9&?2!sD=8positive!sKI1!sKG3!x_y;set_opt_len!#7Nr6wrap64!#:{<add!#>Ryds!uK+!tL<mu!#=-25Logic3and!#=%=2le!vGs7arr_get!v'y?ds_dyn_l!{|$fc!v0=pow!tQ~yn_d!tQ'!#4k{!~['fcC!|c,Classes9MorphismsMtrans_co_eq_inv_impl_m!sE&C!y+8iff!sy5?Relation!s6&>iff_Tran!}l%!u^\!#Ho$9ZdGzkFbsU:!#Gi%_gz!uN??eq_proper_proxy!u#E;reflexivit!sTF=iff_R!sX&!uTc!#KE0imp!uP?N!tD+_partial_app!wy+!~#82eq00!s{?:respectful!sM?@r!tJ,!v{$!sS?I!sS,!s]0!wS7!s\,J!sR,eq_dom!sc,!|:tGzSw0=gzsw_!#Kf&!{X88!|&$d_r!#Rkx5cstrm00K!x%;1!upy7!up$if!t+y<!vv'!#J^w!x%-!#Kj{GzSw2E!u=%!#Jij!~O7let!#3wEeq!#6Mf!ub?1?!ub$!#LE+!w|yB!}#+!#J:t!uE0>!y5%!#JF{!uD1d!uD~zSw0G!wc-!#IO-!t<y@!|i+!#Dl&!z`D<eq!#;X,4!#B9%;setoid_ring>Algebra_syntax8equality!sS86Ncring;eq_not!t7%5!tR+!#J4%6PosDef3Pos3ad!#^5<7pos_sub!#L6?3!#D><sub!sC=opp!ue9!u8%_initial4Zops!ua?>!sT$plus_com!szH2Zr!xny?!{='!#J[BAP!#BD$instance_!#ebqll!uWl!#K&%4parr!s{s3!szo!wP0D!#3g'!#L$-!t9~!t9&d!t9~!#65,!#Km,!t7[4D17b3D6U7TFB6u_18FBSAFE6u".
Local Open Scope Z_scope.

(** FBSAFE6u (CSAFEA's flush-block SAFE) reads no gzhead *)
Lemma FBSAFE6u_gz : forall s g buf len last,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_1.FBSAFE6u (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_gzhead s g) buf len last <-> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_1.FBSAFE6u s buf len last.
Proof. ltac2:(KReplay.run1z (kr_t_ZdSafeGAU ()) [] "#$1Rp%1p%2p%3p%4p'2g0000S10g001VS11g0024Q11O1Q11Q!s6%VS12g003fS13g005ES14f4f3O2S15f2f1f0O4S16Q13f4!s6,7g006fS18g007BS19g007`S1:Q15O1S1;O2S1<g009?S1=Q!tR$9_S1>g00:<S1?g00;_S1@Q14f5f4O2S1AO1S1BO1g00==S1CO2S1Dg00>WS1EQ1Ag00@6S1FQ1Bg00A[S1GQ1AO1O2O2Q1An010!s#$2!um%H!tD%C;S1If0g00DUS1JO2S1KQ10Q!s;&F5S1LO2S1M!sU%GUS1Nf0O!v>&I9S1Of1Q1Jf0O3!sI%JRS1P!sI&Q!sD%L!sD&!s|'L6S1QO2S1R!sY%MVS1Sg00O8S1TQ!s%Rg00OWO1!s$CS1U!tJ$P6S1Vg00PTS1Wg00Q9S1XQ1WQ!s4%^S1Y!sU%ZO1S1[!s2%\O3S1]!uj%RCS1^f1g00SeS1_g00U<S1`Q!s%'g00UYS1af1!wr$W:S1bQ1VQ1XQ!t%'cQ1`f0!s;$Y!wg%S1dO2!sL'W!sO&O1S1eO2Q!s'%VQ!ta%fO2O1O2!vX%WWS1gg00X2S1h!sJ$W!s%4!s\$i!v&1jQ!x5%O2S1kQ1gQ1hQ1cf!s~$g!x#$!s9%9f0O2S1lQ18!u#&W!tq$!s%+!s~0!u@%m!sc+g00XNS1n!vW%YfS1of2O1f1O3S1pO2Q18Q1pg00[L!t&'!uo$!v#'X!vS,O1S1q!t~%rO2O2pB1!{,$si201ipB1120S1t!u4-!u&1q!tn,u!tn+Q!ti'[iS1v!ti,w!ti&wQ!t;1x!t6'y!t36XQ!yD%!t3%z!t35]OS1{!t3,|!t3&|!t32}i211c!t8$1S1~O2S20O2S2!t#%22i222X6pB2122i232mb!s2$3S23i242X5!s5$4S24i252X4!s5$5i263mcd!s3$6S25i272X3!s5$7i283mcl!s3$8S26i292X2!s5$9S27i2:2X1!s5$:S28i2;2s0!s5$;!u&%!u=$9Q1:f4!wh$29Q1=!~M$>Q1?Q1@f5!xD%CO2Q1Ef5Q1F!s<&Q1G!sC$2O2f5!#4Q12:Q10Q28!t9/g00_3S2;p-!s1$mS2<g00`FS2=Q16Q17g00a7f4f3!#73%5Q17!s=%bKS2>p-0Q17O2g00c7S2?p-0Q!si$ceS2@Q17O4O:g00dUS2AQ1<Q!uB4!#7h$2B!uF,Q1!uG$2BQ1G!sD&C!#6s$!uH4D!uH/!vC34!vC+S2EQ1Ef4!vF&4!vF%4!yr&2Ff4!t#3G!t#0!v>$Q2<Q2=!u:%g00eeS2H!#:w$p-0i2<1y!yz$<g00f`S2IQ1!#4_$g:S2J!sL%Q!s<&Q2<O4S2KQ18g00gaS2L!sp+!sk%!z{&2MQ!sb$!sA/!sk,KO4S2Ng00hNS2OQ2MQ!s4$iDS2P!s[4KQ!s;$!u?'@O4O4S2QO3Q18O4Q19Q2>!s[$9O2S2RQ1;!z?&g00j;!#=:$O;Q29!s%$!xg$29O2Q!xb'Q2@Q29!x]&k_S2S!st$!w,$Q11!u+$0!wi'D!xU$A!wV$Bf0!#<A7Q14Q2:f4O2S2TO3i2=1zpB012=Q2S!sl$4!xC+!yB$!|<'UO2f3O2!x0$!tC0f0!t35!t%%>1d!t%$>Q2Sg00l=S2V!y@'2V!sm1>Q1?!#<}$!zm$4!}8'f0!}3/4!uH72TO3!t6$1!u9-!s|$2EQ!zE&121!sV'!u<0f!se->g00m[S2W!sj&2Gf3O2S2XO2!sv,14Q2F!si%5!s~1g00n5!tA'f3O4O6Q2Bg00oS!xV&6!}=&2UO2g0116f4f3Q2UO3O6Q2Cg012Z!sQ+!v<%2DQ2XO3e!s5,!tj$f0f4O2i2?1w!u1$?Q2GO1O3g014FS2Y!sL$HQ!#4J$!sU$5O2S2Z!sS&!}<&012;S2[Q2[f0!s:$;!v6+O1g015VS2\!s3$Q1IQ2ZQ1JO2S2]!w#$K!sy%^g016FS2_f0Q1Jf5O3Q2^!s%$>!ss$^O2Q!vp%2^O2O:!u?']Q2^!uN-]!tw+6O2!tt'KO1O3Q!uD&IQ14f1f6O2!tU$Q1If1!s0&!s`&7O2S2`!uY-7!s2$:S2aQ2a!uY6Q!uT/`Q1LO2S2b!uT$M!st%cQ!uO%Lf7O3Q2c!s%$!uO%c!uO,c!uO/bQ2c!uO-b!tm+8!uO,M!uO68O2!tP$!uO&L!uO-9O2S2d!uO-6!s2$9S2eQ2e!uO,1!#4s+\!#J@%NQ2dO1S2f!#B$%g017lS2g!s|%!s;&!s,'!#4Y%!#BQ%!uT$!s5,!uX&1Q!sr+!u\'!s9%1f0!tp'!sD%!uY'!tT$!uY$:O2S2h!t>%!#L-$!sZ,1Q1OQ14f2f;!xP$f0O3S2i!uQ$!#>j$7S2j!sT$8!sT%f!sM,k!sM1l!sM%f0!tj$!x`82i!~$$kf;O2S2mg019US2n!sz&f;O4Q2m!s%$!x\%m!x\,m!x\/iQ2m!x\-i!wz+<!x\+2k!x\/!u[$3f<!u[%1O3Q1Of3!s2+!sd&=O2S2o!x`-5!s2$7S2pQ2p!x`@PQ2oO1S2qQ!#LN$g01;:!sy%!s8&!s,'!x]&P!x]1P!x]3!so'!x]-q!x%0P!x]3P!x]%>O2S2r!t>%!x]=?!{^$!x6%s!uN$!#D:%S2t!sT$6!x],!sM&u!sM1v!sM%!x]@s!x]$uf?O2S2wQ!xX%Lf0f?O4Q2w!s%$!xX%w!xX,w!xX/sQ2w!xX-s!wr+@!xX,u!xX6@!uV%!xX,L!xX0AO2S2x!xX-4!s2$5S2yQ2y!#4cBxQ1QO2S2zQ14Q1R!st%{!#4c%QfAO3Q2{!s%$!uS%{!uS,{!uS/zQ2{!uS-z!tm+B!#4c+R!#4c5BO2!tP$!#4c%Q!#4c,CO2S2|!uO-!#<S$4S2}Q2}!{%@SQ1UQ2|Q1\O3S2~Q1]g01<cQ1Uf0Q1\fCO4Q1]Q1]!{%']!z},]!zy/~Q1]!zu-~!zA0]!zq/!tA$!uI$DO2S30!tJ$!s=%f1!s3&!z}1^!z}%EO2S31Q1_Q!#Sc,Q1aQ31O1S32Q1dO2S33Q1eO2S34!s-&5Q1fO2S36O1S37O2S38!v/$!#L>$2S39!t9$3!t9%f2!t/5f2O1!t'&:!s{&;!s-&<!t'&=O1S3>O2S3?!t'1@!t'%!|@?38Q14Q3?!uW%A!s>%!s<&!t_$!u+%BfEO2Q3Ag01>Qf2fEQ37O3Q2L!xv$1Q10i2@1vpB112@i2A1s!s1$AS3CQ2J!sK+!sF%!tS,!#Hl$!#IP,!s?%O4S3DO4S3EQ2OQ3CQ3EQ2P!sl33D!#Hc$!uM-g01@8S3F!sl&O4S3GO3!uX$BQ3?Q2H!tY;3DQ1^!uF/!sF%!#Jh%3HQ!tZ&!s/$!s{%^O4f2!}$%f2O2Q37Q3>Q!#KS'B112=!#KG'g01@g!s-%AT!s9$9!#Yh&!sG%!s%%f1!ws%!s0$2Q1Vg01B<f1f0O2S3I!uX$B]S3J!s9%i2B2y'n0112<0003001012B!s'$!sm-3Jf0f1O2g01C>Q3IO1!sY9i2C1xi2D2x!sz%C!sG,D!s'$!yf$<!s+$CS3KQ1bg01C\S3Lg01D9S3M!x9'g01DVS3NO9O2!s:'O4S3OQ2O!v?03O!x4'!#3$+3F!sV+PO3Q1_Q36Q3=g01E?S3Q!v]2!tV$Q3LQ!tL,Q3Ng01EjS3RQ35Q3<Q!s\JQ3RQ34Q3;!sWP3Q3:!sWP2!~7&g01F!|]$O2Q1dQ1d!#5@&dO2O@Q1eQ1e!s9'!~Q$S!s<+!s1%fQ1f!sG'fO2O@O7O;fEfE!s;%fEO2O:O6Q3AQ3A!#8l%3A!#8l'3A!#8l,38Q3A!#8l+!#4X$14f0fF!#8l'3?!#8l-^!#;A$FO2S3T!#5r6TO1Q1bQ!#bA$1!#bA/3UO!#b&&!s'$!#b#'^f3!#5\53O1Q!sY<!tu&GO2S3V!#:%+1gQ!#b,-!tD$WQ21O2S3XO2S3Y!sR$2S3ZQ3Z!#:I$12!sT$jQ1NQ3VO1S3[O2S3\!sp&3W!#`b&m!#_91Q1o!#8x$IO2S3]!#_>%3^O2Q18Q3^!#_>03_!#`K%3`!sw'!#a?2Q1vQ!sn,a!sn&a!sn2b!sn'c!sY$!#`w2Q1{!sk-d!sk&d!sk2e!#`n%3fO2S3gO2S3hO2S3iQ3X!#Z]/!u~%!#ZX,!#YK3Q1hg01H7S3jQ1j!zY'jO2Q3[!#KF'g!ws%O;!vt$k!#X_%1k!#X_11kO4O:Q12Q3W!s%$hQ21!sH03WO4!sF$`Q1tQ3gQ20g01HbS3k!tq%Q3_!#4\$!s5$s!s2,2A!x1$!x4:1fHO2S3lO1S3mf0O3S3nO2S3o!v]$n!v]$S3pO2!se5f1O1!sX%qO2S3r!sX$q!sX&s!uX3m!u6&oQ3rQ3pQ3s!w61!s>$!w6BQ3jQ19Q2RQ3nQ3qQ2Lg01J2S3t!#BF%!#6l'0i2E1a!s1$ES3uQ2JQ!sK6Q2Ig01KGS3v!#=:+1!#=:/!#7C%wO4S3xQ2OQ3uQ3xQ2PQ3v!sq03wQ3PO4O3S3y!vA%O1Q3m!vF&g01L[!w3%f0f0!#4b%0O2S3zO:S3{O;!v6$r!y8&3r!v^23r!y8$!vQ0!vc%!#aI512CS3|Q2N!u#$!s/%QO3S3}!xD&3qQ3{Q1rQ1r!zw'!w|$~O:Q3s!s}$!tU%!x533sO4O:O6O6Q2<Q3_Q1sO2e!z'%!xO&cQ1yQ3fQ1~Q!zZ,b!zZ-x!zZ1u!~o:lO1S40!yw$41O2S4!~0$4!ty&43!zQ6v!zQ+44O2S45!sX$4!sX&6!zQ3u!u$%42Q45Q43Q46!v~0!s>%!zQL41Q44Q2L!y8&!xt-40!ti&g01NF!xt-!xj$47O;!tO$5!w;&45!tw245!xj4!t|&L!xL&!xG%!tP%47!xG&!x<$46!sO$!t#%!ux346!x<0bQ1x!x</!x,,e!x,-}!x,1z!#719!x,$8!wS%9O2S4:!tq$9!wS&;!x,6{!x,,<O2S4=!sX$<!sX&>!x,3z!x,&:Q4=Q4;Q4>!vA1!s>$!x,M9Q4<!x,98!ti&g01P1!x,4?O;!tO$=!w+'=!w+3=!x,5!t|%!x,2!tP$4?!x,0>!sO$!t#%!ux34>!x,0eQ1}!x,-O6!s$%Q2<Q1gQ3\Q3iO2Q3YO2ei2F2w!#d^$FO8i2G1EpB212G!so$9Q3@!sK$H2w!#bP$HO8!sF,2~!vq$^Q30!#A@60!#O+%!#@N9!#Nr&!s+$3Q23!t8$I2w!#a9$I!t80zQ!#Sn%2124Q24!sR$J2w!#\'$J!sR0tQ2v!sF$K2w!#Vq$K!sF0q!u+$OQ2r!$%O,!#Yj&!s+$6Q25!sh$L2w!#U2$L!sh0jQ2l!sF$M2w!#DU$M!sF0f!t0'h!$&w+!#`S'!s+$8Q26!sh$N2w1!sh$N!sh0b!sX$!#y[$9Q27!sR$O2w!#TU$O!sR0]!sR$!s~%:Q28!xi'?!sL'!xk&g01QZS4@Q!$/_+Q4@!$/\+!t2$P4las!#]4$Pi2Q3len!s3$Qi2R3buf!s3$Ri2S1g!s1$S!s+$Ao").
Qed.

Section Gz.
  Variable g : Z.
  (** stored's transfer (ZdSafeStoredAU) *)
  Hypothesis STAgz : forall Y f, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DStA6a_YW.DSTORED_SAFEA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_gzhead Y g) f <-> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DStA6a_YW.DSTORED_SAFEA Y f.

  Theorem CSAFEA_gz : forall Y f, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflSafeDefsA.CSAFEA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_gzhead Y g) f <-> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflSafeDefsA.CSAFEA Y f.
  Proof using STAgz.
    intros Y f. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflSafeDefsA.CSAFEA, DflA6a_F.strat_safeA. rewrite gzsw_ds_level, gzsw_ds_strategy.
    pose proof (fun s b l t => FBSAFE6u_gz s g b l t) as FBgz.
    destruct (ds_level Y =? 0); [exact (STAgz Y f)|].
    destruct (ds_strategy Y =? 2); [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdGzkHuffU.huff_safe6u_gz g OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_1.FBSAFE6u FBgz Y f)|].
    destruct (ds_strategy Y =? 3); [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdGzkRleU.rle_safe6u_gz g OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_1.FBSAFE6u FBgz Y f)|].
    destruct (ds_level Y <=? 3);
      [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdGzkFastU.fast_safe6u_gz g OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_1.FBSAFE6u FBgz Y f)
      | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdGzkSlowU.slow_safe6u_gz g OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_1.FBSAFE6u FBgz Y f)].
  Qed.
End Gz.

(**        's BSE at CSAFEA: the block part's precondition at every block entry FG's invariant reaches *)
Definition BSEA (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (f : Z) : Prop :=
  forall ws hs PBL ILEN OCAP tot0 Y, 512 <= PBL -> PBL = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lit_bufsize s * 4 -> ILEN < 2 ^ 31 -> OCAP < 2 ^ 31 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdDeflInvG7U.DIGc ws hs PBL ILEN OCAP tot0 Y ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_status Y = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.BUSY_STATE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending Y = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending_out Y = 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflInvCore.dcore ws hs PBL ILEN OCAP tot0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_gzhead Y 0) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U.Defl6x_G.bsafe_f OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflSafeDefsA.CSAFEA s f Y.

Section ST.
  (** stored's SAFE at a level-0 drained BUSY state and its gzhead transfer (ZdSafeStoredAU) *)
  Hypothesis STA : forall ws hs PBL ILEN OCAP tot0 f, 0 <= f <= 5 -> ILEN < 2 ^ 31 -> forall X,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflInvCore.ZB ws hs PBL ILEN OCAP tot0 X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_status X = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.BUSY_STATE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_level X = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DStA6a_YW.DSTORED_SAFEA X f.
  Hypothesis STAgz0 : forall Y f, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DStA6a_YW.DSTORED_SAFEA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_gzhead Y 0) f <-> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DStA6a_YW.DSTORED_SAFEA Y f.

  (** ZdDeflBse2U.BSE_U at CSAFEA *)
  Theorem BSEA_of : forall s f, 0 <= f <= 5 -> BSEA s f.
  Proof using STA STAgz0.
    intros s f Hf ws hs PBL ILEN OCAP tot0 Y HP EP HI HO _ SY PY POY D0.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdDeflBseU.BSE_gen _ s f ws hs PBL ILEN OCAP tot0 Y); try assumption.
    - intros Y'. exact (CSAFEA_gz 0 STAgz0 Y' f).
    - exact (ZdSafeA0U.csafeA_of ws hs PBL ILEN OCAP tot0 HP f Hf (STA ws hs PBL ILEN OCAP tot0 f Hf HI)).
  Qed.

  Section FR.
    Variables (ws hs PBL ILEN OCAP tot0 : Z).
    Hypothesis HPBL : 512 <= PBL.
    Hypothesis HOCAP : OCAP < 2 ^ 31.
    Local Notation DIGc := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdDeflInvG7U.DIGc ws hs PBL ILEN OCAP tot0).

    (** ZdDeflFrG3U.SAFEG6x_of3 at SAFEGA CSAFEA *)
    Theorem SAFEGA_of3 : forall gzh s f, DIGc s -> 0 <= f <= 5 ->
      0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s) < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s) < 2 ^ 31 ->
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_status s <> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.FINISH_STATE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_wrap s = 2) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_next_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s) = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U.Defl6h_M.rank_err s f = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateHdrpDef.HDRP gzh s ->
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_T0.hcase s -> forall Y, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U.Defl6x_G.HX gzh s f = (Y, None) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U.Defl6x_G.bsafe_f OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflSafeDefsA.CSAFEA s f Y) ->
      (~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_T0.hcase s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6u_E8M.dsafe6uh OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflSafeDefsA.CSAFEA s f) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflOblA.SAFEGA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflSafeDefsA.CSAFEA gzh s f.
    Proof using HPBL.
      intros gzh s f Hs F AO AI W NI RK HD BS NH.
      unfold DeflOblA.SAFEGA.
      split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdDeflSafeG2U.DWF_DIGc ws hs PBL ILEN OCAP tot0 HPBL s Hs)|].
      split; [| exact NH].
      intros Hc. pose proof Hc as (HS & _).
      assert (W2 : ds_wrap s = 2).
      { apply W. destruct HS as [E|[E|[E|[E|E]]]]; rewrite E; discriminate. }
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdDeflFrG3U.hcase_DIGc3 ws hs PBL ILEN OCAP tot0 HPBL OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflSafeDefsA.CSAFEA gzh s f Hs F Hc AO AI W2 NI RK HD
               (BS Hc)).
    Qed.

    (** ZdDeflFrG3U.SAFEG6x_of_bse3 at SAFEGA CSAFEA *)
    Theorem SAFEGA_of_bse3 : forall gzh s f, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdDeflInvG3U.bytes (match OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_extra gzh with Some l => l | None => [] end) ->
      DIGc s -> 0 <= f <= 5 -> ILEN < 2 ^ 31 ->
      0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s) < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s) < 2 ^ 31 ->
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_status s <> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.FINISH_STATE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_wrap s = 2) -> (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_status s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.GZIP_STATE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.Defl6_M_free.G3 s f) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_next_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s) = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U.Defl6h_M.rank_err s f = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateHdrpDef.HDRP gzh s ->
      BSEA s f -> (~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_T0.hcase s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6u_E8M.dsafe6uh OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflSafeDefsA.CSAFEA s f) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflOblA.SAFEGA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflSafeDefsA.CSAFEA gzh s f.
    Proof using HOCAP HPBL.
      intros gzh s f BY Hs F IL AO AI W NG NI RK HD BS NH.
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdDeflSafeG2U.run_facts ws hs PBL ILEN OCAP tot0 HPBL s Hs) as (EP & _).
      apply (SAFEGA_of3 gzh s f Hs F AO AI W NI RK HD); [| exact NH].
      intros Hc Y E. pose proof Hc as (HS & HG).
      assert (W2 : ds_wrap s = 2).
      { apply W. destruct HS as [E'|[E'|[E'|[E'|E']]]]; rewrite E'; discriminate. }
      assert (G : ds_gzhead s <> 0).
      { destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdDeflSafeG2U.hstat_cases _ HS) as [Gz|H4]; [exact (HG Gz)|].
        destruct HD as (_ & HB & _). apply HB. unfold hdr4 in H4.
        destruct (Z.eqb_spec (ds_status s) EXTRA_STATE) as [X|X]; [left; exact X|].
        destruct (Z.eqb_spec (ds_status s) NAME_STATE) as [X'|X']; [right; left; exact X'|].
        destruct (Z.eqb_spec (ds_status s) COMMENT_STATE) as [X''|X'']; [right; right; left; exact X''|].
        destruct (Z.eqb_spec (ds_status s) HCRC_STATE) as [X3|X3]; [right; right; right; exact X3|].
        cbn in H4. discriminate H4. }
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdDeflFrG3U.HX_cases3 ws hs PBL ILEN OCAP tot0 HPBL gzh s f BY Hs ltac:(lia) Hc W2 G NG Y E)
        as (HY & SY & PY & PoY & DY).
      exact (BS ws hs PBL ILEN OCAP tot0 Y HPBL EP IL HOCAP HY SY PY PoY DY).
    Qed.

    (** ZdDeflNh2U.NH_of at CSAFEA *)
    Theorem NHA : forall s f, DIGc s -> 0 <= f <= 5 -> ILEN < 2 ^ 31 ->
      0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s) < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s) < 2 ^ 31 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_next_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s) = 0 ->
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_status s <> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.FINISH_STATE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_wrap s = 2) ->
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_status s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.FINISH_STATE -> f = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_FINISH /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s) = 0) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U.Defl6h_M.rank_err s f = false ->
      BSEA s f -> ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_T0.hcase s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6u_E8M.dsafe6uh OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflSafeDefsA.CSAFEA s f.
    Proof using HOCAP HPBL STA.
      intros s f Hs F IL AO AI NI W F666 RK BS NHC.
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdDeflNhU.NH_core ws hs PBL ILEN OCAP tot0 HPBL HOCAP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflSafeDefsA.CSAFEA s f Hs F AO AI NI W F666 RK
               (ZdSafeA0U.csafeA_of ws hs PBL ILEN OCAP tot0 HPBL f F (STA ws hs PBL ILEN OCAP tot0 f F IL)));
        [| exact NHC].
      intros EB G.
      assert (H4 : hdr4 (ds_status s) = false) by (rewrite EB; reflexivity).
      pose proof Hs as (D & _).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdDeflNhU.hn_get s H4) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Glb).
      pose proof (co_pbl _ _ _ _ _ _ _ D) as EPB. rewrite Glb in EPB.
      pose proof (DIGc_last_flush ws hs PBL ILEN OCAP tot0 s f ltac:(lia) Hs) as H1.
      assert (Hx : DIGc (X3 s f) /\ ds_pending (X3 s f) = 0 /\ ds_pending_out (X3 s f) = 0).
      { unfold G3 in G. unfold X3, X2, X1 in G |- *.
        destruct (Z.eqb_spec (ds_pending s) 0) as [P0|P0]; cbv beta iota in G |- *.
        - assert (P1 : ds_pending (set_last_flush s f) = 0) by (destruct s; exact P0).
          split; [exact H1|]. split; [exact P1|]. exact (DIGc_po0 ws hs PBL ILEN OCAP tot0 _ H1 P1).
        - specialize (G P0).
          destruct (DIGc_flush ws hs PBL ILEN OCAP tot0 HPBL (set_last_flush s f) H1 ltac:(destruct s; exact P0))
            as (Hx & Hao & _ & _).
          destruct (Hao G) as (Px & Pox). split; [exact Hx|]. split; [exact Px | exact Pox]. }
      destruct Hx as (Hx & Px & Pox).
      pose proof (X3_keeps s f) as (Ks & _).
      assert (D3 : dcore ws hs PBL ILEN OCAP tot0 (set_gzhead (X3 s f) 0)).
      { pose proof Hx as (D3 & _). rewrite (hn_gz0 (X3 s f) Px ltac:(rewrite Ks, EB; reflexivity)) in D3. exact D3. }
      exact (BS ws hs PBL ILEN OCAP tot0 (X3 s f) HPBL (eq_sym EPB) IL HOCAP Hx ltac:(rewrite Ks; exact EB) Px Pox D3).
    Qed.
  End FR.
End ST.
