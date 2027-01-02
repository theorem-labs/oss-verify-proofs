(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AImg AProto ABase ADepot_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AKit2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AsanW Require Import AModelFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import F_apoison. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import F_aalloc_s. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import F_aalloc1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import F_aalloc2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import F_aalloc3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_F_aalloc () := KReplay.lz_vm "##S>I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00!sH<4list00C99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees3Lib5Frame3ivlC<!sgT4D17b3DUA3Tr25AsanW9F_apoison<!s,%_cells!tl`5munch!siawmono!uYi4AImg5asegs!w[,5Lists7ListDef6Forall!w|?prod!sF/!yv4Z!sd45Logic2or00C56Stdlib6ZArith6BinInt1Z2le!u\i5ABase7AIMG_HIC!u>;3fst!sC=snd!t\uLO!ut<3addC!wZ::!wZ%_ind!ya`=disjoint_fromK!wi74True01K!}iA!sFC2K!ySA1!tJ83and01I4!v@&9micromega:ZM!s1';!vU%!up$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK!u[=3nat!sEC1!u2N!sR76VarMap1t03!sD@2!sD@!w47!sD,!v~75Tauto8GFormula08I!vMC7!sQ'0C!su;5eKind!#3x<uni!t\?4kind!vD8!t|34K!t|L!su77EnvRing5PExpr!w@8!sI2!z5E3Op203!#<YF!}+>!v?$!sF=!#<y&2!vAF6!wl<8B!sJ&C!zy@CZ!sT$Checker_sound!~N82eq01!xc=bool!#@U-!sF81I!t$;0!ttA=!tt0C!{m<4fi!u5/!#;25!tQ93and!#@i[4Step8rw!#?h$!tL@2I!#8`YCells4cell00K!sje1C!#Ei?7Z_to_bv!t8f4C!sj_8!vq$_at!slZ3Mem5wr_at!#=a;6of_n!t/\!tu%:!tu%size!uegwf!ue^8byte!vQ^!tX%;!tX%!sr$!so`7cell_wf!#CB;6length!#BI<powI!#=3?0!t&25Peano2l!yK_3mrd!se^2w!#6u+!#DL$4List9nth_errorI4ELinuxProcessSemantics?!s<2<MemImageType7Segmen!#NCbB!#4Y&_transpor!|+=2l!#HD2!#6/%notC!u:J>Riscv!sE+5wview!#<{D1".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
(* [comment removed for export] *)
Local Ltac band_lin :=      (* [comment removed for export] *)
  repeat match goal with H : iclr ?a ?n |- _ => unfold iclr, AIMG_LO, AIMG_HI in H end.
Local Ltac with_band H tac :=
  let H' := fresh H in pose proof H as H'; unfold sclr, iclr, ablk, KLS, AIMG_LO, AIMG_HI in H'; tac; try clear H'.


Section CANSEC1. Context {rc : runConstT}.
(* [comment removed for export] *)
Lemma poison_cells_frame_b : forall m m' W,
  poison_cells m -> munch W m m' -> wmono asegs m m' ->
  Forall (fun iv => AIMG_HI <= fst iv \/ snd iv <= AIMG_LO) W -> poison_cells m'.
Proof.
  ltac2:(KReplay.run1z (kr_t_F_aalloc ()) [] "#%:Ip%1p%2p%3p%4p%5p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1g002;Q10Q11Q!sG%9O1S1:O1S1;pB1!t:$<Q1<g002]S1=g003=S1>!sa$4>S1?f2!s2$5[S1@f1f3f2O3g006^S1Ag007aS1Bf4f3!s<$92S1Cg009SS1Dg00:3S1EQ1EO2S1FQ1Fg00:QS1Gg00:kS1Hg00;GS1Ig00<[S1JQ!sT$f0O3O2Q!sE$=8S1K!s=,g00=US1LO2O2i202ivpB0120S1Mf3O3!sO%Q1HQ1Lf1O2S1N!sm%>iS1Of2f1O2Q1IO2S1Pg00?FQ1FQ1MQ1=Q1FO1S1Qg00?iS1Rf0!uK%i211W!t2$1g00A4S1SQ1Rg00APS1T!s\$!v2%e!sq$D!tP'QQ1G!tV$IQ!uM+1!uM&Q!uH+1O3Q!uC%Q1C!tZ%f1O3S1UQ1Rf2f8f7O3!t>%B0S1VQ1F!te%f9f8O3!x0%!s+/i221lpB1122f0!tZ>g00BPS1W!tV&2f1O4S1X!to3Q1X!tp-!tc&;f:!wO$C0S1Y!t%'Of<f;O2f5!sg$f4f<!sZ%Rf3!s@$!wa+!s%/Vg00CKS1Zg00D7S1[g00DcS1\!tp%ELS1]!s1%F5S1^Q!s%$g00FTS1_!{P%`O1S1aO2Q!s[$Q!sV$Q1`O2S1b!s4'_O2O!z^%G3S1cO2Q1VQ1ZQ1[!s\1^Q1aO1!sr,b!s?-_O1!sl%Q!sg%TQ1ZO1!s7%=!s2$g00G_S1d!sX$d!u,%H=S1eQ1Ef4O2f2Q!s2%6O2O4f1!sK%!s:&5O2f3g00H[S1fQ1EO1O4O4g00I9S1g!s7$g00IWS1hg00J;S1i!s;'JfS1jg00KES1kQ1kg00KeS1lg00LES1mQ!sQ&Q1jQ!sG$Q!sB%iS1n!tt%MTS1o!s1%N7S1p!te$3O2S1qQ!s4&2Q13!ux%S1rg00NZS1s!sC%g00OAS1t!sK+1S1uO2S1v!u7$OfS1wO7g00PFS1xQ1kO1Q1h!td7Q!t{9Q!tv$!tX-t!t6+yO2S1zQ1sQ1qO4Q1wO7Q!t2Ag00PhS1{!tNVvQ!ui'!tQ+2S1|!tF+!u3F4O2S1}!sn$z!s^&!u$/!tdWr!st$!tTJ}!vI0O7O8O8O8g00QL!s],lO2S1~g00Qnf0f2g00R`g00S:S20g00SZS21O2g00T:S22Q!s;$TTf0f2O2Q21O3dg00U@!y1%U_S23f1O3O4S24i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x2!s4$7i284__x3!s4$8i294__x4!s4$9i2:4__x5!s4$:i2;4__x6!s4$;!u~$!s%2HQ1Of0f1O2f4!#4n$6!#8x$G!s2%!s;&5f7!#5'$!#5I&3!~6$!#5I%6f3O2O2!#7:4pB1126!s+$7!s+$8!s+$9!s+$:!s+$;f0Q1LQ1If5f6f<f=f:f;f3O9i2<7__arith!v1$<f0O4Q1RQ1VQ1FQ!#7g'5f4O!#8g$<f;O3ei2=2IH!uh$=i2>2H!vT%>i2?2H!vn%?!#:t$i2@2hi!s2$@i2A2lo!s2$Af1f0O2i2B1pi2C1zn200112B01012112C12Ci2D1x!sU$Df8f4O7i2E2HB!s8$Ei2F2HA!s2$Fi2G1n!s1$Gi2H1!s<%H!wE'NQ1PQ1Rf8!#<8$!vZ4G!s+$Hg00V=S25g00VXS26Q1Bf7g00W]S27!#AV1!}X$t!s/'!s8/t!sA-yO1S28O1S29O1!s$/S2:!s71!s;%;!#:Q$X;S2<g00Y?S2=g00ZCS2>Q18Q!tU0t!s+7!tO2!s++u!t=7?!s;5O1O2O1S2@Q1VQ2<Q2=Q!tI9!t42t!s>:!ux$AO1S2B!t;8!tG4C!tGX!v012AO!uV$DO1S2E!tB?S2F!tE%G!tEC!t<5!sA'!t05S2HO1S2I!s:-!t3$J!t3@!ss%H!sq0!s]$K!s]B!t7/S2L!s[%MQ1TQ2<O1O3S2NO3S2OO3S2PO3S2QO3S2RO3S2SO4S2TQ25Q!{U&!ta6!tj,!zr8U!uKC!sn+!zZ82Q!y05S2V!t84!uK$W!uK/XO4!u/<!t6-!sr5S2Y!u&=t!u#7!sA22Q!~-,S2Z!t-3!s$+!u&$[!ypL!v8-!s{C\!v#/]O3S2^!v+2F!w]I!s%>t!s%O3!t~<!s$$S2_!sGA!uO'`!uO/a!uJ2L!uJ7t!s%~!u+F!s$@S2b!uO'c!u243!s?%d!s?'d!uq/eO3S2fO3S2g!{M;!tv+!yW7!s/%2D!tnCh!tL%g00Zi!tg$9!t0$3!u,'i!tc/jO4!#3-;!#311!#9Q7S2k!x0i!vu$!s$E!u8$l!u8/mO4O2!s$'S2n!vx$TQ2nO2f!uR'9Q2;Q2S!w=/:Q2UQ!#3w0:Q2YQ!}+1:Q2FQ!zs1:Q2LQ!x11:Q2hQ!vi-:Q2kQ!tg1!sS,;!tG'S2o!s<0!tJ3;!tJ5;!tJ5;!tJ2;!tJ3S2p!sT0!v#-oQ2pO2O2f0!sE&=!v35>!tg5>!tg5>!tg5>!tg2>!tg3!sQ,?!t2'S2q!s<0!t53?!t55?!t52?!t51S2r!sR0!xu3?!uh0qQ2r!s^%!v1+A!uv5B!tg5B!tg5B!tg2B!tg1!sO,C!su'S2s!s<0!sx3C!sx2C!sx/S2t!sP0!u_3C!xI5C!uQ0sQ2t!wa'!ut+E!ua5F!tg5F!tg2F!tg/!sM,G!s`'S2u!s<0!sc0G!sc,S2v!sN0!uJ3G!uJ5G!wu5G!u:0uQ2v!u]'!u_-I!uL5J!tg2J!tg,!sK,K!sK'S2w!s9,!sN%S2x!sO0!u53K!u55K!u55K!wI5K!t{0wQ2x!uH,!uJ-M!u72N!tg,yQ1Y!s<,!tg3N!#4Q+z!s<0!}\'{!s<0!z|'|!s<0!xY'}!s<0!vK'~Q2yO2S30O2S31O2S32O2S33O2Q1Yg00[mS34!tm0g00]3S35!s;'g00^4S36g00^TS37Q2SO1O1S38O4!sj%_\S39!s=$g00`bS3:!sb-afS3!t#$1S3<!sX'boS3=Q2@O1Q39Q2RO1Q1SQ1YQ3=Q2C!s<&Q!s<0G!s<&P!s<0J!s<&O!s<0K!s<&N!s<0M!s<%!#:q&1S3>!sD$SO4!s$,Q1YQ1HQ23Q2;O2S3?Q25!#VP$Q2;Q!u|$d4S3@Q1:Q3<O2S3AO!#Yh$dT!#=o&3O1O1!s3$7O!w9$BO2S3Cg00e1S3Dg00ePS3Ef0Q3AO2Q22Q1;g00ehS3FQ1BfPg00fgS3G!tD+f!#=%%O3g00geS3H!tN%f1O3!#TC&i2I1ipB112IS3IO2Q1=g00hCS3JO1Q1=Q1>O1Q1<!s%$EQ1=!u}$Q26f5f3f1f0O4S3KQ1@f5!#i>$S3LQ1Af7f5f4O3S3MQ1Rf7f4Q36Q37f!#F5$3S3NQ25Q34f9f6!#X:$S3OQ35!s6%!sS&4!w7%PO4S3QQ35f:f7f6!sC&5!sC%R!z:$iBf9f8f7!ss%f3f2!tj$:S3Sf0n20010!s#$12!s-%0pB!s+9i2J2cspB012J!#Wz$i2K2m'!s2$Ki2L1m!s1$L!#Yb&M4seg!sW%MS3TQ1=Q!vYA3KQ3LQ3MQ3NQ3Q!#\K7!#Xu&J!#Xu$!s+$K!s+$L!s+$1!s+$MS3U!t=Q!zS%23f5O2S3V!zc+f5Q3PO2Q!z1%WQ1E!sQ,!~a$Xg00jRS3Yf0Q3RO2!zy$jnS3Z!zF+kGS3[f;f8Q!z@$f7f!z:&Q1xQ1:O1S3\O3O1!uU-IS3]O2S3^!t9&6O2f:!x6;_f1n201!x6K!x0/!x&%!w}/!wu'`!wuRV!wuaaf0Q1BfOfQfP!#67$fGfMfLfJ!}g$8!#nC&!#n?&Q!#mP%Q!#mG%!#g2?g00lDS3b!x+$!#Q1C7!#I88S3cO2S3dQ1sQ!sq&;O2S3e!#h\'~Q24!#fk$!#f_$!#fV$Q1HQ3c!sS&ff0!#ca$Q3feS3g!uM`Q1oQ1EQ3eQ!uQ228O1S3h!u+%iO2O3!u'-!#T%L!#O50!sv%!s$ES3jO2S3k!v5F!#74%iO2Q3jO2!v:+!sA,8O2S3l!sD$eS3mO4O:i2N2H!sP%Ni2O1H!s1$OS3nQ1YQ3CQ3I!~YT3OQ3QQ34!#6D$f5O4Q3S!|d$0!|dqo!|dRO!|dap!v$U9f4O1Q3:!#9d&;f4O1O4S3qQ3:!#9\&;f5O1O4Q3_!#99P!vCIr!vCRq!vCas!vCU!#8n06Q!#@M%!vJ%2O1!#9#'tQ3DQ!#@$$!sI'5!#@Q$u!#@7&Q3F!#8j-!#@'/Q!#?~%;f6O1!#@&-!u2$IS3vO2S3w!t\,!#>@$u!tP-x!tP56!t,$!tM-<f9!tM&8!tM:7!tM9yO2!xr'!#9u$1!xrkz!xrRw!xra{!xrUtQ3vQ3xQ!#<mx|!uvRt!uva}!#<m$QfSfR!#<m%IfOfNfL!#<m%3gQ!#6}$S3~pB212>!s+$?!#7-$!#7%$Q3oQ3pQ3rQ3sQ3zQ!vt]y!yly40!vtRv!vt`41Q!vK=!#M4+!#M%'3l!}j%42Q!#E=$3XQ!#E-$8!}f$!#E%&Q3[Q1BfPQ!#L?&!#D~'!#Dv543O2Q!#;b$42Q43Q3TQ!#GCU3VQ3^!#3n/R!#3i&44!t}36Q37f6O!#3N$!u-0!#3q-!u+@5!#3`z46!xrR^!xra7!w1UWQ3]Q44!#3`&!#<Lp48!uvRW!uva9!#3`$PfRfQ!#3`%HfNfM!#\F$!#3`/4:!#3Z6!zm$46Q!vh]5!#@6x4;!vhR]!vha<Q!v?7!#3N+2zQ33Q1YQ!#\n'!#`3%!#\i'U!}Q%Q2XO1O1S4=!#4/%9!s8$Q!#\U'UQ3;!s9$S4>!sI&=Q2WO1Q!#[$+!#Zv,UO2S4!#Zv-U!#AJ+4>O2S4@!#?w+4A!#?w'4@!#?k,!#5$/U!#?m64>!#?i54BO2!y:&3`Q!#PU1UQ2XfC!#PU&UQ4=!#N-`!#Oc/!ul$C!#OcI!sS$D!#LO'4DeS4E!#Ocf4C!#O>,5O1S4FO2S4G!#OY%!#NDJUQ4F!#ND9UQ4=O2S4H!#ND%4IO4O:!zA/S4JQ1YQ4AQ4B!#>B53|Q!#?F1!w^$E!#?F&!w^$4EQ!t#%S4K!s|$!#?FH40Q41Q!sY=!|+,!z_+4H!zG&L!#:U14=!#<T?U!#:N?MO2Q!u}&LQ4M!#4e/48Q!#5]1!uw$D!#5]&!uw3N!uq7!sv/;Q4<Q!sM7!~k-{Q32!~k0!#ke%!~k+Y!~k'^!~k%O!~k,^!~k/Y!~k$^O1S4P!~k,[O!#g8$]O!#g8-\!#3%/!#3'/YO2S4Q!#3',Y!#3',PO2S4R!#3',S!#3'+R!#3':Y!#3'7P!#3'6T!#3'=YQ2^f?!#3'&YQ4O!#3'm!ul$U!#3'I!sS$V!#3'+VeS4W!#3'gU!#3',6O1S4X!#[['!#3$JYQ4X!#3$9YQ4OO2S4Y!#3$&Z!#3$4[!|%$SQ4T!#3$G!w[$A!#3$&!w[$4WQ!t#%S4\!s|$!#3$O!sY<!#3$,!z\'4Y!zD&]!#3$2O!#3$?Y!#3$?^O2Q!u}&]Q4^!#3$A!uw$@!#3$&!uw3_!uq7!#3$4_!ue?2|Q31!#3$/!#wT%!#3$'F!#3$&a!#3$$`!#3$+a!#3$-FQ3;!s9$S4a!#3$+`!#>m:FO2S4b!~h-F!~h-aO2S4c!~h-d!~h,c!~h;F!~h8a!~h7e!~h>FQ2af;!~h'FQ4`!~hn!ul$f!~hJ!sS$g!~h,geS4h!~hhfQ!#>ZSF!#>Z<FQ4`O2S4i!~X'j!~X5k!{Y$dQ4e!~XH!wK$=!~X'!wK$4hQ!t#%S4l!s|$!~XP!sY<!~X-!zL'4i!z4&m!~X3`!~X@F!~X@nO2Q!u}&mQ4n!~XB!uw$<!~X'!uw3o!uq7!~X5o!ue?2}Q30!~X0!$&s%!~X+L!~X'g!~X%p!~X,g!~X/L!~X$gO1S4q!~X,c!#>Z%fO!#>Z-dO1S4r!s?$e!s?+4r!#>n/!#3-/LO2S4s!#3-,L!#3-,qO2S4t!#3-,u!#3-+t!#3-:L!#3-7q!#3-6v!#3-=LQ2gf7!#3-&LQ4p!#3-m!ul$w!#3-I!sS$x!#3-+xeS4y!#3-gw!#>p+3hO1S4z!#>pSLQ4z!#3>9LQ4pO2S4{!#3>&|!#3>4}!y6$uQ4v!#3>G!w[$9!#3>&!w[$4yQ!t#%S4!#c:N!#3>%!#`HE!z\+4{!zD%50!#3>2p!#3>?L!#3>>51O2Q!u}%50Q51!#3>A!uw$8!#3>&!uw252!uq7!#3>3!sM7!#3>,~Q!$6>$!#3>'!$6d%!#3>'h!#3>&jO1O1S53!#3>+j!#3>-hQ3;!s9$S54!#3>+i!#>p:hO2S55!~h-h!~h,54O2S56!~h,57!~h+56!~h;h!~h754!~h658!~h>hQ2jf3!~h'hQ53!~hn!ul$9!~hJ!sS$:!|v+5:eS5;!~hg59!#JZ,!$o=%!~ePh!s`,!~j8hQ53O2S5<!~j&5=!~j45>!{k$7Q58!~jH!w]$5!~j'!w]$5;Q!t#%S5!{D%!~jO!sY=!|',!z^+5<!zF&@!~j253!~j@h!~j@AO2Q!u}&@Q5A!~jB!uw$4!~j'!uw3B!uq7!~j5B!ue?!~a+!$B7$!~a,k!~a'm!~a%C!~a,m!~a/k!~a$mO1S5D!~a,l!~a;kO2S5E!~a-k!~a-DO2S5F!~a-G!~a,F!~a;k!~a8D!~a7H!~a>kQ2mf2!~a'kQ5C!~an!ul$I!~aJ!sS$J!~a,JeS5K!~ahI!#JSTk!#JS<kQ5CO2S5L!~O'M!~O5N!{P$GQ5H!~OH!wK$4!~O'!wK$5KQ!t#%S5O!s|$!~OP!sY<!~O-!zL'5L!z4&P!~O3C!~O@k!~O@QO2Q!u}&PQ5Q!~OB!uw$3!~O'!uw3R!uq7!~O5R!ue;!s$/i2P2P7pB012Pi2Q2P!$xy$Q!$uY$n21!#wU+1!#ps'12Oi2R2P!$y[$R!sRES2P!$z=$S!sRET2P!$zw$T!sREU2P!$x'$U!sREV2P!#rI$V!sR=Q1?f6O1ei2W1D!vQ$Wi2X2H!%4t$Xi2Y2WM!s2$Yi2Z2MU!s2$Zi2[2PC!s2$[!s+$!t7%!#sl%o").
Qed.
Lemma lt_pow2_of_log2 : forall a k, 0 <= a -> Z.log2 a < k -> a < 2 ^ k.
Proof.
  intros a k Ha Hl. destruct (Z.eq_dec a 0) as [->|]. { cbn in Hl. apply Z.pow_pos_nonneg; lia. }
  assert (K : 0 <= k) by (pose proof (Z.log2_nonneg a); lia).
  destruct (Z.lt_ge_cases a (2 ^ k)) as [L|G]; [exact L|]. exfalso.
  assert (k <= Z.log2 a). { rewrite <- (Z.log2_pow2 k) by lia. apply Z.log2_le_mono. lia. } lia.
Qed.
Lemma hdr_b1_mid_range : forall b1, 0 <= b1 -> 0 <= hdr_b1_mid b1 < 256.
Proof.
  intros b1 Hb. unfold hdr_b1_mid.
  set (x := Z.lor (Z.land b1 18446744073709551612) 1).
  assert (X0 : 0 <= x) by (subst x; apply Z.lor_nonneg; split; [apply Z.land_nonneg; left; lia| lia]).
  assert (A0 : 0 <= Z.land x 143) by (apply Z.land_nonneg; right; lia).
  split. { apply Z.lor_nonneg. lia. }
  change 256 with (2^8). apply lt_pow2_of_log2. { apply Z.lor_nonneg; lia. }
  rewrite Z.log2_lor by lia.
  pose proof (Z.log2_land x 143 X0 ltac:(lia)) as L1.
  replace (Z.log2 143) with 7 in L1 by reflexivity. replace (Z.log2 16) with 4 by reflexivity. lia.
Qed.

(* [comment removed for export] *)
End CANSEC1.
Ltac ub H := let X := fresh "Y" in pose proof H as X; unbox X.

Section CANSEC2. Context {rc : runConstT}.
Section WithDepot.
Variable DI : ADepotIface.

(* [comment removed for export] *)
Notation allocate_W L sp t c AB UB PG pgw n :=
  ([(bv_unsigned sp - 1152, bv_unsigned sp); (t + 208 + c * 80, t + 208 + c * 80 + 4); (t + 2784, t + 2792);
    (t + 2800, t + 3168); (UB - 16, UB + n); (AB, AB + 16);
    (shad UB, shad UB + shlen (n - n mod 8)); (PG, PG + pgw);
    (ADEPOT_LO, ADEPOT_HI); (al_nodes L, al_nodes L + 1048576); (al_store L, al_store L + 8388608)]%Z) (only parsing).

Definition allocate_post (L : alayout) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (n t c cnt AB UB PG pgw lo b1 : Z) (maxc csz : word) (m : amem) : machine_state -> Prop :=
  fun ms' => exists (id : Z) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m' (sj' : list word) (stj' : word),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 UB) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch (allocate_W L sp t c AB UB PG pgw n) m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp)
    /\ 0 < id < 2^31
    (* [comment removed for export] *)
    /\ rw_cells asegs m' (t + 208 + c * 80) [C4 (Z_to_bv 64 (cnt - 1)); C4 maxc; C8 csz]
    /\ rw_cells asegs m' (t + 2784) [C8 stj']
    /\ u64arr asegs m' (t + 2800) sj' /\ length sj' = 46%nat
    (* [comment removed for export] *)
    /\ rw_cells asegs m' (UB + -16) [C1 (Z_to_bv 8 2); C1 (Z_to_bv 8 (Z.lor (Z.land (hdr_b1_mid b1) 243) 0)); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 (Z_to_bv 64 id)]
    /\ rw_cells asegs m' UB [CB (Z.to_nat n) (repeat (Z_to_bv 8 0xbe) (Z.to_nat n))]
    /\ (16 < rz_size n -> rw_cells asegs m' AB [C8 (Z_to_bv 64 0xCC6E96B9CC6E96B9); C8 (Z_to_bv 64 (UB + -16))])
    /\ rw_cells asegs m' (shad UB) [CB (Z.to_nat (shlen (n - n mod 8))) (repeat (Z_to_bv 8 0) (Z.to_nat (shlen (n - n mod 8))))]
    /\ (n mod 8 <> 0 -> rw_cells asegs m' PG [C1 (Z_to_bv 8 (n mod 8))])
    /\ ADEPOT DI L m'.

(* [comment removed for export] *)
End WithDepot.
End CANSEC2.
(* [comment removed for export] *)
