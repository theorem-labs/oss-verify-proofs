(*                      (                       , helper of owner          ;                                   ):
   D17b/DUAU/Tr2/AsanW/F_aalloc.v =               of                           (TOOLS 2646537a; its output is byte-identical
   to r10's, r12's and r13's) of the DUA r2 text
   D17b/DUA/Tr2/AsanW/F_aalloc.v md5                                  (replay 0); names and statements kept; AU r2 pin 82286177.
   - REVIEW-HEX: runtime layout VALUES, not image addresses (the allocator magic 0xCC6E96B9CC6E96B9, the shadow
     offset 0x7fff8000, the shadow / high-memory bounds 0x10007fff8000, 0x7fffffffffff, 0x2008fff7000, as in the
     placed DUA text): kept.
   - REVIEW-DEC (r12): every decimal the scan flags is a SIZE or COUNT that only lies inside the image range by its
     value (1048576, 131072, 65536; 65537 = the primary size-class limit + 1 in needed_size bounds;       = the
     secondary map size floor): kept, as in the placed DUA text. Symbol + offset only. THE ASan r2 HEADER FOLLOWS. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg AProto ABase ADepot_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AKit2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AsanW Require Import AModelFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_apoison. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_aalloc_s. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_aalloc1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_aalloc2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_aalloc3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_F_aalloc () := KReplay.lz_vm "##TnI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00!sH<4list00C99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees3Lib5Frame3ivlC<!smZ4D17b4DUAU3Tr25AsanW9F_apoison<!s,%_cells!tyf5munch!sogwmono!ulp4AImg5asegs!w{,5Lists7ListDef6Forall!xD?prod!sF/!z>4Z!sd45Logic2or00C56Stdlib6ZArith6BinInt1Z2le!ucp5ABase7AIMG_HIC!uE;3fst!sC=snd!tc|LO!v&<3addC!wh::!wh%_ind!y|f=disjoint_fromK!w}74True01K!~EA!sFC2K!ygA1!tJ83and01I4!vF&9micromega:ZM!s1';!v[%!uv$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK!u[=3nat!sEC1!u2N!sR76VarMap1t03!sD@2!sD@!w47!sD,!v~75Tauto8GFormula08I!vMC7!sQ'0C!su;5eKind!#44<uni!t\?4kind!vD8!t|34K!t|L!su77EnvRing5PExpr!w@8!sI2!z5E3Op203!#=5F!}+>!v?$!sF=!#=U&2!vAF6!wl<8B!sJ&C!zy@CZ!sT$Checker_sound!~N82eq01!xc=bool!#A1-!sF81I!t$;0!ttA=!tt0C!{m<4fi!u5/!#;F5!tQ93and!#AEa4Step8rw!#@=$!tR@2I!#8l_Cells4cell00K!spk1C!#FW?7Z_to_bv!t>l4C!spe8!w1$_at!sr`3Mem5wr_at!#>3;6of_n!t5b!u%%:!u%%size!uwmwf!uwd8byte!vid!td%;!td%!sx$!suf7cell_wf!#D9;6length!#C9<powI!#=u?0!t&25Peano2l!yoe3mrd!skd2w!#7k+!#EH$4List9nth_errorI4ELinuxProcessSemantics?!s<2<MemImageType7Segmen!#OmhB!#5O&_transpor!|\=2l!#IM2!#7'%notC!u@J>Riscv!sE+5wview!#=wD1".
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
  ltac2:(KReplay.run1z (kr_t_F_aalloc ()) [] "#%9tp%1p%2p%3p%4p%5p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1g002;Q10Q11Q!sG%9O1S1:O1S1;pB1!t:$<Q1<g002]S1=g003=S1>!sa$4DS1?f2!s2$5hS1@f1f3f2O3g0071S1Ag008:S1Bf4f3!s<$9RS1Cg00:3S1Dg00:SS1EQ1EO2S1FQ1Fg00;1S1Gg00;KS1Hg00;gS1Ig00=BS1JQ!sT$f0O3O2Q!sE$=_S1K!s=,g00><S1LO2O2i202ivpB0120S1Mf3O3!sO%Q1HQ1Lf1O2S1N!sm%?WS1Of2f1O2Q1IO2S1Pg00@4Q1FQ1MQ1=Q1FO1S1Qg00@WS1Rf0!uK%i211W!t2$1g00AhS1SQ1Rg00BDS1T!s\$!v2%e!sq$D!tP'QQ1G!tV$IQ!uM+1!uM&Q!uH+1O3Q!uC%Q1C!tZ%f1O3S1UQ1Rf2f8f7O3!t>&dS1VQ1F!te%f9f8O3!x0%!s+/i221lpB1122f0!tZ>g00CDS1W!tV&2f1O4S1X!to3Q1X!tp-!tc&;f:!wO$CdS1Y!t%'Of<f;O2f5!sg$f4f<!sZ%Rf3!s@$!wa+!s%/Vg00D?S1Zg00DkS1[g00EWS1\!tp%F@S1]!s1&iS1^Q!s%$g00GHS1_!{P%`O1S1aO2Q!s[$Q!sV$Q1`O2S1b!s4'_O2O!z^%GgS1cO2Q1VQ1ZQ1[!s\1^Q1aO1!sr,b!s?-_O1!sl%Q!sg%TQ1ZO1!s7%=!s2$g00HSS1d!sX$d!u,%I1S1eQ1Ef4O2f2Q!s2%6O2O4f1!sK%!s:&5O2f3g00IOS1fQ1EO1O4O4g00ImS1g!s7$g00JKS1hg00JoS1i!s;'KZS1jg00L9S1kQ1kg00LYS1lg00M9S1mQ!sQ&Q1jQ!sG$Q!sB%]S1n!tt%NHS1o!s1&kS1p!te$3O2S1qQ!s4&2Q13!ux%S1rg00ONS1s!sC%g00P5S1t!sK+1S1uO2S1v!u7$PZS1wO7g00Q:S1xQ1kO1Q1h!td7Q!t{9Q!tv$!tX-t!t6+yO2S1zQ1sQ1qO4Q1wO7Q!t2Ag00Q\S1{!tNVvQ!ui'!tQ+2S1|!tF+!u3F4O2S1}!sn$z!s^&!u$/!tdWr!st$!tTJ}!vI0O7O8O8O8g00R@!s],lO2S1~g00Rbf0f2g00STg00SnS20g00TNS21O2g00TnS22Q!s;$UHf0f2O2Q21O3dg00V4!y1%VSS23f1O3O4S24i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x2!s4$7i284__x3!s4$8i294__x4!s4$9i2:4__x5!s4$:i2;4__x6!s4$;!u~$!s%2HQ1Of0f1O2f4!#4n$6!#8x$G!s2%!s;&5f7!#5'$!#5I&3!~6$!#5I%6f3O2O2!#7:4pB1126!s+$7!s+$8!s+$9!s+$:!s+$;f0Q1LQ1If5f6f<f=f:f;f3O9i2<7__arith!v1$<f0O4Q1RQ1VQ1FQ!#7g'5f4O!#8g$<f;O3ei2=2IH!uh$=i2>2H!vT%>i2?2H!vn%?!#:t$i2@2hi!s2$@i2A2lo!s2$Af1f0O2i2B1pi2C1zn200112B01012112C12Ci2D1x!sU$Df8f4O7i2E2HB!s8$Ei2F2HA!s2$Fi2G1n!s1$Gi2H1!s<%H!wE'NQ1PQ1Rf8!#<8$!vZ4G!s+$Hg00W1S25g00WLS26Q1Bf7g00XWS27Q!#AY3!s%'t!s>=yO1S28O1O1O1S29!s/%!s$'S2:!s73;!#:Q$Y5S2<g00Z?S2=g00[IS2>Q18Q!tU0t!s+'t!s8-t!sG1!sJ+u!t91!t?'?!s=62O1S2@Q1VQ2<Q2=Q!tI9!tF>!s;'!up%S2A!t36!t?4B!t?X!s+'2AO1S2CO1S2D!t8=S2E!t;%F!t;C!xE8!tD$2C!s|5GO1S2H!s:-!t3$I!t3@!u,%G!sq0!s]$J!s]B!t7/S2K!s[%LQ1TQ2<O1O3S2MO3S2NO3S2OO3S2PO3S2QO3S2RO4S2SQ25Q!{C&!ta61tQ!zV5T!uAC!wZ2!s%-!{\5U!s71!u7%V!u7/WO4!ts<!t5'!sm3S2X!yXI!xL5t!s/1!}k$Y!t$/Z!u$2!s$,!u2$[!tG=t!tG:tQ!s{C\!v//]O3S2^!v42E!w[F!s%At!s%O3!t~<!s$$S2_!sGA!uO'`!uO/a!uJ2K!uJ7t!s%~!u+F!s$@S2b!uO'c!u243!s?%d!s?'d!uq/eO3S2fO3S2g!{U;!tv+!s57!#5?@h!tB%g00[o!t]$9!s~$3!t{'i!tY/jO4!~p<!tF-!#8|6S2k!wyi!vf$!s$E!u3$l!u3/mO4O2!s$'S2n!vi$SQ2nO2f!uM'9Q2;Q2R!w-/:Q2TQ!#3p0:Q2XQ!|u1:Q2EQ!zd1:Q2KQ!wz1:Q2hQ!vd-:Q2kQ!tg1!sS,;!tG'S2o!s<0!tJ3;!tJ5;!tJ5;!tJ2;!tJ3S2p!sT0!v#-oQ2pO2O2f0!sE&=!v35>!tg5>!tg5>!tg5>!tg2>!tg3!sQ,?!t2'S2q!s<0!t53?!t55?!t52?!t51S2r!sR0!xu3?!uh0qQ2r!s^%!v1+A!uv5B!tg5B!tg5B!tg2B!tg1!sO,C!su'S2s!s<0!sx3C!sx2C!sx/S2t!sP0!u_3C!xI5C!uQ0sQ2t!wa'!ut+E!ua5F!tg5F!tg2F!tg/!sM,G!s`'S2u!s<0!sc0G!sc,S2v!sN0!uJ3G!uJ5G!wu5G!u:0uQ2v!u]'!u_-I!uL5J!tg2J!tg,!sK,K!sK'S2w!s9,!sN%S2x!sO0!u53K!u55K!u55K!wI5K!t{0wQ2x!uH,!uJ-M!u72N!tg,yQ1Y!s<,!tg3N!#4Q+z!s<0!}\'{!s<0!z|'|!s<0!xY'}!s<0!vK'~Q2yO2S30O2S31O2S32O2S33O2Q1Yg00]9S34!tm0g00^ES35!s;'g00_LS36g00_lS37Q2RO1O1S38O4!sj%a:S39!s=$g00bFS3:!sb-cPS3!t#$1S3<!sX'd_S3=Q2@O1Q39Q2QO1Q1SQ1YQ3=Q2B!s<&P!s<0F!s<&O!s<0I!s<&N!s<0J!s<&M!s<0L!s<%!#:q&1S3>!sD$SO4!s$,Q1YQ1HQ23Q2;O2S3?Q25!#U{$Q2;Q!u|$ejS3@Q1:Q3<O2S3AO!#Y;$fJ!#=j&3O1O1!s3$7O!w9$BO2S3Cg00fgS3Dg00gFS3Ef0Q3AO2Q22Q1;g00g^S3FQ1BfPg00hcS3G!tD+f!#=%%O3g00igS3H!tN%f1O3!#Sn&i2I1ipB112IS3IO2Q1=g00jES3JO1Q1=Q1>O1Q1<!s%$EQ1=!u}$Q26f5f3f1f0O4S3KQ1@f5!#hi$S3LQ1Af7f5f4O3S3MQ1Rf7f4Q36Q37f!#E~$3S3NQ25Q34f9f6!#We$S3OQ35!s6%!sS&4!w7%PO4S3QQ35f:f7f6!sC&5!sC%!z:%kDf9f8f7!ss%f3f2!tj$:S3Sf0n20010!s#$12!s-%0pB!s+9i2J2cspB012J!#WM$i2K2m'!s2$Ki2L1m!s1$L!#Y5&M4seg!sW%MS3TQ1=Q!vYA3KQ3LQ3MQ3NQ3Q!#[v7!#XH&J!#XH$!s+$K!s+$L!s+$1!s+$MS3U!t=Q!zS%23f5O2S3V!zc+f5Q3PO2Q!z1%WQ1E!sQ,!~a$Xg00lZS3Yf0Q3RO2!zy$m6S3Z!zF+mOS3[f;f8Q!z@$f7f!z:&Q1xQ1:O1S3\O3O1!uU-IS3]O2S3^!t9&6O2f:!x6;_f1n201!x6K!x0/!x&%!w}/!wu'`!wuRV!wuaaf0Q1BfOfQfP!#67$fGfMfLfJ!}g$8!#mn&!#mj&Q!#l{%Q!#lr%!#f]?g00nLS3b!x+$!#PzC7!#I88S3cO2S3dQ1sQ!sq&;O2S3e!#h/'~Q24!#f>$!#f2$!#f%$Q1HQ3c!sS&ff0!#c4$Q3feS3g!uM`Q1oQ1EQ3eQ!uQ22YO1S3h!u+%iO2O3!u'-!#SrI!#LM$!#M[,!sv%!s$ES3jO2S3k!v5F!#74%iO2Q3jO2!v:+!sA,8O2S3l!sD$eS3mO4O:i2N2H!sP%Ni2O1H!s1$OS3nQ1YQ3CQ3I!~YT3OQ3QQ34!#6D$f5O4Q3S!|d$0!|dqo!|dRO!|dap!v$U9f4O1Q3:!#9d&;f4O1O4S3qQ3:!#9\&;f5O1O4Q3_!#99P!vCIr!vCRq!vCas!vCU!#8n06Q!#@M%!vJ%2O1!#9#'tQ3DQ!#@$$!sI'5!#@Q$u!#@7&Q3F!#8j-!#@'/Q!#?~%;f6O1!#@&-!u2$IS3vO2S3w!t\,!#>@$u!tP-x!tP56!t,$!tM-<f9!tM&8!tM:7!tM9yO2!xr'!#9u$1!xrkz!xrRw!xra{!xrUtQ3vQ3xQ!#<mx|!uvRt!uva}!#<m$QfSfR!#<m%IfOfNfL!#<m%3gQ!#6}$S3~pB212>!s+$?!#7-$!#7%$Q3oQ3pQ3rQ3sQ3zQ!vt]y!yly40!vtRv!vt`41Q!vK=!#M4+!#M%'3l!}j%42Q!#E=$3XQ!#E-$8!}f$!#E%&Q3[Q1BfPQ!#L?&!#D~'!#Dv543O2Q!#;b$42Q43Q3TQ!#GCU3VQ3^!#3n/R!#3i&44!t}36Q37f6O!#3N$!u-0!#3q-!u+@5!#3`z46!xrR^!xra7!w1UWQ3]Q44!#3`&!#<Lp48!uvRW!uva9!#3`$PfRfQ!#3`%HfNfM!#\F$!#3`/4:!#3Z6!zm$46Q!vh]5!#@6x4;!vhR]!vha<Q!v?7!#3N+2zQ33Q1YQ!#\n'!#`3%!#\i'T!}Q%Q2WO1O1S4=!#4/%9!s8$Q!#\U'TQ3;!s9$S4>!sI&=Q2VO1Q!#[$+!#Zv,TO2S4!#Zv-T!#AJ+4>O2S4@!#?w+4A!#?w'4@!#?k,!#5$/T!#?m64>!#?i54BO2!y:&3`Q!#PU1TQ2WfC!#PU&TQ4=!#N-`!#Oc/!ul$C!#OcI!sS$D!#LO'4DeS4E!#Ocf4C!#O>,5O1S4FO2S4G!#OY%!#NDJTQ4F!#ND9TQ4=O2S4H!#ND%4IO4O:!zA/S4JQ1YQ4AQ4B!#>B53|Q!#?F1!w^$E!#?F&!w^$4EQ!t#%S4K!s|$!#?FH40Q41Q!sY=!|+,!z_+4H!zG&L!#:U14=!#<T?T!#:N?MO2Q!u}&LQ4M!#4e/48Q!#5]1!uw$D!#5]&!uw3N!uq7!sv/;Q4<Q!sM7!~k-{Q32!~k0!#ke%!~k+X!~k'^!~k%O!~k,^!~k/X!~k$^O1S4P!~k,[O!#g8$]O!#g8-\!#3%/!#3'/XO2S4Q!#3',X!#3',PO2S4R!#3',S!#3'+R!#3':X!#3'7P!#3'6T!#3'=XQ2^f?!#3'&XQ4O!#3'm!ul$U!#3'I!sS$V!#3'+VeS4W!#3'gU!#3',6O1S4X!#[['!#3$JXQ4X!#3$9XQ4OO2S4Y!#3$&Z!#3$4[!|%$SQ4T!#3$G!w[$A!#3$&!w[$4WQ!t#%S4\!s|$!#3$O!sY<!#3$,!z\'4Y!zD&]!#3$2O!#3$?X!#3$?^O2Q!u}&]Q4^!#3$A!uw$@!#3$&!uw3_!uq7!#3$4_!ue?2|Q31!#3$/!#wT%!#3$'E!#3$&a!#3$$`!#3$+a!#3$-EQ3;!s9$S4a!#3$+`!#>m:EO2S4b!~h-E!~h-aO2S4c!~h-d!~h,c!~h;E!~h8a!~h7e!~h>EQ2af;!~h'EQ4`!~hn!ul$f!~hJ!sS$g!~h,geS4h!~hhfQ!#>ZSE!#>Z<EQ4`O2S4i!~X'j!~X5k!{Y$dQ4e!~XH!wK$=!~X'!wK$4hQ!t#%S4l!s|$!~XP!sY<!~X-!zL'4i!z4&m!~X3`!~X@E!~X@nO2Q!u}&mQ4n!~XB!uw$<!~X'!uw3o!uq7!~X5o!ue?2}Q30!~X0!$&s%!~X+K!~X'g!~X%p!~X,g!~X/K!~X$gO1S4q!~X,c!#>Z%fO!#>Z-dO1S4r!s?$e!s?+4r!#>n/!#3-/KO2S4s!#3-,K!#3-,qO2S4t!#3-,u!#3-+t!#3-:K!#3-7q!#3-6v!#3-=KQ2gf7!#3-&KQ4p!#3-m!ul$w!#3-I!sS$x!#3-+xeS4y!#3-gw!#>p+3hO1S4z!#>pSKQ4z!#3>9KQ4pO2S4{!#3>&|!#3>4}!y6$uQ4v!#3>G!w[$9!#3>&!w[$4yQ!t#%S4!#c:N!#3>%!#`HE!z\+4{!zD%50!#3>2p!#3>?K!#3>>51O2Q!u}%50Q51!#3>A!uw$8!#3>&!uw252!uq7!#3>3!sM7!#3>,~Q!$6>$!#3>'!$6d%!#3>'h!#3>&jO1O1S53!#3>+j!#3>-hQ3;!s9$S54!#3>+i!#>p:hO2S55!~h-h!~h,54O2S56!~h,57!~h+56!~h;h!~h754!~h658!~h>hQ2jf3!~h'hQ53!~hn!ul$9!~hJ!sS$:!|v+5:eS5;!~hg59!#JZ,!$nh%!~ePh!s`,!~j8hQ53O2S5<!~j&5=!~j45>!{k$7Q58!~jH!w]$5!~j'!w]$5;Q!t#%S5!{D%!~jO!sY=!|',!z^+5<!zF&@!~j253!~j@h!~j@AO2Q!u}&@Q5A!~jB!uw$4!~j'!uw3B!uq7!~j5B!ue?!~a+!$B7$!~a,k!~a'm!~a%C!~a,m!~a/k!~a$mO1S5D!~a,l!~a;kO2S5E!~a-k!~a-DO2S5F!~a-G!~a,F!~a;k!~a8D!~a7H!~a>kQ2mf2!~a'kQ5C!~an!ul$I!~aJ!sS$J!~a,JeS5K!~ahI!#JSTk!#JS<kQ5CO2S5L!~O'M!~O5N!{P$GQ5H!~OH!wK$4!~O'!wK$5KQ!t#%S5O!s|$!~OP!sY<!~O-!zL'5L!z4&P!~O3C!~O@k!~O@QO2Q!u}&PQ5Q!~OB!uw$3!~O'!uw3R!uq7!~O5R!ue;!s$/i2P2P7pB012Pi2Q2P!$xL$Q!$u+$n21!#wU+1!#ps'12Oi2R2P!$y-$R!sRES2P!$yh$S!sRET2P!$zJ$T!sREU2P!$wV$U!sREV2P!#rI$V!sR=Q1?f6O1ei2W1D!vQ$Wi2X2H!%4G$Xi2Y2WM!s2$Yi2Z2MU!s2$Zi2[2PC!s2$[!s+$!t7%!#sl%o").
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
