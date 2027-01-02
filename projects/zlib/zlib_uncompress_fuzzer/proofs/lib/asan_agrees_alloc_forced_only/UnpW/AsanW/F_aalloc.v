(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import AImg AProto ABase ADepot_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import AKit AKit2. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AModelFacts. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import F_apoison F_aalloc_s F_aalloc1 F_aalloc2 F_aalloc3.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_aalloc () := KReplay.lz_vm "##ZJI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00!sH<4list00C99OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3ivlC:!t,r4UnpW5AsanW9F_apoison<!s,%_cells!uH~5munch!t/~5wmono!vS~W4AImg5asegs!y1,5Lists7ListDef6Forall!yR?prod!sF/!{L4Z!sd45Logic2or00C56Stdlib6ZArith6BinInt1Z2le!ur~W5ABase7AIMG_HIC!uT;3fst!sC=snd!tr~!tr0LO!vH<3addC!x-::!x-%_ind!zi~=disjoint_fromK!x[74True01K!#41@!sFC2K!zEA1!tJ83and01I4!v^&9micromega:ZM!s1';!vs%!v6$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK!u[=3nat!sEC1!u2N!sR76VarMap1t03!sD@2!sD@!w47!sD,!v~75Tauto8GFormula08I!vMC7!sQ'0C!su;5eKind!#4j<uni!t\?4kind!vD8!t|34K!t|L!su77EnvRing5PExpr!w@8!sI2!z5E3Op203!#>yF!}+>!v?$!sF=!#?A&2!vAF6!wl<8B!sJ&C!zy@CZ!sT$Checker_sound!~N82eq01!xc=bool!#Bu-!sF81I!t$;0!ttA=!tt0C!{m<4fi!u5/!#;|5!tQ93and!#C1y4Step8rw!#Ar$!tj@2I!#9DwCells4cell00K!t0~!t0$1C!#I3?7Z_to_bv!tV~!tV%4C!t0}8!x9$_at!t2x3Mem5wr_at!#@';6of_n!tMz!uY%:!uY%size!vg~!vg&wf!vg|8byte!wq|!u<%;!u<%!t8$!t5~7cell_wf!#G`;6length!#FQ<powI!#@u?0!t&25Peano2l!{O}3mrd!t'|2w!#;C+!#I8$4List9nth_errorI4ELinuxProcessSemantics?!s<2<MemImageType7Segmen!#U1~meB!#9#&_transpor!~l=2l!#Md2!#:s%notC!uXJ>Riscv!sE+5wview!#AgD1".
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
  ltac2:(KReplay.run1z (kr_t_F_aalloc ()) [] "#%9op%1p%2p%3p%4p%5p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1g002;Q10Q11Q!sG%9O1S1:O1S1;pB1!t:$<Q1<g002]S1=g003=S1>!sa$4\S1?f2!s2$6OS1@f1f3f2O3g0080S1Ag009QS1Bf4f3!s<$;8S1Cg00;YS1Dg00<9S1EQ1EO2S1FQ1Fg00<WS1Gg00=1S1Hg00=MS1Ig00?7S1JQ!sT$f0O3O2Q!sE$?TS1K!s=,g00@1S1LO2O2i202ivpB0120S1Mf3O3!sO%Q1HQ1Lf1O2S1N!sm%A[S1Of2f1O2Q1IO2S1Pg00B8Q1FQ1MQ1=Q1FO1S1Qg00B[S1Rf0!uK%i211W!t2$1g00DDS1SQ1Rg00D`S1T!s\$!v2%e!sq$D!tP'QQ1G!tV$IQ!uM+1!uM&Q!uH+1O3Q!uC%Q1C!tZ%f1O3S1UQ1Rf2f8f7O3!t>%E@S1VQ1F!te%f9f8O3!x0%!s+/i221lpB1122f0!tZ>g00E`S1W!tV&2f1O4S1X!to3Q1X!tp-!tc&;f:!wO$F@S1Y!t%'Of<f;O2f5!sg$f4f<!sZ%Rf3!s@$!wa+!s%/Vg00F[S1Zg00GGS1[g00H3S1\!tp%H\S1]!s1%IES1^Q!s%$g00IdS1_!{P%`O1S1aO2Q!s[$Q!sV$Q1`O2S1b!s4'_O2O!z^%JCS1cO2Q1VQ1ZQ1[!s\1^Q1aO1!sr,b!s?-_O1!sl%Q!sg%TQ1ZO1!s7%=!s2$g00JoS1d!sX$d!u,%KMS1eQ1Ef4O2f2Q!s2%6O2O4f1!sK%!s:&5O2f3g00KkS1fQ1EO1O4O4g00LIS1g!s7$g00LgS1hg00MKS1i!s;'N6S1jg00NUS1kQ1kg00O5S1lg00OUS1mQ!sQ&Q1jQ!sG$Q!sB$P9S1n!tt%PdS1o!s1%QGS1p!te$3O2S1qQ!s4&2Q13!ux%S1rg00QjS1s!sC%g00RQS1t!sK+1S1uO2S1v!u7$S6S1wO7g00SVS1xQ1kO1Q1h!td7Q!t{9Q!tv$!tX-t!t6+yO2S1zQ1sQ1qO4Q1wO7Q!t2Ag00T8S1{!tNVvQ!ui'!tQ+2S1|!tF+!u3F4O2S1}!sn$z!s^&!u$/!tdWr!st$!tTJ}!vI0O7O8O8O8g00T\!s],lO2S1~g00U>f0f2g00V0g00VJS2!s-$jS21O2g00WJS22Q!s;$Wdf0f2O2Q21O3dg00XP!y1%XoS23f1O3O4S24i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x2!s4$7i284__x3!s4$8i294__x4!s4$9i2:4__x5!s4$:i2;4__x6!s4$;!u~$!s%2HQ1Of0f1O2f4!#4n$6!#8x$G!s2%!s;&5f7!#5'$!#5I&3!~6$!#5I%6f3O2O2!#7:4pB1126!s+$7!s+$8!s+$9!s+$:!s+$;f0Q1LQ1If5f6f<f=f:f;f3O9i2<7__arith!v1$<f0O4Q1RQ1VQ1FQ!#7g'5f4O!#8g$<f;O3ei2=2IH!uh$=i2>2H!vT%>i2?2H!vn%?!#:t$i2@2hi!s2$@i2A2lo!s2$Af1f0O2i2B1pi2C1zn200112B01012112C12Ci2D1x!sU$Df8f4O7i2E2HB!s8$Ei2F2HA!s2$Fi2G1n!s1$Gi2H1!s<%H!wE'NQ1PQ1Rf8!#<8$!vZ4G!s+$Hg00YMS25g00YhS26Q1Bf7g00[KS27!#AS,t!#Ab1!s8$!s%52Q1yO1S28O1!s$,S29!s1,:!s@/O1S2;!#:Q$[iS2<g00]KS2=g00^mS2>Q18Q!tU6t!td:t!s+1u!t91!t?'?!s=62O1S2@Q1VQ2<Q2=Q!tI9!uc5!s22!s+%!ux$AO1S2BO1S2C!t>6!tJ4D!tJX!us12A!sx%S2E!t??S2F!tB%G!tBC2!t?:tQ!t05S2HO1S2I!s:-!t3$J!t3@!ss%H!sq0!s]$K!s]B!t7/S2L!s[%MQ1TQ2<O1O3S2NO3S2OO3S2PO3S2QO3S2RO3S2SO4S2TQ25Q!{U&!w29!zh5U!uAE!sg,!ss1!u'&B!sy1!t#'V!s70!uA$W!uA/XO4!t}?2Q!sh1S2Y!txL!y^7!sz&8O1S2Z!s{,[!tt0!s$/!u$$\!tB=t!s+<!s{C]!u}/^O3S2_!v&2F!uaC!s%Dt!s%O3!t~<!s$$S2`!sGA!uO'a!uO/b!uJ2L!uJ7t!s%~!u+F!s$@S2c!uO'd!u243!s?%e!s?'e!uq/fO3S2gO3S2h!{K;!tv+!zj/!u62!#6bAS2i!tL%g00_S!tg$9!t0$3!u,'j!tc/kO4!|{92!tS-tQ!#9@6S2l!x'i!vp$!s$E!u3$m!u3/nO4O2!s$'S2o!vs$TQ2oO2f!uM'9Q2;Q2S!w8/:Q2UQ!#3p0:Q2YQ!}#1:Q2FQ!zn1:Q2LQ!x+1:Q2iQ!vd-:Q2lQ!tg1!sS,;!tG'S2p!s<0!tJ3;!tJ5;!tJ5;!tJ2;!tJ3S2q!sT0!v#-pQ2qO2O2f0!sE&=!v35>!tg5>!tg5>!tg5>!tg2>!tg3!sQ,?!t2'S2r!s<0!t53?!t55?!t52?!t51S2s!sR0!xu3?!uh0rQ2s!s^%!v1+A!uv5B!tg5B!tg5B!tg2B!tg1!sO,C!su'S2t!s<0!sx3C!sx2C!sx/S2u!sP0!u_3C!xI5C!uQ0tQ2u!wa'!ut+E!ua5F!tg5F!tg2F!tg/!sM,G!s`'S2v!s<0!sc0G!sc,S2w!sN0!uJ3G!uJ5G!wu5G!u:0vQ2w!u]'!u_-I!uL5J!tg2J!tg,!sK,K!sK'S2x!s9,!sN%S2y!sO0!u53K!u55K!u55K!wI5K!t{0xQ2y!uH,!uJ-M!u72N!tg,zQ1Y!s<,!tg3N!#4Q+{!s<0!}\'|!s<0!z|'}!s<0!xY'~!s<0!vK&30Q2zO2S31O2S32O2S33O2S34O2Q1Yg00a5S35!tm0g00bYS3!u&+g00d8S37g00dXS38Q2SO1O1S39O4!sj%f>S3:!s=$g00gbS3;!sb-iDS3<!sC$S3=!sX'jkS3>Q2@O1Q3:Q2RO1Q1SQ1YQ3>Q2D!s<&Q!s<0G!s<&P!s<0J!s<&O!s<0K!s<&N!s<0M!s<%!#:q&1S3?!sD$SO4!s$,Q1YQ1HQ23Q2;O2S3@Q25!#V?$Q2;Q!u|$lNS3AQ1:Q3=O2S3BO!#YW$ln!#=j&3O1O1!s3$7O!w>$CO2S3Dg00mKS3Eg00mjS3Ff0Q3BO2Q22Q1;g00nBS3GQ1BfPg00o_S3!tD,f!#=%%O3g011;S3I!tN%f1O3!#T2&i2I1ipB112IS3JO2Q1=g011YS3KO1Q1=Q1>O1Q1<!s%$EQ1=!u}$Q26f5f3f1f0O4S3LQ1@f5!#i,$S3MQ1Af7f5f4O3S3NQ1Rf7f4Q37Q38f!#F0$3S3OQ25Q35f9f6!#X%$S3PQ36!s6%!sS&4!w7%QO4S3RQ36f:f7f6!sC&5!sC%!z:$12Xf9f8f7!ss%f3f2!tj$:S3Tf0n20010!s#$12!s-%0pB!s+9i2J2cspB012J!#Wi$i2K2m'!s2$Ki2L1m!s1$L!#YQ&M4seg!sW%MS3UQ1=Q!vYA3LQ3MQ3NQ3OQ3R!#\:7!#Xd&J!#Xd$!s+$K!s+$L!s+$1!s+$MS3V!t=Q!zS%23f5O2S3W!zc+f5Q3QO2Q!z1%XQ1E!sQ,0O2S3Yg014FS3Zf0Q3SO2O2g014bS3[!zF'15;S3\f;f8Q!z@$f7f!z:&Q1xQ1:O1S3]O3O1!uU-IS3^O2S3_!t9&6O2f:!x6;`f1n201!x6K!x0/!x&%!w}/!wu'a!wuRW!wuabf0Q1BfOfQfP!#67$fGfMfLfJ!}g$9!#n2&!#n-&Q!#m?%Q!#m6%!#fy?g0168S3c!x+$!#Q+C7!#I88S3dO2S3eQ1sQ!sq&;O2S3f!#hK'~Q24!#fZ$!#fN$!#fE$Q1HQ3d!sS&gf0!#cP$Q3geS3h!uM`Q1oQ1EQ3fQ!uQ/!#U`$S3iO2O3!t{-!#StK!#a;+!u}9jO2S3k!ulF!#6k%iO2Q3jO2!uq+!sA,9O2S3l!sD$eS3mO4O:i2N2H!sP%Ni2O1H!s1$OS3nQ1YQ3DQ3J!~8T3PQ3RQ35!#5{$f5O4Q3T!|C$0!|Cqo!|CRP!|Cap!v$U:f4O1Q3;!#9C&<f4O1O4S3qQ3;!#9;&<f5O1O4Q3`!#8pP!vCIr!vCRq!vCas!vCU!#8M07Q!#@+%!vJ%2O1!#8^'tQ3EQ!#?_$!sI'5!#@0$u!#?n&Q3G!#8I-!#?b/Q!#?]%<f6O1!#?a-!u2$IS3vO2S3w!t\,!#=w$u!tP-x!tP56!t,$!tM-<f9!tM&8!tM:7!tM9yO2!xr'!#9T$1!xrkz!xrRw!xra{!xrUtQ3vQ3xQ!#<Lx|!uvRt!uva}!#<L$QfSfR!#<L%IfOfNfL!#<L%3hQ!#6}$S3~pB212>!s+$?!#7-$!#7%$Q3oQ3pQ3rQ3sQ3zQ!vt]y!yly40!vtRv!vt`41Q!vK=!#Lk+!#L`'3l!}j%42Q!#Dt$3YQ!#De$9!}f$!#D`&Q3\Q1BfPQ!#Kv&!#D]'!#DU543O2Q!#;b$42Q43Q3UQ!#FzU3WQ3_!#3n/S!#3i&44!t}37Q38f6O!#3N$!u-0!#3q-!u+@5!#3`z46!xrR_!xra7!w1UXQ3^Q44!#3`&!#<Lp48!uvRX!uva9!#3`$PfRfQ!#3`%HfNfM!#[}$!#3`/4:!#3Z6!zm$46Q!vh]5!#@6x4;!vhR^!vha<Q!v?7!#3N+2{Q3!#3W$5!#^%/Q!#\H'U!}Q%Q2XO1O1S4!#[d$Q3:!s8$Q!#\4'UQ3<!s9$S4>!sI&>Q2WO1Q!#Z_+!#ZU,UO2S4?!~{+!t6'AQ1:Q4>O2S4@!#?w+4A!#?w'4@!#?k,!#5$/U!#?m64>!#?i54BO2!y:&3aQ!#P41UQ2XfC!#P4&UQ4=!#Me`!#OB/!ul$C!#OBI!sS$D!#LO'4DeS4E!#OBf4C!#N},5O1S4FO2S4G!#O@%!#NDJUQ4F!#ND9UQ4=O2S4H!#ND%4IO4O:!zA/S4JQ1YQ4AQ4B!#>B53|Q!#?F1!w^$E!#?F&!w^$4EQ!t#%S4K!s|$!#?FH40Q41Q!sY=!|+,!z_+4H!zG&L!#:U14=!#<T?U!#:N?MO2Q!u}&LQ4M!#4e/48Q!#5]1!uw$D!#5]&!uw3N!uq7!sv/;Q4<Q!sM7!~k-|Q33!~k0!#kD%!~k+Y!~k'!$Ia$4O!~k,_!~k/Y!~k$_O1S4P!~k,\O!#fo$^O!#fo-]!#3%/!#3'/YO2S4Q!#3',Y!#3',PO2S4R!#3',S!#3'+R!#3':Y!#3'7P!#3'6T!#3'=YQ2_f?!#3'&YQ4O!#3'm!ul$U!#3'I!sS$V!#3'+VeS4W!#3'gU!#3',6O1S4X!#[B'!#3$JYQ4X!#3$9YQ4OO2S4Y!#3$&Z!#3$4[!|%$SQ4T!#3$G!w[$A!#3$&!w[$4WQ!t#%S4\!s|$!#3$O!sY<!#3$,!z\'4Y!zD&]!#3$2O!#3$?Y!#3$?^O2Q!u}&]Q4^!#3$A!uw$@!#3$&!uw3_!uq7!#3$4_!ue?2}Q32!#3$/!#w3%!#3$'F!#3$&b!#3$$`!#3$+b!#3$-FQ3<!s9$S4a!#3$+a!#>m:FO2S4b!~h-F!~h-aO2S4c!~h-d!~h,c!~h;F!~h8a!~h7e!~h>FQ2bf;!~h'FQ4`!~hn!ul$!#g1J!sS$!#g1+4geS4!#g1g4fQ!#>ZSF!#>Z<FQ4`O2S4i!~X'j!~X5k!{Y$dQ4e!~XH!wK$=!~X'!wK$4hQ!t#%S4l!s|$!~XP!sY<!~X-!zL'4i!z4&m!~X3`!~X@F!~X@nO2Q!u}&mQ4n!~XB!uw$<!~X'!uw3o!uq7!~X5o!ue?2~Q31!~X0!$&R%!~X+L!~X'h!~X%p!~X,h!~X/L!~X$hO1S4q!~X,d!#>Z%gO!#>Z-eO1S4r!s?$f!s?+4r!#>n/!#3-/LO2S4s!#3-,L!#3-,qO2S4t!#3-,u!#3-+t!#3-:L!#3-7q!#3-6v!#3-=LQ2hf7!#3-&LQ4p!#3-m!ul$w!#3-I!sS$x!#3-+xeS4y!#3-gw!#>p+2ZO1S4z!#>pSLQ4z!#3>9LQ4pO2S4{!#3>&|!#3>4}!y6$uQ4v!#3>G!w[$9!#3>&!w[$4yQ!t#%S4!#c:N!#3>%!#`HE!z\+4{!zD%50!#3>2p!#3>?L!#3>>51O2Q!u}%50Q51!#3>A!uw$8!#3>&!uw252!uq7!#3>3!sM7!ue,30Q!$5u$!#3>'!$6C%!#3>'i!#3>&kO1O1S53!#3>+k!#3>-iQ3<!s9$S54!#3>+j!#>p:iO2S55!~h-i!~h,54O2S56!~h,57!~h+56!~h;i!~h754!~h658!~h>iQ2kf3!~h'iQ53!~hn!ul$9!~hJ!sS$:!|v+5:eS5;!~hg59!#JZ,!$nc%!~ePi!s`,!~j8iQ53O2S5<!~j&5=!~j45>!{k$7Q58!~jH!w]$5!~j'!w]$5;Q!t#%S5!{D%!~jO!sY=!|',!z^+5<!zF&@!~j253!~j@i!~j@AO2Q!u}&@Q5A!~jB!uw$4!~j'!uw3B!uq7!~j5B!ue?!~a+!$An$!~a,l!~a'n!~a%C!~a,n!~a/l!~a$nO1S5D!~a,m!~a;lO2S5E!~a-l!~a-DO2S5F!~a-G!~a,F!~a;l!~a8D!~a7H!~a>lQ2nf2!~a'lQ5C!~an!ul$I!~aJ!sS$J!~a,JeS5K!~ahI!#JSTl!#JS<lQ5!wk$L!~O'M!~O5N!{P$GQ5H!~OH!wK$4!~O'!wK$5KQ!t#%S5O!s|$!~OP!sY<!~O-!zL'5L!z4&P!~O3C!~O@l!~O@QO2Q!u}&PQ5Q!~OB!uw$3!~O'!uw3R!uq7!~O5R!ue;!s$/i2P2P7pB012Pi2Q2P!$xG$Q!$u#$n21!#wU+1!#ps'12Oi2R2P!$y%$R!sRES2P!$yc$S!sRET2P!$zE$T!sREU2P!$wQ$U!sREV2P!#rI$V!sR=Q1?f6O1ei2W1D!vQ$Wi2X2H!%4B$Xi2Y2WM!s2$Yi2Z2MU!s2$Zi2[2PC!s2$[!s+$!t7%!#sl%o").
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

Lemma allocate_fast_spec : forall (L : alayout) RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem)
    (n S t c cnt spacebeg AB UB PG pgw lo b0 b1 szh szl ctxj sz pc : Z) (maxc csz stj idxw j1 j2 : word) (pj : byte)
    (chunks sj : list word) (sjunk uj : list byte) (tb : list word) (tr : list Z),
  let ctx := al_ctx L in
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 1152 ->
  mem_inv asegs m ->
  tp = Z_to_bv 64 ATP ->
  a0 = Z_to_bv 64 AINSTANCE -> a1 = Z_to_bv 64 n -> a2 = Z_to_bv 64 8 -> a3 = Z_to_bv 64 S -> a4 = Z_to_bv 64 1 -> a5 = Z_to_bv 64 1 ->
  1 <= n <= 448 ->
  (* [comment removed for export] *)
  allocA_cells m ctx t -> poison_cells m ->
  rw_cells asegs m 0xd5e4d [C1 (Z_to_bv 8 1)] ->
  rw_cells asegs m 0xd5e24 [C4 (Z_to_bv 64 0x1000); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0xbe)] ->
  rw_cells asegs m 0xd0a70 [C8 (Z_to_bv 64 0x10)] -> rw_cells asegs m 0x65b7c8 [C4 (Z_to_bv 64 0)] ->
  rw_cells asegs m 0x16a0c0 [C8 (Z_to_bv 64 0)] ->
  rw_cells asegs m 0xd4fb8 [C8 (Z_to_bv 64 spacebeg)] ->
  (* [comment removed for export] *)
  rw_cells asegs m (ctx + 8) [C4 (Z_to_bv 64 0)] -> rw_cells asegs m t [C8 (Z_to_bv 64 ctx)] ->
  u64arr asegs m (t + 2800) sj -> length sj = 46%nat ->
  AIMG_HI <= ctx -> ctx + 4096 <= ATOP -> sclr ctx 65536 ->
  iclr t 4096 -> t + 4096 <= ATOP -> t mod 4096 = 0 -> sclr t 4096 ->
  (ctx + 4096 <= t \/ t + 4096 <= ctx) ->
  (* [comment removed for export] *)
  Z.shiftr (needed_size n + 31) 5 = c ->
  rw_cells asegs m (t + 208 + c * 80) [C4 (Z_to_bv 64 cnt); C4 maxc; C8 csz] ->
  u32arr asegs m (t + 208 + c * 80 + 16) chunks -> length chunks = 16%nat ->
  0 < cnt <= 16 -> nth_error chunks (Z.to_nat (cnt - 1)) = Some idxw -> bv_unsigned idxw < 2^32 ->
  rw_cells asegs m (t + 2784) [C8 stj] ->
  0 <= spacebeg < 2^47 ->
  (* [comment removed for export] *)
  AB = spacebeg + c * 2^32 + 16 * bv_unsigned idxw ->
  UB = AB + rz_size n -> 0x10007fff8000 <= AB -> UB + (size_of_class (class_id (needed_size n)) - rz_size n) <= ATOP -> AB mod 16 = 0 ->
  needed_size n <= size_of_class (class_id (needed_size n)) <= 65536 ->
  PG = shad UB + shlen (n - n mod 8) -> pgw = (if n mod 8 =? 0 then 0 else 1) ->
  0x2008fff7000 <= shad AB -> shad AB + 2 <= shad UB -> 0 <= shlen (n - n mod 8) <= 56 -> PG + 1 <= 0x10007fff8000 ->
  rw_cells asegs m (UB + -16) [C1 (Z_to_bv 8 b0); C1 (Z_to_bv 8 b1); C2 (Z_to_bv 64 szh); C4 (Z_to_bv 64 szl); C8 (Z_to_bv 64 ctxj)] ->
  0 <= b1 < 256 ->
  rw_cells asegs m UB [CB (Z.to_nat n) uj] ->
  (16 < rz_size n -> rw_cells asegs m AB [C8 j1; C8 j2]) ->
  rw_cells asegs m (shad AB) [C1 (Z_to_bv 8 0xfa)] ->
  rw_cells asegs m (shad UB) [CB (Z.to_nat (shlen (n - n mod 8))) sjunk] ->
  (n mod 8 <> 0 -> rw_cells asegs m PG [C1 pj]) ->
  (* [comment removed for export] *)
  (t + 4096 <= AB \/ AB + 65536 <= t) -> (ctx + 4096 <= AB \/ AB + 65536 <= ctx) ->
  (al_nodes L + 1048576 <= AB \/ AB + 65536 <= al_nodes L) -> (al_store L + 8388608 <= AB \/ AB + 65536 <= al_store L) ->
  (t + 4096 <= al_nodes L \/ al_nodes L + 1048576 <= t) -> (t + 4096 <= al_store L \/ al_store L + 8388608 <= t) ->
  (ctx + 4096 <= al_nodes L \/ al_nodes L + 1048576 <= ctx) -> (ctx + 4096 <= al_store L \/ al_store L + 8388608 <= ctx) ->
  sclr (al_nodes L) 1048576 -> al_nodes L + 1048576 <= ATOP -> sclr (al_store L) 8388608 -> al_store L + 8388608 <= ATOP ->
  (* [comment removed for export] *)
  rw_cells asegs m S [C8 (Z_to_bv 64 (S + 16)); C8 (Z_to_bv 64 sz)] ->
  sz = 1 + Z.of_nat (length tr) -> sz <= 255 ->
  u64arr asegs m (S + 16) tb -> length tb = 255%nat -> map bv_unsigned (firstn (Datatypes.S (length tr)) tb) = pc :: tr ->
  In (pc :: tr) (al_U L) -> bv_unsigned sp <= S -> S + 2056 <= 2^47 ->
  ADEPOT DI L m ->
  (* [comment removed for export] *)
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG S 2056 -> rng RNG ctx 4096 -> rng RNG t 4096 ->
  rng RNG (al_nodes L) 1048576 -> rng RNG (al_store L) 8388608 ->
  rng RNG (UB - 16) (n + 16) -> rng RNG AB 16 -> rng RNG (shad AB) 1 -> rng RNG (shad UB) (shlen (n - n mod 8)) -> (n mod 8 <> 0 -> rng RNG PG 1) ->
  AIMG_HI <= al_nodes L -> AIMG_HI <= al_store L ->      (* [comment removed for export] *)
  evtF asegs RNG (allocate_post L ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc n t c cnt AB UB PG pgw lo b1 maxc csz m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 allocate_entry) fc None m (seg_rom asegs)).
Proof.
  intros until tr. cbv zeta.
  intros ST CEIL LO MI TP Ha0 Ha1 Ha2 Ha3 Ha4 Ha5 N AC PC PP FLG LS1 LS2 HK SB CT8 TT0 STATS LSJ CX0 CX1 CXS T0 T1 TAL TS CT2
         HC CR CH LCH CNT NTH IXS STS SBR HAB HUB ABLO UBHI AB16 NSZ HPG HPW SB1 SB2 SB3 SB4 HDR B1 UJ LH SHA SHU SHP
         DJT DJC DJN DJS DTN DTS DCN DCS N0 N1 R0 R1 SS SZ SZB TB LTB TRF TRU SPS S47 DEP
         RIMG RSTK RS RCTX RT RNO RST RU RAB RSA RSU RSP NI SI. band_lin.   (* [comment removed for export] *)
  assert (PW01 : 0 <= pgw <= 1) by (rewrite HPW; destruct (n mod 8 =? 0); lia).
  pose proof (small_facts n N) as (PRIM & NS & RZR & RZE & RSR & RSM & NSR).
  assert (C16 : 1 <= c <= 16) by (rewrite <- HC; rewrite Z.shiftr_div_pow2 by lia; clear -NSR; Z.div_mod_to_equations; lia).   (* [comment removed for export] *)
  pose proof AC as AC'. destruct AC' as (INI & RSS & IMAX & TI & TK & T88 & TSD & CT).
  unfold AIMG_HI, AINSTANCE, ATP88, ATSD, ATSDI, ATSDK, AINITED, ARSSLIM in *.
  word_range sp SPR.
  box DJT. box DJC. box DJN. box DJS. box DTN. box DTS. box DCN. box DCS. box CT2.
  (* [comment removed for export] *)
  eapply evtF_cut.
  { eapply (allocA_spec RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              F fc m n S (al_ctx L) t c cnt spacebeg lo maxc csz stj chunks idxw);
      try eassumption; try reflexivity; try (unfold AIMG_HI; lia).
    all: try (with_box CT2 lia). all: try solve_rng. }
  cbv beta. intros ms1 PA. unfold allocA_post in PA. destruct_exs PA.
  destruct PA as (-> & MUa & WMa & MIa & STa & [fr0 FRa] & CRa & [stja STSa]).
  rewrite <- HAB.
  (* [comment removed for export] *)
  xport HDR MUa WMa ltac:(with_box DJT lia). xport SHA MUa WMa ltac:(with_band TS lia). xport SHU MUa WMa ltac:(with_band TS lia).   (* [comment removed for export] *)
  xport PP MUa WMa ltac:(lia). xport CT8 MUa WMa ltac:(with_box CT2 lia). xport TT0 MUa WMa ltac:(lia).
  xport SS MUa WMa ltac:(lia). xport TB MUa WMa ltac:(rewrite LTB; lia).
  xport STATS MUa WMa ltac:(rewrite LSJ; lia). xport CT MUa WMa ltac:(with_box CT2 lia).
  xport UJ MUa WMa ltac:(with_box DJT lia).
  xport FLG MUa WMa ltac:(lia). xport LS1 MUa WMa ltac:(lia). xport LS2 MUa WMa ltac:(lia). xport HK MUa WMa ltac:(lia).
  xport TI MUa WMa ltac:(lia). xport TK MUa WMa ltac:(lia). xport T88 MUa WMa ltac:(lia). xport TSD MUa WMa ltac:(lia).
  assert (PC1 : poison_cells x13).
  { eapply poison_cells_frame_b; [exact PC | exact MUa | exact WMa |]. unfold AIMG_HI, AIMG_LO.   (* [comment removed for export] *)
    repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil. }
  assert (SHP1 : n mod 8 <> 0 -> rw_cells asegs x13 PG [C1 pj]).
  { intros NE. specialize (SHP NE). xport SHP MUa WMa ltac:(with_band TS lia). exact SHP. }
  assert (LH1 : 16 < rz_size n -> rw_cells asegs x13 AB [C8 j1; C8 j2]).
  { intros RZ. specialize (LH RZ). xport LH MUa WMa ltac:(with_box DJT lia). exact LH. }
  assert (DEP1 : ADEPOT DI L x13).
  { eapply (adi_frame DI); [exact DEP | exact MUa | exact WMa |].
    repeat (apply Forall_cons; [cbn [fst snd]; intros a Ha; pose proof DTN as X1; unbox X1; pose proof DTS as X2; unbox X2; lia|]).
    apply Forall_nil. }
  clear SHP LH PC DEP.
  (* [comment removed for export] *)
  eapply evtF_cut.
  { eapply (allocBC_spec DI L RNG sp gp tp _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc x13 n S t AB UB PG pgw lo b0 b1 szh szl ctxj sz pc pj sjunk tb tr fr0 _ _ _ _ _ _ _ _ _ _ _ _ _).
    all: try lazymatch goal with
         | |- stk _ _ _ _ => exact STa
         | |- mem_inv _ _ => exact MIa
         | |- poison_cells _ => exact PC1
         | |- ADEPOT _ _ _ => exact DEP1
         | |- @eq word _ _ => first [reflexivity | exact TP]
         | |- u64arr _ _ _ _ => exact TB
         | |- _ \/ _ => first [unboxed DJT | unboxed DJC | unboxed DJN | unboxed DJS]
         | |- rng _ _ _ => solve_rng
         | |- ~ _ -> _ => exact SHP1
         | |- _ -> rw_cells _ _ _ _ => exact LH1
         end.
    all: try eassumption. all: try (unfold AIMG_HI; lia).
    all: match goal with |- ?G => idtac "REMBC" G end. }
  cbv beta. intros ms2 PB. unfold allocBC_post in PB. destruct_exs PB.
  destruct PB as (-> & MUb & WMb & MIb & STb & IDR & HDRb & SHUb & SHPb & DEPb).
  (* [comment removed for export] *)
  xport FRa MUb WMb ltac:(lia).
  xport STATS MUb WMb ltac:(ub DJT; ub DTN; ub DTS; with_band TS lia).   (* [comment removed for export] *)
  xport TI MUb WMb ltac:(lia). xport TK MUb WMb ltac:(lia). xport T88 MUb WMb ltac:(lia). xport TSD MUb WMb ltac:(lia).
  xport CT MUb WMb ltac:(ub DJC; ub DCN; ub DCS; with_band CXS lia).
  xport FLG MUb WMb ltac:(lia). xport LS1 MUb WMb ltac:(lia). xport LS2 MUb WMb ltac:(lia). xport HK MUb WMb ltac:(lia).
  destruct PC1 as (GOT & GOT80 & REAL & PC4 & PC5 & PC6 & PC7).
  xport GOT MUb WMb ltac:(lia). xport GOT80 MUb WMb ltac:(lia). xport REAL MUb WMb ltac:(lia).
  xport UJ MUb WMb ltac:(ub DJN; ub DJS; lia).
  xport CRa MUb WMb ltac:(ub DJT; ub DTN; ub DTS; with_band TS lia). xport STSa MUb WMb ltac:(ub DJT; ub DTN; ub DTS; with_band TS lia).
  assert (LH2 : 16 < rz_size n -> rw_cells asegs x32 AB [C8 j1; C8 j2]).
  { intros RZ. specialize (LH1 RZ). pose proof (rz_size_small_cases n N) as RZC.
    xport LH1 MUb WMb ltac:(ub DJN; ub DJS; lia). exact LH1. }
  clear LH1 SHP1.
  pose proof (hdr_b1_mid_range b1 ltac:(lia)) as B1M.
  (* [comment removed for export] *)
  eapply evtF_mono.
  { eapply (allocD_spec L RNG sp gp tp F fc x32 n t c AB UB lo b0 (hdr_b1_mid b1) x14 S sj uj j1 j2 fr0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
    all: try lazymatch goal with
         | |- stk _ _ _ _ => exact STb
         | |- mem_inv _ _ => exact MIb
         | |- @eq word _ _ => first [reflexivity | exact TP]
         | |- u64arr _ _ _ _ => exact STATS
         | |- _ \/ _ => first [unboxed DJT | unboxed DJC | unboxed DJN | unboxed DJS]
         | |- rng _ _ _ => solve_rng
         | |- _ -> rw_cells _ _ _ _ => exact LH2
         | |- rw_cells _ _ (_ + 152) _ => exact CT
         | |- rw_cells _ _ (_ + -16) _ => exact HDRb
         end.
    all: try eassumption. all: try (unfold AIMG_HI; lia).
    all: match goal with |- ?G => idtac "REMD" G end. }
  cbv beta. intros ms3 PD. unfold allocD_post in PD. destruct_exs PD.
  destruct PD as (-> & MUd & WMd & MId & STd & STATSd & LSJd & UFd & HDRd & LHd).
  xport CRa MUd WMd ltac:(ub DJT; lia). xport STSa MUd WMd ltac:(ub DJT; lia).
  xport SHUb MUd WMd ltac:(with_band TS lia).   (* [comment removed for export] *)
  assert (SHPd : n mod 8 <> 0 -> rw_cells asegs x47 PG [C1 (Z_to_bv 8 (n mod 8))]).
  { intros NE. specialize (SHPb NE). xport SHPb MUd WMd ltac:(with_band TS lia). exact SHPb. }
  assert (DEPd : ADEPOT DI L x47).
  { eapply (adi_frame DI); [exact DEPb | exact MUd | exact WMd |].
    repeat (apply Forall_cons; [cbn [fst snd]; intros a Ha; first [clear -Ha SPR S47 CEIL LO T0 T1 TAL NI SI N0 N1 R0 R1 HUB ABLO UBHI AB16 NSZ NS RZR RSR NSR HPG PW01 SB1 SB2 SB3 SB4 C16 LSJ N DTN DTS DJN DJS; ub DTN; ub DTS; ub DJN; ub DJS; lia | ub DTN; ub DTS; ub DJN; ub DJS; lia]|]). apply Forall_nil. }   (* [comment removed for export] *)
  (* [comment removed for export] *)
  assert (MU : munch (allocate_W L sp t c AB UB PG pgw n) m x47).
  { eapply munch_trans; [| eapply munch_weaken; [| exact MUd]].
    eapply munch_trans; [| eapply munch_weaken; [| exact MUb]].
    eapply munch_weaken; [| exact MUa].
    all: first [clear -N C16 PW01; unfold sub_fp; cbn [outside]; intros q Hq; lia | unfold sub_fp; cbn [outside]; intros q Hq; lia]. }   (* [comment removed for export] *)
  assert (WM : wmono asegs m x47).
  { eapply wmono_trans; [| exact WMd]. eapply wmono_trans; [exact WMa | exact WMb]. }
  unfold allocate_post. do 18 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MId|]. split; [exact STd|]. split; [exact IDR|].
  split; [exact CRa|]. split; [exact STSa|]. split; [exact STATSd|]. split; [exact LSJd|].
  split; [exact HDRd|]. split; [exact UFd|]. split; [exact LHd|]. split; [exact SHUb|]. split; [exact SHPd|]. exact DEPd.
  Unshelve. all: try exact STb.
Qed.
End WithDepot.
End CANSEC2.
(* [comment removed for export] *)
