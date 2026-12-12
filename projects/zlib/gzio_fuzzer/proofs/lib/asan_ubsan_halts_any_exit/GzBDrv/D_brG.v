(* SPDX-License-Identifier: MIT *)
(** * GzBDrv.D_brG — the per-call bridge: DrvDefs' [fuzz_one_g] from [fuzz_gz]

    target_run's call of LLVMFuzzerTestOneInput, read off GzBH/HarnessB's [fuzz_gz] at the ASan instance
    (GzBInst/GzEnvB's [genvA] / [gframeA] / [gclientA], GzBInst/GzObsB's [gnstepA]):
    - the client is the driver: its live chunks are all of the runtime's ([clA_live := rt_live]: main's input
      buffer and target_run's copy), no fake frame; so env_A's live bound holds with nothing owned;
    - the payload is target_run's copy (a live chunk), or empty at target_run's static [TR_EMPTY];
    - [MODEL]: the model side at the call's file system ((A1) with the transfer, stated here once): a
      model state at the entry (ghost fd facts, a warm heap with nothing owned), whose run of the patched harness
      reaches no unreachable leaf from any kernel model
      with the driver's fd table and that file system, makes progress there ([ImplMA.prog_free], the kit's
      prog_free: each node it reaches has a step), and every event-free path of which ends with result
      [rc_of d fs0], the fd table [fds0] and file system [fs_of fs0];
    - the return: the frame keeps every byte of the driver's (its stack above sp, the client statics, its chunks),
      so the lib's, stderr's and stdout's states and the driver's memory outside them are kept; the live set after
      holds the driver's chunks (env_A's [incl]) and is no longer, so it is the same set. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Frame Cells Step Arr Exec ITree Nodes RzCPS ImageA ZBridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim Canon Stdio.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_iface D_defs D_kit D_libiface D_clx.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require L_libA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RetF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require R_unwind_chain.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzMW Require Import MWarm.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require Import HarnessB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require Import GzEnvB GzObsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import SoLines.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBDrv Require Import DrvDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_D_brG () := KReplay.lz_vm "##<lI47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface9in_ranges!s}g:D_lib!t#$6LIB_FP!uA,4Init5Logic2ex00!s@83and00C46Stdlib5Lists4List2In!sX29Datatypes4prod00K!sFA1C5!s}&6ZArith6BinInt1Z2le!sB>t!w7p=client_static!t%g5D_clxC!s~0_intro!wC9or!wC:2eq!vc/!z:62!sD=8positive!sKI1!sKG3!x@=list!t8/!sF81C!u]77f_equal!sC86eq_indI!z@'9micromega:ZM!s1';!y:%!wv$!vj4!tS30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'!|g,!su35eK!ul$!u@;uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!z,>!v>$!t8J5!sm<6option02!vCF6!sJF3!x^<8B!sJ&!sH6!{O-CZ!sT$Checker_soundK!#3A:1!yU=bool!#7F>!sF$1!tZA=!tZ0!sR6!|E&4fi!ts/!#4t51!#5T75False00".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(** The lib's footprint is client static memory. *)
Lemma lib_fp_static : forall x, in_ranges LIB_FP x -> client_static x.
Proof.
  ltac2:(KReplay.run1z (kr_t_D_brG ()) [] "#%JWp%1p%2p%3p'2g0000S10g000Ng001eS11f0O2g003;S12Q10!s%$!s/&g003US13g0040S14g004GS15!sD%O2S16g004gS17!s9%f1f0O4Q11O3S18Q!s`$5GS19f1f3!t5$5cS1:f3f0O2O2O2i202hipB0120O2i212lo!s4$1g006?S1;f2O1f!td0Q13Q!t'$Q!s~$5O2Q1:f5!sy'!ss'!sV14Q16Q!tu+2!tu+!sm&2f6!sm%6!sm1Q1;f6!tO+!sn44!sn34f8!sn%8!sn'!s\65f1!s\15f9!s\%9f1!sZ%;f:!tD%!s`17f3!s`18f<!s`%<f4O2!w$$7Zf=g0098S1<g009RS1=!sk/g009lS1>g00:JS1?Q!s%-g00:oS1@Q1@!s7$@Q!s2,!s%+!s5+@g00;TS1AO1O1O1S1BO1S1C!s4'D!s/'E!s,%F!s6%!s$,S1GQ1>!t'1!s%8@Q!ss'O1S1HO1S1IO1S1J!sv3KO4S1L!vN,9f5O4S1MO!wJ+Mg00<9S1N!v1/!tT7!uq/E!u03!t<%O!s^4!sX+!ub6PO4S1QQ!tHH!uO4R!vG:@Q!v$%S!sW3TO4S1U!t<I!sc4V!w]=@Q!wF%WO1S1X!s_3YO4S1Z!tDI!sc4[!uZ=W!sR1O1S1\O4S1]!t9@@!s%7!t$2!s5/!z}$^!t51_O1S1`!s8/a!tX3bQ1bO4S1c!t[4b!{EF@Q!t,/!t&3dO4S1eg00<YS1fQ16O1S1gO3S1hO3S1iO3S1jO3S1kO3S1lO3S1mO3Q1<!~~%Q1Gf>!#3#$>Q1K!#3b$!sB+O!sB-P!sB2R!sB-T!sB2V!sB-Y!sB2[!sB-\!sB2!wbD!wh/@Q1CO1S1n!v;;!vA'o!t@-!t05!t?5!s5+!t$Dp!u6>!yT+!yrA!uQ5A!tDA!s$3S1q!uV:!t2+!zO4r!u-2r!sh-b!sB2b!sB-d!sB2d!tH=!vr/!s2/_!tR's!t_/t!s3/u!y+A!sR0v!urC!s2+!t>$S1wO1S1xO!v/2y!x7D@Q!s\%S1z!s_/{!yr=!sN0|!uJA!s/+w!th1O1S1}!z}C@!s%4!s~5!#4c'S1~!t1420!s731!v-A!sz$!s\52!x}O!s;/!ta&S23!sy34!s3/5!#Ae'!v`4!sO16!vQ@!vH2@Q!tE3!sq/7O2!s$Af1Q!#Au%!#?=,:f6O4S28O3g00=9S29!sH$0!s+$!#GD%Q10f0f0i221pi231zn2001122000120123123i241epB0124S2:!t20;f7O4S2;f0O6!tQ$0Q1Kf7O3Q!t<=1!t27!t,'<!t,0<f8O4S2=f1!t,,Gf<O3!s3,=!uU%VS2>!s8%!s+$3Q19f0fC!wH%Cf;!w|%!to'<!#9t1EO2S2?Q1:fE!#9w6E!sm%E!#9w6!sB,!#9w4!sB,!#9w4!sB,!#9w2o!sB-!#8'2q!sB-!#6?4!sB,!#6?4!sB,!#6?4!sB,!#5M2v!sB-!#4N2{!sB-!#3a2}!sB,!}~322!sB-!|\/26!s?-!{YDpB1000i252HxpB1125!#NP$!xC,BO2S2@Q1:fBf:O!xn0;O3Q!yF&K!yF&!xm&!#M#$!y30F!tc%F!y07!sB,!y0$S2A!y30FO2S2B!sH&!y65!sd,!y65!sB,!y65!sB,!y65!sB,!y65!sB,!y65!sB,!y65!sB,!y65!sB,!y65!sB,!y65!sB+!y66!sB,!y62!s?,!y6$S2CO!y9>S2D!y0-0!x@,D!sm%D!x@&S2Ep-0p-!#4Q$fg00>2S2FO1g00>^S2GQ!s3&?>Q10f1O2S2Hg00?\S2IQ10!sB$@:S2Jg00@^S2K!s;'AIS2Lg00AhS2MQ2Mg00BHS2Ng00BhS2OQ!sQ&Q2LQ!sG$Q!sB$CLS2P!sB:D0S2Q!#S#$D[S2R!#5K$O2g00E>S2Sg00Ee!s;$AO2S2TO4g00FHS2UO7Q!s|9Q!sw$Q2Tg00FhS2VQ!s}&KO2O4Q2UO7O7S2Wg00GOS2XQ2M!uT$H1S2Y!sw9WQ!s@9g00HUS2Z!sB7f3O6S2[!s`:Q!vL9!uIB!u>%RO2Q2SQ2T!uD&!u~CQ!uy,T!uy0\!tkvV!tk]Y!tk0]!tkv[!tk]\!tk0^!tkvo!tk]p!tk0_!tkvq!tk]rO2S2`!tn-a!tnp`!tf[bO2S2b!s^&S2cO7S2d!tipb!ti0S2e!tlNdO2S2f!vT-g!tipf!vT[u!z%0h!z%vv!z%]y!tk0i!tkv{!tk]|!tk0j!tkv}!tk\21!tk0k!tku22!tk]5!tk0lQ!#<_94O6O7!s$=S2mO8g00I9!sd,NO2S2ng00I[f0f2g00JMg00JgS2og00KGS2pO2Q1=Q!s6%gf0f!u?$pO3dg00LS!#@J$M2f1O3O4S2qi264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1pB0129i2:4__p!s4%:i2;4__p!#o}$;!#C[,!#D$&0!#D$$0!#IB4Gf1!sB%1!#DD'rQ1<f!sJ/R!sJ-T!sJ%s!#IG/!sE,Y!sE%t!#IJ/!sE,\!sE%u!#IM/!sE,p!sE%v!#IP/!sE,r!sE%w!#IS/!sE,b!sE%x!#IV/!sE,d!sE%y!#IY/!sE,u!sE%z!#I\/!sE,y!sE%{!#I_/!sE,|!sE%|!#Ib/!sE+!#Ib$S2}!#Ie/!sE,5!sE%~f3O!#IN>30!#Od$pB1129!s+$:!s+$;f0Q2CQ2AfFf1O4i2<7__arith!yR$<!y-$5f<f0f1O7i2=1H!s9$=!s?&>f0f5O7!s:%f0O1!s]$!s0-i2>1E!sE$>f0O1!#qf%28Q!#iG'!#Y}$QQ2;!#r,'2;Q1l!#Vp1@!uj%@!#Pc6!sB,!#Vm4!sB,!#P]4!sB,!#P]4!sB,!#P]4!sB,!#P]4!sB,!#P]4!sB,!#P]4!sB,!#P]4!sB,!#P]4!sB,!#P]4!sB,!#P]4!sB+!#P]5!sB,!#P]1!s?,!#_HD0!xI-=!#]v-2:Q1Q!#]I+=f9O4S31!#^P-Pf9!sX0<!sX0>f:O4S32!#]{-Of>!#]{+Of?!#WV+O!#4~'f0!#X~'f=!uO%!t='>!z+2G!sN%G!z+7GO2S33!sE&!z/5!sa,!z/5!sB,!z/5!sB,!z/5!sB,!z/5!sB,!z/5!sB,!z/5!sB,!z/5!sB,!z/5!sB,!z/5!sB,!z/5!sB+!z/6!sB,!z/2!s?,!#]vI!#]p6OfDO2S34Q1:fDf<O!xh0=!y@,P!y@&!xK&!#]p5H!t]%H!y,7!sB,!y&5!sB,!#;L$35!y,0HO2S36!sH&!y05!sd,!y05!sB,!y05!sB,!y05!sB,!y05!sB,!y05!sB,!y05!sB,!y05!sB,!y05!sB+!y06!sB,!y02!s?,!#]p$3!y7@S38!#]p/2A!#]T'Q2FO1Q!#]J%Q2HQ!#]9%Q2J!#GdrO!#IQ\P!#Ew-39Q!#\C%Q!#\>RQ39!sZ<!#ZK<!#Xx<!#WM<!#Uz<!#TL<!#R{<!#QR<!#P/<!#N\<!#M1<!#K^<lQ2[!#Is>O8Q2nQ2q!#Hd$!#HX$!#HO$!#HG$!#H?$!#H-0O!#H-,!#3<'2r!#3^/!#DY+!sH,s!s+$t!s+$u!s+$v!s+$w!s+$x!s+$y!s+$z!s+${!s+$|!s+$}!s+$~f!|<>!#6K/!#D]%f0Q37fHf1O3!#DI/>!#DI$!#DD/@f0f7!#DD>!#D?4=!#Cx+!#>t$UQ31!#D?'31Q1k!#=9'!#nb%!#7'6B!vK%B!#7'6!sB,!#=/4!sB,!#6}4!sB,!#6}4!sB,!#6}4!sB,!#6}4!sB,!#6}4!sB,!#6}4!sB,!#6}4!sB,!#6}4!sB,!#6}4!sB+!#6}5!sB,!#6}1!s?,!#D8MUQ32!#D82U!#C^+?f;O4S3:!#D8-T!#t%$!#D8-!sX-@f<O4S3;!#D8-Rf@!#D8+RfA!#=v+RQ!#D8,!#?@&f?!uO%!t='@!#D81I!sN%I!z+7!sB,!z+5IO2S3<!sE&!z/5!sa,!z/5!sB,!z/5!sB,!z/5!sB,!z/5!sB,!z/5!sB,!z/5!sB,!z/5!sB,!z/5!sB,!z/5!sB+!z/6!sB,!z/2!s?,!#D8Y!#yM%f>O!x^0!#JH,T!y6&!w}&!#D-5J!tS%J!x{7!sB,!#zx$3=!x~0!sE,!x{5!sB,!#XT$3>!x~0JO2S3?!sH&!y%5!sd,!y%5!sB,!y%5!sB,!y%5!sB,!y%5!sB,!y%5!sB,!y%5!sB,!y%5!sB+!y%6!sB,!y%2!s?,!#D1%@O!y+>S3A!#D1/35!#zb-!#D4S\!#Ba+m!#>9IB!#_J7R!#>B,!y1%!#ZL?3@Q3=fJf1O4!#<v/@!#<v5Bf0f9!#<vO32!#<W+!#7Z$ZQ3:!#<v+:Q1j!sE%2E!wk&!#Mn%!#5Z6!#~u+!{Z5!sB,!#5W4!sB,!{T5!sB,!{T5!sB,!{T5!sB,!{T5!sB,!{T5!sB,!{T5!sB,!{T5!sB,!{T5!sB+!{T6!sB,!{T2!s?,!#<`MZQ3;!#<`2Z!#<-+Af=O4S3B!#<`-Yf=!#<`2!sX-Bf>O4S3C!#<`-VfB!#<`+VfC!#6P+V!#<`-!#7h&fA!uO%!t='B!#<`1K!sN%K!#6c6!sB,!z+5!sB,!z+5KO2S3D!sE&!z/5!sa,!z/5!sB,!z/5!sB,!z/5!sB,!z/5!sB,!z/5!sB,!z/5!sB,!z/5!sB,!z/5!sB+!z/6!sB,!z/2!s?,!#<`Y!#Wy%f@O!x^0!#Bp,Y!#<`&!wa%!#<`5L!tS%L!x{7!sB,!#<`%E!x~0!sE,!x~5!sB,!x{5!sB,!#n3$3F!x~0!sE,!x~5!sB,!x~5!sB,!x~5LO2S3G!sE&!y%5!sa,!y%5!sB,!y%5!sB,!y%5!sB+!y%6!sB,!y%2!s?,!#<`%HO!y+>S3I!#<`0>!#<`_]!#<`jV!#<`,!xm%!#<`@HQ3EfL!#<`3B!#<`5Df0f;!#<`P;!#<A'!#7Z%]Q3B!#<`+BQ1iO3Q2D!#7{+]Q3C!#7{2]!#7I+Cf?O4S3J!#7{-\!#Ff$!#7{-!sX-Df@O4S3K!#7{-[fD!#7{+[fE!}k,[!#7{-!#3'&fCO!~C-\!sc%!}~-M!sN%M!}~7!sB,!#7{4!sB,!}{5!sB,!}{5MO2S3L!sE&!#7{4!sa,!}{5!sB,!}{5!sB,!}{5!sB,!}x5!sB,!}x5!sB,!}x5!sB,!}x5!sB+!}x6!sB,!}x2!s?,!#7{Z!#KO$fBO!x^0!#>3,\!#7{&!wE%!#7{5N!tS%N!x{7!sB,!#7{%M!x~0!sE,!x~5!sB,!x~5!sB,!x{5!sB,!x{5!sB,!x{5!sB,bO2S3N!sE0bfNO2S3O!sH&!y%5!sd,!y%5!sB,!y%5!sB,!y%5!sB+!y%6!sB,!y%2!s?,!#7{%!w?$O!y+=!#7x,F!#7x_^!#7xj[!#7x,!xN%!#7x@PQ3MfN!#7x3D!#7x5Ff0f=!#7xPC!#7Y$1!#7x'cQ3J!#7x+JQ1hO3Q38!#7x+cQ3K!#7x2c!#7F+EfAO4S3Q!#7x-b!#A~$!#7x-!sX-FfBO4S3R!#7x-bfFO3S3S!s6,G!}k,b!#7{-!#3'&fE!vj%S!}t0O!sD%O!}t7!sB,!#7q4!sB,!}q5!sB,!}q5!sB,!}q5!sB,!}q5!sB,!}q5!sB,!#7n4OO2S3T!sE&!}n5!sa,!}n5!sB,!}n5!sB,!}n5!sB+!}n6!sB,!}n2!s?,!#7qZ!#EH$fD!s~%!y+'E!y+5!v,&!#7q5P!tS%P!x{7!sB,!x{5!sB,!x{5!sB,!x{5!sB,!x{5!sB,!x{5!sB,!x{5!sB,!x{5!sB,!$7l$3U!x{0!sE,!x{5!sB,!x{5!sB,!x{5!sB+!x{6!sB,!x{2!s?,!x{DS3V!#7k/13Q3OQ3NO2!#{ZseQ2cO7!#84+[!#u{Vbf0O2S3WQ!#8-$!wj$f!#tP9VfP!#tP3F!#7|5Hf0f?!#7|PK!#7]$1!#7|'eQ3Q!#7|+QQ1gO3Q3A!#7|+eQ3R!#7|2e!#7J+GfCO4!#7y-dfC!#7y2!sU-HfDO4!#7v0H!#Hp+bfI!#7s9!#3,&fGO!~E-d!sc%!~$-Q!sN%Q!~$7!sB,!~$5!sB,!~$5!sB,!~$5!sB,!~$5!sB,!~$5!sB,!~$5!sB,!~$5QO2S3X!sE&!#7}4!sa,!~$5!sB,!~$5!sB,!~$5!sB+!~$6!sB,!~$2!s?,!#7}Z!#EJ$fFO!x^0!#>',d!#7}&!v,%!#7}5R!tS%R!x{7!sB,!#Hp%Y!x~0!sE,!x~5!sB,!x~5!sB,!x~5!sB,!x~5!sB,!x~5!sB,!x~5!sB,!x{5!sB,!x{5!sB,!x{5!sB,!x{5!sB+!x{6!sB,!x{2!s?,!#Hj%ZO!x~A!#Hj,U!#Hj_g!#Hjf!#7['!w%%!#Hc@ZQ3YfR!#Hc3H!#7e5Jf0fA!#7ePRQ1gO3g00MPQ3If0n010000100i2?3Hin!sY$?f0O1n21!sC'211000!s'$!sF01!sF~!sFz!%ER%!y5%?f1f0O2n2!ux$!sR$2!s/&!w/-!%HG$2i2@1x!sQ112@!sQ11!sw7!sL4@o").
Qed.

(** Distinct positive live chunks are distinct entries. *)
Lemma nodup_of_split : forall {A : Type} (l : list A), (forall l1 x l2, l = l1 ++ x :: l2 -> ~ In x (l1 ++ l2)) ->
  List.NoDup l.
Proof.
  intros A l. induction l as [|x l IH]; intros G; [apply List.NoDup_nil|].
  apply List.NoDup_cons.
  - exact (G [] x l eq_refl).
  - apply IH. intros l1 y l2 E Hin. apply (G (x :: l1) y l2); [rewrite E; reflexivity| right; exact Hin].
Qed.

Lemma live_nodup : forall (RT : rt_sig) (AF : art_facts RT) (Σ : rts RT) m, ART RT Σ m ->
  (forall p n, In (p, n) (rt_live RT Σ) -> 0 < n) -> List.NoDup (rt_live RT Σ).
Proof.
  intros RT AF Σ m HA HP. apply nodup_of_split. intros l1 [p n] l2 E Hin.
  pose proof (HP p n ltac:(rewrite E; apply in_or_app; right; left; reflexivity)) as Hn.
  destruct (af_live_disj RT AF Σ m p n p n l1 l2 HA E Hin) as [H|H]; lia.
Qed.

Section BrG.
Context {DS IS : Type}.
Variable gops : gz_ops (@Monad.M GSt) gptr DS IS.
Variable hops : h_ops (@Monad.M GSt).
Variable gfuel : nat.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable IO_FP : list (Z * Z).
Variable LIB : mem -> Prop.
Variable rc_of : list Z -> Fs -> Z.
Variable fs_of : Fs -> Fs.
Variable FSOK : Fs -> Prop.
Hypothesis AF : art_facts RT.
Hypothesis FUZZ : fuzz_gz gops hops gfuel gaddr genvA gframeA gclientA clA_live clA_frames RT gnstepA.
Hypothesis MODEL : forall fs0 (d : list Z), FSOK fs0 -> Forall (fun x => 0 <= x < 256) d ->
  exists s : GSt, gfd_ok s /\ warm [] (ps_m (gs_p s)) /\ forall mo, m_fds mo = fds0 -> m_fs mo = fs0 ->
    @ImplMA.unr_free node gnstepA (Z * GSt) (fuzz_one_p gops hops gfuel d s) mo
    /\ ImplMA.prog_free node gnstepA (fuzz_one_p gops hops gfuel d s) mo
    /\ forall a s' mo1, tpath gnstepA (fuzz_one_p gops hops gfuel d s) mo [] (Ok (a, s')) mo1 ->
         a = rc_of d fs0 /\ m_fds mo1 = fds0 /\ m_fs mo1 = fs_of fs0.
Hypothesis OUT_loc : forall so, fp_local IO_FP (OUT_rep so).
Hypothesis ERR_loc : fp_local IO_FP ERR_rep.
Hypothesis LIB_loc : fp_local LIB_FP LIB.
Hypothesis IO_img : forall x, in_ranges IO_FP x -> client_static x /\ ~ drv_cell x /\ outside LIB_FP x.
(** The lib's cells in place (genvA's last conjunct, ENV_LIB (a')); D_rtaG's [LIB] is [L_libA.LIB_A] itself. *)
Hypothesis LIB_A_of : forall m, LIB m -> L_libA.LIB_A m.

Local Ltac ul :=unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK, FUZZ_STACK, FUZZ_STACK_GZ, TR_EMPTY in *; lia.

Theorem fuzz_one_g_of_gz : fuzz_one_g RT OUT_rep ERR_rep IO_FP LIB rc_of fs_of FSOK.
Proof using AF FUZZ MODEL OUT_loc ERR_loc LIB_loc IO_img LIB_A_of.
  intros Σ fs0 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m d bs lo
    HFS Ea0 Ea1 Etp Era Hd Hlen HB HIN HFR HVS HPOS HLIVE HCR HS0 HLIB HERR HIOS HART HMI HERRNO HSSP HSTK HLO1 HLO2 HSPU
    HSP16 HSP0.
  set (dl := map bv_unsigned bs).
  assert (DLB : Forall (fun x => 0 <= x < 256) dl).
  { unfold dl. apply Forall_forall. intros x Hx. apply in_map_iff in Hx as (b & <- & _).
    pose proof (bv_unsigned_in_range 8 b) as R. unfold bv_modulus in R. cbn in R. lia. }
  assert (ZL : zlen dl = Z.of_nat (length bs)) by (unfold zlen, dl; rewrite length_map; reflexivity).
  assert (GB : gz_bytes dl = bs).
  { unfold gz_bytes, dl. rewrite map_map. erewrite map_ext; [apply map_id|]. intros b. cbn beta.
    apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range. }
  destruct (MODEL fs0 dl HFS DLB) as (s & GF & WARM & HM).
  set (c := mkGClA (rt_live RT Σ) []).
  pose proof (af_sp0_range RT AF Σ m HART) as SP0R.
  pose proof (live_nodup RT AF Σ m HART HPOS) as ND.
  pose proof (af_sp0_win RT AF Σ m HART) as SP0W.
  assert (SHU : shad USTACK_TOP < 0x7fff7f800000) by (vm_compute; reflexivity).
  assert (ENV : env_A gaddr genvA clA_live clA_frames RT Σ c s m [] sp tp lo).
  { unfold env_A, genvA.
    repeat match goal with |- _ /\ _ => split end.
    all: first [ exact HSTK | exact HMI | exact GF | exact WARM | exact ND | exact Etp | apply List.NoDup_nil
               | apply Forall_nil | (intros x Hx; exact Hx) | (intros x []) | (cbn; lia) | ul
               | (apply Forall_forall; intros [p n] Hin; pose proof (af_live_range RT AF Σ m p n HART Hin) as (_ & R2 & _);
                  split; [unfold chunk_iv; cbn; lia| apply Forall_nil])
               | (apply Forall_forall; intros [p n] Hin; exact (HPOS p n Hin))
               | (apply Forall_forall; intros [p n] Hin; pose proof (af_live_range RT AF Σ m p n HART Hin) as (_ & _ & R3);
                  unfold img_out, chunk_iv; cbn; lia)
               | exact (LIB_A_of m HLIB) ]. }
  assert (CL : gclientA c s sp d (zlen dl) /\ d + zlen dl <= lo
               /\ Forall (fun '(B, n) => 0 < n -> acc bsegs m B n /\ rng_class RT Σ B n) [(d, zlen dl)]).
  { rewrite ZL. destruct HIN as [(p & n & Hin & H1 & H2)|(-> & ->)].
    - pose proof (af_live_range RT AF Σ m p n HART Hin) as (_ & R2 & _).
      pose proof (af_acc_live RT AF Σ m p n HART Hin) as (_ & ACC).
      split; [right; right; left; exists p, n; split; [exact Hin| lia]|]. split; [lia|].
      constructor; [| constructor]. intros _. split; [exact (acc_sub bsegs m p n d _ ACC H1 H2)|].
      left. exists p, n. split; [exact Hin| lia].
    - cbn [length Z.of_nat]. split.
      + right; left. unfold CLIENT_STATIC. eexists; eexists.
        split; [right; right; right; left; reflexivity| split; [ul| split; [ul| split; intros x Hx; lia]]].
      + split; [ul|]. constructor; [intros Hn; lia| constructor]. }
  destruct CL as (CLI & DLO & ACCS).
  apply cpsE_nil. intros T cf Hcf Hk.
  pose proof Hcf as HcfU. unfold ASTA, AST in HcfU. destruct HcfU as (_ & _ & (_ & EF1 & EF2) & _).
  assert (INC : 0 < zlen dl -> exists p n, In (p, n) (clA_live c) /\ p <= d /\ d + zlen dl <= p + n).
  { rewrite ZL. intros Hn. destruct HIN as [(p & n & Hin & H1 & H2)|(-> & _)];
      [exists p, n; split; [exact Hin| lia]| cbn in Hn; lia]. }
  (* fuzz_gz's premises, each by the first closer that fits *)
  pose proof (FUZZ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F (fcv fc) m c s lo
                Σ (PMfd fds0 fs0) cf dl d) as HI.
  repeat match type of HI with
         | ?A -> _ =>
             let H := fresh "HP" in
             assert (H : A) by first
               [ exact ENV | exact HSP16 | exact (fc_ok fc) | exact Era | exact Ea0 | (rewrite ZL; exact Ea1)
               | (rewrite GB; exact HB) | exact DLB | exact CLI | exact Hd | exact DLO | (rewrite ZL; exact Hlen)
               | exact ACCS | exact (PMfd_fdfs_only fds0 fs0) | exact (PMfd_mat_stable fds0 fs0) | exact HART | exact HLIVE
               | exact Hcf | exact INC | exact HERRNO | exact HSSP | (split; [exact HSTK| split; [ul| split; [ul| split; ul]]])
               | (unfold R_unwind_chain.fp_stop; lia)
               | (rewrite (rt_ceil_nil RT Σ HVS); ul)
               | (rewrite HFR; cbn; unfold FUZZ_FK_GZ, FRAMES_MAX; lia) | (unfold FUZZ_CR_GZ, FUZZ_COST in *; lia) | ul ];
             specialize (HI H); clear H
         end.
  destruct (HM (cfg_model cf) EF1 EF2) as (UNR & PRG & UNQ).
  apply (HI (conj UNR PRG) T cf eq_refl).
  intros c' (a & s' & mo1 & Hp & (EO1 & EO2) & (Σ' & HA' & FR' & CR' & SP' & VS' & LEN')).
  destruct (UNQ a s' mo1 Hp) as (-> & EM1 & EM2).
  apply Hk. exists Σ'.
  unfold ASTA, AST in HA'. destruct HA' as (MAC & (GP & RAF) & (ARTM' & _) & HZ').
  destruct GP as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc' & m' & Ems & Hfrm & HENV'
                  & HFRAME & _ & Hb0 & HER').
  rewrite Ems in RAF. cbn [ms_mem] in RAF.
  assert (KEEP : forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) ->
                   outside ERRNO_FP (bv_unsigned a) -> m' a = m a).
  { intros w Hw Hout. destruct HFRAME as (FK & _).
    pose proof (bv_unsigned_in_range 64 w) as R. unfold bv_modulus in R. cbn in R.
    assert (Hk' : keptA c (bv_unsigned sp) (bv_unsigned w)).
    { rewrite HFR in Hw. destruct Hw as [H|[H|[H|[(f & k & [] & _)|(f & k & [] & _)]]]].
      - left. lia.
      - right; left. exact H.
      - right; right; left. exact H. }
    destruct (FK (bv_unsigned w) ltac:(lia) Hk' Hout) as [E _]. rewrite wa_unsigned_idA in E. exact E. }
  assert (KST : forall a : word, client_static (bv_unsigned a) -> ~ drv_cell (bv_unsigned a) -> m' a = m a).
  { intros w Hw Hnd. apply KEEP; [right; left; exact Hw| exact (errno_out_nd _ Hnd)]. }
  split.
  - unfold ASTA, AST. split; [exact MAC|]. split.
    + exists m'. split.
      * exists u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F', (mkFc fc' Hfrm).
        rewrite Ems. cbn [fcv]. rewrite Hb0. unfold gzw. rewrite Z_to_bv_mod64. reflexivity.
      * split; [exact RAF|].
        split; [intros w Hw Hout; exact (KEEP w Hw (outside_app_r _ _ _ (outside_app_r _ _ _ Hout)))|].
        split; [exact (LIB_loc m m' HLIB (fun w Hw => KST w (lib_fp_static _ Hw) (proj2 (LIB_img _ Hw))))|].
        split; [exact (ERR_loc m m' HERR (fun w Hw => KST w (proj1 (IO_img _ Hw)) (proj1 (proj2 (IO_img _ Hw)))))|].
        split; [intros so Hso;
                exact (OUT_loc so m m' Hso (fun w Hw => KST w (proj1 (IO_img _ Hw)) (proj1 (proj2 (IO_img _ Hw)))))|].
        exact HER'.
    + split; [split; [exact ARTM'| split; [rewrite <- EO1; exact EM1| rewrite <- EO2; exact EM2]]| exact HZ'].
  - pose proof HENV' as (_ & _ & _ & INCL & _ & _).
    assert (BACK : incl (rt_live RT Σ') (rt_live RT Σ)) by (eapply List.NoDup_length_incl; [exact ND| exact LEN'| exact INCL]).
    split; [intros p n Hin; exact (INCL _ Hin)|]. split; [exact LEN'|].
    split; [intros p n Hin; exact (HPOS p n (BACK _ Hin))|]. split; [rewrite FR'; exact HFR|].
    split; [exact SP'|]. split; [exact VS'| unfold FUZZ_CR_GZ, FUZZ_COST in *; lia].
Qed.

End BrG.
