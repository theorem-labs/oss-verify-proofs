(*                           (                       ;                   ; an AU_A13 piece done early, closure of the C-MAIN M4
   relabel ASec): the AU twin                                 = RELABEL (             ,                 relabel rule) of the placed
   ASan r2 text D17b/DUA/Tr2/AsanW/F_apoison.v 5e327fc9 (replay 0): 3 path rewrites, 20 AddrA. -> AddrAU. names, 0 REVIEW lines.
   The walk is over runtime code byte-equal AU vs ASan (PoisonShadow). The .got cells, written sec_got_lo-relative, CHECKED ON AU
   by the symbol each holds (           on the AU ELF;                      AddrAU.sec_got_lo is the .got start): +0x50 .. +0x78 =
   the six runtime-layout pointers (as F_ammap), +0x80 = &REAL(memset) (__interception::real_memset). Nothing else changed. ASan
   provenance follows. *)
(*                               r2 retarget (ASan pin         ) of 11-15 D17b/AsanW/F_apoison.v (                                                                        md5                                 ), by hand. Hand rows: the .got run of six runtime-layout pointers (sec_got_lo + 0x50) and the .got slot of &REAL(memset) (sec_got_lo + 0x80, found by content); REAL(memcpy)/REAL(memset) cells (.data initial values, checked); PoisonShadow + 0 / + 0x34 (RELOC-UB in                   ); the shadow bound shad AIMG_HI (11-15 wrote shad of its image top) and KHIGH; runtime cells keep 11-15 values (r2 start-up values: to confirm,           ): shadow offset KLOW, kHighMemEnd 2^47 - 1, can_poison_memory 1, common_flags + 0x78 = 2^64 - 1. The decimals 2147450879 / 2147450880 are KLOW - 1 / KLOW (outside the image), kept. *)
(* reloc14 858f8df43e36dfca51ed566117ff44e2 *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (dslasan) *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg AProto ABase F_memset.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_F_apoison () := KReplay.lz_vm "##SzI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00!sH<4list00C99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees3Lib5Frame3ivlC=!smZ4D17b4DUAU3Tr25AsanW9F_apoison7CANSEC1<!s5%_cells!u%f5munch!sogwmonoC<!utn4AImg5asegs!x',5Lists7ListDef6Forall!xL?prod!sF/!zF4Z00C56Stdlib6ZArith6BinInt1Z2le!uIp5ABase7AIMG_HIC!u';3fst!tb<3addC!v-::!v-%_ind!xBf=disjoint_fromK!t|15Logic4True01K!|kA!sFC2K!x,A1!tJ83and01I!sA72or00I4!v`&9micromega:ZM!s1';!vu%!v8$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK!uu=3nat!sEC1!u2N!sR76VarMap1t03!sD@2!sD@1I!sD?!v~75Tauto8GFormula08I!vMC7!sQ'0C!su;5eKind!~l=uni!t\?4kind!vD8!t|34K!t|L!su77EnvRing5PExpr!w@8!sI2!z5E3Op203!#;uF!}F>!v?$!sF=!#<=&2!vAF6!sJF3!x8<8B!sJ&!sH6!{E-CZ!sT$Checker_sound!#3472eq!#333!un-bool!#@=-!sF8!#3s9eq!zP8!tt-=!tt0C!|9<4fi!u5/!#:J5!tQ93and!#@Qa4Step8rw!#?A$!tR@2I!#9R_Cells4cell00K!spk1C!#Ec?7Z_to_bv!t>l4C!spe8!w1$_at!sr`3Mem5wr_a!#>q<6of_n!t5b!u%%:!u%%size!uwmwf!uwd8byte!vid!td%;!td%!sx$!suf7cell_wf!#Ct;6length!#Cw<powI!#>A?0!t&25Peano2l!yoe3mrd!skd2w!#7k+!#F-$4List9nth_errorI4ELinuxProcessSemantics?!s<2<MemImageType7Segmen!#NyhB!#5O&_transpor!|\=2ltC!#7'7notC!u@J>Riscv!sE+5wview!#>CD1".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section CANSEC1. Context {rc : runConstT}.
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition poison_cells (m : amem) : Prop :=
     rw_cells asegs m (addr! (AddrAU.sec_got_lo + 0x50))
       [C8 (Z_to_bv 64 AddrAU.d__ZN11__sanitizer21common_flags_dont_useE); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE);
        C8 (Z_to_bv 64 AddrAU.d___asan_shadow_memory_dynamic_address);
        C8 (Z_to_bv 64 AddrAU.d__ZN6__asan10kMidMemBegE); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan10kMidMemEndE); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan11kHighMemEndE)]
  /\ rw_cells asegs m (addr! (AddrAU.sec_got_lo + 0x80)) [C8 (Z_to_bv 64 AddrAU.d__ZN14__interception11real_memsetE)]
  /\ rw_cells asegs m AddrAU.d__ZN14__interception11real_memcpyE [C8 (Z_to_bv 64 AddrAU.f_memcpy); C8 (Z_to_bv 64 AddrAU.f_memset)]
  /\ rw_cells asegs m AddrAU.d___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64 (addr! LibA.Shadow.KLOW))]
  /\ rw_cells asegs m AddrAU.d__ZN6__asan11kHighMemEndE [C8 (Z_to_bv 64 (addr! (2^47 - 1))); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]
  /\ rw_cells asegs m AddrAU.d__ZN6__asanL17can_poison_memoryE [C1 (Z_to_bv 8 1)]
  /\ rw_cells asegs m (addr! (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x78)) [C8 (Z_to_bv 64 18446744073709551615)].

Lemma poison_cells_frame : forall m m' W,
  poison_cells m -> munch W m m' -> wmono asegs m m' ->
  Forall (fun iv => AIMG_HI <= fst iv) W -> poison_cells m'.
Proof.
  ltac2:(KReplay.run1z (kr_t_F_apoison ()) [] "#%$Tp%1p%2p%3p%4p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1O1S14O1S15!s2%6O1S17O1g002;Q10Q11Q!sG%8O1S19O1S1:pB1!t7$;Q1;g002]S1<g003=S1=!sa$4DS1>f2!s2$60S1?f1f3f2O3g0079S1@g008BS1Af4f3!s<$9ZS1Bg00:;S1Cg00:[S1DQ1DO2S1EQ1Eg00;9S1Fg00;US1Gg00=0S1HQ!sL$f0O3O2i202ivpB0120S1If3O3!sE%Q!s^$=MS1Jf1f0O2Q1GO2S1Kg00=jQ1EQ1IQ1<Q1EO1S1Lg00>MS1Mf0!u'%i211W!s}$1g00?^S1NQ1Mg00@:S1O!s\$f2f1O3e!sq$C!tC'LQ1FQ1GQ!tt+1O3O2Q1B!t@%f1O3S1PQ1Mf2f7f6O3!s|&ZS1QQ1E!v:%f8f7O3!w8%!s+/i221lpB1122f0!t@;g00A:S1R!tN&2f1O4!tR%!tE&:f9!wE$AZS1Sg00B5S1T!sk$Jf;f:O2f5O2Q1Ff4f;O2O2Q1Mf3!s@$3p-!tE+!s%%Qg00BOS1Ug00C;g00CgS1V!tT%DPS1W!s1%E9S1XQ1Xg00EXS1Y!zD$2Q!sP$Q!sK$Q1XQ!s>$2!s6'YO2O!y>%F7O2Q1OQ1UO1O3!w{$U!y}$FcS1Z!t0%GAS1[!uf$O2f1Q!s=$Q!s8%4O2f3g00G_S1\Q1DO1O4O4g00H=S1]!s7$g00H[S1^g00I?S1_!s;'IjS1`g00JIS1aQ1ag00JiS1bg00KIS1cQ!sQ&Q1`Q!sG$Q!sB%mS1d!tf%LXS1e!s1%M;S1f!te$!wT$!s1%2Q!}J$2O3S1gg00M^S1h!sC%g00NES1i!sK+1S1jO2S1k!u4$NjS1lO7g00OJS1mQ1aO1Q1^!ta7Q!tx9Q!ts$Q1kQ!tA'Q1i!t^&S1nO4Q1lO7Q!t&&g00Ol!t+Vg!t+$!st'g00PP!sU7f6O6O7O8O8g00Q4!sI,bO2S1og00QVf0f2g00RHg00RbS1pg00SBS1qO2g00SbS1rQ!s;$T<f0f!zy$qO3dg00Th!vo%UGS1s!}J$4S1ti234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!~u$6i274__x2!s4$7i284__x3!s4$8i294__x4!s4$9i2:4__p!s^%:!|R4!}/$0f1O2f3!}/'!s/$!}K'!s>$!{,$6O2!~t2126!s+$7!s+$8!s+$9!s+$:f0Q1Ff5f<O2Q1Gf6f;f<f:f3O7i2;7__arith!uP$;f0O4Q1MQ1QQ1EQ!#3B'5f4O!#4?$!~\$ei2<2IH!u=$<i2=2H!us%=i2>2H!uU%>!#62$i2?2hi!s2$?i2@2lo!s2$@!#71$i2A1pi2B1zn200112A00012112B12Bi2C1x!sU$Cf7!t}%D2HA!s8$Di2E1n!s1$Ei2F1!s<%F!vi'KQ1Mf7!#7?$!vA-E!s+$Fg00UeS1ug00V@S1vQ1Af7g00WKS1wQ!#;y3!s%'i!s>@i!}R+xO1S1y!#<O&z!s/%!s$'S1{!s73|!#6=$WiS1}g00Y3S1~g00Z=S20Q17Q!tb0!t;+i!s8-i!sG1!sJ+j!t91!t?&2!s;6O2O1S22!xg$}Q1~Q!tI9!tF>!s;+!up$S23!t36!t?44!t?X!s+'23O1S25O1S26!t8=S27!t;%8!t;C2!uH:iQ25!s|59O1S2:!s:-!t3$;!t3@!u,%9!sq0!s]$<!s]B!t7/S2=!s[%>Q1OQ1}O1O3S2?O3S2@O3S2AO3S2BO3S2CO3S2DO4S2EQ1uQ!{P&!ta61iQ!zV42F!uAC!wZ2!s%/!{\32G!s71!u7%H!u7/IO4!ts<!t5'!sm3S2J!yXI!xL5i!s/1xO1S2K!t$/L!u$2!s$,!u2$M!tG=i!tG:iQ!s{CN!v//OO3S2P!v4127!w[F!s%Ai!s%O!}|BS2Q!sGA!uO'R!uO/S!uJ2=!uJ7i!s%~!u+F!s$@S2T!uO'U!u24s!s?%V!s?&2V!uq/WO3S2XO3S2Y!{U;!tv+!s57!#5?@Z!tB%g00Zc!t]$8!s~$3!t{'[!tY/\O4!~p<!tF-!#8|6S2]!wyi!vf$!s$E!u3$^!u3/_O4O2!s$'S2`Q1uQ2EQ2`O2f!uM'9Q1|Q2D!w-/:Q2FQ!#3p0:Q2JQ!|u1:Q27Q!zd1:Q2=Q!wz1:Q2ZQ!vd-:Q2]Q!tg1!sS,;!tG'S2a!s<0!tJ3;!tJ5;!tJ5;!tJ2;!tJ3S2b!sT/!v#-2aQ2bO2O2f0!sE&=!v35>!tg5>!tg5>!tg5>!tg2>!tg3!sQ,?!t2'S2c!s<0!t53?!t55?!t52?!t51S2d!sR/!xu4?!uh/2cQ2d!s^%!v1+A!uv5B!tg5B!tg5B!tg2B!tg1!sO,C!su'S2e!s<0!sx3C!sx2C!sx/S2f!sP/!u_4C!xI5C!uQ/2eQ2f!wa'!ut+E!ua5F!tg5F!tg2F!tg/!sM,G!s`'S2g!s<0!sc0G!sc,S2h!sN/!uJ4G!uJ5G!wu5G!u:/2gQ2h!u]'!u_-I!uL5J!tg2J!tg,!sK,K!sK'S2i!s9,!sN%S2j!sO/!u54K!u55K!u55K!wI5K!t{/2iQ2j!uH,!uJ-M!u72N!tg,kQ1S!s<+!tg4N!#4Q+l!s<0!}\'m!s<0!z|'n!s<0!xY'o!s<0!vK'pQ2kO2S2qO2S2rO2S2sO2S2tO2Q1Sg00[mS2u!tm0g00]9S2!u&+g00^@S2wg00^`S2xQ2DO1O1S2yO4!sj%_nS2z!s=$g00a:S2{!sb-bDS2!t#$1S2}!sX'cSS2~Q22O1Q2zQ2CO1Q1NQ1SQ2~Q24!s<&B!s<08!s<&A!s<0;!s<&@!s<0<!s<&?!s<0>!s<%!#:q&1S30!sD$NO4!s$,!wv$FQ1sQ1|O2S31!vt$FQ1J!v>$wg00d^S32Q19Q2}O2S33O1O2g00e>!#=j&3O1O1!s3$6O1O2S34O2S35g00e[S36g00f:S37f0Q33O2Q1rQ1:g00fRS38Q1AfPg00gWS39!tD+f!#=%%O3g00h[S3:!tN%f1O3!#Su&i2G1ipB112GS3;O2Q1<g00i9S3<O1Q1<Q1=O1Q1;!s%$D!s7$}O1Q1vf5f3f1f0O4S3=Q1?f5!#d9$S3>Q1@f7f5f4O3S3?!#U8$4Q2wQ2xf!#E~$3S3@!|+$uf9f6!#W]$S3AQ2v!s6%!sS&4!w7%BO4S3CQ2vf:f7f6!sC&!#j&$3!z:%j8f9f8f7!ss%f3f2!tj$:S3Ef0n20010!s#$12!s-%0pB!s+9i2H2cspB012!#Y-$Fi2I2m'!s2$Ii2J1m!s1$J!#Y,&K4seg!sW%KS3FQ1<Q!vYA3=Q3>Q3?Q3@Q3C!#gZ4!#XU,H!#XU$!s+$I!s+$J!s+$1!s+$KS3G!t=Q!zS&sf5O2S3H!zc+f5Q3BO2Q!z1%I!se$!sQ'0O2S3Jg00kNS3Kf0Q3DO2!zy$kjS3L!zF+lCS3Mf;f8Q!z@$f7f!z:&Q1mQ19O1S3NO3O1!uU-GS3OO2S3P!t9&6O2f:!x6;Qf1n201!x6K!x0/!x&%!w}/!wu'R!wuRH!wuaSf0Q1AfOfQfP!#67$fGfMfLf!}g%y!#jR&!#jP&Q!#iu%Q!#il%!#f7A!#i,%m@S3T!s7$|O2Q!s1&!#JV&2KO1S3U!|J%VO2O3Q1h!sK3!s%B!#J3$!#KA,!sv%!s$ES3WO2S3XO!#hw&oQ1!#f%$3!#f>$!#f5$!#68+3VO2Q3WO2f0!#c~$!#6S,yO2S3Y!sD$eS3ZO3O:i2L2H!sP%Li2M1H!s1$MS3[Q1SQ35Q3;!|?T3AQ3CQ2u!#4&$f5O4Q3E!zJ$0!zJq\!zJRA!zJa]!v$T2zf4O1Q2{!#7J&|f4O1O4S3^Q2{!#7B&|f5O1O4Q3Q!#6wP!vCI_!vCR^!vCa`!yEU!#6T/2wQ!#>3%!vJ%2O1!#6e'aQ36Q!#=f$!sI'5!#>7$b!#=u&Q38!#6P-!#=i/Q!#=d%|f6O1!#=h-!u2$GS3cO2S3d!t\,6!t\$b!tP-e!tP56!t,$!tM-<f9!tM&8!tM:7!tM9fO2!xr'!#7[$1!xrkg!xrRd!xrah!xrUaQ3cQ3eQ!#:Sxi!uvRa!uvaj!#:S$QfSfR!#:S%IfOfNfL!#:S%!#6z$S3kpB212=!s+$>!#7'$!#6~$Q3\Q3]Q3_Q3`Q3gQ!vq]f!yizl!vqRc!vqamQ!vK=!#Jo+!#Jd'3Y!}g&n!#Bx%3JQ3Kf0Q2y!}c$!#Bd&Q3MQ1AfPQ!#Iz&!#Ba'!#BY6oO2Q!#;_%nQ3oQ3FQ!#D~U3HQ3P!#3k-3D!#3f'p!t}3wQ2xf!#dG$!u-2!#3n-!u+@q!#3]{r!xrRP!xras!w1UIQ3OQ3p!#3]&!#<Iqt!uvRI!uvau!#3]$PfRfQ!#3]%HfNfM!#Z%%!#3]+v!#3W6!zj$3rQ!ve]q!#@0yw!veRO!veaxQ!v?7!#3K+2lQ2t!s/$u!#\&/Q2!#\:,wQ2xQ2I!#Hq$!#Z?$Q2z!s8$Q!#Z5&2FQ2|!s9$S3z!sI&~Q2HO1Q!#X`+!#XV+2FO2S3{!~x+!t6&!#?O$3zO2S3|!#?q,}!#?q+|!#?e,!#4}-!sg$!#?g33z!#?c6~O2!y:'RQ!#N50!uv$fC!#N5%2FQ3!#N5f!#MX%2F!#N0/4O1S40O2S41!#M~%!#LiI2FQ40!#Li8!u$$O2S4!sD%eS43O3O:!xl/S4!#96$}Q3~!#<j53iQ!#=k0!v1%E!#=k%!v1%!s|%S45!#:F:!t#7lQ3mQ!sY=!#:y,!y/'4!xo&46!#8z13!#:y?2F!#8s>47O2Q!uz%46Q47!#35/3tQ!#4&0!ut%D!#4&%!ut18!un7!ss/wQ3xQ!sM7!}8-mQ2s!}80!#gj%2!#f6,!}8%P!}8$49!}8,P!}8/J!}8$PO1S4:!}8,M!#c=%OO!#c=-N!}N0!}P0JO2S4;!}P-J!}P,4:O2S4<!}P,4=!}P+4<!}P;J!}P74:!}P64>!}P>JQ2Pf?!}P'JQ49!}PnJ!}P05O1S4?!#XM'!}MKJQ4?!}M:JQ49O2S4@!}M'A!}M5B!zQ$=Q4>!}MH!v-$A!}M'!v-$!s|%S4C!|r;!}M=!sY<!zi,!y++4@!xl&D!}M249!}M@J!}M@EO2Q!uz&DQ4E!}MB!ut$@!}M'!ut0F!un7!}M5F!ub?2nQ2r!}M0!#q~%2!#pG,!}M%S!}M%G!}M,S!}M/7!}M$SO1S4H!}M,R!#;_:7O2S4I!}5-7!}5-HO2S4J!}5-K!}5,J!}5;!#Uo74H!}57L!}5>7Q2Sf;!}5'7Q4G!}5n7O2Q!#;LS7!#;L<7Q4GO2S4M!|}'N!|}5O!z%$KQ4L!|}H!uv$=!|}'!uv$!s|%S4P!|J;!|}=!sY<!|}-!xt'4M!x\&Q!|}3G!|}@7!|}@RO2Q!uz&QQ4R!|}B!ut$<!|}'!ut0S!un7!|}5S!ub?2oQ2q!|}0!#{j%2!#z0,!|}%Y!|}%T!|},Y!|}/=!|}$YO1S4U!|},U!#;L%X!#;L/VO1S4V!s?$W!s?+4V!#;`/!}S0=O2S4W!}S-=!}S-UO2S4X!}S-Y!}S,X!}S;=!}S8U!}S7Z!}S>=Q2Yf7!}S'=Q4T!}Sn=!#;b-3UO1S4[!#;bS=Q4[!}c:=Q4TO2S4\!}c']!}c5^!wa$YQ4Z!}cH!v-$9!}c'!v-$!s|%S4_!}0;!}c=!sY<!}c-!y+'4\!xl&`!}c3T!}c@=!}c@aO2Q!uz&`Q4a!}cB!ut$8!}c'!ut0b!un7!}c5b!ub?2pQ!$,Z$!}c+!$-$%2!$+W,!}c%\!}c%c!}c,\!}c/Z!}c$\O1S4d!}c,[!#;b:ZO2S4e!}5-Z!}5-dO2S4f!}5-g!}5,f!}5;Z!}58d!}57h!}5>ZQ2\f3!}5'ZQ4c!}5nZ!#Eq/!$aT%!}2PZ!s`,!}78ZQ4cO2S4i!}7'j!}75!x_$4gQ4h!}7H!v0$5!}7'!v0$!s|%S4l!|\;!}7=!sY<!}7-!y-'4i!xn&m!}73c!}7@Z!}7@nO2Q!uz&mQ4n!}7B!ut$4!}7'!ut0o!un7!}75o!ub?!}-+!$7x$!}-,]!}-'_!}-%p!}-,_!}-/]!}-$_O1S4q!}-,^!}-;]O2S4r!}--]!}--qO2S4s!}--t!}-,s!}-;]!}-8q!}-7u!}->]Q2_f2!}-']Q4p!}-n]!#EjV]!#Ej<]Q4pO2S4v!|t'w!|t5x!yx$tQ4u!|tH!uv$4!|t'!uv$!s|%S4y!|A;!|t=!sY<!|t-!xt'4v!x\&z!|t3p!|t@]!|t@{O2Q!uz&zQ4{!|tB!ut$3!|t'!ut0|!un7!|t5|!ub;!s$/i2N2P7pB012Ni2O2P6!s2$O!$i2$n21!#n$+1!#gI'12Mi2P2P5!s2$P!sREQ2P!$m5$Q!sRER2P!$mo$R!sRES2P!$k\$S!sRET2P!#hw$T!sR=Q1>f6O1ei2U1D!vQ$Ui2V2H!${c$Vi2W2WM!s2$Wi2X2MU!s2$Xi2Y2PC!s2$Y!s+$!t7%!#jB%o").
Qed.

(* [comment removed for export] *)
Definition poison_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (addr size v lo : Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 64, bv_unsigned sp); (shad addr, shad addr + shlen size)]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp)
    /\ rw_cells asegs m' (shad addr) [CB (Z.to_nat (shlen size)) (repeat (Z_to_bv 8 v) (Z.to_nat (shlen size)))].

End CANSEC1.
(*     size gate (          ): poison_tail is cut into its three phases, so a proof can run them as three sentences
   per goal; poison_tail itself is their composition, unchanged in effect. *)
Local Ltac poison_tail_steps := do 3 step; do 8 step; step.
Local Ltac poison_tail_call DST RSH :=
  eapply evtF_mono;
  [ eapply memset_spec;
    [ rewrite !unsigned_lit by (unfold shlen in *; rewrite ?Z.shiftr_div_pow2 in * by lia; Z.div_mod_to_equations; lia); exact DST
    | assumption
    | rewrite !unsigned_lit by (unfold shlen in *; rewrite ?Z.shiftr_div_pow2 in * by lia; Z.div_mod_to_equations; lia); exact RSH ]
  | ].
Local Ltac poison_tail_post sp v MU WM FR ST :=
  let ms' := fresh "ms'" in let PO := fresh "PO" in let MU2 := fresh "MU2" in let WM2 := fresh "WM2" in
  let MI2 := fresh "MI2" in let DST2 := fresh "DST2" in let FR' := fresh "FR'" in let ST' := fresh "ST'" in
  intros ms' PO; unfold memset_post in PO; unfold poison_post; destruct_exs PO;
  destruct PO as (-> & MU2 & WM2 & MI2 & DST2);
  rewrite !unsigned_lit in MU2, DST2 by (unfold shlen in *; rewrite ?Z.shiftr_div_pow2 in * by lia; Z.div_mod_to_equations; lia);
  rewrite ?unsigned_lit in DST2 by lia; rewrite ?(Z.mod_small v 256) in DST2 by lia; change (0 mod 256) with 0 in DST2;
  do 16 eexists; split; [reflexivity|];
  split; [eapply munch_trans; [exact MU|]; eapply munch_weaken; [| exact MU2]; let xq := fresh in let Hxq := fresh in intros xq Hxq; cbn in Hxq |- *; tauto |];
  split; [eapply wmono_trans; [exact WM| exact WM2] |]; split; [exact MI2|];
  split; [| exact DST2];
  pose proof (rw_cells_transport asegs _ _ _ _ _ FR MU2 WM2 ltac:(cbn [disjoint_from cells_size csize]; lia)) as FR';
  pose proof (stk_transport_disjoint asegs _ _ _ _ _ ST MU2 WM2 ltac:(cbn [disjoint_from]; lia)) as ST';
  eapply stk_release in FR'; [| exact ST' | lia]; cbn [cells_size csize Nat.add] in FR';
  match type of FR' with stk _ _ _ ?hi => replace hi with (bv_unsigned sp) in FR' by lia end; exact FR'.
Local Ltac poison_tail sp v MU WM DST RSH FR ST :=
  poison_tail_steps; poison_tail_call DST RSH; poison_tail_post sp v MU WM FR ST.

(* [comment removed for export] *)
Section CANSEC2. Context {rc : runConstT}.
Lemma poison_core : forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) fc (m m1 : amem) (addr size v lo : Z) (junk fj : list byte),
  stk asegs m1 lo (bv_unsigned sp + -64) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  mem_inv asegs m1 ->
  poison_cells m1 ->
  rw_cells asegs m1 (bv_unsigned sp + -64) [CB 8 fj; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  munch [(bv_unsigned sp - 64, bv_unsigned sp); (shad addr, shad addr + shlen size)]%Z m m1 -> wmono asegs m m1 ->
  addr mod 8 = 0 -> size mod 8 = 0 -> 0 < size -> ablk addr (addr + size) -> addr + size <= 2^47 ->     (* [comment removed for export] *)
  0 <= v < 256 -> (v = 0 -> shlen size < 18446744073709551615) ->
  rw_cells asegs m1 (shad addr) [CB (Z.to_nat (shlen size)) junk] ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (shad addr) (shlen size) ->
  evtF asegs RNG (poison_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc addr size v lo m)
    (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 addr) (Z_to_bv 64 size) (Z_to_bv 64 v) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrAU.f__ZN6__asan12PoisonShadowEmmh + 0x34))) fc None m1 (seg_rom asegs)).
Proof.
  intros until fj. intros ST CEIL LO MI PC FR MU WM AL SL SZ HI HE V V0 DST RIMG RSTK RSH.
  atop_facts. destruct PC as (GOT & GOTMS & REAL & SHB & LAY & CANP & THR).
  unfold ablk, AIMG_HI, KLS in HI.                     (* [comment removed for export] *)
  assert (SHR : addr! (shad AddrAU.img_hi) <= shad addr /\ shad addr + shlen size <= addr! LibA.Shadow.KHIGH /\ 0 < shlen size).
  { unfold shad, shlen, ASHOFF. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations. lia. }
  zstep. step. if_cases K1; zify_cond K1.               (* [comment removed for export] *)
  { exfalso. apply K1. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2^3) with 8. exact AL. }
  do 3 step.                                           (* [comment removed for export] *)
  do 4 zstep.                                          (* [comment removed for export] *)
  match goal with |- context [Z.land ?x 2147450879] => let v := eval vm_compute in (Z.land x 2147450879) in change (Z.land x 2147450879) with v end.
  step. if_cases K2; zify_cond K2.                     (* [comment removed for export] *)
  2: do 6 step.                                        (* [comment removed for export] *)
  2: zstep; step; if_cases K3; zify_cond K3; [| exfalso; lia].   (* [comment removed for export] *)
  2: do 3 step; do 2 zstep.                            (* [comment removed for export] *)
  2: step; if_cases K4; zify_cond K4; [exfalso; lia|].           (* [comment removed for export] *)
  2: step; if_cases K5; zify_cond K5; [| exfalso; lia].          (* [comment removed for export] *)
  2: step; do 2 zstep.                                 (* [comment removed for export] *)
  2: step; if_cases K6; zify_cond K6; [exfalso; lia|].
  2: step; if_cases K7; zify_cond K7; [| exfalso; lia].          (* [comment removed for export] *)
  (* [comment removed for export] *)
  all: zstep; step; if_cases K8; zify_cond K8;
       [ exfalso; apply K8; change 7 with (Z.ones 3); rewrite Z.land_ones by lia; change (2^3) with 8; exact SL |].
  all: do 2 zstep.                                     (* [comment removed for export] *)
  all: step; if_cases K9; zify_cond K9.                (* [comment removed for export] *)
  all: try (exfalso; lia).
  (* [comment removed for export] *)
  2: do 6 step; zstep.                                 (* [comment removed for export] *)
  2: step; if_cases K10; zify_cond K10; [| exfalso; lia].
  2: do 3 step; do 2 zstep.                            (* [comment removed for export] *)
  2: step; if_cases K11; zify_cond K11; [exfalso; lia|].
  2: step; if_cases K12; zify_cond K12; [exfalso; lia|].
  (* [comment removed for export] *)
  all: do 3 step.                                      (* [comment removed for export] *)
  all: step; if_lit.                                   (* [comment removed for export] *)
  all: do 5 zstep.                                     (* [comment removed for export] *)
  all: replace ((Z.shiftr (addr + size + -8) 3 + 1) mod 18446744073709551616 - Z.shiftr addr 3) with (shlen size)
      by (unfold shlen; rewrite !Z.shiftr_div_pow2 by lia; change (2^3) with 8; Z.div_mod_to_equations; lia).
  all: change (2147450880 + Z.shiftr addr 3) with (shad addr).
  (* [comment removed for export] *)
  all: step; if_cases KV; zify_cond KV;
      [| do 2 step; lstep; step; if_cases KT; zify_cond KT;
         [| exfalso; rewrite ?Z.mod_small in KT by (unfold shlen; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia); lia]].
  (* [comment removed for export] *)
  (*     size gate (          ): `all: poison_tail sp v MU WM DST RSH FR ST.` ran as ONE sentence over the FOUR open
     goals (2 x the K9 split, then the KV split; 6.75 s u at load 220); here poison_tail's three phases run as three
     sentences on each goal. *)
  - poison_tail_steps. poison_tail_call DST RSH. poison_tail_post sp v MU WM FR ST.
  - poison_tail_steps. poison_tail_call DST RSH. poison_tail_post sp v MU WM FR ST.
  - poison_tail_steps. poison_tail_call DST RSH. poison_tail_post sp v MU WM FR ST.
  - poison_tail_steps. poison_tail_call DST RSH. poison_tail_post sp v MU WM FR ST.
Qed.

Lemma poison_shadow_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (addr size v lo : Z) (junk : list byte),
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  mem_inv asegs m ->
  poison_cells m ->
  a0 = Z_to_bv 64 addr -> a1 = Z_to_bv 64 size -> a2 = Z_to_bv 64 v ->
  addr mod 8 = 0 -> size mod 8 = 0 -> 0 < size -> ablk addr (addr + size) -> addr + size <= 2^47 ->     (* [comment removed for export] *)
  0 <= v < 256 -> (v = 0 -> shlen size < 18446744073709551615) ->
  rw_cells asegs m (shad addr) [CB (Z.to_nat (shlen size)) junk] ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (shad addr) (shlen size) ->
  evtF asegs RNG (poison_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc addr size v lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrAU.f__ZN6__asan12PoisonShadowEmmh) fc None m (seg_rom asegs)).
Proof.
  intros until junk. intros ST CEIL LO MI PC -> -> -> AL SL SZ HI HE V V0 DST RIMG RSTK RSH.
  atop_facts. pose proof PC as PC'. destruct PC' as (GOT & GOTMS & REAL & SHB & LAY & CANP & THR).
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp); (shad addr, shad addr + shlen size)]%Z m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  pose proof HI as HI'. unfold ablk, AIMG_HI, KLS in HI'.
  assert (SHR : addr! (shad AddrAU.img_hi) <= shad addr /\ shad addr + shlen size <= addr! LibA.Shadow.KHIGH /\ 0 < shlen size).
  { unfold shad, shlen, ASHOFF. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations. lia. }
  word_range sp SPR.
  carve_frame 64%nat ST.
  do 8 step.                                           (* [comment removed for export] *)
  (* [comment removed for export] *)
  step. if_cases KV; zify_cond KV.
  2: step; lstep; step; step; if_lit.                  (* [comment removed for export] *)
  all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
         eapply (poison_core RNG ra sp gp tp t0 t1 t2 s0 s1 _ _ _ a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m mm addr size v lo junk) end.
  all: try eassumption; try lia.
  all: eapply poison_cells_frame; [exact PC | exact MU | exact WM | ].
  all: apply Forall_cons; [cbn; unfold AIMG_HI; lia|]; apply Forall_cons; [cbn; unfold AIMG_HI; lia | apply Forall_nil].
Qed.
End CANSEC2.
