(*                          (api r2         , ASan pin          =                            , lps         ;                 ,
             's row A_V1_HEAD,    ): D17b/DUA/Tr2/Seg/A_V1_HEAD_proof.v, the proof of V_snap_stmtA of D17b/DUA/Tr2/Seg/A_V_stmts.v
   (             ,         ): the      (sub 0, or the clamped fetch at pc >= frame_end) entered at A_V_SNAP = target_run+0x970.
   Part 1, the walk target_run+0x970 .. +0xa70, is D17b/DUA/Tr2/Pf/A_V1_HEAD_walk (port of 11-15         D17b/DUA/Sp/A_tr_V4A.v).
   This file is Part 2: the port of 11-15         D17b/DUA/Sp/A_fr_V2A.v (           base relabel/e7, same line numbers)
   l.981-997 and l.1007-1638 (XAobj, the      lines' facts, slot_postP, T_note_snapA, snap_iterA, snap_loopA, V_snapA) to the
   r2 statement (entry A_V_SNAP, d = the     's D-state: no fetch, no head walk). r2 changes: see Part 2's banner below.
   Section Hypotheses: exactly the 11-15 A_fr_V2A.v Section's (l.258-315); the closed lemma keeps the ones its proof uses.
   Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import String.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2 SysStepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit FrameA FrameOccA Callee6a CalleeSnp6a CalleeFw6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Printf_model Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame ASpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import ASpPure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DriverD DslMonad DslPrimD DslRunD DslRunDFacts DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require Import A_SegBase A_V_stmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require Import A_Vchk_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpPres A_minvA ASpKit ASpKitF ASpClose A_okitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_nsiteS ASpMach A_zallocA A_hsiteA ShadowKitA RelroLawsA A_spvnA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require Import A_V1_HEAD_walk.   (* Part 1: the walk *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import AFpkTacA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_A_V1_HEAD_proof () := KReplay.lz_vm "##lEI99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees3Lib8RunConst9r!s/&T00I;!srT4D17b3DUA3Tr28ArmStmtA5actxA00I47Corelib7Numbers7BinNums1Z!t=ptrsA!sw]2DU3Tr26PSpInv6svregs00I45stdpp9bitvector;definitions2bv00K!uW=N02!sD=8positive!sKI3!vg,4Init9Datatypes6option00C<!vka3Seg9A_SegBase7sprivXA!s|c2Sp7ASpKitF<!sy&_open!uF25Logic2ex!y'pscr!zB0!vY24list00!|OZ5Cells4cell!t24!uE%3and!sA:2eq!tg>3nat00C!tf_:cells_sizeK!t5@2!sEA1C!wUk7aframeA!swc6A!}[$7sprestA!tnl4afkA!w:Z4Step8rw_!w<$C:!ta]5DAImg5psegsC56Stdlib6ZArith6BinInt1Z3addC!#7Qm_s1!#4v=Z!#4QH1K!|vA2K!|ve1C!#78?7Z_to_bv!v:c7ShadowA3SHB!uLB!|-m3S_A!vAf2!#7Xm:!}i%_lo!|um:aflo!|6&!{%ofr!uodPf:A_Vchk_lib>!~+'_takeV!}B<6of_natC!y=+5Lists7ListDef6firstn!sE;3map!u}nt_j0!suq8!sul6at_j16!}Rk9s!s-$_of!tpnx_112!svq20!svr8!svq36!svq44!svq5!wVr6!wVr6!wVr7!wVm7A_V_OFF!top24!ugm7at_f256!#@w<sub!t<l:at_repeat!#9pl;at_step_max!s{l8at_terse!x#nt_cfg!vipcfg_len!trppay!trppay!trp7at_seed!w_q03!}Xp42!#7%n!|B$!#L@U6Common3Dsl8DslBytes9fnv_prime!swobasis!xQpj5!#:dm!sw%52!#D1:5skipn!#F;zskipVI4!#6^%9micromega:ZM!s1';!#6s$!tC$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#Zv<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op2!#Sq>!uq$1!vX<8B!uJ&C!y%@CZ!sT$Checker_soundK!#]^:1!wO=bool!#dR-!sF81!tZA=!tZ0C!z?<4fi!ts/!#Wm51C!u978eq_ind_r!uW83a!yA%!ur8x01!#Stg_okitA<s!#St$openK".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Local Notation wz z := (Z_to_bv 64 z).

(* ==================================================================== *)
(** * Part 2. The proof (the port of the 11-15 A_fr_V2A.v V_snapA, snap_iterA, snap_loopA) *)
(* ==================================================================== *)
Module PL := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
Open Scope dmd_scope.

(** the     's real-frame words (11-15 A_fr_V2A.v:193 vframe_wordsA at the r2 layout: ArmStmtA.aflo_cells word 57 = 456 the
    shadow base, 66 = 528 the FNV prime, 67 = 536 the FNV basis; S's three cells at S_A F = s1 + 568) *)
Lemma vframe_wordsA : forall `{rc : runConstT} F SPE T sv m, sprivXA F SPE T sv m ->
  rw_cells psegs m (ac_s1 F + 456) [C8 (Z_to_bv 64 SHB)]
  /\ rw_cells psegs m (ac_s1 F + 528) [C8 (Z_to_bv 64 1099511628211)]
  /\ rw_cells psegs m (ac_s1 F + 536) [C8 (Z_to_bv 64 1469598103934665603)]
  /\ exists hv sn sw : word, rw_cells psegs m (S_A F) [C8 hv; C8 sn; C4 sw].
Proof.
  ltac2:(KReplay.run1z (kr_t_A_V1_HEAD_proof ()) [] "#%#Fp%1p%2p%3p'2g0000g001<g002MS10g002kg004<g005KS11g005nS12g006LS13Q!s%1g0071S14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;g007VQ11Q12Q16O1O1O1pB1!tS%88f5f4f3f2f1f0O6g009Nf6!s;07g00:fS!t~$;@S1=Q1=Q1<Q1;!s%$!s/?g00<QS1>g00=1S1?O1Q1>Q1?O1g00>5S1@g00>PS1Ag00>jS1Bg00?IS1Cf0!sJ$@QS1DQ!s%~!s%~!s%~!s%Fg00A0S1E!x_%!s$~!s$4S1F!s;7GO1S1HO1!s$kS1IO3S1JQ!y[$AOS1Kf;f9!zy/f7O9!sE%B`S1Lf;f:f8!s=$5g00CoS1Mf;f7O2!s$%i203fsvpB0120O2i212h2!s4$1O2i222sw!s4$!sQ$32sn!s4$3O2i242h!s^%4O2i251X!s3$5O2!{t$!|@N!|-'!s-,@Q!uZ$Q1Kf<f:!uU08!uU$Q1Lf<!uq$0f8O5Q1Mf<f8!uK'!uD'!u>'!u8'!u2'!u+'!u#%!vL%E=S1Ng00FBS1Of3g00GJS1Pg00GgS1Qf7!}R$I6S1R!#4B-ITS1S!s7'S!s%$!#4Q%T!s,%U!x+/VO2g00J9S1WQ1?g00JYS1Xg00K]S1YQ1:g00LCS1ZO2!t=$MOS1[!v2$O3S1\O4!uq$NQ1Of3Q1PQ!tf%Q!ta-!tV'7O1S1]O1S1^!tM,_O2Q!tH$Q1XQ!t>$!sa$!u,%!u9/3!s;1!s%h9O1S1`O1S1aO1S1bO1S1cO!{M:d!s=9e!s=7O2O1Q!vE-f!vEHSQ1]!t%/g!v:E!sb/!v=;S!sG7!s5A!s}2!sG/!sM5S!s+-!wl5!s2%!z?&h!uQ'i!vT8!s$~!wX3jO4!~`@!wp$6g00MoS1kf:O1!wQ+f2!s3/1!s3'g00O<f0!t51lO3S1mO3S1nO4!~R;!s$%f0!#4Mi>f<!#4M/:!#4M'>f=f;!s8$5Q1Mf>f:!#4MR!tng?f=f6!tn-;!tn+?!u2$0f;!tn%?f;!tnQ!|r,7!|r&;O1Q1VO2Q!#4X0!sE0_O2Q!}X1!sE0!}<$!yEH:Q1kf>O1Q!x[I!vb_Af?f8!vb-=!vb+Af@f>!s8$!vb$Af=!vbK!t]^Bf@f9f5!t]+>!t]+B!ty$0f>!t]%Bf>!t]I!wS,;!wS&?!x99!sE0!x95!sE0!x9M>Q1kfB!x9d!vQ>DfBf;f7!vQ+@!vQ+DfCfA!s8$!vQ$Df@!vQC!tLUEfCf<!yX$!tL%A!tL+E!th$0fA!tL%EfA!tLA!w1,?!w1&C!wo9!sE0!wo5!sE0!woMBQ1kfF!wo[!v@>GfEf>f:f6!v@&C!v@+GfFfD!s8$!v@$GfC!v@;!t;LHfFf?!x}&1f0fD!t;+H!tW$0fD!t;%HfD!t;9!vg,C!vg&G!wM9!sE0!wM5!sE0!wMMFQ1kfJ!wMR!v/>JfHfAf=f9f5!v/$F!v/+JfIfG!s8$!v/$JfF!v/3!t&CKfIfB!xJ+0fG!t&+!tF%0fG!t&%KfG!t&1!vE,G!vE&K!w'9!sE0!w'5!sE0!w'MJQ1kfN!w'L!uq6MfKfDf@!~Y&0fI!uq+MfLfJ!s8$!uq$MfI!sq'!sG$AQ1BQ1C!#@|$IO!#7E$KfNfLfE!wo-J!sv+N!t:$1fJ!sv%NfJ!st-!uD$K!u{&O!va9!sE0!va5!sE0!vaMNQ1kfR!vaL!um'3!um1QfOfH!vg-M!um+QfPfN!s8$!um$QfM!um-KfRfPfI!vP-N!s_+R!s{$5fN!s_%RfN!vL1O!uf&S!vL9!sE0!vL5!sE0!vLMRQ1kfV!vLLKfTfRfKfGfC!#4|%P!uV+U!sB$8fQ!uV%UfQ!uV+LfVfUfSf9fR!sC%VfR!uq/S!u3&W!uq9!sE0!uq5!sE0!uqMVQ1kfZ!uqLLfXfWfUf;fT!u:%YfUO2g00P@fZfXfQfM!xg+Vf5O:!t5,QfZO1g00QVg00RjS1ofZO1fXfQO3O4g00T9S1pf\fW!u@&[!sU$UVS1qQ1Cg00V6S1rQ1?Q1Fg00VUS1sQ10!s7$0!#PI'f0O2O1i261z!u5$6S1tQ1WQ10g00W1S1ufYO1!s8+X@S1v!s80YOS1w!s8,!t[$of[O!#UB4!#O_'5O1S1xO1O1S1y!s,%z!#NM$S1{O2!soA!#QU1!#PP%|O1S1}O1S1~!#OC+S!#8E$!st&g00Z_S21!s|&!s~0SQ1TO1S22!s]%3O1S!#LE$!sb%!tU&!s36!uc<!tU05!uKC}!sN%6O1S27O1S28!sX:aO1S29!suC!#Zh'S2:!sRC!ut%|!t},O1S2;!s\:9O1S2<!sC'g00\1S2=!#68$!s8&]AS2>!s80^QS2?!s80_aS2@!s80a1S2A!s80bAS2B!s80cQS2C!s80daS2D!s80f1S2E!s8,!xQ1!#W%7!#WP-!s/'26!v,/O1S2!#db5!s?%G!vF-!vI'g00gAS2HO2S2IQ!vk<3Q27!sk%J!sH:8O1S2K!x0?23!tW'L!sM:zO1S2M!sC:`O1S2N!y9Ih!uo1O!xt-hRS2P!wN0ibS2Q!#3-/k3S2R!~r:!s%t!#_d8!s$RS2S!t~$!#^|:!s%@!#3Q&TO1S2UO1S2V!t>B2S2W!wN,2I!tJ$!~k$X!w1-kPS2Y!#6m,2RQ!tu6!tlA3Q2U!t[B!t]$Z!t2[3Q!udG[!}Z4!t#+b!sR/S2\!uu+ldS2]!yn0n9S2^!s80oKS2_!s8/10[S2`!s801oS2a!s803?S2b!s804SS2c!s805dS2d!#;2-!#;$:!s/'!#3>$S2!zN6S2f!x\,!}+7!vl+6!sU%g!sb/h!}j,!v\5a!t61i!t6A!t9/xO!tt4j!t8?!#j4/S2k!uHDy!sU/l!{>,174S2m!#7_7!se/!v|1!#mG+!s$3S2n!sn&!|-W!{$%T!t';!s$-2S2o!u#4!#9E4!xm$S2pO1S2q!sg/S2r!se'Z!sn7!tX%qO1S2s!s\/t!tC9!sK1u!v{+8DS2v!zv8!ug/p!th/O1S2w!x=,2IQ!#8@+!y`=!zc1x!sW+!wL0!#p@$2S2y!su>!#lx%S2z!y;-9TS2{!s4+:eS2|!s4+<6S2}!}d0=GS2~!ul/!t2&[Q10O1O3!s$~!s$U4S30O!#=c$2S31g01>XS32!#I5$Q30O3S33Q1DQ1EO1g01?6S34!#It$Q!uM$30Q1Ff0O6O6!#Jc%WQ31Q!#Ix%!s^%Q3!t9$Q1pf]fX!w>$Qf\O1Q1qQ1C!sR'GQ!#JG+!z#+u!#Ld$!s3%v!s3/w!s3/!x8$!sx$!#I?2\O1Q!#H^/Q!#HY$\O1O1Q!#H<0\!wz/\!t+6!#Gx3!s;$8!s;79!s;7:!s;7;!s;7!#Fk'Q2=!#S-$!s3%>!s3/?!s3/@!s3/A!s3/B!s3/C!s3/D!s3/E!s3/!#E63!td$HO2S35!u%:J!s;7K!s;7L!s;7M!s;7N!s;7!~o,2P!u&/Q!y$-!#@b-35Q!#@Z+Q2Y!sM/!#?R'!#>T&!#>3&Q2]!sN/^!s3/_!s3/`!s3/a!s3/b!s3/c!s3/d!s3/!#<~0!uX$!#<U+!#<41!sD$!#;a+!#;@1!sD$!#:|'Q2m!v</!#:8'!#90&!#8R4!#8-'!#7j&Q2!}%/!#7?-35!#7?4!tM$!#6{,y!sD5!#6T'Q!#6O&Q!#6J&Q2}!t:/~!~=/!sd%!#6@~!#6@_6!#6@+7Q!#6;%GQ36O3S38!#5[+4!#5T$!#5Q$36Q1Gf1!#66,XQ37!#6628!#66&^fY!vf$Qf]O!#661H!#668[!v],v!s3/w!s3/!w`$!sx$!#662]O!#668]!#665]!wp/]!t+6!#663!s;$8!s;79!s;7:!s;7;!s;7!#66/T!ye,>!s3/?!s3/@!s3/A!s3/B!s3/C!s3/D!s3/E!s3/!#663!td$HO2S39!u%:J!s;7K!s;7L!s;7M!s;7N!s;7!#66/!u&-Q!y$-!#66/9!#661!sM-!#66?!sN-^!s3/_!s3/`!s3/a!s3/b!s3/c!s3/d!s3/!#660!uX$!#66;!sD$!#66;!sD$!#66/!v<-!#66Z!tx-!#66-9!#664!tM$!#66;!sD$!#66A!t:-~!~=/!sd%!#66~!#66_:!#66+;!#66&HQ3:O3S3<!#66-^fY!#5Q&3:Q1Hf2!#66,YQ3;!#662<!#66$0Q1[g01@SS3=O1Q1>Q3=O1g01A?Q10f!tH$>g01A]S3?!vC$g01B;S3@g01B_S3A!s;'CJS3Bg01CiS3CQ3Cg01DIS3Dg01DiS3E!#Iq$ETS3F!s1%F7!tM$4O2S3Gg01FZS3H!s9$VO2O3S3Ig01G=S3JQ3IO4g01GdS3KO7g01HDQ!tH&Q3DO2S3Lg01Hff0f2g01IXg01J2S3Mg01JRS3!~K$AQ!s6$K2f0f2O2Q3NO3dg01K^!t^%L=f1!w<%Oi274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1pB012:!u9$A!z]%f!uD%S3PQ3PO3pB112:f0Q1Qf_O1O1i2;7__arith!sq$;!s`+Q1Qf^O!#pO&!s5,q!$KHC!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%;IO1!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$dS3QO1S3R!#>E$SeQ3Sg01L[S3T!#;c+_O1Q3RO2!s8$NQ1Of\f0Q1\!$++%6!$S}'_!#<4%S3Uf0!#AJ'[Q3U!$,o%0Q1[Q!#A5-Q3>Q!#@|%Q3@!#?P+BQ3C!s%$DQ3EQ10Q3F!s+$GQ!#@G%_!u$%VQ3JQ3VO4Q3KO7Q3LQ3O!#?1$!#>}$!#>t$!#>l8_O2S3WQ3W!#>l0aO1O1!#>a5`O!$/k&!s5,!#>a~!#>a~!#>aD3QO1!s$~!s$VS3XO1S3Y!xg%ZeQ3ZQ!zd/aO1Q3Y!zd/^f0Q1!$['02{!$WT13[!{++4!so-!y3%\!{+-]Q3\Q3[!{+qg!uC%]!{+$]!{+XgO2S3^Q3^!{+1cO!{+9bO!$7R&!s5,!{+=3X!wN7!}2&`eQ3`!wI0cO1Q3_!wI/`!wI6|!wI3a!wI+5!so-!uP%b!wI-_Q3bQ3aO4g01M9S3c!t3'!s\&dO!$:d7!sE0!$:d&S3d!sH:!$:g&S3e!$:jDcQ1kfgO!$:j>S3fO2S3!uD$hO2f4Q3cQ3dQ3hf2!s1$eQ3gf0g01MTS3iQ1;Q3ffWQ!s1%!tA5bQ1kffO1!vv+!#r=$mO3!tP3fS!sk-!sb$aQ1kfe!sb/X!s3/TO1Q1l!#Rp$!sq%fOg01Mnfdfbf[fWfSfOfKfGf`f?O:O4!s$,i2<4W536!z1$<i2=1H!s1$=i2>4W5!{&&>!s:'?4W45!sS%?!s:%!s_%!sL-?i2@3FL0!s3$@i2A3_H!#O^$Ai2B3_H0!s3$Bf1f0O2n200100001012!s/$0!sF%=i2C3AF!s3%C!sSED2_H!s2$D!sR'1!sR<E4fsv!s4%E!sT%i2F1xn201!sY,12F!sY-G3h2!s3%G!tZ+!sS<H3sw!s3%H!sSEI3sn!s3%I!sSEJ3h!u/&J!sSEK2X!s2%K!sR=i2L1e!wq$Li2M3SPR!sX$Mi2N1m!s1$Ni2O2!$t&%Oi2P1T!s1$Pi2Q3SPE!s3$Qi2R1F!s1$Ri2S2rc!s2$So").
Qed.

(** the slot's word in the serializer's argument (11-15 A_fr_V2A.v:182) *)
Lemma pws_nthA : forall c i kd p n, nth_error (mv_h c) (Z.to_nat i) = Some (kd, p, n) -> 0 <= i -> nthN (Z.to_N i) (pws c) 0 = p.
Proof.
  intros c i kd p n NTH Hi. rewrite nthN_nth, A_hsiteA.Z_nat_NA by lia. unfold pws.
  apply nth_error_nth. rewrite (map_nth_error _ _ _ NTH). reflexivity.
Qed.

(** the      lines: lengths, bytes and format checks, closed (11-15 A_fr_V2A.v:1032-1082) *)
Lemma snap_line_lenA : forall (i : N) kd (nN : N) h (trb : bool),
  1 <= zlength (DslBytes.s "snap slot=" ++ udecN i ++ DslBytes.s " kind=" ++ sdecZ kd
                ++ DslBytes.s " ser=" ++ udecN nN ++ DslBytes.s "/" ++ hex16 h
                ++ (if trb then DslBytes.s " trunc" else []) ++ [10]) <= 239.
Proof.
  intros. pose proof (udecZ_lenU0 (Z.of_N i)); pose proof (sdecZ_lenV kd); pose proof (udecZ_lenU0 (Z.of_N nN));
  pose proof (hex16_lenV h). unfold udecN.
  destruct trb; unfold zlength; cbn [app DslBytes.s Datatypes.length String.length Ascii.N_of_ascii Nat.add];
    repeat (rewrite length_app; cbn [app DslBytes.s Datatypes.length String.length Ascii.N_of_ascii Nat.add]); lia.
Qed.
Lemma snap_line_bytesA : forall (i : N) kd (nN : N) h (trb : bool),
  Forall (fun c => 0 <= c < 256) (DslBytes.s "snap slot=" ++ udecN i ++ DslBytes.s " kind=" ++ sdecZ kd
                ++ DslBytes.s " ser=" ++ udecN nN ++ DslBytes.s "/" ++ hex16 h
                ++ (if trb then DslBytes.s " trunc" else []) ++ [10]).
Proof.
  intros. destruct trb;
  repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_sdecZ| apply bytes_ok_udecN
               | apply bytes_ok_hex16| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil].
Qed.
Lemma snap_noser_lenA : forall (i : N) kd,
  1 <= zlength (DslBytes.s "snap slot=" ++ udecN i ++ DslBytes.s " kind=" ++ sdecZ kd ++ DslBytes.s " ser=-" ++ [10]) <= 239.
Proof.
  intros. pose proof (udecZ_lenU0 (Z.of_N i)); pose proof (sdecZ_lenV kd). unfold udecN.
  unfold zlength; cbn [app DslBytes.s Datatypes.length String.length Ascii.N_of_ascii Nat.add];
    repeat (rewrite length_app; cbn [app DslBytes.s Datatypes.length String.length Ascii.N_of_ascii Nat.add]); lia.
Qed.
Lemma snap_dg_lenA : forall dg st ok err skip last (live : N),
  1 <= zlength (DslBytes.s "snap digest=" ++ hex16 dg ++ DslBytes.s " steps=" ++ udecZ st
                ++ DslBytes.s " ok=" ++ udecZ ok ++ DslBytes.s " err=" ++ udecZ err
                ++ DslBytes.s " skip=" ++ udecZ skip ++ DslBytes.s " last=" ++ sdecZ last
                ++ DslBytes.s " live=" ++ udecN live ++ [10]) <= 239.
Proof.
  intros. pose proof (hex16_lenV dg); pose proof (udecZ_lenU0 st); pose proof (udecZ_lenU0 ok); pose proof (udecZ_lenU0 err);
  pose proof (udecZ_lenU0 skip); pose proof (sdecZ_lenV last); pose proof (udecZ_lenU0 (Z.of_N live)). unfold udecN.
  unfold zlength; cbn [app DslBytes.s Datatypes.length String.length Ascii.N_of_ascii Nat.add];
    repeat (rewrite length_app; cbn [app DslBytes.s Datatypes.length String.length Ascii.N_of_ascii Nat.add]); lia.
Qed.
Lemma fpc_snapV : forall a b c e sx,
  PL.fp_calls (Datatypes.length OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_snap_slot)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_snap_slot
    [PL.PA_i a; PL.PA_i b; PL.PA_lu c; PL.PA_lu e; PL.PA_s sx] = [].
Proof. intros. vm_compute. reflexivity. Qed.
Lemma fpc_snap_noserV : forall a b,
  PL.fp_calls (Datatypes.length OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_snap_slot_noser)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_snap_slot_noser [PL.PA_i a; PL.PA_i b] = [].
Proof. intros. vm_compute. reflexivity. Qed.
Lemma fpc_snap_dgV : forall a b c e f g h,
  PL.fp_calls (Datatypes.length OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_snap_digest)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_snap_digest
    [PL.PA_lu a; PL.PA_lu b; PL.PA_lu c; PL.PA_lu e; PL.PA_lu f; PL.PA_i g; PL.PA_u h] = [].
Proof. intros. vm_compute. reflexivity. Qed.

Section FrVsnapA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation TGT := (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation MINV := (MemInvA librep hp AI glob_shzA).
  #[local] Abbreviation PRES F SPE := (presFA AI F (winFA F SPE)).
  (** the 11-15 A_fr_V2A.v Section's hypotheses (l.258-315), word for word over the r2 names *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis GS_SHO : forall L RNG st LB m, AHEAPa L RNG st LB m -> u8ro psegs m (shadow_of AddrA.d_stdout) [Z_to_bv 8 0].
  Hypothesis FREL : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.fake_release_a AHEAPa.
  Hypothesis RTMS : forall L RNG st LB m, AHEAPa L RNG st LB m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.rt_real_memset m.
  Hypothesis HSM0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 0.
  Hypothesis HSM : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 3.
  Hypothesis VSN : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeSnp6a.vsnprintf_run6a.
  Hypothesis FWR : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeFw6a.fwrite_run6a psa_so set_so_psa.
  Hypothesis FFLAG : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.FrameFlagA.fake_flag_a AI.
  Hypothesis SER_DEF : ser_stmtA librep hp AI glob_shzA DslZlib.K_DEF (ASpMach.ser_def_streamfA zser_def).
  Hypothesis SER_INF : ser_stmtA librep hp AI glob_shzA DslZlib.K_INF (ASpMach.ser_inf_streamfA zser_inf).
  Hypothesis SER_RAW : ser_stmtA librep hp AI glob_shzA DslZlib.K_RAW ASpMach.ser_bytes_streamfA.
  Hypothesis SER_ZBUF : ser_stmtA librep hp AI glob_shzA DslZlib.K_ZBUF ASpMach.ser_bytes_streamfA.
  Hypothesis SER_NONE : ser_none_stmtA librep hp AI glob_shzA.
  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
      (h_kind e = DslZlib.K_DEF <-> exists z ds, h_p e = Some (DslZlib.ZO_def z ds))
      /\ (h_kind e = DslZlib.K_INF <-> exists z st, h_p e = Some (DslZlib.ZO_inf z st))
      /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
      /\ (h_kind e = DslZlib.K_RAW <-> exists bs, h_p e = Some (DslZlib.ZO_raw bs))
      /\ (h_kind e = DslZlib.K_ZBUF <-> exists bs, h_p e = Some (DslZlib.ZO_zbuf bs)).
  Hypothesis LR_NOWIN13 : forall m d ps LA LBL i z ds, librep m d ps LA LBL ->
      h_p (nthN i (d_h d) h_empty) = Some (DslZlib.ZO_def z ds) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslZlibD.dslp_win13 ds = false.

  Local Notation sp_vnoteV := (A_spvnA.sp_vnoteA librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_DSLC ACI_ERRNO ACI_GOTSTD
                                 ACI_STDC ACI_AUXV ACI_FILE ACI_BUF GS_SHO FREL RTMS HSM0 HSM VSN FWR FFLAG).
  Local Notation closeFSV := (closeFS librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF).

  (** the serializer's model step (11-15 A_fr_V2A.v:320) *)
  Lemma z_serD_evalA : forall kind (o : DslZlib.zobj) (n : Z) (d : DS) st, ser_refusesA o = false ->
    exists stream,
      dtD_serialize TGT kind (Some o) n d st = Monad.mret (Some stream, d) st
      /\ ((exists bs, o = DslZlib.ZO_raw bs /\ ASpMach.ser_bytes_streamfA d o n = Some stream)
          \/ (exists bs, o = DslZlib.ZO_zbuf bs /\ ASpMach.ser_bytes_streamfA d o n = Some stream)
          \/ (exists z ds, o = DslZlib.ZO_def z ds /\ ASpMach.ser_def_streamfA zser_def d o n = Some stream)
          \/ (exists z ist, o = DslZlib.ZO_inf z ist /\ ASpMach.ser_inf_streamfA zser_inf d o n = Some stream)).
  Proof.
    intros kind o n d st RFS.
    destruct o as [bs|bs|z ds|z ist].
    - exists bs. split; [reflexivity|]. left. exists bs. split; reflexivity.
    - exists bs. split; [reflexivity|]. right; left. exists bs. split; reflexivity.
    - cbn [ser_refusesA] in RFS.
      exists (zser_def (d_t d) n z ds). split.
      + unfold zlib_targetDA, zlib_targetD. cbn [dtD_serialize]. cbv beta iota delta [z_serD]. rewrite RFS. reflexivity.
      + right; right; left. exists z, ds. split; reflexivity.
    - exists (zser_inf (d_t d) n z ist). split; [reflexivity|]. right; right; right. exists z, ist. split; reflexivity.
  Qed.

  (** the D-state invariant as the     's extra fact (11-15 A_fr_V2A.v:981 XAobj) *)
  Definition XAobj (d : DS) (m : mem) : Prop := dinv d.
  Lemma XAobj_step : forall F SPE RNG (d d' : DS) st (m m' : mem), XAobj d m -> PRES F SPE m m' -> MINV F RNG d' st m' ->
    d_live d' = d_live d -> d_arena d' = d_arena d -> d_h d' = d_h d -> d_blocks d' = d_blocks d -> d_alloc_n d' = d_alloc_n d ->
    XAobj d' m'.
  Proof.
    intros F SPE RNG d d' st m m' DI PR (c' & MC') EL EA EH EB EN. unfold XAobj in *.
    pose proof (proj1 (MemInvAc_iff librep hp AI glob_shzA F RNG d' st m' c') MC') as (LA' & LBL' & errv' & MO').
    pose proof MO' as (_ & _ & WF' & _).
    destruct DI as [W L A H0 HB HID].
    constructor; [exact WF'| rewrite EL, EA; exact L| rewrite EA; exact A| rewrite EH; exact H0| rewrite EH; exact HB
                 | rewrite EB, EN; exact HID].
  Qed.
  Lemma XAobj_noteA : forall F SPE RNG (d0 d : DS) l st (m m' : mem), XAobj d0 m -> PRES F SPE m m' ->
    MINV F RNG (A_nsiteS.vnote_dA false l d) st m' ->
    d_live d = d_live d0 -> d_arena d = d_arena d0 -> d_h d = d_h d0 -> d_blocks d = d_blocks d0 -> d_alloc_n d = d_alloc_n d0 ->
    XAobj (A_nsiteS.vnote_dA false l d) m'.
  Proof.
    intros F SPE RNG d0 d l st m m' XA PR MI E1 E2 E3 E4 E5.
    pose proof (vnote_keepsA l d) as KP. cbv zeta in KP. destruct KP as (K1 & K2 & K3 & K4 & K5 & _).
    eapply XAobj_step; [exact XA| exact PR| exact MI| ..]; congruence.
  Qed.

  (** the per-slot post: at [pc] (the loop step + 0xa64, or + 0xa1c before its j), the loop registers intact *)
  Definition slot_postP (pc : Z) (F : actxA) (SPE : Z) (RNG0 : footprint) (T : atrsA) (sv : svregs) (m0 : mem) (i ob : Z)
      (r : unit * DS) (st' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG0 RNG'
    /\ exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (vsregsA (ac_gp F) SPE (ac_s1 F) (ac_s1 F) (shadow_of (ac_fr F)) (ac_fr F + 160) (V_A F)
                       y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 (wz i) (wz AddrA.d___str__27) (wz AddrA.d___str__28)
                       (wz (V_A F + 192 + 24 * i)) y28 y29 y30 y31)
               FR' (wz pc) fc' None m' (seg_rom psegs)
      /\ frm0 fc' /\ MINV F RNG' (snd r) st' m' /\ sprivXA F SPE T sv m' /\ PRES F SPE m0 m' /\ XAobj (snd r) m'
      /\ d_out_bytes (snd r) <= ob + 239.

  (** a slot line's note (no stacked words, at the frame base), ra + 0xa64 or + 0xa1c (11-15 A_fr_V2A.v:1112) *)
  Lemma T_note_snapA : forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m0 m : mem)
      (T : atrsA) (sv : svregs) (c : vmc) (fmt line : list Z) (args : list PL.parg) (A ra i : Z)
      (x5 x6 x7 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okA F K SPE -> fpA F RNG -> MemInvAc librep hp AI glob_shzA F RNG d st m c -> sprivXA F SPE T sv m ->
    frm0 fc -> PRES F SPE m0 m -> XAobj d m -> (ra = A_TR_VSNX \/ ra = A_TR_VSNU) ->
    A_nsiteS.fmt_staticA A fmt = true -> A_nsiteS.args_staticA [x12; x13; x14; x15; x16; x17] args ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_lines.renders fmt args line ->
    PL.fp_calls (Datatypes.length fmt) fmt args = [] ->
    1 <= zlength line <= 239 -> Forall (fun ch => 0 <= ch < 256) line ->
    d_out_bytes d + 239 < 2^63 ->
    ImplA.implMDA RNG (DslPrimD.dsl_vnote psa_so set_so_psa Lz line d) st
      (slot_postP ra F SPE RNG T sv m0 i (d_out_bytes d))
      (MS (vsregsA (ac_gp F) SPE (ac_s1 F) (ac_s1 F) (shadow_of (ac_fr F)) (ac_fr F + 160) (V_A F)
                  (wz ra) x5 x6 x7 (wz (V_A F)) (wz A) x12 x13 x14 x15 x16 x17 (wz i) (wz AddrA.d___str__27) (wz AddrA.d___str__28)
                  (wz (V_A F + 192 + 24 * i)) x28 x29 x30 x31)
          FR (wz AddrA.f_dsl_vnote) fc None m (seg_rom psegs)).
  Proof.
    intros F K SPE RNG d st m0 m T sv c fmt line args A ra i x5 x6 x7 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 FR fc
      SP FP MC SPR FRM PR0 XA ER FMTS ARGS REN FPC LL BY OBR.
    destruct (note_s1_premsA F K SPE m SP) as (NS1 & NS2 & NS3 & NS4).
    unfold vsregsA.
    eapply ImplAKit.implMDA_mono.
    { eapply (sp_vnoteV F K SPE RNG d st m T sv c fmt line args A (ac_s1 F) []);
        [ exact SP | exact FP | exact MC | exact SPR | exact NS1 | exact NS2 | exact NS3 | exact NS4
        | exact FMTS | rewrite app_nil_r; exact ARGS | exact REN | exact FPC | exact LL | exact BY | exact OBR | exact FRM ]. }
    intros r st3 RNG3 ms3 (LE3 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6
                           & FR3 & fc3 & m3 & EMS & FRM3 & ED3 & MI3 & SPR3 & PR3).
    subst ms3.
    replace (ret_pc (Z_to_bv 64 ra)) with (Z_to_bv 64 ra)
      by (symmetry; apply ret_pc_even; clear - ER; destruct ER as [-> | ->]; unfold A_TR_VSNX, A_TR_VSNU; lia).
    split; [exact LE3|].
    exists (wz ra), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR3, fc3, m3.
    split; [reflexivity|]. split; [exact FRM3|]. split; [exact MI3|]. split; [exact SPR3|].
    split; [eapply presFA_trans; [exact PR0| exact PR3]|].
    rewrite ED3. split.
    - eapply XAobj_noteA; [exact XA| exact PR3| rewrite <- ED3; exact MI3| reflexivity ..].
    - rewrite vnote_out_bytesA. clear - LL. lia.
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** snap_iterA: one slot of the      loop from + 0x9d8 (11-15 A_fr_V2A.v:1155, + 0x9dc there): a dead slot steps; a
      live one stores S := (basis, 0, 0) (r2: the basis loaded from 536(s1)), calls dsl_serialize (ra + 0xa00), closes S.h
      and prints the ser= line, or the ser=- line when there is no payload *)
  (* ------------------------------------------------------------------ *)
  Lemma snap_iterA : forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m0 m : mem)
      (T : atrsA) (sv : svregs) (i : Z)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okA F K SPE -> fpA F RNG -> MINV F RNG d st m -> sprivXA F SPE T sv m -> frm0 fc ->
    PRES F SPE m0 m -> XAobj d m -> 0 <= i < 16 -> d_out_bytes d + 239 < 2^63 ->
    ImplA.implMDA RNG (DslRunD.snap_slotD psa_so set_so_psa TGT (Z.to_N i) d) st
      (slot_postP A_TR_VSNX F SPE RNG T sv m0 i (d_out_bytes d))
      (MS (vsregsA (ac_gp F) SPE (ac_s1 F) (ac_s1 F) (shadow_of (ac_fr F)) (ac_fr F + 160) (V_A F)
                  x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz i) (wz AddrA.d___str__27) (wz AddrA.d___str__28)
                  (wz (V_A F + 192 + 24 * i)) x28 x29 x30 x31)
          FR (wz A_TR_VSNI) fc None m (seg_rom psegs)).
  Proof.
    intros F K SPE RNG d st m0 m T sv i x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 FR fc
      SP FP MI SPR FRM PR0 XA IR OB.
    pose proof MI as MI0. pose proof XA as DI. unfold XAobj in DI.
    afrag_openA librep hp AI glob_shzA F SPE SP FP MI.
    assert (MC : MemInvAc librep hp AI glob_shzA F RNG d st m c)
      by (apply (proj2 (MemInvAc_iff librep hp AI glob_shzA F RNG d st m c)); exists LA, LBL, errv; exact MO).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HS & _).
    pose proof (vw_h_len _ WF) as DHL.
    pose proof ESP as ESP'. unfold A_TRF_SIZE in ESP'.
    pose proof TS as TS1. rewrite <- ES1 in TS1.
    destruct (frame_ctxA _ _ _ _ SP FP) as (S1L & S1H & RS1).
    destruct (vframe_wordsA F SPE T sv m SPR) as (_ & _ & W536 & hv0 & sn0 & sw0 & SS0).
    assert (WVF : forall a, winVSA F a -> winFA F SPE a).
    { intros a [Ha|Ha]; unfold winFA.
      - right. unfold winVA, V_A, A_V_OFF, A_V_SIZE in Ha.
        change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048. lia.
      - left. unfold S_A, A_S_OFF in Ha. clear - Ha TS1 ESP'. lia. }
    (* the model: the slot's entry *)
    unfold DslRunD.snap_slotD, DslPrimD.handle_at. apply implMDA_pure_bindV. cbv beta zeta.
    rewrite (fst_pairV (nthN (Z.to_N i) (d_h d) h_empty) d), (snd_pairV (nthN (Z.to_N i) (d_h d) h_empty) d).
    assert (IN : In (nthN (Z.to_N i) (d_h d) h_empty) (d_h d)).
    { rewrite nthN_nth, A_hsiteA.Z_nat_NA by (clear - IR; lia). apply nth_In. rewrite DHL. clear - IR. lia. }
    set (e := nthN (Z.to_N i) (d_h d) h_empty) in *.
    assert (Ee : nthN (Z.to_N i) (d_h d) h_empty = e) by reflexivity. clearbody e.
    apply A_zallocA.implMDA_prefix.
    pose proof (fun Q =>
      A_tr_VSNI RNG Q (ac_gp F) SPE (ac_s1 F) (shadow_of (ac_fr F)) (ac_fr F + 160) (V_A F) i c m FR fc hv0 sn0 sw0
        x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz AddrA.d___str__27) (wz AddrA.d___str__28) x28 x29 x30 x31
        VIM ltac:(clear - VF ALS AAB AB47; unfold V_A, A_V_OFF, VSIZE, ARM_STACK_A in *; lia) IR V WFC MEMI
        ltac:(left; clear - VF ALS ESP'; unfold VSIZE, ARM_STACK_A in *; lia) S1H W536 SS0 FP6 RS1 FP3) as WALKI.
    apply WALKI.
    - (* a dead slot: nothing *)
      intros p n NTH. apply ExecF.evtF_done.
      pose proof (A_hsiteA.hs_rel_nth_errorA hp _ _ _ _ _ _ HS NTH) as (EK & _).
      rewrite <- (A_hsiteA.Z_nat_NA i) in EK by (clear - IR; lia). rewrite <- nthN_nth in EK. rewrite Ee in EK.
      rewrite <- EK. cbn [Z.eqb]. cbv iota.
      apply A_zallocA.implMDA_retD. apply ExecF.evtF_done.
      split; [fprf|].
      exists x1, x5, x6, x7, (wz 0), x11, x12, x13, x14, x15, x16, x17, x28, x29, x30, x31, FR, fc, m.
      split; [reflexivity|]. split; [exact FRM|]. split; [exact MI0|]. split; [exact SPR|]. split; [exact PR0|].
      split; [exact XA| cbn [snd]; clear; lia].
    - (* a live slot: the serializer *)
      intros m3 kd p n NTH K0 MU3 WM3 MI3 V3 SC3.
      pose proof (proj1 (Forall_forall _ _) (wf_h c WFC) _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
      (* the close after S := (basis, 0, 0) *)
      assert (CL3 : MemInvAc librep hp AI glob_shzA F RNG d st m3 c /\ sprivXA F SPE T sv m3 /\ PRES F SPE m m3).
      { eapply (closeFSV F K SPE RNG d d st m m3 T sv c c LA LBL errv
                  [(ac_s1 F + 568, ac_s1 F + 588)] (ac_s1 F) (wz fnv_basis) (wz 0) (wz 0) SP MO SPR MU3 WM3 MI3);
          [ constructor; [right; right; cbn [fst snd]; unfold S_A, A_S_OFF; clear; lia| constructor]
          | clear - ALS ESP'; unfold ARM_STACK_A in *; lia
          | clear; lia
          | exact SC3 | exact V3 | exact REL | exact WF | reflexivity.. ]. }
      destruct CL3 as (MC3 & SPR3 & PR3).
      pose proof (proj1 (MemInvAc_iff librep hp AI glob_shzA F RNG d st m3 c) MC3) as (LA3 & LBL3 & errv3 & MO3).
      pose proof MO3 as (_ & _ & _ & _ & _ & HP3 & LR3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI3 & STK3 & _ & _ & SZ03 & SW3 & _).
      assert (S03 : S_cells0A m3 F) by (unfold S_cells0A; exact SC3).
      assert (PWS : nthN (Z.to_N i) (pws c) 0 = p) by (apply (pws_nthA c i kd p n NTH); clear - IR; lia).
      pose proof (A_hsiteA.hs_rel_nth_errorA hp _ _ _ _ _ _ HS NTH) as (EK & EPp & _ & EN).
      rewrite <- (A_hsiteA.Z_nat_NA i) in EK, EPp, EN by (clear - IR; lia). rewrite <- nthN_nth in EK, EPp, EN.
      rewrite Ee in EK, EPp, EN.
      pose proof (LR_KINDS m3 d (pws c) LA3 LBL3 e LR3 IN) as (KD & KI & _ & _ & KRW & KZB).
      assert (SSH3 : shz0 psegs m3 (S_A F) 20 /\ shw psegs m3 (S_A F) 20).
      { unfold stk_shz0 in SZ03. unfold stk_shw in SW3. split.
        - eapply ShadowKitA.shz0_sub with (P := ac_sp F - ARM_STACK_A) (len := ARM_STACK_A); [ | | | | | exact SZ03];
            unfold S_A, A_S_OFF; clear - ALS ALO AL S1L S1H ESP'; unfold ARM_STACK_A in *; lia.
        - eapply ShadowKitA.shw_sub with (P := ac_sp F - ARM_STACK_A) (len := ARM_STACK_A); [ | | | | | exact SW3];
            unfold S_A, A_S_OFF; clear - ALS ALO AL S1L S1H ESP'; unfold ARM_STACK_A in *; lia. }
      (* the model: a live slot, the serializer *)
      apply ExecF.evtF_done.
      rewrite <- EK. replace (kd =? 0) with false by (symmetry; apply Z.eqb_neq; exact K0). cbv iota.
      rewrite <- EN.
      assert (EE : e = {| h_kind := kd; h_p := h_p e; h_n := n |}) by (rewrite EK, EN; destruct e; reflexivity).
      destruct (h_p e) as [o|] eqn:EPo.
      + (* a payload *)
        assert (RFS : ser_refusesA o = false).
        { destruct o as [bs|bs|z ds|z ist]; cbn [ser_refusesA]; try reflexivity.
          apply (LR_NOWIN13 m3 d (pws c) LA3 LBL3 (Z.to_N i) z ds LR3). rewrite Ee. exact EPo. }
        destruct (z_serD_evalA kd o n d st RFS) as (stream & EVAL & SCASES).
        eapply (implMDA_bind_evalA RNG _ _ d (Some stream) d st); [exact EVAL|]. cbv iota beta zeta.
        change (dtD_limits TGT) with Lz.
        apply A_zallocA.implMDA_prefix.
        unfold vsregsA.
        eapply ExecF.evtF_cut.
        { destruct SCASES as [(bs & -> & SF)|[(bs & -> & SF)|[(z & ds & -> & SF)|(z & ist & -> & SF)]]].
          - assert (K1 : kd = DslZlib.K_RAW) by (rewrite EK; apply (proj2 KRW); exists bs; first [exact EPo| reflexivity]).
            eapply (SER_RAW F RNG d st c (Z.to_N i) (DslZlib.ZO_raw bs) n stream);
              [ exact AOK | exact FP | exact MC3 | exact DI | exact S03 | exact ESP
              | unfold S_A, A_S_OFF; clear - ESP' AAB; lia
              | unfold S_A, A_S_OFF; clear - ESP' TOP; lia | exact (proj1 SSH3) | exact (proj2 SSH3) | clear - IR; lia
              | rewrite Ee, EE; try rewrite EPo; rewrite K1; reflexivity | exact SF | reflexivity | reflexivity | reflexivity
              | left; reflexivity | rewrite K1; reflexivity | rewrite PWS; reflexivity | reflexivity
              | unfold S_A, A_S_OFF; reflexivity | exact FRM ].
          - assert (K2 : kd = DslZlib.K_ZBUF) by (rewrite EK; apply (proj2 KZB); exists bs; first [exact EPo| reflexivity]).
            eapply (SER_ZBUF F RNG d st c (Z.to_N i) (DslZlib.ZO_zbuf bs) n stream);
              [ exact AOK | exact FP | exact MC3 | exact DI | exact S03 | exact ESP
              | unfold S_A, A_S_OFF; clear - ESP' AAB; lia
              | unfold S_A, A_S_OFF; clear - ESP' TOP; lia | exact (proj1 SSH3) | exact (proj2 SSH3) | clear - IR; lia
              | rewrite Ee, EE; try rewrite EPo; rewrite K2; reflexivity | exact SF | reflexivity | reflexivity | reflexivity
              | left; reflexivity | rewrite K2; reflexivity | rewrite PWS; reflexivity | reflexivity
              | unfold S_A, A_S_OFF; reflexivity | exact FRM ].
          - assert (K3 : kd = DslZlib.K_DEF) by (rewrite EK; apply (proj2 KD); exists z, ds; first [exact EPo| reflexivity]).
            eapply (SER_DEF F RNG d st c (Z.to_N i) (DslZlib.ZO_def z ds) n stream);
              [ exact AOK | exact FP | exact MC3 | exact DI | exact S03 | exact ESP
              | unfold S_A, A_S_OFF; clear - ESP' AAB; lia
              | unfold S_A, A_S_OFF; clear - ESP' TOP; lia | exact (proj1 SSH3) | exact (proj2 SSH3) | clear - IR; lia
              | rewrite Ee, EE; try rewrite EPo; rewrite K3; reflexivity | exact SF | reflexivity | reflexivity | reflexivity
              | left; reflexivity | rewrite K3; reflexivity | rewrite PWS; reflexivity | reflexivity
              | unfold S_A, A_S_OFF; reflexivity | exact FRM ].
          - assert (K4 : kd = DslZlib.K_INF) by (rewrite EK; apply (proj2 KI); exists z, ist; first [exact EPo| reflexivity]).
            eapply (SER_INF F RNG d st c (Z.to_N i) (DslZlib.ZO_inf z ist) n stream);
              [ exact AOK | exact FP | exact MC3 | exact DI | exact S03 | exact ESP
              | unfold S_A, A_S_OFF; clear - ESP' AAB; lia
              | unfold S_A, A_S_OFF; clear - ESP' TOP; lia | exact (proj1 SSH3) | exact (proj2 SSH3) | clear - IR; lia
              | rewrite Ee, EE; try rewrite EPo; rewrite K4; reflexivity | exact SF | reflexivity | reflexivity | reflexivity
              | left; reflexivity | rewrite K4; reflexivity | rewrite PWS; reflexivity | reflexivity
              | unfold S_A, A_S_OFF; reflexivity | exact FRM ]. }
        intros ms9 (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR9 & fc9 & m9 & -> & FRM9 & MI9 & SC9
                    & PR39 & SHZ9 & SHW9 & SF9).
        replace (ret_pc (Z_to_bv 64 A_TR_VSNS)) with (Z_to_bv 64 A_TR_VSNS)
          by (symmetry; apply ret_pc_even; clear; unfold A_TR_VSNS; lia).
        unfold S_cellsNA in SC9. cbv zeta in SC9.
        assert (SPR9 : sprivXA F SPE T sv m9)
          by (eapply sprivXA_serK; [exact SP| exact SPR3| exact PR39| exact SF9| exact SC9]).
        assert (PR9 : PRES F SPE m m9) by (eapply presFA_trans; [exact PR3| eapply presFA_weaken; [exact PR39| exact WVF]]).
        destruct MI9 as (c9 & MC9).
        pose proof (proj1 (MemInvAc_iff librep hp AI glob_shzA F RNG d st m9 c9) MC9) as (LA9 & LBL9 & errv9 & MO9).
        pose proof MO9 as (V9 & REL9 & WF9 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI9 & STK9 & _).
        pose proof (minv_wfcA librep hp AI glob_shzA _ _ _ _ _ c9 LA9 LBL9 errv9 AOK MO9) as WFC9.
        pose proof REL9 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                            & HS9 & _).
        pose proof (wf_h_len c9 WFC9) as HL9.
        destruct (nth_error (mv_h c9) (Z.to_nat i)) as [[[k9 p9] n9]|] eqn:NTH9.
        2:{ exfalso. apply nth_error_None in NTH9. unfold NHANDLES in HL9. clear - NTH9 HL9 IR. lia. }
        pose proof (A_hsiteA.hs_rel_nth_errorA hp _ _ _ _ _ _ HS9 NTH9) as (EK9 & _).
        rewrite <- (A_hsiteA.Z_nat_NA i) in EK9 by (clear - IR; lia). rewrite <- nthN_nth in EK9. rewrite Ee in EK9.
        assert (Ek9 : k9 = kd) by (rewrite EK9, EK; reflexivity). rewrite Ek9 in NTH9. clear EK9 Ek9.
        destruct (vframe_wordsA F SPE T sv m9 SPR9) as (_ & W528c & _ & _).
        pose proof (ser_close_eqA stream) as (En & Eh & Etr). pose proof (ser_acc_lengthA stream) as [AL1 AL2].
        rewrite En, Eh, Etr.
        change (if zlength stream <=? 4194304 then 0 else 1) with (ser_trA stream) in SC9.
        pose proof (fnv64_rangeA (@firstn Z (Z.to_nat 4194304) stream)) as HR.
        set (acc := @firstn Z (Z.to_nat 4194304) stream) in *. clearbody acc.
        assert (TB : ser_trA stream = (if zlength stream <=? 4194304 then 0 else 1)) by reflexivity.
        set (bt := zlength stream <=? 4194304) in *. set (tr := ser_trA stream) in *. clearbody tr bt.
        assert (TR : tr = 0 \/ tr = 1) by (rewrite TB; destruct bt; lia).
        assert (NL : Z.of_N (lengthN acc) = zlength acc) by (rewrite lengthN_length; unfold zlength; lia).
        assert (ACR : 0 <= zlength acc) by (unfold zlength; lia).
        set (hh := obj_closeA (fnv64 acc) tr).
        assert (HHR : 0 <= hh < 2^64) by (unfold hh, obj_closeA; apply Z.mod_pos_bound; clear; lia).
        pose proof (fun Q =>
          A_tr_VSNA RNG Q (ac_gp F) SPE (ac_s1 F) (shadow_of (ac_fr F)) (ac_fr F + 160) (V_A F)
            i kd (fnv64 acc) (zlength acc) tr 0 c9 m9 FR9 fc9 (wz A_TR_VSNS) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
            VIM ltac:(clear - VF ALS AAB AB47; unfold V_A, A_V_OFF, VSIZE, ARM_STACK_A in *; lia) IR V9 WFC9
            (ex_intro _ p9 (ex_intro _ n9 NTH9)) HR ltac:(clear - AL1 ACR; lia) TR ltac:(clear; lia)
            W528c SC9 ltac:(left; clear - VF ALS ESP'; unfold VSIZE, ARM_STACK_A in *; lia) S1H MEMI9 FP6 RS1 FP3) as WALKA.
        cbv zeta in WALKA. fold hh in WALKA. unfold vsregsA in WALKA.
        apply WALKA.
        * intros NZ. exfalso. apply NZ. reflexivity.
        * intros m10 _ MU10 WM10 MI10 V10 SC10. apply ExecF.evtF_done.
          assert (CL10 : MemInvAc librep hp AI glob_shzA F RNG d st m10 c9 /\ sprivXA F SPE T sv m10 /\ PRES F SPE m9 m10).
          { eapply (closeFSV F K SPE RNG d d st m9 m10 T sv c9 c9 LA9 LBL9 errv9
                      [(ac_s1 F + 568, ac_s1 F + 576)] (ac_s1 F) (wz hh) (wz (zlength acc)) (wz tr) SP MO9 SPR9 MU10 WM10 MI10);
              [ constructor; [right; right; cbn [fst snd]; unfold S_A, A_S_OFF; clear; lia| constructor]
              | clear - ALS ESP'; unfold ARM_STACK_A in *; lia
              | clear; lia
              | exact SC10 | exact V10 | exact REL9 | exact WF9 | reflexivity.. ]. }
          destruct CL10 as (MC10 & SPR10 & PR10).
          assert (PRm10 : PRES F SPE m m10) by (eapply presFA_trans; [exact PR9| exact PR10]).
          eapply (T_note_snapA F K SPE RNG d st m0 m10 T sv c9
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_snap_slot _
                    [PL.PA_i (Z.of_N (Z.to_N i)); PL.PA_i kd; PL.PA_lu (Z.of_N (lengthN acc)); PL.PA_lu hh;
                     PL.PA_s (if negb bt then DslBytes.s " trunc" else [])]
                    AddrA.d___str__34 A_TR_VSNX i);
            [ exact SP | exact FP | exact MC10 | exact SPR10 | exact FRM9
            | eapply presFA_trans; [exact PR0| exact PRm10] | exact XA | left; reflexivity
            | vm_compute; reflexivity
            | cbn [A_nsiteS.args_staticA A_nsiteS.arg_staticA];
              split; [rewrite Z2N.id by (clear - IR; lia);
                      split; [clear - IR; lia| rewrite unsigned_lit by (clear - IR; lia); reflexivity]|];
              split; [split; [clear - EWF; lia| rewrite unsigned_lit by (clear - EWF; lia); reflexivity]|];
              split; [split; [clear - NL AL1 ACR; lia| rewrite unsigned_lit by (clear - AL1 ACR; lia); clear - NL; lia]|];
              split; [split; [clear - HHR; lia| rewrite unsigned_lit by (clear - HHR; lia); reflexivity]|];
              split; [rewrite TB; apply sfx_staticV| exact I]
            | apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_lines.line_snap_slot (Z.to_N i) kd (lengthN acc) hh
                       (if negb bt then DslBytes.s " trunc" else []));
              [clear - IR; lia| clear - EWF; lia| clear - NL AL1; lia| exact HHR| destruct bt; cbv; discriminate]
            | apply fpc_snapV
            | apply snap_line_lenA
            | apply snap_line_bytesA
            | exact OB ].
      + (* no payload: dsl_serialize's default case, a0 = 1, the ser=- line *)
        eapply (implMDA_bind_evalA RNG _ _ d (@None (list Z)) d st); [reflexivity|]. cbv iota beta.
        change (dtD_limits TGT) with Lz.
        apply A_zallocA.implMDA_prefix.
        unfold vsregsA.
        eapply ExecF.evtF_cut.
        { eapply (SER_NONE F RNG d st c (Z.to_N i) kd n);
            [ exact AOK | exact FP | exact MC3 | exact DI | exact S03 | exact ESP
            | unfold S_A, A_S_OFF; clear - ESP' AAB; lia
            | unfold S_A, A_S_OFF; clear - ESP' TOP; lia | exact (proj1 SSH3) | exact (proj2 SSH3) | clear - IR; lia
            | rewrite Ee, EE; try rewrite EPo; reflexivity | exact K0 | reflexivity | reflexivity | reflexivity
            | left; reflexivity | reflexivity | rewrite PWS; reflexivity | reflexivity
            | unfold S_A, A_S_OFF; reflexivity | exact FRM ]. }
        intros ms9 (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR9 & fc9 & m9 & -> & FRM9 & MI9 & SC9
                    & PR39 & SHZ9 & SHW9 & SF9).
        replace (ret_pc (Z_to_bv 64 A_TR_VSNS)) with (Z_to_bv 64 A_TR_VSNS)
          by (symmetry; apply ret_pc_even; clear; unfold A_TR_VSNS; lia).
        unfold S_cells0A in SC9.
        assert (SPR9 : sprivXA F SPE T sv m9)
          by (eapply sprivXA_serK; [exact SP| exact SPR3| exact PR39| exact SF9| exact SC9]).
        assert (PR9 : PRES F SPE m m9) by (eapply presFA_trans; [exact PR3| eapply presFA_weaken; [exact PR39| exact WVF]]).
        destruct MI9 as (c9 & MC9).
        pose proof (proj1 (MemInvAc_iff librep hp AI glob_shzA F RNG d st m9 c9) MC9) as (LA9 & LBL9 & errv9 & MO9).
        pose proof MO9 as (V9 & REL9 & WF9 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI9 & STK9 & _).
        pose proof (minv_wfcA librep hp AI glob_shzA _ _ _ _ _ c9 LA9 LBL9 errv9 AOK MO9) as WFC9.
        pose proof REL9 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                            & HS9 & _).
        pose proof (wf_h_len c9 WFC9) as HL9.
        destruct (nth_error (mv_h c9) (Z.to_nat i)) as [[[k9 p9] n9]|] eqn:NTH9.
        2:{ exfalso. apply nth_error_None in NTH9. unfold NHANDLES in HL9. clear - NTH9 HL9 IR. lia. }
        pose proof (A_hsiteA.hs_rel_nth_errorA hp _ _ _ _ _ _ HS9 NTH9) as (EK9 & _).
        rewrite <- (A_hsiteA.Z_nat_NA i) in EK9 by (clear - IR; lia). rewrite <- nthN_nth in EK9. rewrite Ee in EK9.
        assert (Ek9 : k9 = kd) by (rewrite EK9, EK; reflexivity). rewrite Ek9 in NTH9. clear EK9 Ek9.
        destruct (vframe_wordsA F SPE T sv m9 SPR9) as (_ & W528c & _ & _).
        pose proof (fun Q =>
          A_tr_VSNA RNG Q (ac_gp F) SPE (ac_s1 F) (shadow_of (ac_fr F)) (ac_fr F + 160) (V_A F)
            i kd fnv_basis 0 0 1 c9 m9 FR9 fc9 (wz A_TR_VSNS) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
            VIM ltac:(clear - VF ALS AAB AB47; unfold V_A, A_V_OFF, VSIZE, ARM_STACK_A in *; lia) IR V9 WFC9
            (ex_intro _ p9 (ex_intro _ n9 NTH9)) ltac:(unfold fnv_basis; clear; lia) ltac:(clear; lia) ltac:(left; reflexivity)
            ltac:(clear; lia)
            W528c SC9 ltac:(left; clear - VF ALS ESP'; unfold VSIZE, ARM_STACK_A in *; lia) S1H MEMI9 FP6 RS1 FP3) as WALKA.
        cbv zeta in WALKA. unfold vsregsA in WALKA.
        apply WALKA.
        * intros _. apply ExecF.evtF_done.
          eapply implMDA_post_evtV.
          { eapply (T_note_snapA F K SPE RNG d st m0 m9 T sv c9
                      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_snap_slot_noser _
                      [PL.PA_i (Z.of_N (Z.to_N i)); PL.PA_i kd] AddrA.d___str__33 A_TR_VSNU i);
              [ exact SP | exact FP | exact MC9 | exact SPR9 | exact FRM9
              | eapply presFA_trans; [exact PR0| exact PR9] | exact XA | right; reflexivity
              | vm_compute; reflexivity
              | cbn [A_nsiteS.args_staticA A_nsiteS.arg_staticA];
                split; [rewrite Z2N.id by (clear - IR; lia);
                        split; [clear - IR; lia| rewrite unsigned_lit by (clear - IR; lia); reflexivity]|];
                split; [split; [clear - EWF; lia| rewrite unsigned_lit by (clear - EWF; lia); reflexivity]| exact I]
              | apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_lines.line_snap_slot_noser (Z.to_N i) kd);
                [clear - IR; lia| clear - EWF; lia]
              | apply fpc_snap_noserV
              | apply snap_noser_lenA
              | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_sdecZ
                             | apply bytes_ok_udecN| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
              | exact OB ]. }
          intros r st' RNG' ms' (LE & y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31
                                 & FR' & fc' & m' & EMS & HR').
          subst ms'.
          apply (A_tr_VSNJ RNG' _ (ac_gp F) SPE (ac_s1 F) (shadow_of (ac_fr F)) (ac_fr F + 160) (V_A F) m' FR' fc'
                   y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 (wz i) (wz AddrA.d___str__27) (wz AddrA.d___str__28)
                   (wz (V_A F + 192 + 24 * i)) y28 y29 y30 y31).
          apply ExecF.evtF_done.
          split; [exact LE|].
          exists y1, y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, FR', fc', m'.
          split; [reflexivity| exact HR'].
        * intros m' E. discriminate E.
  Qed.

  (** the slot loop: slots i .. 15 ([cnt] = 16 - i iterations of [mrep_aux]), ending at the join (11-15 A_fr_V2A.v:1433) *)
  Lemma snap_loopA : forall (cnt : nat) (F : actxA) (K : spconst) (SPE : Z) (sv : svregs) (m0 : mem) (i : Z) (acc : list unit)
      (RNG : footprint) (d : DS) (st : PStateA) (T : atrsA)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : mem),
    spctx_okA F K SPE -> fpA F RNG -> (1 <= cnt)%nat -> Z.of_nat cnt + i = 16 -> 0 <= i ->
    frm0 fc -> MINV F RNG d st m -> sprivXA F SPE T sv m -> PRES F SPE m0 m -> XAobj d m ->
    d_out_bytes d + 239 * Z.of_nat cnt < 2^63 ->
    ImplA.implMDA RNG (DslPrimD.mrep_aux cnt (Z.to_N i) (DslRunD.snap_slotD psa_so set_so_psa TGT) acc d) st
      (fun r st' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
         /\ exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (FR' : bvmap 5 word) (fc' : bv 32)
                   (m' : mem),
           ms' = MS (vsregsA (ac_gp F) SPE (ac_s1 F) (ac_s1 F) (shadow_of (ac_fr F)) (ac_fr F + 160) (V_A F)
                            y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 (wz 16) (wz AddrA.d___str__27) (wz AddrA.d___str__28)
                            (wz (V_A F + 576)) y28 y29 y30 y31)
                    FR' (wz A_TR_JOIN) fc' None m' (seg_rom psegs)
           /\ frm0 fc' /\ MINV F RNG' (snd r) st' m' /\ sprivXA F SPE T sv m' /\ PRES F SPE m0 m' /\ XAobj (snd r) m')
      (MS (vsregsA (ac_gp F) SPE (ac_s1 F) (ac_s1 F) (shadow_of (ac_fr F)) (ac_fr F + 160) (V_A F)
                  x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz i) (wz AddrA.d___str__27) (wz AddrA.d___str__28)
                  (wz (V_A F + 192 + 24 * i)) x28 x29 x30 x31)
          FR (wz A_TR_VSNI) fc None m (seg_rom psegs)).
  Proof.
    induction cnt as [|cnt IH]; intros F K SPE sv m0 i acc RNG d st T x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31
      FR fc m SP FP Hcnt Hsum Hi FRM MI SPR PR XA OB; [lia|].
    pose proof MI as MIc.
    afrag_openA librep hp AI glob_shzA F SPE SP FP MIc.
    cbn [DslPrimD.mrep_aux]. eapply implMDA_bindDV.
    { exact (snap_iterA F K SPE RNG d st m0 m T sv i x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 FR fc
               SP FP MI SPR FRM PR XA ltac:(clear - Hsum Hi Hcnt; lia) ltac:(clear - OB; lia)). }
    intros u d1 st1 RNG1 ms1 (LE1 & y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31
                              & FR1 & fc1 & m1 & EMS & FRM1 & MI1 & SPR1 & PR1 & XA1 & OB1).
    subst ms1. cbn [snd] in MI1, XA1, OB1. cbv beta.
    assert (FPn : fpA F RNG1) by (fpAk LE1; [ exact FP]).
    replace (N.succ (Z.to_N i)) with (Z.to_N (i + 1)) by lia.
    apply A_zallocA.implMDA_prefix.
    apply (A_tr_VSNX RNG1 _ (ac_gp F) SPE (ac_s1 F) (shadow_of (ac_fr F)) (ac_fr F + 160) (V_A F) i m1 FR1 fc1
             y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 (wz AddrA.d___str__27) (wz AddrA.d___str__28) y28 y29 y30 y31
             VIM ltac:(clear - VF ALS AAB AB47; unfold V_A, A_V_OFF, VSIZE, ARM_STACK_A in *; lia) ltac:(clear - Hsum Hi; lia)).
    - intros LT. apply ExecF.evtF_done.
      destruct cnt as [|cnt']; [exfalso; clear - Hsum LT; lia|].
      eapply ImplAKit.implMDA_mono.
      { exact (IH F K SPE sv m0 (i + 1) (u :: acc) RNG1 d1 st1 T y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31
                 FR1 fc1 m1 SP FPn ltac:(lia) ltac:(clear - Hsum; lia) ltac:(clear - Hi; lia)
                 FRM1 MI1 SPR1 PR1 XA1 ltac:(clear - OB OB1; lia)). }
      intros r st' RNG' ms' (LE' & H).
      split; [fptr; [exact LE1| exact LE']| exact H].
    - intros EQ. apply ExecF.evtF_done.
      destruct cnt as [|cnt']; [| exfalso; clear - Hsum EQ; lia].
      cbn [DslPrimD.mrep_aux]. apply A_zallocA.implMDA_retD. apply ExecF.evtF_done.
      split; [exact LE1|].
      exists y1, y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, FR1, fc1, m1.
      split; [reflexivity|]. split; [exact FRM1|]. split; [exact MI1|]. split; [exact SPR1|]. split; [exact PR1| exact XA1].
  Qed.

  (** the row: V_snap_stmtA (11-15 A_fr_V2A.v:1489 V_snapA from its l.1510, the     's own code) *)
  Lemma V_snap_proof : V_snap_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA.
  Proof.
    intros F K SPE RNG d st m T sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 FR fc
      SP FP MI SPR SINV DC DI ROOM FRM EXK.
    (* the model: the      *)
    unfold DslRunD.dsl_snapD. apply A_zallocA.implMDA_getD. cbv beta.
    apply A_zallocA.implMDA_prefix.
    pose proof MI as MIc.
    afrag_openA librep hp AI glob_shzA F SPE SP FP MIc.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & R12 & R13 & R14 & R15 & _ & R17 & _ & _ & _ & _ & _ & _ & R24
                       & _ & _ & HS & _).
    pose proof (liveA0_rel hp (d_h d) (mv_h c) HS) as LV.
    pose proof (wf_h_len c WFC) as HLc. pose proof (liveA_count_range 0 (mv_h c)) as LCR. rewrite HLc in LCR.
    unfold NHANDLES in LCR.
    pose proof (vw_digest _ WF) as RDG. pose proof (vw_steps _ WF) as RST. pose proof (vw_budget _ WF) as RBU.
    pose proof (vw_step_max _ WF) as RSM. pose proof (vw_n_ok _ WF) as ROK. pose proof (vw_n_liberr _ WF) as RLE.
    pose proof (vw_n_skip _ WF) as RSK. pose proof (vw_last_rc _ WF) as RLR.
    destruct ROOM as (RM1 & RM2 & RM3).
    pose proof ESP as ESP'. unfold A_TRF_SIZE in ESP'.
    destruct (frame_ctxA _ _ _ _ SP FP) as (S1L & S1H & RS1).
    destruct (vframe_wordsA F SPE T sv m SPR) as (_ & _ & _ & hv0 & sn0 & sw0 & SS0).
    assert (STK1b : stk psegs m (ac_lo F) (ac_s1 F)).
    { destruct STK as (K0 & K1 & K2). split; [exact K0|]. split; [clear - K1 ESP'; lia|]. intros a Ha. apply K2. clear - Ha ESP'. lia. }
    (* the machine: the head, the count, the state line's call *)
    rewrite lregsA_vs.
    eapply (A_tr_VSNH RNG _ (ac_gp F) SPE (ac_s1 F) (shadow_of (ac_fr F)) (ac_fr F + 160) (V_A F) (ac_lo F) c m FR fc
              x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz 1) x28 x29 x30 x31);
      [ exact VIM | clear - VF ALS AAB AB47; unfold V_A, A_V_OFF, VSIZE, ARM_STACK_A in *; lia | exact V | exact WFC
      | exact MEMI | exact STK1b
      | clear - ALS ESP'; unfold ARM_STACK_A in *; lia
      | left; clear - VF ALS ESP'; unfold VSIZE, ARM_STACK_A in *; lia
      | exact S1H | exact FP6
      | eapply ExecF.rng_sub'; [exact FP1| clear - TOP ALS ALO AAB AB47 ESP'; unfold ARM_STACK_A in *; lia]
      | exact FP3 | ].
    intros m2 cs MU2 WM2 MI2 SW2 ST2 CS8 V2. apply ExecF.evtF_done.
    assert (SS2 : rw_cells psegs m2 (S_A F) [C8 hv0; C8 sn0; C4 sw0]).
    { eapply rw_cells_munchD; [exact SS0| exact MU2|].
      cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. unfold S_A, A_S_OFF. clear. lia. }
    assert (CL2 : MemInvAc librep hp AI glob_shzA F RNG d st m2 c /\ sprivXA F SPE T sv m2 /\ PRES F SPE m m2).
    { eapply (closeFSV F K SPE RNG d d st m m2 T sv c c LA LBL errv
                [(ac_s1 F - 16, ac_s1 F)] (ac_s1 F - 16) hv0 sn0 sw0 SP MO SPR MU2 WM2 MI2);
        [ constructor; [right; left; cbn [fst snd]; clear; lia| constructor]
        | clear - ALS ESP'; unfold ARM_STACK_A in *; lia
        | clear; lia
        | exact SS2 | exact V2 | exact REL | exact WF | reflexivity.. ]. }
    destruct CL2 as (MC2 & SPR2 & PR2).
    (* the state line *)
    change (dtD_limits TGT) with Lz.
    lazymatch goal with |- ImplA.implMDA _ (bindD (DslPrimD.dsl_vnote _ _ _ ?l) _ _) _ _ _ => set (LINE := l) end.
    assert (LL : 1 <= zlength LINE <= 239) by (unfold LINE; apply snap_dg_lenA).
    eapply implMDA_bindDV.
    { unfold vsregsA.
      eapply (sp_vnoteV F K SPE RNG d st m2 T sv c
                OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_snap_digest LINE
                [PL.PA_lu (d_digest d); PL.PA_lu (d_steps d); PL.PA_lu (d_n_ok d); PL.PA_lu (d_n_liberr d);
                 PL.PA_lu (d_n_skip d); PL.PA_i (d_last_rc d); PL.PA_u (Z.of_N (count_live (d_h d)))]
                AddrA.d___str__32 (ac_s1 F - 16) [wz (liveA_count 0 (mv_h c))]);
        [ exact SP | exact FP | exact MC2 | exact SPR2
        | clear - ESP'; unfold ARM_STACK_A, A_nsiteS.NOTE_STACK_A; lia
        | unfold zlength; cbn [Datatypes.length]; clear; lia
        | clear - A32 ESP'; Z.div_mod_to_equations; lia
        | exact (stk1_bytesA m2 _ _ _ SW2)
        | vm_compute; reflexivity
        | cbn [A_nsiteS.args_staticA A_nsiteS.arg_staticA app];
          rewrite R24, R12, R13, R14, R15, R17;
          split; [split; [clear - RDG; lia| rewrite unsigned_lit by (clear - RDG; lia); reflexivity]|];
          split; [split; [clear - RST RBU RSM; lia| rewrite unsigned_lit by (clear - RST RBU RSM; lia); reflexivity]|];
          split; [split; [clear - ROK RBU RSM; lia| rewrite unsigned_lit by (clear - ROK RBU RSM; lia); reflexivity]|];
          split; [split; [clear - RLE RBU RSM; lia| rewrite unsigned_lit by (clear - RLE RBU RSM; lia); reflexivity]|];
          split; [split; [clear - RSK RBU RSM; lia| rewrite unsigned_lit by (clear - RSK RBU RSM; lia); reflexivity]|];
          split; [split; [clear - RLR; lia| rewrite unsigned_lit by (clear - RLR; lia); reflexivity]|];
          split; [rewrite LV; split; [clear - LCR; lia| rewrite unsigned_lit by (clear - LCR; lia); apply Z.mod_small; clear - LCR; lia]
                 | exact I]
        | unfold LINE; apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_lines.line_snap_digest
                                (d_digest d) (d_steps d) (d_n_ok d) (d_n_liberr d) (d_n_skip d) (d_last_rc d)
                                (count_live (d_h d)));
          [ clear - RDG; lia | clear - RST RBU RSM; lia | clear - ROK RBU RSM; lia | clear - RLE RBU RSM; lia
          | clear - RSK RBU RSM; lia | clear - RLR; lia | rewrite LV; clear - LCR; lia ]
        | apply fpc_snap_dgV
        | exact LL
        | unfold LINE; repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_sdecZ
                                    | apply bytes_ok_udecN| apply bytes_ok_hex16| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
        | clear - RM2; lia
        | exact FRM ]. }
    intros [] d3 st3 RNG3 ms3 (LE3 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6
                               & FR3 & fc3 & m3 & EMS & FRM3 & ED3 & MI3 & SPR3 & PR3).
    subst ms3. cbn [snd] in ED3, MI3. subst d3.
    replace (ret_pc (Z_to_bv 64 A_TR_VSNR)) with (Z_to_bv 64 A_TR_VSNR)
      by (symmetry; apply ret_pc_even; clear; unfold A_TR_VSNR; lia).
    cbv beta.
    assert (FPn : fpA F RNG3) by (fpAk LE3; [ exact FP]).
    assert (PRm3 : PRES F SPE m m3) by (eapply presFA_trans; [exact PR2| exact PR3]).
    assert (XA3 : XAobj (A_nsiteS.vnote_dA false LINE d) m3)
      by (eapply XAobj_noteA; [exact DI| exact PRm3| exact MI3| reflexivity ..]).
    assert (OB3 : d_out_bytes (A_nsiteS.vnote_dA false LINE d) + 239 * Z.of_nat 16 < 2^63).
    { rewrite vnote_out_bytesA. change (Z.of_nat 16) with 16. clear - RM2 LL. lia. }
    destruct (frame_ctxA _ _ _ _ SP FPn) as (_ & _ & RS1n).
    apply A_zallocA.implMDA_prefix.
    apply (A_tr_VSNR RNG3 _ (ac_gp F) SPE (ac_s1 F) (shadow_of (ac_fr F)) (ac_fr F + 160) (V_A F) m3 FR3 fc3
             (wz A_TR_VSNR) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x18 (wz AddrA.d___str__27) (wz AddrA.d___str__28) (wz 1)
             t3 t4 t5 t6
             ltac:(clear - ALS ALO ESP'; unfold ARM_STACK_A in *; lia) S1H).
    apply ExecF.evtF_done.
    eapply implMDA_bindDV.
    { unfold DslPrimD.mrep. change (N.to_nat (DSL_HANDLES Lz)) with 16%nat.
      exact (snap_loopA 16 F K SPE sv m 0 [] RNG3 _ st3 T (wz A_TR_VSNR) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FR3 fc3 m3
               SP FPn ltac:(lia) ltac:(lia) ltac:(lia) FRM3 MI3 SPR3 PRm3 XA3 OB3). }
    intros l d4 st4 RNG4 ms4 (LE4 & y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31
                              & FR4 & fc4 & m4 & EMS4 & FRM4 & MI4 & SPR4 & PR4 & XA4).
    subst ms4. cbv beta.
    apply A_zallocA.implMDA_retD. apply ExecF.evtF_done.
    split; [fptr; [exact LE3| exact LE4]|].
    exists y1, y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, (wz 16), (wz AddrA.d___str__27), (wz AddrA.d___str__28),
      (wz (V_A F + 576)), y28, y29, y30, y31, FR4, fc4, m4, T.
    split; [rewrite jregsA_vs; reflexivity|]. split; [exact FRM4|]. split; [exact MI4|]. split; [exact SPR4|]. split; [exact SINV|].
    split; [exact PR4|]. split; [intros af H; exact H| reflexivity].
  Qed.
End FrVsnapA.
