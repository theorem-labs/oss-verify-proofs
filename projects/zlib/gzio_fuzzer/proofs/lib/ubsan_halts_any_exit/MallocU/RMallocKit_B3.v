(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/MallocU/RMallocKit_B3.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep SFModel Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_gzio_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import F_malloc_free MallocModel_B.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Export MallocKit_B3.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.MallocU Require Import RMallocRep RMallocTree RMallocKit_B.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import STree Malloc MallocCtrl.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_RMallocKit_B3 () := KReplay.lz_vm "#$%@C99OSSVerify6Proofs4zlib;gzio_fuzzer3libDubsan_halts_any_exit6Malloc7CeilWinAceil_window_holds!t+o;!t+-I!s~_4Spec!t'&6mstate00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z00!w;`7!v6%U:R!s/%Rep5rmrep!td25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!vS>Z01!s`>t!s`@2!u[s;rregions_wf!t&s9!v_$_ctx!t$s=!t$%globals!v2u!t+$area!t&t<!u0&roup!t'{shadowC!#32j7upd!x3d!sw0set_seqC4ELinuxProcessSemantics?!s<2>Riscv!sE+<write_to_mem!tc`3Lib3Mem2wa!}H<3add!wns4RCTX!#5jF1K!#5j:4list!~mb!wU&9!tf+2b8!t?B1!w6d4Step8rw_cel!}qb3Lib5Image5useg!|]t?rctx_head!t{j3Arr6u64arr!x#q7actives!s|q6usage!umi5u8!ult:unmap_seq!uor8bounces!s}r>ctx_tail!{bkFrame;munch_write!#Ay;4prod!#CQ-!sF81!taj:!ta%reflI4!#6V%9micromega:ZM!s1';!#6k$!t8$!#Ce-!#4&70K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203!spE3K!uNA1!v5<8B!u#&C!x~@CZ!sT$Checker_soundK!#HO62eq01!w+=bool!{T?!sF$1I!t$;0!ttA=!tt0C!z6<4find!sE6;ZifyClasses;rew_iff_rev!#?j;6of_nat!uF<3nat!#M{-!sE7!#K:<3pow!ttB5mkrelC!vN78!u3%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!v/@!#N}<>pow_pos_nonneg!y=84True!sj>:pow!sf9!tU,:comparison!sp>7!sL%e!}UE7C!t8;6length!{W9or!#6y3!s@%5False!{t8!w3/8or_morph!sNB9and!sO%!#7o?2!#7QE6!sJF5!vOE!t9G3!#;Zi6inside!stj5munch!#?$jwmono!#?$$!#>@j!sy%!~v$!uhj!sx$!#IYg<!#IY%Kit_B@!#WK'_frameWI3!#^P$4gma!s'%!#\g?N00C!#_&%7n!sB%1N6eq_decC!sq&9countable;N_!s2+!#`[l!#Za$!#^@a!sx/9s_!#[]%!syl4aptr!v/+decid!v/$prod_!vM&!vf3Z!vf<>!s]$!s5+!w/6Z!w/v4meta!w,n7s_metas!tomare!torare!tooghdr!ton8s!#_1%!|[m!#^|$!trq!#_xq:s_reserve!#E5+5Lists4List2In!#C177f_equa!#CN86eq_i!#H<:or02I!#7ncCells4cel!#Hj4!#ju,1!tQ<!#\ki>!#\k&!#;8$K!uNo4!xRl5c_seq!sul3!#f?b!u`,7cell_at!suj5csizeK!#H3<1!t7j6cbyt!#]ee!st%8!u|$upd!#I/<add_0_r!y%ms_ctx!znp5!tk`!#]x35zeros!tpp1!tpq2wz!#8yk8brk!#|5%!~Uobrk!#TZ<sub!t:l4conc".
Open Scope bv_scope.
Open Scope Z_scope.


Ltac rctx_same := intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX; lia.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib.ZBridge.flia ::= first [ assumption | OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib.ZBridge.slim; lia | lia ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib.ZBridge.mlia ::= Z.div_mod_to_equations; lia.
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib.Step.slia ::= first [ exact I | lia | split; [lia|exact I] ].
Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Lemma rmrep_set_usage : forall st m sc v,
  rmrep st m -> 0 <= sc < 48 ->
  rmrep (set_usage sc v st) (write_to_mem m (wa (RCTX + 464 + 8 * sc)) (le8 (wz v))).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m sc v MR Hsc. pose proof MR as (_ & (X1 & X2 & X3 & X4 & X5 & X6) & _).
  pose proof (length_le8 (wz v)) as L8.
  pose proof (munch_write [(RCTX + 464 + 8 * sc, RCTX + 464 + 8 * sc + 8)] m m (RCTX + 464 + 8 * sc) (le8 (wz v)) (munch_refl _ m)
                ltac:(unfold RCTX; lia) ltac:(rewrite L8; unfold RCTX; lia) ltac:(rewrite L8; cbn [inside]; lia)) as MU.
  pose proof (wmono_write usegs m m (wa (RCTX + 464 + 8 * sc)) (le8 (wz v)) (wmono_refl usegs m)) as WM.
  eapply (rmrep_ctx_frameW st (set_usage sc v st) m _ _ MR MU WM); try reflexivity.
  - rctx_same.
  - right. split; [reflexivity| rctx_same].
  - right. split; [reflexivity| rctx_same].
  - left. rewrite usages_set_usage by lia. replace (RCTX + 464 + 8 * sc) with ((RCTX + 464) + 8 * sc) by lia.
    apply u64arr_write; [exact X3| rewrite usages_length; lia].
  - right. split; [reflexivity| rctx_same].
  - right. split; [reflexivity| rctx_same].
  - right. split; [| rctx_same].
    unfold ctx_tail_cells, brk_word, ctx. cbn [s_ctx set_usage upd_ctx c_seq c_brk set_usage_map]. reflexivity.
Qed.

Lemma rmrep_set_seq : forall st m v,
  rmrep st m -> 0 <= v < 256 ->
  rmrep (upd_ctx (set_seq v) st) (write_to_mem m (wa (RCTX + 912)) [b8 v]).
Proof. ltac2:(KReplay.run1z (kr_t_RMallocKit_B3 ()) [] "#$dBp%1p%2p%3p'2g0000p,4CE__O1g001N!s4/2fg0048S10g004[S11g0059S12Q!s%1g005^S13O1O1O1S14!s/'5O1S16O1S17g006CS18Q10Q11Q!sJ%S19O1pB1000g006eS1:g007CS1;!tW&p,4RN__f2f1O4g008YS1<g0094S1=g009PS1>f1O2g009nS1?f1g00:JS1@!tm'5!t\%O2O2f1Q!t$44f3O4Q!s{$:hS1A!sE&f5O2!s<%<DS1B!sT'5f4O3!s>%=^S1C!sl+!sT'?<S1D!sT6@XS1E!s7$2g00B5S1F!s4%!s$'!th4g00CRS1Gg00DcS1Hf4O1f6!se$F4S1If5g00G8S1Jg00H@S1Kg00H]S1LQ!us,!we&J2S1M!s7'M!s%$!wt+N!v>&!s3$O!s,%PO2S1QO1S1Rg00JWS1SQ19g00K7S1Tf4!y6$LHS1UQ19O1S1VO3O3O4f0Q!v`,7!v2$Q!v[,8f7!v,$Q!vV,!sJ'D!sJ5E!s2$2Q1F!s/%!vG,!sz/9f8!sz38!sz3!sJ,E!s2$!sz$!s/$!wA:Q1GQ1Hf8O1f:O2Q1If9Q1RQ!u{$Q1Tf8O1Q!ui/!t\+;f:!x_'LhS1Wg00N7S1Xf;Q1Lg00ODS1Y!sS'<O2!z8'PdS1ZQ!sN%KQ!x04Q!x'&3!wq,!wn%[O2S1\g00R0S1]f<O1!sx$Q!ssD!xc0^O1S1_O2S1`g00SFS1a!sq+g00T[S1b!tkE!s++!tt$S1cO1S1d!u$3eO2S1fg00UfS1g!u$-!t0CMQ!ss5hO2S1ig00W?S1j!ss'W!sp&Qg00XVS1k!s?%!yV0C!wK-!yC1=f<!yC+=!sE%F!s/%!yCA<O1f>!yC%=!yC0<!yC-!#5B$f0!ts&=!ub$!y#+>!y#&!x,&>Q1\Q1]f?!xD1>Q1`Q1a!s=-b!s=&fQ1g!s=6iQ1j!s='W!s:&QQ1k!s:%!v50!t/$?!tF&@!tF1?!tF&@!t/1?!tF&!s=5!tF$@!tF-?!tF&@!tF,!wS1@!wS3Af@!wS+A!sE%F!s/%!wSA@O1fB!wS%A!wS0@!wS8!uV$A!um&B!um1B!um&C!uV1B!um&!s=5!um$C!um-B!um&C!um2!t,$C!t,&D!sn1C!t,&!s=5!t,$D!t,-C!t,&D!t,'!vr1D!vr3EfD!vr+E!sE%F!s/%!vrADO1fF!vr%E!vr0D!vr=E!uT&F!u=1F!uT&G!s=4!uT$G!uT-F!uT&G!uT0!sU$G!sl&H!sl1G!sl&H!sl-G!sl&!s:$!v@3H!v@3IfH!v@+I!sE%F!s/%!v@AHO1fJ!v@%I!v@0H!v@8!t|$I!u;&J!u;1J!u;&K!u;-J!u;&K!u;-!sS$K!sS&L!sS-K!sS&L!s~+!uf+L!uf3MfL!uf+M!sE%F!s/%!ufALO1fN!uf%M!uf0L!uf=M!tz&N!tz-N!tz&O!tz5O!tz3PfO!tz+P!sE%F!s/%!s$%g00Z3Q1Sg00[FS1lQ1:Q1:O2S1mg00[fS1n!s9%!tB$!#9c'MQ!#A1&oO2S1pO4S1qQ1UQ1mO1S1rO3S1sfPfP!s]$!u^'O!u^&S1tg00\FQ1sfPO2Q1Ug00]XS1uO1g00^DS1vQ!s3'dS1wQ1:!s3$_BS1x!s3+`S1yg00`DS1z!s;'`oS1{g00aNS1|Q1|g00anS1}g00bNS1~Q1:g00c9S20!uK$>!uy$c\S21g00dCS22Q1:Q!sD&!#<E7M!#=a3!s//c!#<c0!s$7S23O2S24!t4'PO2S25O3S26O4g00dfS27O7g00eFQ!uQ&Q1}O2S28g00ehf0f2g00fZS29g00g4S2:g00gTS2;!uF$h4S2<Q!s;$hNf0f2O2Q2;O3dg00i!x<%>f1O3O4S2=i204__ffpB2120i218__varmap!s8$1i225__wit!s5$2Q1=Q1>Q1KQ23!u2&>O2f0i237__arith!sO$3!sO'QO2eg00iYS2?!s:$KQ2>g00jDS2@g00jdS2Ag00kCS2B!v>%CO2S2Dg00kb!wK'!#A\$2E!s6$5O1S2FO2S2GO2!sz+!sA$3O1O2S2HQ2GO2S2Ig00l?S2J!{+'=Q1:f0i241xpB0124!s9%!y-%ldS2KQ1=f1f0O2O1i251y!sM$5!sS%S2LQ2DQ2Hg00mBS2M!s}'!s%/K!t1$!t+'!s19K!sS&29!tH%mh!tS+nKQ1K!tP&4O2i261m!s]$6i271n!s1$7S2NQ2>!s%$9!sn$>O2Q2C!uy'g00nog00oTS2O!ti,2@Q2@!ta:2O!sq'@f0O1O2!s>'AQ2BO1!t$'!sK&!w1+O<S2POBQ2G!s%$!sh%GO2O<g0103Q2EQ2FO2Q1?Q1>Q2EO2S2Q!y1&!s?/GO2!#5Q$S2R!s/%!sK'!sY$Sg010[S2Tg0117!s|%f1O3pB0000i282Ha!u#$8Q2SQ2T!sc'!s}+pB1128f1Q29g011[g012A!t-'O2Q2QeO1Q2RQ1UQ1uO1Q!#41%Q!#4+%Q!#4#%Q1y!}J,{Q1|!s%$}Q1~!up$!#3D$6!#3G,!zO&UO3Q21g012bQ!#3g'2EO2Q16O3O4Q27O7Q28Q2=!}?%!}3%!}&&2If!s7%3i296__sat!sA%9i2:!s6%!sF%:!s<%O!{=%KQ1QQ!|\%V!v&$e!s=-@g013EQ19Q1tO2O1S2WO2!sL&2?g013eS2XQ1<!sZ$Q!~#$S2YQ1=Q2VQ1pO2S2ZO2S2[g014?S2\O2Q!sW%!sL%!t6%!uz-]!s\&^O2S2_Q2\O2g014\Q2[Q2\Q!s9$g015DQ2YQ2Z!s+$^Q2KQ2YO1Q!}z3!}u,2LQ2VQ2]Q!}F_2!#<E$Q!{G'Q!|_0Q!{K$1pQ1p!sG'pO2O<O6!tn$\O1O6p-!xc%!yW1g015mQ1:f1O2!y['g016KS2`!y`7g016oS2a!y|9!z;Dg017S!tU$3O2S2bQ!#9P$cQ21Q2c!y~'!{'GcQ!zs&!s7'b!{<'oO2S2d!zt+O7g0186!sx7f3O6!{==i2;4__x1!wK$;i2<4__p!s4%<!vk&!z?,Kf0!#9e%eQ2e!#8E+e!yx,!sK&o!#@i$f1!~Z$12;!s+$<f0Q2\Q1LO2!|X%O4g018ZQ1s!xd$WO3eO9g019hQ1sfPQ1IfPQ1RQ1tO3O3g01;5Q1XfQfQ!#CC/P!#@c&2fg01<H!sJ$O2O6g01=Z!s4$Q1I!s[%2f!sq&>g!#_=1S!#DR%QO1fSO2S2gfRQ1IfR!t:0Q!#DW'S2!tt%f1f0!#5%$@JS2ig01@^S2jg01A<S2kg01AUS2lg01B!ug%CEfS!vJ$29Q!sV$DXS2mg01EfQ2jQ2k!yZ%FDS2nO4S2og01F]!sA&2l!wZ$ng01G>O6S2pg01G\!t#$Hl!t#/Q2mQ2oQ!sG$J=!sG$KM!sG;L^!sG$Mn!sG1!tA&g01O@!sG$PR!sG,1vQ1m!|X$Qd!s<&!~M$g01S8S2qQ1mQ!#F:&f1f0O4Q1sO3S2rQ2XQ2<!sF$q!sI,2f1O4S2!sI$tQ!sf%2sQ1rO3S2u!zC'Lf3!z8$f2!#Yp0^!#@+$vO2S2w!z;$0!t263f2O4S2xO3S2y!sF,!s/$f1!sN,6f5O4S2zO3S2{!tI,7!tI%6Q!t1%!#JH'!t754f3O4S2|O3S2}!sF65f4O4S2~O3S30g01SOS31!sK$:!s+$!#I}%Q1:f0f0i2=1pi2>1zn200112=00012012>12>i2?1e!}j$?!uC$zf0O6S32!tE$:Q1pf5O3S33Q!t0=1!s~7!sy,!u,+7f6O4f1O6S34!t,'Qf7O3S35!s6,8O3S36!v6&!s8$9O3S37g01SlS38!s;%Q1:!tp,:O3S39!w0,!yd$=f;!w00!t_$>!s[,!s|$:f0Q39Q!s|&p!s+$!sl&!#;w$3;Q1=f0!sp+!sj$!tS3!wd10f<O4O3S3<Q1<Q!sg$Q1p!sh&S3=i2@1EpB112@i2A3lo'!s}$A!sq5Q1Qf;!sr%>!tr0!sP80!sP%?Q3=!t+'B3hi!t+%B!sZ-qO3S3@!#A`C!#:bW4Q21Q26!#:GN4Q2dO3S3A!#:J,!#Ms&2vO2!#:G,!#B?;!w{%23!#Go$!#9Q%3!#;1$3B!s4&!ss$!~;$!#LP%3=!{`%@f<f2f0O7!s4+3f8O7f;f0O6i2C2H!#9j$Ci2D2H!#;$$Df:f0O6!s>$Di2E2H!yx%Ef0O!td%!s0-i2F1H!sE$F!s;%012Fn2002!|D%00010!|n$!#3S$0Q!~;%C!{:,6!{:%5!{:5=Q2|O!#9>$!sh$~O2O1S3D!tI$F!uI&0O1!#5l&x!#5l$3EQ2\!t-,5!t-%4!t-&f0n01!th%0!u/,n21!s<'211!u+$!sF+!y}%!{1%g01THS3F!#X@$Q2h!#fx/Q2gO2S3G!#XL$2<Q1vg01TbS3HO1Q3G!#gJ,SO2S3IO3S3!#Dl&!#8O$1=Q1\f2!u&%1Q1L!v2,i2G2hi!{h$Gi2H2lo!s2$HS3KO2g01V0S3LQ3JQ3K!#:#%!tE%I!#9y&!t1&2tQ2u!t:,!#9/+L!#8o&!#8R-{!sP,!#86'!td/f0Q2}Q30Q32Q33Q34Q35Q36f0Q37!#3V/39!sp,!#4v'!sp/!#42&!#4i5!s_'!#4i%M!#4i$!sc'!#4i33<Q2XQ!sM$!sg$!sN$S3N!#3D$!#4C%!#4$13?Q!sG0BQ!#3PF`!#G4Y!~g,1[O2O3S3O!#3fM!#3X%4!#3ED!vW&!#3:$[O2S3P!#3P'3BQ23!#3=0N!#3=E!#37$!#314!#3'<!~~H3C!y5,!~q+!y54!~q%Q!~b6!~T%!si+!~T+!{<'!~T_O4O3Q3F!#j'$!~S$\Q1]Q2gO1S3Q!~L-Q17O1S3RQ3QQ1]fSO1O3S3S!~@4`!~@-\!uY/112G!~4'TO2Q3LQ3SQ3TQ29Q3R!sz'!~->`!~--\!~-@`!~--\!~-``!~--\!~-O`!~-&U!~-&\!~-AU!~-'!sN$S3V!~-CV!~-~!~-<_!~-%W!~-T3O!~-R_O2S3X!~-/3P!~-1V!~-~!~-L`!~--\!~-Y`!~--\!~-O1!~-J`Q1a!~-&Y!~-+3RQ3YQ1a!}~'Z!}~4f!}~-`!}~;[!}~&ZQ3[!}~'a!}~Cf!}~-`!}~@f!}~-`!}~`f!}~-`!}~Of!}~&\!}~&`!}~A\!}~'!sN$S3]!}~C]!}~~!}~<e!}~%^!}~UW!}~ReO2S3_!}~0X!}~1]!}~~!}~91!}~5f!}~-`!}~Yf!}~-`!}~nb!}~'fQ1g!}~&`!#=-/9O1S3aQ3`Q1g!~-'b!~-4i!~--f!~-;c!~-&bQ3c!~-$a!sz'!~->i!~--f!~-@i!~--f!~-`i!~--f!~-Oi!~-&d!~-&f!~-Ad!~-'!sN$S3e!~-Ce!~-~!~-<h!~-%f!~-U^!~-RhO2S3g!~-0_!~-1e!~-~!~-Li!~--f!~-Yi!~--f!~-wiQ1j!~-&h!#=-+aQ3hQ1j!}~'i!}~4Q!}~-i!}~;j!}~&iQ3j!}~'j!}~CQ!}~-i!}~@Q!}~-i!}~`Q!}~-i!}~K2Y!}s&i!}s@!#uh%p!sN&S3k!}sCk!}s~!}s,6!}]Uf!}]K2>!}R0g!}R1k!}R~!}RLQ!}R-i!}RYQ!}R-i!}Rig01VK!#^9,QQ1k!}T&l!#<\-!#\f$lQ1k!}Y%!}V32w!}V-Q!}V9!#]i$eQ1XfR!t8%fSO1Q2Bg01X:S3mQ1Tg01YHS3ng01ZW!t9$!s$$Q!sC$fQO1O1S3of3Q29Q18!te$g01[d!ss,O2!#r5%Og01]3Q3oO1!tH$^@O;!u`&!#uD$J!$$,'Q2BO1O2!sr$^\S3p!s\%3Q1Qg01_jS3q!t/,Q3oO3O4!|T'!$#`$>!#3h%!t,'TQ1J!x/%p!u2&!uB$S3r!s~&Q!sy%U!sy&r!$<?$012>f0!tE%a:Q1QO1O6!s|,SQ1R!sx,R!sx%s!sx1T!sx&s!$Qy&!ta-!#x-,SO!#x-'3t!u9$SQ3H!t$%Q!wF$a[!#xw%SO1fUO2S3uO1S3v!wX&!sV$g01bjQ2A!s%7BO!$9A03wg01d8Q3w!#76$!sf&eLg01fZg01g!#x_%i?Q3vO1Q1>g01jNQ2G!#|f+g01jk!tf&UO1fWO2Q1nQ2j!#vz'O2i2I3ridi2J3offn011240003!{w$012I12J!u9%U!yW$O3!$@^$e!vJ&!v-&kQ3uO1O4ei2K1W!}P$K!s+%O3OGi2L2WM!s6$Li2M2MU!s2$Mi2N3_!#j~%Ni2O2X6!s2$Oi2P2X!$7B$P!$61$n2!#]5%10121!}|/i2Q2X!x}%Q!sR+1!sR;R2X3!s2$R!sRES2X!#90$S!sRET2X!#51$T!sRC!uFEU2_!#mk$U!sR?2!sR$V2Hv!sR$Vi2W2MR!s2$Wi2X1!s=%X!s+$6i2Y2st!s2$Yi2Z<CEIL_RANGE__!sq$Zo").
Qed.

Lemma rmrep_set_unmap_seq : forall st m i v,
  rmrep st m -> 0 <= i < 32 ->
  rmrep (upd_ctx (fun c => set_unmap_seq_map (<[i := v]> (c_unmap_seq c)) c) st) (write_to_mem m (wa (RCTX + 848 + i)) [b8 v]).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m i v MR Hi. pose proof MR as (_ & (X1 & X2 & X3 & X4 & X5 & X6) & _).
  pose proof (munch_write [(RCTX + 848 + i, RCTX + 848 + i + 1)] m m (RCTX + 848 + i) [b8 v] (munch_refl _ m)
                ltac:(unfold RCTX; lia) ltac:(cbn; unfold RCTX; lia) ltac:(cbn; lia)) as MU.
  pose proof (wmono_write usegs m m (wa (RCTX + 848 + i)) [b8 v] (wmono_refl usegs m)) as WM.
  eapply (rmrep_ctx_frameW st _ m _ _ MR MU WM); try reflexivity.
  - rctx_same.
  - right. split; [reflexivity| rctx_same].
  - right. split; [reflexivity| rctx_same].
  - right. split; [reflexivity| rctx_same].
  - left. rewrite unmap_seqs_set by lia. replace (RCTX + 848 + i) with ((RCTX + 848) + i) by lia.
    apply (u8arr_write usegs m (RCTX + 848) (unmap_seqs st) i (b8 v)); [exact X4| rewrite unmap_seqs_length; lia].
  - right. split; [reflexivity| rctx_same].
  - right. split; [| rctx_same].
    unfold ctx_tail_cells, brk_word, ctx. cbn [s_ctx upd_ctx c_seq c_brk set_unmap_seq_map]. reflexivity.
Qed.

Lemma rmrep_group_hdr_zero : forall st m p gh bs,
  rmrep st m -> (s_groups st) !! p = Some gh ->
  (forall o, 0 <= o < 12 -> exists h, cell_read (get_shadow st (fst p)) (snd p + o) = Unknown h) ->
  length bs = 8%nat ->
  rmrep (del_group p st) (write_to_mem m (wa (conc st p)) bs).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m p gh bs MR Hp UNK L8.
  pose proof MR as (WF & _). pose proof WF as (Hres & WR & DJ & WA & WG).
  destruct (rgroup_conc st p gh WF Hp) as (r & Hr & Cp & Kr & Sp0 & Sp1 & SpA & RB0 & RBC).
  destruct (WR _ r Hr) as (_ & RBAL & _ & _ & RF). destruct (rreserved_disjoint _ _ RF) as [D1 D2].
  pose proof (round_up_pg_ge (r_len r)) as RU. unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec.Malloc.MCEIL in RBC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
  eapply rmrep_transport_unowned.
  - apply rmrep_del_group. exact MR.
  - apply (munch_write [(conc st p, conc st p + 8)] m m (conc st p) bs (munch_refl _ m)); [lia| rewrite L8; cbn; lia| rewrite L8; cbn [inside]; lia].
  - apply wmono_write. apply wmono_refl.
  - intros lo hi a [E|[]] Ha. inversion E; subst lo hi. clear E.
    intros [C|[C|[C|[C|[C|[C|[C|[C|C]]]]]]]].
    + unfold RCTX in C. lia.
    + unfold RMLOCK in C. lia.
    + unfold RNEED_LOCKS in C. lia.
    + unfold RPAGE_SIZE in C. lia.
    + destruct C as (ak & ar & Hak & Hin). cbn in Hak.
      destruct (rarea_conc st ak ar WF Hak) as (ra & Hra & Ca & Sa0 & Sa1 & SaL & NK & _).
      assert (NE : fst ak <> fst p) by (intros E; rewrite E, Hr in Hra; inversion Hra; subst; congruence).
      change (conc (del_group p st) ak) with (conc st ak) in Hin.
      pose proof (rarea_lr_lo st ak ar ra WF Hak Hra). pose proof (lr_lo_group r Kr).
      destruct (DJ (fst ak) ra (fst p) r Hra Hr NE); lia.
    + destruct C as (b & gh' & Hb & Hin). cbn in Hb. apply lookup_delete_Some in Hb. destruct Hb as [NEb Hb].
      change (conc (del_group p st) b) with (conc st b) in Hin.
      destruct (rgroup_conc st b gh' WF Hb) as (rb & Hrb & Cb & Krb & Sb0 & Sb1 & SbA & _).
      destruct (N.eq_dec (fst b) (fst p)) as [E|NE].
      * rewrite E, Hr in Hrb. inversion Hrb; subst rb.
        assert (snd b <> snd p) by (intros E2; apply NEb; destruct b, p; cbn in *; congruence).
        Z.div_mod_to_equations. lia.
      * pose proof (lr_lo_group rb Krb). pose proof (lr_lo_group r Kr). destruct (DJ (fst b) rb (fst p) r Hrb Hr NE); lia.
    + destruct C as (rid & r' & v & Hr' & Hk' & Hin & HC). cbn in Hr'. change (get_shadow (del_group p st) rid) with (get_shadow st rid) in HC.
      destruct (N.eq_dec rid (fst p)) as [E|NE].
      * subst rid. rewrite Hr in Hr'. inversion Hr'; subst r'.
        destruct (UNK (a - r_base r - snd p) ltac:(lia)) as [h Hh].
        replace (snd p + (a - r_base r - snd p)) with (a - r_base r) in Hh by lia. rewrite Hh in HC. discriminate.
      * pose proof (lr_lo_group r' Hk'). pose proof (lr_lo_group r Kr). destruct (DJ rid r' (fst p) r Hr' Hr NE); lia.
    + unfold RGOT_SSP in C. lia.
    + unfold RSSP_GUARD in C. lia.
Qed.

Lemma rmrep_grp_del_eq : forall st m g p, rmrep (del_group p st) m -> rmrep (grp_del st g p) m.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros. unfold grp_del. apply rmrep_del_slots. exact H. Qed.
End WithCeiling0.
