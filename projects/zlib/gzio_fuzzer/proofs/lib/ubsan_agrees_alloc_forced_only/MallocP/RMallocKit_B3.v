(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/MallocP/RMallocKit_B3.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep SFModel Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import Src_zlib_gzio_fuzzer_repro.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import F_malloc_free MallocModel_B.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Export MallocKit_B3.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.MallocP Require Import RMallocRep RMallocTree RMallocKit_B.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RMallocKit_B3 () := KReplay.lz_vm "#$0DC99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only6M!s9$7CeilWinAceil_window_holds!t6y;!t6-I!t0i4Spec!t5&6mstate00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z00!wOj7!v@%P:R!s/%Rep5rmrep!tn25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!v]>Z01!s`>t!s`@2!ue};rregions_wf!t4}9!vs$_ctx!t2}=!t2%globals!vP~!t6%area!t4~<!uD&roup!t5~!t5&shadowC!#4&t7upd!xen!t%0set_seqC4ELinuxProcessSemantics?!s<2>Riscv!sE+<write_to_mem!tmj3Lib3Mem2wa!~J<3add!x>}4RCTX!#7$F1K!#7$:4list!#3yk!ws&9!tp+2b8!tIB1!wTn4Step8rw_cel!~sl3Lib5Image5pseg!}U~?rctx_head!u7t3Arr6u64arr!xY{7actives!t-{6usage!v3s5u8!v2~:unmap_seq!v5|8bounces!t/|>ctx_tail!|duFrame;munch_write!#DW;4prod!#F/-!sF81!tkt:!tk%reflI4!#82%9micromega:ZM!s1';!#8G$!tB$!#FM-!#5J70K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203!spE3K!uNA1!v5<8B!u#&C!x~@CZ!sT$Checker_soundK!#K,62eq01!w+=bool!{^?!sF$1I!t$;0!ttA=!tt0C!z6<4find!sE6;ZifyClasses;rew_iff_rev!#AF;6of_nat!uF<3nat!#Pc-!sE7!#Mp<3pow!ttB5mkrelC!vN78!u3%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!v/@!#Q[<>pow_pos_nonneg!y=84True!sj>:pow!sf9!tU,:comparison!sp>7!sL%e!}UE7C!t8;6length!{W9or!#6y3!s@%5False!{t8!w3/8or_morph!sNB9and!sO%!#7o?2!#7QE6!sJF5!vOE!t9G3!#;ds6inside!s~t5munch!#?Ptwmono!#?P$!#>ht!t'%refl!v-u!t&$!#K?q<!#K?%Kit_B@!#ZQ'_frameWI3!#at$4gma!s'%!#`3?N00C!#bN%7n!sB%1N6eq_decC!sq&9countable;N_!s2+!#d1v!#]{$!#ank!t&/9s_!#_%%!t'v4aptr!vM+decid!vM$prod_!vk&!w+3Z!w+<>!s]$!s5+!wM6Z!wM~oc4meta!wKx7s_metas!u'ware!u'|are!u'yghdr!u'x8s!#bs%!}]w!#bf$!u-{!#cl{:s_reserve!#G9+5Lists4List2In!#E577f_equa!#ER86eq_i!#J@:or02I!#9JmCells4cel!#Jx4!#oa,1!t[<!#`As>!#`A&!#=2$K!uby4!xzv5c_seq!t#v3!#jel!u~,7cell_at!t#t5csizeK!#J}<1!tAt6cbyt!#aEo!s~%8!vB$upd!#L5<add_0_r!yews_ctx!{fz5!u#j!#aX35zeros!u+z1!u+{2wz!#:su8brk!$&_%!#3uxbrk!#XN<sub!tDv4conc".
Open Scope bv_scope.
Open Scope Z_scope.

Ltac rctx_same := intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX; lia.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib.ZBridge.flia ::= first [ assumption | OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib.ZBridge.slim; lia | lia ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib.ZBridge.mlia ::= Z.div_mod_to_equations; lia.
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib.Step.slia ::= first [ exact I | lia | split; [lia|exact I] ].
Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Lemma rmrep_set_usage : forall st m sc v,
  rmrep st m -> 0 <= sc < 48 ->
  rmrep (set_usage sc v st) (write_to_mem m (wa (RCTX + 464 + 8 * sc)) (le8 (wz v))).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m sc v MR Hsc. pose proof MR as (_ & (X1 & X2 & X3 & X4 & X5 & X6) & _).
  pose proof (length_le8 (wz v)) as L8.
  pose proof (munch_write [(RCTX + 464 + 8 * sc, RCTX + 464 + 8 * sc + 8)] m m (RCTX + 464 + 8 * sc) (le8 (wz v)) (munch_refl _ m)
                ltac:(unfold RCTX; lia) ltac:(rewrite L8; unfold RCTX; lia) ltac:(rewrite L8; cbn [inside]; lia)) as MU.
  pose proof (wmono_write psegs m m (wa (RCTX + 464 + 8 * sc)) (le8 (wz v)) (wmono_refl psegs m)) as WM.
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
Proof. ltac2:(KReplay.run1z (kr_t_RMallocKit_B3 ()) [] "#$dBp%1p%2p%3p'2g0000p,4CE__O1g001X!s4/3:g004VS10g0059S11g005WS12Q!s%1g006<S13O1O1O1S14!s/'5O1S16O1S17g006aS18Q10Q11Q!sJ%S19O1pB1000g007CS1:g007aS1;!tW&p,4RN__f2f1O4g009AS1<g009\S1=g00:8S1>f1O2g00:VS1?f1g00;2S1@!tm'5!t\%O2O2f1Q!t$44f3O4Q!s{$;PS1A!sE&f5O2!s<%=6S1B!sT'5f4O3!s>%>ZS1C!sl+!sT'@BS1D!sT6AhS1E!s7$2g00COS1F!s4%!s$'!th4g00E6S1Gg00FQS1Hf4O1f6!se$GlS1If5g00I0S1Jg00JBS1Kg00J_S1LQ!us,!we&L>S1M!s7'M!s%$!wt+N!v>&!s3$O!s,%PO2S1QO1S1Rg00LcS1SQ19g00MCS1Tf4!y6$N^S1UQ19O1S1VO3O3O4f0Q!v`,7!v2$Q!v[,8f7!v,$Q!vV,!sJ'D!sJ5E!s2$2Q1F!s/%!vG,!sz/9f8!sz38!sz3!sJ,E!s2$!sz$!s/$!wA:Q1GQ1Hf8O1f:O2Q1If9Q1RQ!u{$Q1Tf8O1Q!ui/!t\+;f:!x_'O>S1Wg00PWS1Xf;Q1Lg00QnS1Y!sS'<O2!z8'SXS1ZQ!sN%KQ!x04Q!x'&!wz$S1[!wx/\O2S1]g00TnS1^f<O1!s{$Q!svD!xf0_O1S1`O2S1ag00VNS1b!sq+g00WmS1c!tnE!s++!ys+d!t3,!s7%eO2S1fg00YBS1g!t}-!t,CMQ!ss5hO2S1ig00ZeS1j!ss'W!sp&Qg00\FS1k!s?%!yV0C!wK-!yC1=f<!yC+=!sE%F!s/%!yCA<O1f>!yC%=!yC0<!yC-!#5B$f0!ts&=!ub$!y#+>!y#&!x&&>Q1]Q1^f?!xA1>Q1aQ1b!s=-c!s=&fQ1g!s=6iQ1j!s='W!s:&QQ1k!s:%!v50!t/$?!tF&@!tF1?!tF&@!t/1?!tF&!s=5!tF$@!tF-?!tF&@!tF,!wS1@!wS3Af@!wS+A!sE%F!s/%!wSA@O1fB!wS%A!wS0@!wS8!uV$A!um&B!um1B!um&C!uV1B!um&!s=5!um$C!um-B!um&C!um2!t,$C!t,&D!sn1C!t,&!s=5!t,$D!t,-C!t,&D!t,'!vr1D!vr3EfD!vr+E!sE%F!s/%!vrADO1fF!vr%E!vr0D!vr=E!uT&F!u=1F!uT&G!s=4!uT$G!uT-F!uT&G!uT0!sU$G!sl&H!sl1G!sl&H!sl-G!sl&!s:$!v@3H!v@3IfH!v@+I!sE%F!s/%!v@AHO1fJ!v@%I!v@0H!v@8!t|$I!u;&J!u;1J!u;&K!u;-J!u;&K!u;-!sS$K!sS&L!sS-K!sS&L!s~+!uf+L!uf3MfL!uf+M!sE%F!s/%!ufALO1fN!uf%M!uf0L!uf=M!tz&N!tz-N!tz&O!tz5O!tz3PfO!tz+P!sE%F!s/%!s$%g00]mQ1Sg00_JS1lQ1:Q1:O2S1mg00_jS1n!s9%!tB$!#9c'MQ!#A1&oO2S1pO4S1qQ1UQ1mO1S1rO3S1sfPfP!s]$!u^'O!u^&S1tg00`JQ1sfPO2Q1Ug00afS1uO1g00bRS1vQ!s3&c2S1wQ1:!s3%PS1x!s3+nS1yg00dRS1z!s;'e=S1{g00e\S1|Q1|g00f<S1}g00f\S1~Q1:g00gGS20!uK$>!uy$gjS21g00hQS22Q1:Q!sD&!#=L:M!s21!s;/[!#<c0!s$7S23O2S24!t4'PO2S25O3S26O4g00i4S27O7g00iTQ!uQ&Q1}O2S28g00j6f0f2g00jhS29g00kBS2:g00kbS2;!uF$lBS2<Q!s;$l\f0f2O2Q2;O3dg00mH!uo%f1O3O4S2=i204__ffpB2120i218__varmap!s8$1i225__wit!s5$2Q1=Q1>Q1KQ23!u2&>O2f0i237__arith!sO$3!sO'QO2eg00mgS2?!s:$KQ2>g00nRS2@g00o2S2Ag00oQS2B!v>%CO2S2Dg0100!wK'!#CR$2E!s6$5O1S2FO2S2GO2!sz+!sA$3O1O2S2HQ2GO2S2Ig010MS2J!{+'=Q1:f0i241xpB0124!s9%!y-$112S2KQ1=f1f0O2O1i251y!sM$5!sS%S2LQ2DQ2Hg011PS2M!s}'!s%/K!t1$!t+'!s19K!sS&29!tH%26!tS+2YQ1K!tP&4O2i261m!s]$6i271n!s1$7S2NQ2>!s%$9!sn$>O2Q2C!uy'g013=g013bS2O!ti,2@Q2@!ta:2O!sq'@f0O1O2!s>'AQ2BO1!t$'!sK&!w1+O<S2POBQ2G!s%$!sh%GO2O<g014AQ2EQ2FO2Q1?Q1>Q2EO2S2Q!y1&!s?/GO2!#5Q$S2R!s/%!sK'!sY$Sg014iS2Tg015E!s|%f1O3pB0000i282Ha!u#$8Q2SQ2T!sc'!s}+pB1128f1Q29g015ig016O!t-'O2Q2QeO1Q2RQ1UQ1uO1Q!#41%Q!#4+%Q!#4#%Q1y!}J,{Q1|!s%$}Q1~!up$!#3D$6!#3G,!zO&UO3Q21g017!s@$!sF%2EO2Q16O3O4Q27O7Q28Q2=!}?%!}3%!}&&2If!s7%3i296__sat!sA%9i2:!s6%!sF%:!s<%O!{=%KQ1QQ!|\%V!v&$e!s=-@g017!#7A$tO2O1S2WO2!sL&2?g0183S2XQ1<!sZ$Q!~#$S2YQ1=Q2VQ1pO2S2ZO2S2[g018MS2\O2Q!sW%!sL%!t6%!uz-]!s\&^O2S2_Q2\O2g018jQ2[Q2\Q!s9$g019RQ2YQ2Z!s+$^Q2KQ2YO1Q!}z3!}u,2LQ2VQ2]Q!}F_2!#<E$Q!{G'Q!|_0Q!{K$1pQ1p!sG'pO2O<O6!tn$\O1O6p-!xc%!yW1g01:;Q1:f1O2!y['g01:YS2`!y`7g01;=S2a!y|9!z;Dg01;a!tU$3O2S2bQ!#9P$cQ21Q2c!y~'!{'GcQ!zs&!s7'b!{<'oO2S2d!zt+O7g01<D!sx7f3O6!{==i2;4__x1!wK$;i2<4__p!s4%<!vk&!z?,Kf0!#9e%eQ2e!#8E+e!yx,!sK&o!#@i$f1!~Z$12;!s+$<f0Q2\Q1LO2!|X%O4g01<hQ1s!xd$WO3eO9g01>@Q1sfPQ1IfPQ1RQ1tO3O3g01?WQ1XfQfQ!#CC/P!#@c&2fg01A4!sJ$O2O6g01BP!s4$Q1I!s[%2f!sq&Cg!#_=1S!#DR%QO1fSO2S2gfRQ1IfR!t:0Q!#DW'S2h!tt$f1f0!#5%$ETS2ig01EhS2jg01FFS2kg01F_S2lg01G=!ug$HYfS!vJ$29Q!sV$J6S2mg01KNQ2jQ2k!yZ%KlS2nO4S2og01LE!sA&2l!wZ$ng01LfO6S2pg01MD!t#$N^!t#/Q2mQ2oQ!sG$P9!sG$QS!sG;Rn!sG$TH!sG1!tA&g01Ud!sG$W@!sG,1vQ1m!|X$X\!s<&1!#</%Z:S2qQ1mQ!#F:&f1f0O4Q1sO3S2rQ2XQ2<!sF$q!sI,2f1O4S2!sI$tQ!sf%2sQ1rO3S2u!zC'Lf3!z8$f2!#Yp0_!#@+$vO2S2w!z;$0!t263f2O4S2xO3S2y!sF,!s/$f1!sN,6f5O4S2zO3S2{!tI,7!tI%6Q!t1%!#JH'!t754f3O4S2|O3S2}!sF65f4O4S2~O3S30g01ZQS31!sK$:!s+$!#I}%Q1:f0f0i2=1pi2>1zn200112=00012012>12>i2?1e!}j$?!uC$zf0O6S32!tE$:Q1pf5O3S33Q!t0=1!s~7!sy,!u,+7f6O4f1O6S34!t,'Qf7O3S35!s6,8O3S36!v6&!s8$9O3S37g01ZnS38!s;%Q1:!tp,:O3S39!w0,!yd$=f;!w00!t_$>!s[,!s|$:f0Q39Q!s|&p!s+$!sl&!#;w$3;Q1=f0!sp+!sj$!tS3!wd10f<O4O3S3<Q1<Q!sg$Q1p!sh&S3=i2@1EpB112@i2A3lo'!s}$A!sq5Q1Qf;!sr%>!tr0!sP80!sP%?Q3=!t+'B3hi!t+%B!sZ-qO3S3@!#A`C!#:bW4Q21Q26!#:GN4Q2dO3S3A!#:J,!#Ms&2vO2!#:G,!#B?;!w{%23!#Go$!#9Q%3!#;1$3B!s4&!ss$!~;$!#LP%3=!{`%@f<f2f0O7!s4+3f8O7f;f0O6i2C2H!#9j$Ci2D2H!#;$$Df:f0O6!s>$Di2E2H!yx%Ef0O!td%!s0-i2F1H!sE$F!s;%012Fn2002!|D%00010!|n$!#3S$0Q!~;%C!{:,6!{:%5!{:5=Q2|O!#9>$!sh$~O2O1S3D!tI$F!uI&0O1!#5l&x!#5l$3EQ2\!t-,5!t-%4!t-&f0n01!th%0!u/,n21!s<'211!u+$!sF+!y}%!{1%g01[JS3F!#X@$Q2h!#fx/Q2gO2S3G!#XL$2<Q1vg01[dS3HO1Q3G!#gJ,SO2S3IO3S3!#Dl&!#8O$1=Q1]f2!u&%1Q1L!v2,i2G2hi!{h$Gi2H2lo!s2$HS3KO2g01]<S3LQ3JQ3K!#:#%!tE%I!#9y&!t1&2tQ2u!t:,!#9/+L!#8o&!#8R-{!sP,!#86'!td/f0Q2}Q30Q32Q33Q34Q35Q36f0Q37!#3V/39!sp,!#4v'!sp/!#42&!#4i5!s_'!#4i%M!#4i$!sc'!#4i33<Q2XQ!sM$!sg$!sN$S3N!#3D$!#4C%!#4$13?Q!sG0BQ!#3PF`!#G4Y!~g,1\O2O3S3O!#3fM!#3X%4!#3ED!vW&!#3:$\O2S3P!#3P'3BQ23!#3=0N!#3=E!#37$!#314!#3'<!~~H3C!y5,!~q+!y54!~q%Q!~b6!~T%!si+!~T+!{<'!~T_O4O3Q3F!#j'$!~S$]Q1^Q2gO1S3Q!~L-Q17O1S3RQ3QQ1!#EN$3S3S!~@4a!~@-]!uY/112G!~4'TO2Q3LQ3SQ3TQ29Q3R!sz'!~->a!~--]!~-@a!~--]!~-`a!~--]!~-Oa!~-&U!~-&]!~-AU!~-'!sN$S3V!~-CV!~-~!~-<`!~-%W!~-T3O!~-R`O2S3X!~-/3P!~-1V!~-~!~-La!~--]!~-Ya!~--]!~-O1!~-JaQ1b!~-&Y!~-+3RQ3YQ1b!}~'Z!}~4f!}~-a!}~;[!}~&ZQ3[!}~'b!}~Cf!}~-a!}~@f!}~-a!}~`f!}~-a!}~Of!}~&\!}~&a!}~A\!}~'!sN$S3]!}~C]!}~~!}~<e!}~%^!}~UW!}~ReO2S3_!}~0X!}~1]!}~~!}~91!}~5f!}~-a!}~Yf!}~-a!}~nc!}~'fQ1g!}~&`!#=-/9O1S3aQ3`Q1g!~-'b!~-4i!~--f!~-;c!~-&bQ3c!~-$a!sz'!~->i!~--f!~-@i!~--f!~-`i!~--f!~-Oi!~-&d!~-&f!~-Ad!~-'!sN$S3e!~-Ce!~-~!~-<h!~-%f!~-U^!~-RhO2S3g!~-0_!~-1e!~-~!~-Li!~--f!~-Yi!~--f!~-wiQ1j!~-&h!#=-+aQ3hQ1j!}~'i!}~4Q!}~-i!}~;j!}~&iQ3j!}~'j!}~CQ!}~-i!}~@Q!}~-i!}~`Q!}~-i!}~K2Y!}s&i!}s@!#uh%p!sN&S3k!}sCk!}s~!}s,6!}]Uf!}]K2>!}R0g!}R1k!}R~!}RLQ!}R-i!}RYQ!}R-i!}Rig01]W!#^9,QQ1k!}T&l!#<\-!#\f$lQ1k!}Y%!}V32w!}V-Q!}V9O2g01^1Q1XfR!t8%fSO1Q2Bg01_PS3mQ1Tg01`hS3ng01bA!t9$!s$$Q!sC$fQO1O1S3of3Q29Q18!te$g01cX!ss,O2!#r5%Og01e1Q3oO1!tH$fHO;!u`&!#uD$J!$$,'Q2BO1O2!sr$fdS3p!s\%3Q1Qg01h<S3q!t/,Q3oO3O4!|T'!$#`$>!#3h%!t,'TQ1J!x/%p!u2&!uB$S3r!s~&Q!sy%U!sy&r!$<?$012>f0!tE%iVQ1QO1O6!s|,SQ1R!sx,R!sx%s!sx1T!sx&s!$Qy&!ta-!#x-,SO!#x-'3t!u9$SQ3H!t$%Q!wF$j7!#xw%SO1fUO2S3uO1S3v!wX&!sV$g01kPQ2A!s%7BO!$9A03wg01lhQ3w!#76$!sf&nFg01o^g021!$3g$22WQ3vO1Q1>g0240Q2G!#|f+g024M!tf&UO1fWO2Q1nQ2j!#vz'O2i2I3ridi2J3offn011240003!{w$012I12J!u9%U!yW$O3!$@^$e!vJ&!v-&kQ3uO1O4ei2K1W!}P$K!s+%O3OGi2L2WM!s6$Li2M2MU!s2$Mi2N3_!#j~%Ni2O2X6!s2$Oi2P2X!$7B$P!$61$n2!#]5%10121!}|/i2Q2X!x}%Q!sR+1!sR;R2X3!s2$R!sRES2X!#90$S!sRET2X!#51$T!sRC!uFEU2_!#mk$U!sR?2!sR$V2Hv!sR$Vi2W2MR!s2$Wi2X1!s=%X!s+$6i2Y2st!s2$Yi2Z<CEIL_RANGE__!sq$Zo").
Qed.

Lemma rmrep_set_unmap_seq : forall st m i v,
  rmrep st m -> 0 <= i < 32 ->
  rmrep (upd_ctx (fun c => set_unmap_seq_map (<[i := v]> (c_unmap_seq c)) c) st) (write_to_mem m (wa (RCTX + 848 + i)) [b8 v]).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m i v MR Hi. pose proof MR as (_ & (X1 & X2 & X3 & X4 & X5 & X6) & _).
  pose proof (munch_write [(RCTX + 848 + i, RCTX + 848 + i + 1)] m m (RCTX + 848 + i) [b8 v] (munch_refl _ m)
                ltac:(unfold RCTX; lia) ltac:(cbn; unfold RCTX; lia) ltac:(cbn; lia)) as MU.
  pose proof (wmono_write psegs m m (wa (RCTX + 848 + i)) [b8 v] (wmono_refl psegs m)) as WM.
  eapply (rmrep_ctx_frameW st _ m _ _ MR MU WM); try reflexivity.
  - rctx_same.
  - right. split; [reflexivity| rctx_same].
  - right. split; [reflexivity| rctx_same].
  - right. split; [reflexivity| rctx_same].
  - left. rewrite unmap_seqs_set by lia. replace (RCTX + 848 + i) with ((RCTX + 848) + i) by lia.
    apply (u8arr_write psegs m (RCTX + 848) (unmap_seqs st) i (b8 v)); [exact X4| rewrite unmap_seqs_length; lia].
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
  pose proof (round_up_pg_ge (r_len r)) as RU. unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in RBC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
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
