(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefInflate2.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ItableMem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ItableMem2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ISLayout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import InffastModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import InffastCtx.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import InffastMem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import BvAux.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import Inflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefUpdWin1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefInflateInit1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RefInflate2 () := KReplay.lz_vm "##E-I47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z6modulo!sF<3sub!sC=powK!t`?2!sD=8positive!sKI3!t6@1!tq<7div_mod!u:=addC!vV73not!s\=mul!sC=div!sC<=mod_pos_boun!te=2lt!x<83and!x=>2le!tHAneg!tH25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL4!tA3>pow!uc$nonneg!uH84True!uI>:pow!sf&K!sf19Datatypes4list02I4!sj&9micr!u$$:ZM!s1';!t#%Proof00K!sRM3!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!{U@!t_L2!vP<3nat!sEC1!vBN2!taK5!sOK7!tLN1!y0B1I!sFA!x|76VarMap1t!w58!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!vOC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!x~8!t|37!sJF4K!uHL1!|7>5PExpr!t@8!sI2!|\?N!zyF3Op2!yz?!v\$!sF=6option!t78!tx24!sIE!#;uG!vVF3!sIE5!v8I5!xbF!sqJ3!{$<8B!sq&!sH6!~u-CZ!sT$Checker_soundK!#9m62eq!~u?bool00K!sFA1!tZA=!tZ0!sR6!~g&4f!}R5!ts%5False00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z:SymEx2Expr6szwrap".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Local Ltac sxlia := unfold szwrap; change (2 ^ (32 - 1)) with 2147483648; Z.to_euclidean_division_equations; lia.
Lemma szwrap32_congr : forall x y, (x - y) mod 2 ^ 32 = 0 -> szwrap 32 x = szwrap 32 y.
Proof. ltac2:(KReplay.run1z (kr_t_RefInflate2 ()) [] "##\[p%1p%2p'2g0000S10Q10g000NS11!s1&hS12g001HS13f1f0O!s4$eg002BS14g002`S15g003ES16O1O1S17Q14Q15!s%1!sB&8O1S19!s2%:O1S1;O2S1<!s~$3jS1=O3g004HS1>g004iS1?f2!sv7!s%b:O1!s$US1@O1S1AO2Q!u%&5FQ!vJ$Q1<Q1=O3S1BO1S1C!s<'?f3Q1AO2S1DQ1?g005_S1EQ1<g006<S1FQ1D!sr$O2Q12!s3,O3pB1000g006YS1G!s@'g007@S1HQ1=!s6$S1Ig007\S1Jg0087S1K!sA$2Q1?f4!tI&L!sQ&MO2Q1HQ1M!t3&!t1+8SS1NQ!sN&!sI$!uD$2S1OQ1J!s7'!sz$5!sz&P!sz&QO2Q1KQ1Q!sW$!sz-9:S1RQ!sN&Q1B!v0'FQ1?f6!sl&S!sD&=!uf-9`S1TQ!sA+!s_+!tM$7!s_&U!sD&U!s_'!t#$!s<'!sT'8!sT&V!s>,>Q!s4+!wk-9!sO&WQ1?Q!wf$!sv$W!wa/W!wa2Q1G!s;'Q1I!vF$!wB-:!sx&X!vF&Y!vw&Y!wB0Q1NQ!sI&Q!w25;!sj&Z!sj&[!w2&[!w20Q1RQ!sI&!w,3<!sg&\!w,3Q1TQ!s<+!w$1=!sZ&]!sD&]!w$0]!w$2>Q!{t+!v}'3f@f?!s:+!w'+3fAf@O2S1^!w&1^!w&/^!w&7^!w&93fBf!tx$_!v=&`!w%&`!w%5_!w%93fCfBO2S1a!si&b!w$&b!w$5a!w$63fDfCO2S1c!w#8c!w#63fEfDO2S1d!sC&d!v~0d!v~03fFfE!v},g00:FQ17Q1;!ua&=Q17!u%&=!s<&I!st%!sz'K!sK'S1eg00:nS1fg00;J!sn%f1O3pB0000i202HapB0120Q1eQ1f!sc'<!u~'pB1!sC$!s%9g00;nS1gg00<NS1hg00=:S1ig00=fS1j!sI%>OS1k!s1%?8!s-&Y!#8l$2S1lg00@7S1m!s@%@`S1nQ!s%7g00A?S1o!#7<$pO1S1qO1S1rO1S1sO1S1tO1S1uO1S1vO2S1wO3Q!tR$Q!tM$Q1lQ!t4$Q1sO2S1x!sE,!s<%pO2S1y!sY:nQ!tH$2S1zO3!s;'oO2S1{O3!s$%g00A^S1|Q!uo'BJ!s-%C3!sT$!#:o$@O1O1O2Q1{O3S1}!tQ1nQ1v!t4%~!s?1uO2!s71tO2S20!s:'x!u+:qO2S21O3Q1y!tt'!tx&C\S22!};%gQ1hQ1i!si'w!s{=yO3S2!vT+zQ!ur,Q!um'Q!uI,!s]+~!w0,w!sC320!wM3r!ua+21Q2!u+-O3Q!u%%g00DHQ1hO1!uC&Dh!s4$g00EHS24!sb$!s+,g00EfS25Q10f8O2f4g00FDQ10O1O4f2Q!s@%6O2O4f1!s_'!s:$5O2f3!s2&7O2O4O!sb$b!sb$g00G@S26g00GdS27!s;'HOS28g00HnS29Q29g00INS2:Q26Q!sL&Q28Q!sB$Q2:g00In!s?:JRS2;!sB:K6S2<!uT%Ka!s-%LDS2=!vb$7!vC$Lg!#A'$3S2>g00MES2?Q!sH&=O2S2@!uF$MlS2AO7O6S2Bg00NLS2CQ29O1Q!tK9Q!tF'NnS2D!s1%OQS2E!t#$8O2S2FQ!s4&5g00P4S2G!#D<%O2S2HO3Q2?g00PYS2I!sf%Q<S2J!w?$>!sa'9O2O3!s3&!sf'2S2KO3O4Q!u#$8Q!tw+!vy8!s=<!uM>Q2@g00Q_S2LQ2>!t8&S2M!t9'g00RFS2N!t#ZRjS2O!v;+!uK+P!t7&!shBPQ!td/!ux_BQ!xRGQ!we$Q2H!yL'AO2S2Q!x-$!sB'!w|12GQ!xZ-O3Q2P!wvf!wD+Q!w?YQ!w:,6O2S2R!w5IR!w5~!w5?FQ!w&C!yQ'!w&&R!w&O!tO@K!tD$@!v>+!u+HD!vL'!u+'!s7%P!s7$!tg+!s$,g00SQ!sw,:O2g00T3f0f!s/$eg00U?S2Sg00U_S2TO2Q11Q!s6$V?f0f2O2Q2TO3dg00V!#9?$=f1O3O4i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x3!s4$6i274__x4!s4$7i284__x5!s4$8i294__x6!s4$9i2:4__x7!s4$:i2;4__x8!s4$;!ty$!s%8Bg00WJ!#BR$S2U!#Gh+4f6O2!#Ge'f8O2f3!#GS-!#GH+f3O2Q1Hf3!#G20!ss,V!sm,9O2S2Vf4!sp:4!sp%4!sp@2Vf5!sf/1Q10f7Q1=O3!u5,!#O\$Q13!#O,%!sU'!s+D124!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;f0f4f;fIfBfJf3f:fAf9f?f@fFfGfHO>i2<7__arith!xg$<i2=7__sat15!s7$=i2>!s7&6!s7$>i2?2r1!s2$?i2@2q!s2%@i2A3H14!s3$Ai2B3H13!s3$Bi2C3H12!s3$Ci2D3H1!sZ%Di2E3H10!s3$Ei2F2r!s2%Fi2G2q!s2%Gi2H2H9!s2$Hi2I2H8!s2$Ii2J2H7!s2$Ji2K2H!to%Ki2L2H!u4%Li2M1r!s1$Mi2N1q!s1$Ni2O2H!tx%Oi2P2H!tw%Pi2Q2H!tv%Qi2R2H!tu%Ri2S2H!t\%SQ!#[U&WgS2WQ1;!}'%!s0$1O2O3ei2T1H!{=$Ti2U1y!s1$Ui2V1x!s1$Vo").
Qed.
Local Ltac sxeq := f_equal; first [ sxlia | apply szwrap32_congr; sxlia ].

Section Leave1.
End Leave1.

Section Leave2.
End Leave2.

Section Leave3.

End Leave3.

Section Leave4.
End Leave4.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
