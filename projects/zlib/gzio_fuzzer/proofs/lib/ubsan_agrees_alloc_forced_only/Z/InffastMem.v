(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/InffastMem.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ItableMem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import BvAux.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_InffastMem () := KReplay.lz_vm "##;aI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>t!sB<3pow!s}@2!sD=8positive!sKI3C99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1Z:InffastMem8pow2_pos!uX<>pow_pos_nonneg!wA84True!wB>:pow!sf&K!sf19Datatypes4list01I4!sj&9micromega:ZM!s1';!t#%!us$!xu4!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A!uvG3!sj<6option02!wk<8B!sl&C!z\@CZ!sT$Checker_soundK!|>72eq01!xb=bool00K!sFA1I!t$;0!ttA=!tt0C!{l<4find!~1<Bdiv_lt_upper_bou!sR>3sub!xzI5C!uK76eq_!tZ?3add!~J@3!sD@!zfJ!{XF!{1F4!u<=mul!sC<9pow_add_r".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma pow2_pos : forall n, 0 <= n -> 0 < 2 ^ n.
Proof. intros n Hn. apply Z.pow_pos_nonneg; lia. Qed.

Lemma shiftr_lt_pow2 : forall h b n, 0 <= h < 2 ^ b -> 0 <= n <= b -> h / 2 ^ n < 2 ^ (b - n).
Proof.
  ltac2:(KReplay.run1z (kr_t_InffastMem ()) [] "##M,p%1p%2p'2g0000S10Q!s%$g000NS11g000iS12g001ES13f2O!s2$cS14f2g002?S15g002\g003:S16g003_S17O1O1S18f1O2O2O2Q11Q12Q13f1O2S19Q12f1f!sA$g004D!st$5aS1:Q18f3O2S1;Q14Q13Q18O2S1<!se&4O2!s>'5Q18f5O2S1=O2pB1000!s+%S1>!sT%!sb&?g006IS1@g006eS1AQ18f6f1O3pB0000i202HapB0120S1BQ1?Q1@!sh'!t4$6O2S1C!t4-!sP$D!uL,6!te$f6Q1=O2!s:&!ti$Ef3!s5&!tY$FQ14f9!s|&!s8$GO2S1Hp-!w>&7IS1Ig007iS1JO1g008US1KQ!s3&95S1LQ10!ve%Mg009SS1NQ10!sE$:1S1Og00:US1P!s;';@S1Qg00;_S1RQ1Rg00<?S1Sg00<_S1TQ!sQ&Q1QQ!sG$Q!sB$=CS1U!sB;gS1V!u#%>R!yJ$!wy$Wg00?5S1Xg00?\S1Y!sA$7O2S1ZO4g00@?S1[O7S1\g00@_S1]!t/7f3O6O7g00ACS1^Q1RO1Q1\O8g00Ae!sW,SO2S1_g00BGf0!yW$C9g00CSS1`g00D3S1a!yu$DSS1bQ!s;%mf0f!zN$aO3dg00E!tr%3f1O3O4S1ci214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!yT$4i254__p!s4%5S1d!xF%!y>,0O2f1O2Q19!ya-4!s+$5S1ef0Q12f9f:O2f9f7O3i267__arith!t>$6i272H0!t-$7i281H!s1$8f1f0O2n20010!s#$12!s/&i296__sat0!sg$9i2:!s6%1!s6$:!|^2!}I'F8f5!s9&!xI$f!s3%g00FdS1gf4!s=%hO2S1iQ1;Q1>Q1BQ1DQ!}y%!|@$jQ!}n+7!t6,!{X$k!}g1l!}''!}R$9!}R,!}L'm!}L69O2S1n!}L3o!w4,!sG$pQ1HQ1kf6!s;&;O2S1qQ14f<!sn&;O2O2S1r!wp$I!|y$Q!}%&Q1MQ!|m&Q1O!zk7Q!|39Q!|-$Q!{y$GAS1sQ1ZO4Q!{d%tQ!{=+tO8Q1_Q1c!z-%!yz%!yq%!yi%!sl$4!yR&!s0&1!uj04f0!u?&<O2S1uf9O2!yC';2H!zK%;!yI%!y>=!y4%!y&%i2<!y:%!sn%<i2=!s6%3!s6$=g00GhS1v!tj$!y,&HDS1wf3Q!y%%xO2!u/%f6f0O2i2>1z!tP$>!yB1jQ1lQ1mQ!w|&!wr%bQ10f9Q1wf8Q1gf9!#6#$yO2O3f6Q1qQ!wq&!wt4g00Ha!s>$LQ1!~F$f1g00I?!we$O4S1z!x<,!w}@Zg00I]g00JD!s6$!#3+$6Q17O1O2S1{g00Jg!sQ%Q1{O3S1|O3!xO&!x?Ai2?4__x2!s4$?!u?'!uj$0Q1wf1Q1gf0!#<#%3!#3#,?f0f<f=!xK'!xEU!x;%!x1%!t@&4Q1xO3Q!x9$f5!wy&7!ye&0O2O2!w|'!~4$4O2!~1$E!~&'C!#<h0!}|07!}|3!}y67!t1%!}v,!t7&7!t7&F!t7'n!t7>:!t7F:O2S1}!t:3!#3/&!#5\$f:!t6$Q14f;Q1}O2f7!sF&!|g$~Q14f=Q1u!{B&!#335z!#33`ZQ1sQ1{!#3-&20!#3-'20!#3-B!ye14!yX%Q14!#BE$!#9d3?!#3;'>O2f?!v`%!ymgwf4Q1gf5f4O2O2f0O6!s@$7g00KJQ1fQ1iO2g00KgQ18f3Q1h!~pFF!~V,dQ!#;m&!{r$f<f:!u1k!tUD!yf%yO2!t]'!#=u&!xyX!#BW7Q!#AI94O6!ySB{Q1X!#9[+O7!#9Z+!#:?@!s]$|!s]'!y|H!s+$5!us-1f2!#IH$0!#Ic$!vG%g!#IY&!z<5!#A$$f0Q1~f<f=f:O4!x2gO5O6O5!s2$8i2@2Hn!sp$@i2A2Hh!s2$Ai2B1!s=%Bi2C1b!s1$Ci2D1!sG%Do").
Qed.

Lemma mod64_id : forall a, 0 <= a < 2 ^ 64 -> a mod 2 ^ 64 = a.
Proof. intros a Ha. apply Z.mod_small. exact Ha. Qed.
Lemma mod32_id : forall a, 0 <= a < 2 ^ 32 -> a mod 2 ^ 32 = a.
Proof. intros a Ha. apply Z.mod_small. exact Ha. Qed.

Lemma land_ones_mod : forall h n, 0 <= n -> Z.land h (2 ^ n - 1) = h mod 2 ^ n.
Proof.
  intros h n Hn. replace (2 ^ n - 1) with (Z.ones n) by (unfold Z.ones; rewrite Z.shiftl_1_l; lia).
  apply Z.land_ones. exact Hn.
Qed.
Lemma land_ones_range : forall h n, 0 <= n -> 0 <= Z.land h (2 ^ n - 1) < 2 ^ n.
Proof. intros h n Hn. rewrite land_ones_mod by lia. apply Z.mod_pos_bound. apply pow2_pos. lia. Qed.

Lemma code_op_eq : forall v, code_op v = v mod 256.
Proof. intros v. unfold code_op. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma code_bits_eq : forall v, code_bits v = (v / 256) mod 256.
Proof.
  intros v. unfold code_bits. change 255 with (Z.ones 8). rewrite Z.land_ones, Z.shiftr_div_pow2 by lia. reflexivity.
Qed.
Lemma code_val_eq : forall v, code_val v = (v / 65536) mod 65536.
Proof.
  intros v. unfold code_val. change 65535 with (Z.ones 16). rewrite Z.land_ones, Z.shiftr_div_pow2 by lia. reflexivity.
Qed.
Lemma code_op_range : forall v, 0 <= code_op v < 256.
Proof. intros v. rewrite code_op_eq. apply Z.mod_pos_bound. lia. Qed.
Lemma code_bits_range : forall v, 0 <= code_bits v < 256.
Proof. intros v. rewrite code_bits_eq. apply Z.mod_pos_bound. lia. Qed.
Lemma code_val_range : forall v, 0 <= code_val v < 65536.
Proof. intros v. rewrite code_val_eq. apply Z.mod_pos_bound. lia. Qed.

Section WithSegs.

Definition tab_u32 (f : Z -> Z) (n : nat) : bool :=
  forallb (fun j => (0 <=? f (Z.of_nat j)) && (f (Z.of_nat j) <? 4294967296)) (seq 0 n).

End WithSegs.
