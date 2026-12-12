(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Malloc/MallocKit_A.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep SFModel ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocRep F_malloc_free F_malloc_fast F_malloc_enframe MallocTree MallocFacts_A.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl Monad Prog.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_MallocKit_A () := KReplay.lz_vm "##L4C99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only6M!s9$7CeilWinAceil_window_holds!t6y;!t6-I47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>t!sB<3pow!s}@2!sD=8positive!sKI3C!ul78eq_ind_r!v282eq!vL49Datatypes4list00I45stdpp9bitvector;definitions2bv00!uY>N02C4ELinuxProcessSemantics?!s<26BvBase=Z_to_le_bytesK!tl;3nat!v8/!sE71K!uRA2C!uR@7!tX$bv!xM<6modulo!xm=div!tQB!yn=6shiftr!t'=add!|xj3Lib3Mem<!ug&8_modK!yH;!u%=7mod_mod!sG<>pow_pos_nonneg!zS84True!}`>:pow!sf9!vz,:comparison!sp>7!sL%eI4!sG&9micromega:ZM!s1';!s\%!v|$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula07!sh6=Ring!t]+7!sQ'0C!su;5eKind!~6=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op2!~3?!uO$1!v6<8B!t\&C!x_@CZ!sT$Checker_sou!vk?bool!#5X-!sF81!t@A=!t@0C!y[<4f!xF5!|C%5False00!#8S+7Classes9MorphismsMtrans_co_eq_inv_impl_m!sE&!s`5?Relation!s6&=eq_Tran!#9g$!t8?@reflexive_proper!sS?:respectful!sM?I!sz,!t+0xy!s\?J!sR,eq_dom!sc,!ugE<eq_R!sU=!t4,?eq!u_&!t`EN!sx+_partial_app!wM,!#4[:?!#8]$_div_pow2!|;I3!},E3!tA<=!tA&!#:#%!#;r?;bv_unsigne!#:4n6MState<!t%'_lit!#7%?2!#4eE8!sJF5!vWE!wIJ!spF7!#3E;6option02!#>$q3le4!#Hup9!s,%Rep2wz!t%|b8".
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Section WithCeiling0. Context {CE__ : Ceiling}.
Lemma ticks_ok_upd_meta st g f : ticks_ok st -> ticks_ok (upd_meta g f st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros T; exact T. Qed.
Lemma ticks_ok_wr16 st p v : ticks_ok st -> ticks_ok (wr16 p v st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros T. unfold wr16. apply ticks_ok_wr8, ticks_ok_wr8, T. Qed.
Lemma s_regions_wr8 st p v : s_regions (wr8 p v st) = s_regions st.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). reflexivity. Qed.
Lemma s_groups_wr8 st p v : s_groups (wr8 p v st) = s_groups st.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). reflexivity. Qed.
Lemma conc_havoc st p n q : conc (havoc p n st) q = conc st q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold havoc. destruct (n <=? 0); reflexivity. Qed.
Lemma conc_set_size p e n b st q : conc (set_size p e n b st) q = conc st q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold set_size. destruct (5 <=? _); destruct (negb _); reflexivity. Qed.
Lemma conc_enframe_at st g k n off q : conc (fst (enframe_at st g k n off)) q = conc st q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold enframe_at. destruct (negb (off =? 0)); cbn [fst]; rewrite conc_set_size; reflexivity. Qed.

Lemma le4_bytes : forall v, 0 <= v < 2^32 ->
  le4 (wz v) = [b8 (v mod 256); b8 ((v / 256) mod 256); b8 ((v / 65536) mod 256); b8 (v / 16777216)].
Proof. ltac2:(KReplay.run1z (kr_t_MallocKit_A ()) [] "##ZPp%1p%2p'2g0000p,4CE__O1g001X!s4/3:S10g003XS11g0043S12g004OS13f0O!s2$mS14f0g005IS15g005fS16g006DS17g006iS18O1O1S19Q16Q17!s%1!sB$O1S1:!s,%;O1S1<O2S1=O2O2S1>g007NS1?Q10f1Q!ta$7lS1@g008FS1Ag008fg009IS1BQ1:O1S1CO1S1DO1S1Eg009gS1Fg00:dS1GQ!s%'g00;C!tL%O1S1H!uI&;bS1IQ1Dg00<BS1JQ1Cg00<hS1Kf2!u81!tz$L!se%MO1S1N!u%%OQ!sh$Q!sc$Q1Kg00=HS1Pf2Q1NO2S1QQ!sQ'R!sQ2Q!sL%!vF5!s%+M!u%'!u1,SO1S1TO2S1U!t#+V!t#1!s|CS!s|3O1S1WO2!v1$=eS1XQ!vn%YO3!s$%S1ZO3i201zpB0120Q!wh$g00>ES1[f1g00>eS1\!tE$!w[$]Q1]O2S1^O2S1_Q10Q1@Q1E!tw/f!u2$`!u21[f2!s`$O2S1a!sT00O2S1b!sT30!sT&Q!t{,Q1ZO3!tv/Q1[f1Q1\Q1^!td&cO2S1d!td4!tZ+a!tc6^!tc%e!sA'b!tA$S1f!tD<Pf1Q15Q19!tD&gO2!tA=!uP+e!tJ6c!uY+S1h!t>G!w=$i!t>?!yA-g!uP%j!tY-!t3H!td&!t0;j!t96i!sY%!vR70g00?Bf0Q1Kf0!|J&k!tD'k!t5'!sE$1!sE&lf0!sf'g00@^S1m!sT%O2!|m$k!sN$g00A8!sy$g00AYS1n!u4$<O2S1oQ14Q13Q19O2S1pQ12!s4$<O2!s?'=O2pB1000S1q!s/'r!sN'!s\$sg00BAS1tg00B]S1u!t,%f1!tj$000i212Ha!tv$1S1vQ1sQ1t!si'!t-+pB1!sF$wf1Q1mg00CAg00Cg!t7'O2Q1peS1xO1S1yQ1qQ1Xg00DHS1zO1Q1AQ1zO1g00E4S1{Q10!s3%RS1|!s3'F0g00FTS1}!s8'G?S1~g00G^S20Q!ve$H>S21g00H^S22Q!sQ&Q1~Q!sG$Q!sB$IBS23!wy%ImS24!w<$!w1%JPQ!s6&3O2S25O4g00K7S26O7O6g00KW!s{+21O2S27g00L9f0f2!un%LkS28g00MKS29O2Q1@Q!s6%kf0f2O2Q29O3dg00NW!t6%f1O3O4S2:i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4!yg'NQ13O3g00O6!wQ%f0i257__arith!sR$5i266__sat1!s6$6i27!s6%0!s6$7!s<%O3O6O3i281x!x]$8!zu'!|d%!{o%kO2O3!x\$8!sB'`Q1O!tP%SS2;!|[$@Q1EO1S2<g00PM!s3&=!#5h/!w#$>!|t33!|'%2?O2S2@!sD6TO2S2AO2S2B!sD6W!#3q+2CO3S2DO3S2EO3!sR1K!t6&O2S2FQ2EO3S2Gg00Q=S2H!sN$EQ1Ei291l!ua$9S2Ii2:1a!s4$:S2Jg00QjS2KQ1DQ2I!v$%O1S2LQ2K!sd%Q2<Q2<O4S2MO4S2Ng00RQS2OQ2JQ!s4$SGS2P!sf&2MQ2P!s^+g00T>!vS$O4O4S2QO3S2!#<n%O1S2SQ2>Q2Ff0Q2EQ2Eg00TmS2T!sc$EO2O:!ud&2F!um2Q2?!un+U!sB4A!sB+VQ!v\%WO3S2XO3S2YQ2YQ!t1&YO2S2ZO9i2;5lemm!~{%;!{F$1!y''!s|%QO2Q1RO3Q!y-%2<Q2=Q2G!tn32UQ!wp%[O3S2\g00UYS2]!v;'L!v>$SQ!wb%2I!#4x%2^Q2NQ2OQ!s/&QO3Q2SO4S2_Q2F!t|$DQ2FO2S2`!vH$[Q2H!wE%Q2R!sw$@Q2Uf0Q2D!s%$!uU%DO2O:O;Q!uj&ZO9!uV'Q1Q!uW3UO2Q1V!uW3\!s`$!u65!tf%`!tX$X!sG:U!u/'UO2!td$W!u+4BQ2Vf0Q2C!s%$!u+%C!u+%!u-:UO1Q1m!yw$ZO2!s$%i2<1E!~X$<Q1dg00VTS2af1Q1cQ1oQ1rQ1vQ1wQ!#7U&Q!#7P-Q!#7K%Q!#7F%Q!#6l8Q23Q10Q25g00W=S2bg00WdS2c!s<$!s+%!#6n$]O2S2dQ2dO3S2e!s-$O4Q26O7Q27Q2:!#5l$!#5`$!#5W&!#9z$cO2f!#4v$5!#4v$!#5&2Q1_Q!uO%^!uOuQ2bQ2e!tyJ^!tyE[f1!v'&f!u'&]!u'zd!u'J]!u'?S2g!u-&Q1_!sR$g00XGS2h!w6&]Q2gO4!sH%2f!sH$Q!sC%]!sC/!#Bb$FQ1Hf1O2!#4I0l!s73K!#CO%NO!#Km%2i!sI;T!sI+j!sI3!sF$WO2S2kO!#HP-O3eg00XnQ1BQ1LO1S2lQ1JQ2lf1!#K+%YXf1!w[1!#Bs$6!sV&mO2Q!#Bm'!s4%!#Bm$5Q19!s7$S2n!#Bx'2o!s/%!#B8&u!sK%!#B`+!#BZ$!#BW/!se,!#BW$Q1yQ2of4Q1xO1!y7$0!y:3g00[7Q10!v~%!#B4'[U!#A\9\9S2p!y\9!ysDg00\]!tR$8O2S2q!z$&S2r!scBqg00]@S2sg00]gS2t!#3$,9O2S2u!w\$;O1!~}+O7g00^JQ2!{^$!u$:!tFDQ2sQ!t<&uQ2l!t+-O8!|/;i2=4__x1!wf$=!tr$>Q11!wi%!w,%4f1!wr$!wt0=f0f8f7O!ss%5i2>!#Bk$!s}%>!|s5i2?!sH%!sX%?!sN%O2!|G'g00^lg00`?f1O1O1!{N%g00aZS2vQ1l!s9'Q2vQ2i!s40j!s40kO1!{p1i2@2Hv!uX$@i2A1!s1%Ai2B<CEIL_RANGE__!t`$Bo").
Qed.

Lemma lowbit_facts : forall v, 0 < v < 2^32 -> exists k, 0 <= k < 32 /\ lowbit v = 2 ^ k.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros v Hv. destruct (lowbit_pow2 v ltac:(lia)) as (k & Hk & E & Hle). exists k.
  split; [|unfold lowbit; exact E]. split; [exact Hk|].
  destruct (Z.lt_ge_cases k 32) as [?|GE]; [assumption|].
  assert (2 ^ 32 <= 2 ^ k) by (apply Z.pow_le_mono_r; lia). lia.
Qed.

Lemma b8_of_byte : forall x : byte, b8 (bv_unsigned x) = x.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros x. unfold b8. apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range. Qed.

Lemma byte_range : forall x : byte, 0 <= bv_unsigned x < 256.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros x. pose proof (bv_unsigned_in_range 8 x) as H. unfold bv_modulus in H. cbn in H. lia. Qed.
End WithCeiling0.
