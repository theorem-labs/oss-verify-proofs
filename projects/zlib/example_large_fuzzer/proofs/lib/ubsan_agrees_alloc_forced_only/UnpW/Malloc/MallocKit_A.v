(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Lib Require Import Tac Image. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Lib Require Import SysStep SFModel. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocRep F_malloc_free F_malloc_fast F_malloc_enframe MallocTree MallocFacts_A.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl Monad. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Spec Require Import Prog.
Import ListNotations.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_MallocKit_A () := KReplay.lz_vm "##L}C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only6M!s9$7CeilWinAceil_window_holds!t?~lWin;!t?-I47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>t!sB<3pow!s}@2!sD=8positive!sKI3C!ul78eq_ind_r!v282eq!vL49Datatypes4list00I45stdpp9bitvector;definitions2bv00!uY>N02C4ELinuxProcessSemantics?!s<26BvBase=Z_to_le_bytesK!tl;3nat!v8/!sE71K!uRA2C!uR@7!tX$bv!xM<6modulo!xm=div!tQB!yn=6shiftr!t'=add!}%s3Lib3Mem<!up&8_modK!yQ;!u2=7mod_mod!sG<>pow_pos_nonneg!z\84True!}i>:pow!sf9!w',:comparison!sp>7!sL%eI4!sG&9micromega:ZM!s1';!s\%!w,$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula07!sh6=Ring!t]+7!sQ'0C!su;5eKind!~?=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op2!~<?!uO$1!v6<8B!t\&C!x_@CZ!sT$Checker_sou!vk?bool!#5a-!sF81!t@A=!t@0C!y[<4f!xF5!|C%5False00!#8\+7Classes9MorphismsMtrans_co_eq_inv_impl_m!sE&!s`5?Relation!s6&=eq_Tran!#9p$!t8?@reflexive_proper!sS?:respectful!sM?I!sz,!t+0xy!s\?J!sR,eq_dom!sc,!ugE<eq_R!sU=!t4,?eq!u_&!t`EN!sx+_partial_app!wM,!#4[:?!#8f$_div_pow2!|;I3!},E3!tA<=!tA&!#:0%!#;{?;bv_unsigne!#:=w6MState<!t2'_lit!#72?2!#4nE8!sJF5!v`E!wRJ!spF7!#3N;6option02!#>:z3le4C:!t&q4UnpW!#IF%9!s,%Rep2wz!t7~!t7/b8".
Open Scope Z_scope.

(* [comment removed for export] *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(* [comment removed for export] *)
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

(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma le4_bytes : forall v, 0 <= v < 2^32 ->
  le4 (wz v) = [b8 (v mod 256); b8 ((v / 256) mod 256); b8 ((v / 65536) mod 256); b8 (v / 16777216)].
Proof. ltac2:(KReplay.run1z (kr_t_MallocKit_A ()) [] "##ZPp%1p%2p'2g0000p,4CE__O1g001a!s4/3LS10g003jS11g004ES12g004aS13f0O2g005?S14f0g005[S15g0068S16g006VS17g007;S18O1O1S19Q16Q17!s%1!sB$O1S1:!s,%;O1S1<O2S1=O2O2S1>g007`S1?Q10f1Q!ta$8>S1@g008XS1Ag0098g009[S1BQ1:O1S1CO1S1DO1S1Eg00:9S1Fg00;6S1GQ!s%'g00;U!tL%O1S1H!uI&<4S1IQ1Dg00<TS1JQ1Cg00=:S1Kf2!u81!tz$L!se%MO1S1N!u%%OQ!sh$Q!sc$Q1Kg00=ZS1Pf2Q1NO2S1QQ!sQ'R!sQ2Q!sL%!vF5!s%+M!u%'!u1,SO1S1TO2S1U!t#+V!t#1!s|CS!s|3O1S1WO2!v1$>7S1XQ!vn%YO3!s$%S1ZO3i201zpB0120Q!wh$g00>WS1[f1g00?7S1\!tE$!w[$]Q1]O2S1^O2S1_Q10Q1@Q1E!tw/f!u2$`!u21[f2!s`$O2S1a!sT00O2S1b!sT30!sT&Q!t{,Q1ZO3!tv/Q1[f1Q1\Q1^!td&cO2S1d!td4!tZ+a!tc6^!tc%e!sA'b!tA$S1f!tD<Pf1Q15Q19!tD&gO2!tA=!uP+e!tJ6c!uY+S1h!t>G!w=$i!t>?!yA-g!uP%j!tY-!t3H!td&!t0;j!t96i!sY%!vR70g00?Tf0Q1Kf0!|J&k!tD'k!t5'!sE$1!sE&lf0!sf'g00A9S1m!sT%O2!|m$k!sN$g00AS!sy$g00B4S1n!u4$<O2S1oQ14Q13Q19O2S1pQ12!s4$<O2!s?'=O2pB1000S1q!s/'r!sN'!s\$sg00B\S1tg00C8S1u!t,%f1!tj$000i212Ha!tv$1S1vQ1sQ1t!si'!t-+pB1!sF$wf1Q1mg00C\g00DB!t7'O2Q1peS1xO1S1yQ1qQ1Xg00DcS1zO1Q1AQ1zO1g00EOS1{Q10!s3%mS1|!s3'FKg00FoS1}!s8'GZS1~g00H9S20Q!ve$HYS21g00I9S22Q!sQ&Q1~Q!sG$Q!sB%]S23!wy%JHS24!w<$!w1%JkQ!s6&3O2S25O4g00KRS26O7O6g00L!s{,21O2S27g00LTf0f2!un%MFS28g00MfS29O2Q1@Q!s6$NFf0f2O2Q29O3dg00!z;&3f1O3O4S2:i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4!yg'NQ13O3g00OQ!wQ%f0i257__arith!sR$5i266__sat1!s6$6i27!s6%0!s6$7!s<%O3O6O3i281x!x]$8!zu'!|d%!{o%kO2O3!x\$8!sB'`Q1O!tP%nS2;!|[$@Q1EO1S2<g00Ph!s3&=!#5h/!w#$>!|t33!|'%2?O2S2@!sD6TO2S2AO2S2B!sD6W!#3q+2CO3S2DO3S2EO3!sR1K!t6&O2S2FQ2EO3S2Gg00QXS2H!sN$EQ1Ei291l!ua$9S2Ii2:1a!s4$:S2Jg00RES2KQ1DQ2I!v$%O1S2LQ2K!sd%Q2<Q2<O4S2MO4S2Ng00RlS2OQ2JQ!s4$SbS2P!sf&2MQ2P!s^+g00TY!vS$O4O4S2QO3S2!#<n%O1S2SQ2>Q2Ff0Q2EQ2Eg00UHS2T!sc$EO2O:!ud&2F!um2Q2?!un+U!sB4A!sB+VQ!v\%WO3S2XO3S2YQ2YQ!t1&YO2S2ZO9i2;5lemm!~{%;!{F$1!y''!s|%QO2Q1RO3Q!y-%2<Q2=Q2G!tn32UQ!wp%[O3S2\g00V4S2]!v;'L!v>$SQ!wb%2I!#4x%2^Q2NQ2OQ!s/&QO3Q2SO4S2_Q2F!t|$DQ2FO2S2`!vH$[Q2H!wE%Q2R!sw$@Q2Uf0Q2D!s%$!uU%DO2O:O;Q!uj&ZO9!uV'Q1Q!uW3UO2Q1V!uW3\!s`$!u65!tf%`!tX$X!sG:U!u/'UO2!td$W!u+4BQ2Vf0Q2C!s%$!u+%C!u+%!u-:UO1Q1m!yw$ZO2!s$%i2<1E!~X$<Q1dg00VoS2af1Q1cQ1oQ1rQ1vQ1wQ!#7U&Q!#7P-Q!#7K%Q!#7F%Q!#6l8Q23Q10Q25g00WXS2bg00X?S2c!s<$!s+%!#6n$]O2S2dQ2dO3S2e!s-$O4Q26O7Q27Q2:!#5l$!#5`$!#5W&!#9z$cO2f!#4v$5!#4v$!#5&2Q1_Q!uO%^!uOuQ2bQ2e!tyJ^!tyE[f1!v'&f!u'&]!u'zd!u'J]!u'?S2g!u-&Q1_!sR$g00XbS2h!w6&]Q2gO4!sH%2f!sH$Q!sC%]!sC/!#Bb$FQ1Hf1O2!#4I0l!s73K!#CO%NO!#Km%2i!sI;T!sI+j!sI3!sF$WO2S2kO!#HP-O3eg00YIQ1BQ1LO1S2lQ1JQ2lf1!#K+%Z3f1!w[1!#Bs$6!sV&mO2Q!#Bm'!s4%!#Bm$5Q19!s7$S2n!#Bx'2o!s/%!#B8&u!sK%!#B`+!#BZ$!#BW/!se,!#BW$Q1yQ2of4Q1xO1!y7$0!y:3g00[[Q10!v~%!#B4'\9!#A\9\]S2p!y\9!ysDg00]A!tR$8O2S2q!z$&S2r!scBqg00]dS2sg00^KS2t!#3$,9O2S2u!w\$;O1!~}+O7g00^nQ2!{^$!u$:!tFDQ2sQ!t<&uQ2l!t+-O8!|/;i2=4__x1!wf$=!tr$>Q11!wi%!w,%4f1!wr$!wt0=f0f8f7O!ss%5i2>!#Bk$!s}%>!|s5i2?!sH%!sX%?!sN%O2!|G'g00_Pg00`lf1O1O1!{N%g00bUS2vQ1l!s9'Q2vQ2i!s40j!s40kO1!{p1i2@2Hv!uX$@i2A1!s1%Ai2B<CEIL_RANGE__!t`$Bo").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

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
