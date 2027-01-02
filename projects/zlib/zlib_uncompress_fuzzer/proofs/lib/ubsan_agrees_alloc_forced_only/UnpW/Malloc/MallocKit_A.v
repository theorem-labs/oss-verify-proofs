(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM15. Import MM15. Import MM15.MallocRep. Import MM15.F_malloc_free. Import MM15.F_malloc_fast. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM11. Import MM11. Import MM11.F_malloc_enframe. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocFacts_A.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01. Import SM01. Import SM01.Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM15. Import MM15. Import MM15.ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_MallocKit_A () := KReplay.lz_vm "##JeI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>t!sB<3pow!s}@2!sD=8positive!sKI3C!ul78eq_ind_r!v282eq!vL49Datatypes4list00I45stdpp9bitvector;definitions2bv00!uY>N02C4ELinuxProcessSemantics?!s<26BvBase=Z_to_le_bytesK!tl;3nat!v8/!sE71K!uRA2C!uR@7!tX$bv!xM<6modulo!xm=div!tQB!yn=6shiftr!t'=addC99OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libNubsan_agrees_alloc_forced_only3Lib3Mem<!ur&8_modK!yS;!u4=7mod_mod!sG<>pow_pos_nonneg!z^84True!}k>:pow!sf9!w,,:comparison!sp>7!sL%eI4!sG&9micromega:ZM!s1';!s\%!w/$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula07!sh6=Ring!t]+7!sQ'0C!su;5eKind!~A=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op2!~>?!uO$1!v6<8B!t\&C!x_@CZ!sT$Checker_sou!vk?bool!#5c-!sF81!t@A=!t@0C!y[<4f!xF5!|C%5False00!#8^+7Classes9MorphismsMtrans_co_eq_inv_impl_m!sE&!s`5?Relation!s6&=eq_Tran!#9r$!t8?@reflexive_proper!sS?:respectful!sM?I!sz,!t+0xy!s\?J!sR,eq_dom!sc,!ugE<eq_R!sU=!t4,?eq!u_&!t`EN!sx+_partial_app!wM,!#4[:?!#8h$_div_pow2!|;I3!},E3!tA<=!tA&!#:2%!#;}?;bv_unsigne!#:?y6MState<!t4'_lit!#74?2!#4pE8!sJF5!vbE!wTJ!spF7!#3P;6option02!#>>|3le4C;!t+s4UnpW6M!s>$4MM159!s2%Rep2wz!t>~!t>6b8".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* [comment removed for export] *)
(* [comment removed for export] *)

Section CANSEC1. Context {rc : runConstT}.
Lemma ticks_ok_upd_meta st g f : ticks_ok st -> ticks_ok (upd_meta g f st).
Proof. intros T; exact T. Qed.
Lemma ticks_ok_upd_ctx st f : ticks_ok st -> ticks_ok (upd_ctx f st).
Proof. intros T; exact T. Qed.
Lemma ticks_ok_wr16 st p v : ticks_ok st -> ticks_ok (wr16 p v st).
Proof. intros T. unfold wr16. apply ticks_ok_wr8, ticks_ok_wr8, T. Qed.
Lemma ticks_ok_wr32 st p v : ticks_ok st -> ticks_ok (wr32 p v st).
Proof. intros T. unfold wr32. repeat apply ticks_ok_wr8. exact T. Qed.
Lemma ticks_ok_set_size p e n b st : ticks_ok st -> ticks_ok (set_size p e n b st).
Proof.
  intros T. unfold set_size.
  destruct (5 <=? _); destruct (negb _); repeat first [apply ticks_ok_wr8 | apply ticks_ok_wr32]; exact T.
Qed.

Lemma get_shadow_set_tick st t rid : get_shadow (set_tick t st) rid = get_shadow st rid.
Proof. reflexivity. Qed.
Lemma get_shadow_upd_meta st g f rid : get_shadow (upd_meta g f st) rid = get_shadow st rid.
Proof. reflexivity. Qed.
Lemma s_regions_wr8 st p v : s_regions (wr8 p v st) = s_regions st.
Proof. reflexivity. Qed.
Lemma s_groups_wr8 st p v : s_groups (wr8 p v st) = s_groups st.
Proof. reflexivity. Qed.
Lemma conc_wr8 st p v q : conc (wr8 p v st) q = conc st q.
Proof. reflexivity. Qed.
Lemma conc_wr16 st p v q : conc (wr16 p v st) q = conc st q.
Proof. reflexivity. Qed.
Lemma conc_set_tick st t q : conc (set_tick t st) q = conc st q.
Proof. reflexivity. Qed.
Lemma conc_upd_meta st g f q : conc (upd_meta g f st) q = conc st q.
Proof. reflexivity. Qed.
Lemma conc_havoc st p n q : conc (havoc p n st) q = conc st q.
Proof. unfold havoc. destruct (n <=? 0); reflexivity. Qed.
Lemma conc_set_size p e n b st q : conc (set_size p e n b st) q = conc st q.
Proof. unfold set_size. destruct (5 <=? _); destruct (negb _); reflexivity. Qed.
Lemma conc_enframe_at st g k n off q : conc (fst (enframe_at st g k n off)) q = conc st q.
Proof. unfold enframe_at. destruct (negb (off =? 0)); cbn [fst]; rewrite conc_set_size; reflexivity. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma le4_bytes : forall v, 0 <= v < 2^32 ->
  le4 (wz v) = [b8 (v mod 256); b8 ((v / 256) mod 256); b8 ((v / 65536) mod 256); b8 (v / 16777216)].
Proof.
  ltac2:(KReplay.run1z (kr_t_MallocKit_A ()) [] "##Yvp%1p%2p'2g0000S10g000NS11g000iS12g001ES13f0O!s2$cS14f0g002?S15g002\S16g003:S17g003_S18O1O1S19Q16Q17!s%1!sB$O1S1:!s,%;O1S1<O2S1=O2O2S1>g004DS1?Q10f1Q!ta$4bS1@g005<S1Ag005\g006?S1BQ1:O1S1CO1S1DO1S1Eg006]S1Fg007ZS1GQ!s%'g0089!tL%O1S1H!uI&8XS1IQ1Dg0098S1JQ1Cg009^S1Kf2!u81!tz$L!se%MO1S1N!u%%OQ!sh$Q!sc$Q1Kg00:>S1Pf2Q1NO2S1QQ!sQ'R!sQ2Q!sL%!vF5!s%+M!u%'!u1,SO1S1TO2S1U!t#+V!t#1!s|CS!s|3O1S1WO2!v1$:[S1XQ!vn%YO3!s$%S1ZO3i201zpB0120Q!wh$g00;;S1[f1g00;[S1\!tE$!w[$]Q1]O2S1^O2S1_Q10Q1@Q1E!tw/f!u2$`!u21[f2!s`$O2S1a!sT00O2S1b!sT30!sT&Q!t{,Q1ZO3!tv/Q1[f1Q1\Q1^!td&cO2S1d!td4!tZ+a!tc6^!tc%e!sA'b!tA$S1f!tD<Pf1Q15Q19!tD&gO2!tA=!uP+e!tJ6c!uY+S1h!t>G!w=$i!t>?!yA-g!uP%j!tY-!t3H!td&!t0;j!t96i!sY%!vR70g00<8f0Q1Kf0!|J&k!tD'k!t5'!sE$1!sE&lf0!sf'g00=_S1m!sT%O2!|m$k!sN$g00>9!sy$g00>ZS1n!u4$<O2S1oQ14Q13Q19O2S1pQ12!s4$<O2!s?'=O2pB1000S1q!s/'r!sN'!s\$sg00?BS1tg00?^S1u!t,%f1!tj$000i212Ha!tv$1S1vQ1sQ1t!si'!t-+pB1!sF$wf1Q1mg00@Bg00@h!t7'O2Q1peS1xO1S1yQ1qQ1Xg00AIS1zO1Q1AQ1zO1g00B5S1{Q10!s3%SS1|!s3'C!s'$US1}!s8'D@S1~g00D_S20Q!ve$E?S21g00E_S22Q!sQ&Q1~Q!sG$Q!sB$FCS23!wy%FnS24!w<$!w1%GQQ!s6&3O2S25O4g00H8S26O7O6g00HX!s{+21O2S27g00I:f0f2!un%IlS28g00JLS29O2Q1@Q!s6%lf0f2O2Q29O3dg00KX!t6%f1O3O4S2:i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4!yg'NQ13O3g00L7!wQ%f0i257__arith!sR$5i266__sat1!s6$6i27!s6%0!s6$7!s<%O3O6O3i281x!x]$8!zu'!|d%!{o%kO2O3!x\$8!sB'`Q1O!tP%TS2;!|[$@Q1EO1S2<g00MN!s3&=!#5h/!w#$>!|t33!|'%2?O2S2@!sD6TO2S2AO2S2B!sD6W!#3q+2CO3S2DO3S2EO3!sR1K!t6&O2S2FQ2EO3S2Gg00N>S2H!sN$EQ1Ei291l!ua$9S2Ii2:1a!s4$:S2Jg00NkS2KQ1DQ2I!v$%O1S2LQ2K!sd%Q2<Q2<O4S2MO4S2Ng00ORS2OQ2JQ!s4$PHS2P!sf&2MQ2P!s^+g00Q?!vS$O4O4S2QO3S2!#<n%O1S2SQ2>Q2Ff0Q2EQ2Eg00QnS2T!sc$EO2O:!ud&2F!um2Q2?!un+U!sB4A!sB+VQ!v\%WO3S2XO3S2YQ2YQ!t1&YO2S2ZO9i2;5lemm!~{%;!{F$1!y''!s|%QO2Q1RO3Q!y-%2<Q2=Q2G!tn32UQ!wp%[O3S2\g00RZS2]!v;'L!v>$SQ!wb%2I!#4x%2^Q2NQ2OQ!s/&QO3Q2SO4S2_Q2F!t|$DQ2FO2S2`!vH$[Q2H!wE%Q2R!sw$@Q2Uf0Q2D!s%$!uU%DO2O:O;Q!uj&ZO9!uV'Q1Q!uW3UO2Q1V!uW3\!s`$!u65!tf%`!tX$X!sG:U!u/'UO2!td$W!u+4BQ2Vf0Q2C!s%$!u+%C!u+%!u-:UO1Q1m!yw$ZO2!s$%i2<1E!~X$<Q1dg00SUS2af1Q1cQ1oQ1rQ1vQ1wQ!#7U&Q!#7P-Q!#7K%Q!#7F%Q!#6l8Q23Q10Q25g00T>S2bg00TeS2c!s<$!s+%!#6n$]O2S2dQ2dO3S2e!s-$O4Q26O7Q27Q2:!#5l$!#5`$!#5W&!#9z$cO2f!#4v$5!#4v$!#5&2Q1_Q!uO%^!uOuQ2bQ2e!tyJ^!tyE[f1!v'&f!u'&]!u'zd!u'J]!u'?S2g!u-&Q1_!sR$g00UHS2h!w6&]Q2gO4!sH%2f!sH$Q!sC%]!sC/!#Bb$FQ1Hf1O2!#4I0l!s73K!#CO%NO!#Km%2i!sI;T!sI+j!sI3!sF$WO2S2kO!#HP-O3eg00UoQ1BQ1LO1S2lQ1JQ2lf1!#K+%VYf1!w[1!#Bs$6!sV&mO2Q!#Bm'!s4%!#Bm$5Q19!s7$S2n!#Bx'2o!s/%!#B8&u!sK%!#B`+!#BZ$!#BW/!se,!#BW$Q1yQ2of4Q1xO1!y7$0!y:3g00XCQ10!v~%!#B4'Xa!#A\9YES2p!y\9!ysDg00Yi!tR$8O2S2q!z$&S2r!scBqg00ZLS2sg00[3S2t!#3$,9O2S2u!w\$;O1!~}+O7g00[VQ2!{^$!u$:!tFDQ2sQ!t<&uQ2l!t+-O8!|/;i2=4__x1!wf$=!tr$>Q11!wi%!w,%4f1!wr$!wt0=f0f8f7O!ss%5i2>!#Bk$!s}%>!|s5i2?!sH%!sX%?!sN%O2!|G'g00\8g00]Vf1O1O1!{N%g00_FS2vQ1l!s9'Q2vQ2i!s40j!s40kO1!{p1i2@2Hv!uX$@i2A1!s1%Ao").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma lowbit_facts : forall v, 0 < v < 2^32 -> exists k, 0 <= k < 32 /\ lowbit v = 2 ^ k.
Proof.
  intros v Hv. destruct (lowbit_pow2 v ltac:(lia)) as (k & Hk & E & Hle). exists k.
  split; [|unfold lowbit; exact E]. split; [exact Hk|].
  destruct (Z.lt_ge_cases k 32) as [?|GE]; [assumption|].
  assert (2 ^ 32 <= 2 ^ k) by (apply Z.pow_le_mono_r; lia). lia.
Qed.

Lemma b8_of_byte : forall x : byte, b8 (bv_unsigned x) = x.
Proof. intros x. unfold b8. apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range. Qed.

Lemma byte_range : forall x : byte, 0 <= bv_unsigned x < 256.
Proof. intros x. pose proof (bv_unsigned_in_range 8 x) as H. unfold bv_modulus in H. cbn in H. lia. Qed.


End CANSEC1.
