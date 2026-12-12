(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_element/proofs/lib/BA/F_printf_core_common.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, addresses and numbers changed; 234 of its 1951 lines of code are new or changed and 102 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 5 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFPA.Lib Require Import Fcsr0.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFP.Lib Require Import SFModel Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFPA.Lib Require Import SysStep ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFP.Lib Require Import FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFP.Lib Require Bytes PropExec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFP.Spec Require Import Prelim Monad SoftFloat.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFPA.Spec Require Import PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFP.Spec Require Import StrFun.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFP.P Require Import Printf_mlib.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFPA.P Require Import Printf_zfacts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFPA.A Require Import FX_lib F_memset F_memcpy F_memchr I_strnlen F_fwritex F_pop_arg F_printf_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFPA.A Require Import R_m2s Shadow I_consts I_qck IcptSpec I_memsetw I_strnlenw F_achk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFPA.Spec Require Import PrintfModel.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_F_printf_core_common () := KReplay.lz_vm "#$baI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>tC:9OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit4GzFP4Spec6Prelim7zlengthC!u<78eq_ind_r!uZ29Datatypes3nat00!sc23Nat3add!u;<6to_nat!uy@2!sD=8positive03!wC82eq!w]4!u%,4lis!u&05Lists7ListDef5skipnK!sdA2!wJp4znthK!w%@!t?`5GzFPA1ADF_printf_core_common>znth_nth_erro!xX=6option00C4!xD&!vV%4List9!sf+K!sfC1!vYd3Lib3Arr?!tC+_split!xz:x!z^4!vz-app!sC<6!|$37Classes9MorphismsMtrans_co_!|8$v_impl_m!sE&!s`5?Relation!s6&=eq_Tran!{5%!t8?NReflexive_partial_app!t9>!sa,:respectful!sM?@r!t0,roper!sS?I!sS,!s]0xy!s\?J!sR,eq_dom!sc,!vJE<eq_R!sU=!t4,?eq!u8&!t`3!#4L+sub!~AB1!}GA1!#6/76!#6/$C35stdpp7tactics<f_equal_helpK!ze9q!sy/!xn6!z$%sym_co!z%W?Equivalence_PER!sXE>eq_e!s[,!~V+9micromega;Zify!sT&;rew_iff_rev!#8G;3max!sC=sub!sC=!#9F?of_nat!tpB5mkrel!w~87iff_sym!t034Znat5Nat2Z7inj_iff!t3B6mkapp2!so+5!sn$8PeanoNa!z;+!t7>;inj_sub_max!uHEapp!sr>8!sr%cc!so68ZifyInst@!v\%_!#='$_eq!u3@!wN6!vD3add!u/B7!yC&!sp>9is_nonneg!xe<8max_spec!#8H8or00I!tV5:ZM!ta,!sw$Proof00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol!#4>-!#Ad53!t6K2!u\N1!sR66VarMap1t!tA8!sD,2!sD@1I!sD?!wP75Tauto8GFormula08I!ugC7!sQ'0C!su;5eKind!#DX<uni!t\?4kind!vD8!t|36!sJF5!sJF3!sJF4K!v8L1!z3>5PExpr!{PF3Op2!spG4!sIE3!#IjF1!sKG2!t;E!#=w<!xf%1!#FIC2!yo<8B!w%&!sH6!||-CZ!sT$Checker_sou!zL?bool00K!sFA1!t@A=!t@0!sR6!}<&4find!#I`6:!#G;$_app!sE8skipn_all2!#7;2Peano2le!#Ru4!#8D,6inj_le!z3I3!#KQ7!tP&!tn99app_assoc!#;'>8sub_diag!sK?7add_1_r!uD9Z2Nat!#;T';!#N{y3Sfx3sf!#B2=eqb!#PId4Spec;P!tM$Model:digits_au!tI>di!#D7<6modulo!#=q<eqb!#=q6!{U,7reflec!#V|4!#Yw%not!t+<9mod_small!z#I5!sp=div!sp%!#TO{<!w2,_S!x:xec_!t2%!#W|h9SoftFloat4lo64!xr=shiftr!tCs5shl64!s|s<wrap64_range!{Z=pow!~K|9Ranges128=shr!tZ'!w#Dl!sF<>pow_po!#H6&!#Gl74True!#cP=:pow!sf9!}a,:comparison!sp>7!sL%e!#=PD7!#G1=N!#`&j!xi,6INF_HI!s}s;IMPLICIT_HIC8!t&]8PropExec;Z_lor!z`ClorC!#?%;negb!}Ftmk128!s|tadd!~Du5sub!#3Buclz64_mirror!w`<4lxo!#5cs8is_neg!#3'=4land!|Atsext3!}@t5sra63!#6_~!#6_%;!zr$!|Y&!}Rg<Z_lx!}SD;land!#XD&!#jEf5Bytes<!s}$lt_pow2!v\~!v\+!wm$!ub&!yps!#<v$!s}s9f128_of_dI4!#f:$9bitvector;definitions2bv00!wah3Mem7mem_inv!sw_!wZ%3Lib6ImageA5asegs!trl;ro_bytes_at!tve1A6FX_lib2zb!zH|:!#F\$Core3JT!#kp88!#hy$fl!#c0A3inj!#dk>7Inj_Z_Z!}ei!x0$@!w8+b!#Ui$!t&n:!t&,C4ELinuxProcessSemantics5Riscv7Prelude5bvmapI!z_h5Fcsr05fcsr0!|Tj5Frame3stk!{Wl8!{Tg!#3j+6StrFun9memchr_ok!unn5munch!|V~!|V+1W!u,owmono!#3Sh_achk4chkr!svg8IcptSpec;strnlen_chk!#4V~!#4V'hsh!u7g5R_m2s>kHighShadowE!#3F`!u7@4aext!x6oictx!svn7rod!x0$!zzg4Exec3evtI!#679?!s<2>Riscv!sE+=machine_state!#5Vi6MState2MS!#6MnmkRC!#A=?7Z_to_bv!#5yo!}&+res!v;o6ret_pc!yne!#:b+3fcvC9!sv]6C!|N$!#J='7seg_rom!#lk<prod!#lk>!sF$1!#4Y~!#4Y&6ictx_W!}]g9I_memcpyw6icells!s{msetw9!s{%_m!s~h:I_!z_&!t#+sn!#7Zl9m2s_!u{%!x3~!x3+chkr_W!}vp9find_byt!$6\,!$AR06firstn!#80m;!u>$chk!#B7a!s}28!s}$!$3V>7l!$:X$!xohI_qck6!u<n!#>9$3acc!#;AhStep8ro_!}[l!ui%3al8!ufn4shadI!#;NgCells4cell00K!sxs1!ujg8I_consts=region_in_mem!x^h3Mem>!#Lu&_b!#Q:k!#=#%<unsigned_lit!#?O@;bv_!sT'!tQh8StepFast;sf_evt_stepK!#[:C1!tuAD!#AF%_obligation_1K!#Sg?5Instr5instr03C!#E&X:fetch_word!$+FA2!t0Z8is_ecallI!uDM0!#VYADecodeC:d!s-$_any!xIq8sf_cong!wH<!ujB>!#Hx&result!xkC6bv!$@A$!#YFF4s!#MIa!ue57sf_btg!s|i4Exec8evt_!#TRj9!#An'=i!#IX&post!t&{spec!$M:9x!$7;3!$_T,!$VWh!#MX$B!#6;'transport!$<hE!tPo=disjoint_from".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Open Scope bv_scope.

Ltac showall := let x10 := getreg 10%Z in let x11 := getreg 11%Z in let x12 := getreg 12%Z in let x13 := getreg 13%Z in let x14 := getreg 14%Z in let x15 := getreg 15%Z in let x16 := getreg 16%Z in let x17 := getreg 17%Z in let x5 := getreg 5%Z in let x6 := getreg 6%Z in let x7 := getreg 7%Z in let x8 := getreg 8%Z in let x9 := getreg 9%Z in let x18 := getreg 18%Z in let x19 := getreg 19%Z in let x20 := getreg 20%Z in let x21 := getreg 21%Z in let x22 := getreg 22%Z in let x23 := getreg 23%Z in let x24 := getreg 24%Z in let x25 := getreg 25%Z in let x26 := getreg 26%Z in let x27 := getreg 27%Z in let x28 := getreg 28%Z in let x29 := getreg 29%Z in let x30 := getreg 30%Z in let x31 := getreg 31%Z in let x2 := getreg 2%Z in let x1 := getreg 1%Z in
    idtac "a0=" x10; idtac "a1=" x11; idtac "a2=" x12; idtac "a3=" x13; idtac "a4=" x14; idtac "a5=" x15; idtac "a6=" x16; idtac "a7=" x17; idtac "t0=" x5; idtac "t1=" x6; idtac "t2=" x7; idtac "s0=" x8; idtac "s1=" x9; idtac "s2=" x18; idtac "s3=" x19; idtac "s4=" x20; idtac "s5=" x21; idtac "s6=" x22; idtac "s7=" x23; idtac "s8=" x24; idtac "s9=" x25; idtac "s10=" x26; idtac "s11=" x27; idtac "t3=" x28; idtac "t4=" x29; idtac "t5=" x30; idtac "t6=" x31; idtac "sp=" x2; idtac "ra=" x1.
Ltac show_hyp H := let T := type of H in idtac H ":" T.
Ltac show_goal := match goal with |- ?G => idtac "GOAL:" G end.
Ltac dlia := first [lia | match goal with |- ?g => idtac "LIA FAILED:"; idtac g; fail 1 end].
Ltac zl := unfold zlength in *; cbn [length] in *; lia.
Ltac plia := unfold zlength, got_ssp, ssp_guard, PC_DEPTH, OUT_DEPTH, GLOBALS_TOP, FMT_FP_DEPTH, INT_MAX in *; lia.
Ltac hyp_cells :=
  lazymatch goal with |- rw_cells _ ?m ?A ?cs =>
    match goal with H : rw_cells _ m A ?cs' |- _ =>
      replace cs with cs' by (repeat (reflexivity || lazymatch goal with |- @eq Z _ _ => fail | _ => f_equal end); lia); exact H end
  end.
Tactic Notation "callw" tactic3(tac) :=
  lazymatch goal with
  | |- evt ?segs _ (MS _ _ _ _ _ ?m _) => eapply evt_cut; [ tac | post_call segs m ]
  end.
Ltac fix_stk := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m _) =>
  match goal with H : stk _ m _ _ |- _ => let n := fresh "ST" in rename H into n end end.
Tactic Notation "callx" tactic3(tac) := callw tac; try fix_stk.
Ltac fixK K := try (rewrite ?swrap32_small in K by lia); try (rewrite ?signed_of_Z in K by lia); try (rewrite ?Z.add_0_r in K).
Ltac brf K := if_cases K; zify_cond K; fixK K.
Ltac br K := brf K; try (exfalso; lia).
Ltac fixr := try (rewrite !swrap32_small by lia); try (rewrite !Z.add_0_r).
Ltac if_lit :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      let v := eval vm_compute in c in change c with v; cbv iota
  end.

Definition hide (P : Prop) := P.
Ltac stash H := lazymatch type of H with hide _ => idtac | ?T => change T with (hide T) in H end.
Ltac stash_mods := repeat match goal with H : context [Z.modulo _ _] |- _ =>
  lazymatch type of H with hide _ => fail | ?T => change T with (hide T) in H end end.
Ltac unstash := unfold hide in *.

Ltac ienter := lazymatch goal with |- Monad.implM _ _ _ _ _ => unfold Monad.implM; apply impl_from_evt | |- ITree.impl _ _ _ _ _ => apply impl_from_evt | _ => idtac end.
Ltac ileave := lazymatch goal with |- evt _ _ _ => apply evt_done | _ => idtac end;
               lazymatch goal with |- ITree.impl _ _ (?c ?s) (epost (fun p => ?Q (fst p) (snd p))) ?ms => change (Monad.implM asegs c s Q ms) | _ => idtac end.

Lemma zb_length : forall l, length (zb l) = length l.
Proof. intros. unfold zb. apply length_map. Qed.
Lemma zb_app : forall a b, zb (a ++ b) = zb a ++ zb b.
Proof. intros. unfold zb. apply map_app. Qed.
Lemma nth_error_zb : forall l i c, nth_error l i = Some c -> nth_error (zb l) i = Some (Z_to_bv 8 c).
Proof. intros l i c H. unfold zb. rewrite nth_error_map, H. reflexivity. Qed.
Lemma znth_nth_error : forall l i, (0 <= i < zlength l)%Z -> nth_error l (Z.to_nat i) = Some (znth l i).
Proof.
  intros l i Hi. unfold znth. destruct (Z.ltb_spec0 i 0); [lia|].
  destruct (nth_error l (Z.to_nat i)) as [c|] eqn:E.
  - rewrite (nth_error_nth _ _ _ E). reflexivity.
  - apply nth_error_None in E. unfold zlength in Hi. lia.
Qed.
Lemma zbytes_read : forall m A l i a,
  bytes_at asegs m A (zb l) -> (0 <= i < zlength l)%Z -> a = wa (A + i) ->
  ov_read_bytes asegs m a 1 = Some [Z_to_bv 8 (znth l i)].
Proof.
  intros m A l i a HB Hi ->.
  eapply (u8ro_read asegs m A (zb l) i); [exact HB | | lia | reflexivity].
  apply nth_error_zb. apply znth_nth_error. exact Hi.
Qed.
Lemma Forall_znth : forall (P : Z -> Prop) l i, Forall P l -> (0 <= i < zlength l)%Z -> P (znth l i).
Proof.
  intros P l i HF Hi. apply (proj1 (Forall_forall P l) HF). unfold znth. destruct (Z.ltb_spec0 i 0); [lia|].
  apply nth_In. unfold zlength in Hi. lia.
Qed.

Lemma land_lxor_distr : forall a b m, Z.land (Z.lxor a b) m = Z.lxor (Z.land a m) (Z.land b m).
Proof. intros. apply Z.bits_inj'. intros n Hn. rewrite !Z.land_spec, !Z.lxor_spec, !Z.land_spec. destruct (Z.testbit a n), (Z.testbit b n), (Z.testbit m n); reflexivity. Qed.

Section Sfx.
  Variable fmt : list Z.
  Definition sfx (k : Z) : list Z := skipn (Z.to_nat k) fmt.
  Lemma sfx_cons : forall k, (0 <= k < zlength fmt)%Z -> sfx k = znth fmt k :: sfx (k + 1).
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_printf_core_common ()) [] "#$%%p%1p%2p%3p'2g0000S10g000NS11g000iS12g001ES13f0O2S14g001cS15f0g002?Q10p,3fmtO2S16O2O2g003TS17g0042S18g004QS19g004hS1:f1O1Q1:g005HS1;g005fS1<O1O1O2Q!sV$6KS1=g006eS1>Q10O1g007ES1?Q10Q1:f2O1!tD&3g007cS1@Q!u0$8CS1A!sA%f2O2S1BQ!s[$f!tt'3O3O3i201npB0120S1CQ17!tE%9US1DQ!tp%O1Q1Cg00:4!st&1f0O3Q!te$;\!tb'<>!uv+!s^'3g00<\!tv$!tW'1O2S1EO2!sB$=!sY12O1Q1Bf0O5g00>WS1FQ!ui&!s-,!s961Q1=!s4'!ss%g00?1S1GQ10f1Q!v-$!tP,4O2S1Hf0!uu%!sb$8g00?NS1I!sW$O2S1JQ1:f4O1O3O2i214post!vC$1O2i223pre!s5$2O2Q!tu\Q!tp:5O2!tm1Q!t^%5!t^%!tV'!tO%!s|-Q!y&+4!y&,!t''H!sD'D!uQ'1!xu/f0!u3j7!u3:7!u31!t4Q2!t438O2S1K!t73!x-$!wY$:f8!t>/!vC88!vC5K!vC08!vC?!tz<4!tz3:!v05!tw$4!tw%:!tw%!sx>5!sx3;O2f1!sx65!sx%;O1!s?&!ui3<!ui5!sz'<O2!us0<!us7!tn97!sr3=O2f3!tn68!tn%>!tn2!ss09!ss3?O2S1Lf5O3S1MO3S1NO3S1Og00?n!uX,!ss+O1S1Pg00@h!s8,!uw,@!uw/!s;-!tK&:!tK3@O2S1Qf6O3S1RO3S1SO3g00AXS1T!uN$!{%1i231lpB1123S1U!ur%O1g00BSS1V!{W5PQ1PO4S1W!t[%!sQ$C:S1X!t&$UpB1000S1YQ1V!s8%!sy'Q1WO4S1Zg00CgS1[Q1YQ!s4$D]S1\!sR'WQ1\!tC6g00ETS1]!v?,O4S1^O4!v3'!s7%_!v:&g00FCS1`!s|$!s8$O2!wy'Sf0O;!vS'Q!yW0@!wR%a!w6'S1b!z4-Q1S!v{%cQ1bO3S1dQ1X!sA$Ui241a!vc$4S1e!uq$0!uq'0!uq+fQ1[Q1eQ1f!u[$0!ug'!u=&@!sR&QQ1c!t$$!ut'0Q10i251i!t0$5!ws'gQ!wf/0Q10!sF%!wj$!tP%0!tP,=!vC+hO4S1i!tZ$gQ1i!w70!sl/h!tt'!sl-]!sl&!u$%A!vr-f@f@Q1`Q10f@O2O:Q1b!s%$`!t',bO2O:O9i265lemmapB0126f1Q17!sK,G!t>$!{N'?O1f9O3S1j!s:%g00FoS1k!sB&!}[&9O2S1lO2Q1M!}w%!|q4f0Q1dO3!t@$3!t>-g00GFS1m!sV&!s^4!|s&!t`+k!}3+!tG$:O2S1nO2Q1R!tG%!t218!tu+8!sz4Q!tC+!t$1f0!su60!#@s'GfS1o!svEf0!sj5g00HES1p!s^'!x''!uk6R!{[+f!x=$!{W$!uQ'g00Ha!sR,!s-'!sW%LO2S1qQ1qf5!|i0?!|i%r!|i,sg00I>S1t!sq3!#3I$Q1qO2Q1Og00I!{r-Pg00JS!s61KE!s6'O1O3f6!z6$!tJ%aQ1SO3Q!#5P%!#4:-!#3=&Q1_!sM$!#32$a!#3-1O7!zc>!#8K0L!wH'O3S1uO3S1v!#8P$w!w%6f6!tp+!#<W$!zX4!{p1rQ1vO3S1x!yE-r!zC%Q1vO2S1yO2f5!{d;6f0!t18!{^<f6!{`6a!t?'!#9o0Q!uo,O3O2O2f6!#<7$!{p19Q1l!sg'uO2O2S1z!{/1!tC'!|%6af0!s~20g00L6S1{!xB%Q1o!v3'!t7%DQ1oO1O2S1|O2S1}O3S1~!#4w$Q13g00LaS2!s1&M>S21g00M[S22Q!s<$f?O2S23Q1;Q1<!sn$24Q22g00N8S25Q1lO1S26!sF/7!uK$28O3g00NXS29!tf$0!z3+25!#6G+8!~,%O=!ta&25f1!sI$f0!#?Q'8!#K|$g00OZ!s1$2O3i271y!uw$7i281x!s1$8S2:!uw$3Q1t!uW%O2Q1}Q28g00P=S2;!t@%!t_'0!#6I$PcS2<Q25!s%&!s@%!uu$Q21!t@&2i291m!t5$9!w?+QCQ1rQ24g00QjS2=!t%1D!sv,22f0!vB/>!t~%g00RO!#5s&23Q2!w]%!sh+:!z9$!sR%!sp'!w\$0!#GE%8S2?g00S3f?f?!uk%f?O2O<S2@O<S2AQ1|Q27Q!uo:S`S2B!uo,!xF$T@Q1lQ26!va&26O2S2C!y_'!u;'!w#'!uI'OBS2DOBO<g00Tc!zJ'l!#5I&3!xM'6Q23O3S2EQ!y,?2:!tR&2C!v<+?!s,%@O<f0O4S2FQ2Eg00UJQ1nO1S2GQ12!wx$5!s7$O2S2Hg00UoS2IQ13fAO2S2Jg00VQS2KQ11Q15!s>&!tk'0!sN+LfA!#IP'2fA!y_&!sL%LQ1!~?&S2M!s[&BO2S2N!sE$I!yM%Q2>Q22!t\$IQ10f=O2!v\,!sc%OO2Q!tX-Q!s7$!tY-!s7$S2PQ2O!t[,Q2O!t\0P!t\+!zp+Q22f!t9-S2Q!tX0>O2O1S2R!t[/O2Q10p-0p-0!y6+Q1@g00VkS2Sg00WWS2Tg00XCS2U!yT%XlS2V!s1%Y!s9&Z6!tC+Wg00ZTS2!#DI$D!#48'!sC$YO3S2ZQ!sC&oO2S2[!~@$[=S2\O2Q1@Q2SQ2TQ!t;$Q2Y!s/'V!s+$WQ!s~,!#55$2]O3Q2[O3O3Q!sh8Z!s/']!sM1mQ2SO!#NQ'>!s4$g00[iS2^!sV$^!uQ%\GS2_Q!#Q\$S2`f3g00\eS2a!#8B$4f1!sQ%Q!sL%3O2f3Q!sD+O4g00]CS2b!s7$g00]aS2cg00^ES2d!s;'_0S2eg00_OS2fQ2fg00_oS2gg00`OQ!sN&Q2eQ!sD$Q!s?$a3S2h!sB;WS2i!sB7f5O6g00b;S2j!sb:b_S2k!ur%cJS2l!w6$<O2S2mg00cmS2ng00dT!sI%e7S2o!uu$l!s7&Zg00f?S2pQ!#^U&S2qg00fdS2rQ!#3C-S2sO3Q!se-Q2pQ!s^0tQ2s!wi$4g00gGS2uO7O7Q!un9Q!ui:6O6Q!ud9Q!u_$Q2mQ2nQ!tk&3O2S2vO4Q!t:%O7g00ggS2wQ2fO1Q2c!so9!t-@t!t-$q!s{&Q!sr+!s[@v!s[$m!tX'8O8g00hI!sY,gO2S2xg00hkf0f2Q1tg00i]S2yg00j=S2z!#35$!s6%]f!#Y_$2zO3dg00k!#?q$3f1O3O4S2{i2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<i2=4__x1pB012=i2>4__x!#:<$>i2?4__x!#@8$?i2@4__p!sP%@i2A4__p!sP%A!#4&22KQ11f!#9,%f0!#5+%2!yJ/|Q2QO2!#5p%f4!sQ+!#5f'!s7%2f!#Wr&!u\$2O3!#H#$!s++12=!s+$>!s+$?!s+$@!s+$Af0Q12!tJ&!#A:,!#6M/@!#6M$}!#8&0~!#7K%!#8#$~!~k%}f1f2f6O7i2B7__arith!vc$Bi2C2z1!s2$Ci2D2H!s2%Di2E2z0!s2$Ei2F2H!s2%Fi2G4cstr!s4$Gi2H5Hlen!sC%HO4Q1~Q1p!#D=&!#E2/7!#M=8f7!#E&-Q!#KT-!#Ea6o!#EZ%2!#G7&9Q1n!#74+O2f0O6i2I1H!ta$I!tP/5!#F\;rQ1z!#I5&O3eQ1yg00kh!#J}%uO3S30O6Q1xg00lGS3!#TW$rQ1v!#H'&z!#D}$lfS32f0!#L6$!uH&{Q32Q1|Q1rO2!xD$7Q24O2!#?n+3!xC%2g00m@S33!#Aq&D!#Cj$Q2AO<Q2FQ2EQ2GQ2HQ2JQ2MQ!#>5$!s%&!#9C$!#9=&!#8_&`f1!#8X+S34Q!#8T%!#3KX!#4S$!#5}&!{t&35!~~&S36!#3^Io!st'sO3g00mbS37!s<&35!#6n$!#3y&Q2xQ2{!~o%!~c%!~Z%!~R%!~J%!uy'!}<%f1O3S38!w/$QQ2|O2!|~5f0f1Q2Rf4O3S39!{o%!{Q%!{K%!{C%!{:+32!xN$rO2eQ1yQ30O6O4O6!#P%,w!u?$nIS3:!y0+f5!sK%!#Q[&!z9%u!y{%g00ng!yu'!sP%O2O8Q1Nf1O6!zs-!{l:!#Y_'!#^Y'Nf?O2Q1s!{#%2<!#XH'!#G-$2g00oE!#U_'O6Q1lf!{:$jQ!{5&!#[3%!zo'!#Gi'!zs%6Q23!zs7Q33!#GY43Q2@!zrT!z]E!yxLmQ37Q!zX+!y]P!yQ$f1f2!yO7Q!yDE!y0/!wH&NO3Q!y/&!w&+M!xa%i2J4Hle!#vK$Ji2K4Efm!#s<$K!#Of$n20010!s#$12!s/&!sF$I!s+$1!sL7128!sL12!sL=i2L1e!u3$Li2M1!uJ%MQ2BQ!#ya&!#6Z&g00oj!s<&!yX%:Q2QO1g010N!#In+!#<<&!#4@2_Q!#v#$!#42Ch!#4IUvQ37!#@9+S3;!#Bi:3O6!#A6,3;!y2H@!uJ'1Q14f!{x&13f1!y:6@f0Q15f2Q16O2f2f1O3!yI%!v05!#7?$!v-,!uXFs!#CH'!u'9!#QA%!#>P'f!#=0$B!zT%!#3\'g0111S3<!xO%!#3J$EQ3<!x>$O3O3ei2N2Hk!ut$Ni2O1!s1%Oo").
Qed.
  Lemma sfx_nil : forall k, (zlength fmt <= k)%Z -> sfx k = [].
  Proof. intros k Hk. unfold sfx. apply skipn_all2. unfold zlength in Hk. lia. Qed.
  Lemma sfx_skipn : forall n k, (0 <= k)%Z -> skipn n (sfx k) = sfx (k + Z.of_nat n).
  Proof. intros n k Hk. unfold sfx. rewrite skipn_skipn. f_equal. lia. Qed.
  Lemma sfx_length : forall k, (0 <= k <= zlength fmt)%Z -> zlength (sfx k) = (zlength fmt - k)%Z.
  Proof. intros k Hk. unfold sfx, zlength in *. rewrite length_skipn. lia. Qed.
  Lemma sfx_cons_inv : forall k c s, (0 <= k)%Z -> sfx k = c :: s -> (k < zlength fmt)%Z /\ c = znth fmt k /\ s = sfx (k + 1).
  Proof.
    intros k c s Hk E. destruct (Z.lt_ge_cases k (zlength fmt)) as [Hlt|Hge].
    - rewrite sfx_cons in E by lia. injection E as <- <-. split; [exact Hlt| split; reflexivity].
    - rewrite sfx_nil in E by lia. discriminate.
  Qed.

  Lemma conv_state_at : forall k d ps n, (0 <= k)%Z -> conv_state (sfx k) = Some (d_ty d, ps, n) ->
    (k + Z.of_nat n <= zlength fmt)%Z /\ (1 <= n)%nat
    /\ nth (n - 1)%nat (sfx k) 0%Z = znth fmt (k + Z.of_nat n - 1)
    /\ skipn n (sfx k) = sfx (k + Z.of_nat n)
    /\ dir_ps d = ps.
  Proof.
    intros k d ps n Hk CS. unfold dir_ps. rewrite sfx_skipn by exact Hk.
    destruct (conv_state_cases _ _ _ _ CS) as [(t & s' & Es & NE & CT & -> & ->) | [(t2 & s' & Es & CZ & -> & ->) | (t3 & s' & Es & CL & -> & ->)]].
    - destruct (sfx_cons_inv k t s' Hk Es) as (Hk1 & Et & Es'). rewrite Es. cbn [nth Nat.sub].
      split; [lia|]. split; [lia|]. split; [rewrite Et; f_equal; lia|]. split; [reflexivity|].
      pose proof (conv_type_ty _ _ CT) as TY. unfold PrintfModel.T_SIZET, PrintfModel.T_LLONG. destruct (Z.eqb_spec (d_ty d) 20); [lia |]. destruct (Z.eqb_spec (d_ty d) 19); [lia | reflexivity].
    - destruct (sfx_cons_inv k 122%Z (t2 :: s') Hk Es) as (Hk1 & Ez & Es'). symmetry in Es'.
      destruct (sfx_cons_inv (k + 1) t2 s' ltac:(lia) Es') as (Hk2 & Et2 & Es''). rewrite Es. cbn [nth Nat.sub].
      split; [lia|]. split; [lia|]. split; [rewrite Et2; f_equal; lia|]. split; [reflexivity|].
      destruct (conv_type_z_inv _ _ CZ) as [_ ->]. reflexivity.
    -
      destruct (sfx_cons_inv k 108%Z (108%Z :: t3 :: s') Hk Es) as (Hk1 & El1 & Es'). symmetry in Es'.
      destruct (sfx_cons_inv (k + 1) 108%Z (t3 :: s') ltac:(lia) Es') as (Hk2 & El2 & Es''). symmetry in Es''.
      destruct (sfx_cons_inv (k + 1 + 1) t3 s' ltac:(lia) Es'') as (Hk3 & Et3 & Es''').
      rewrite Es. cbn [nth Nat.sub].
      split; [lia|]. split; [lia|]. split; [rewrite Et3; f_equal; lia|]. split; [reflexivity|].
      destruct (conv_type_ll_inv _ _ CL) as [_ ->]. reflexivity.
  Qed.

  Lemma lit_run_firstn : forall s, lit_run s = firstn (length (lit_run s)) s.
  Proof. induction s as [|c s IH]; cbn; [reflexivity|]. destruct ((c =? 0) || (c =? 37))%Z; cbn; [reflexivity|]. f_equal. exact IH. Qed.
  Lemma lit_run_length : forall s, (length (lit_run s) <= length s)%nat.
  Proof. induction s as [|c s IH]; cbn; [lia|]. destruct ((c =? 0) || (c =? 37))%Z; cbn; lia. Qed.
  Lemma lit_run_in : forall s j c, nth_error (lit_run s) j = Some c -> c <> 0%Z /\ c <> 37%Z.
  Proof.
    induction s as [|c s IH]; intros j c' H; cbn in H. { destruct j; discriminate. }
    destruct (Z.eqb_spec c 0); [destruct j; discriminate|]. destruct (Z.eqb_spec c 37); [destruct j; discriminate|]. cbn in H.
    destruct j as [|j]; cbn in H. { injection H as <-. lia. } eapply IH. exact H.
  Qed.
  Lemma lit_run_stop : forall s c s', skipn (length (lit_run s)) s = c :: s' -> c = 0%Z \/ c = 37%Z.
  Proof.
    induction s as [|c s IH]; intros c' s' H; cbn in H; [discriminate|].
    destruct (Z.eqb_spec c 0); [cbn in H; injection H as <- _; lia|]. destruct (Z.eqb_spec c 37); [cbn in H; injection H as <- _; lia|].
    cbn in H. eapply IH. exact H.
  Qed.
  Lemma lit_run_sfx : forall i, (0 <= i)%Z -> let n := zlength (lit_run (sfx i)) in
    (i + n <= Z.max i (zlength fmt))%Z /\ skipn (length (lit_run (sfx i))) (sfx i) = sfx (i + n)
    /\ (forall j, 0 <= j < n -> znth fmt (i + j) <> 0 /\ znth fmt (i + j) <> 37)%Z
    /\ lit_run (sfx i) = firstn (Z.to_nat n) (sfx i).
  Proof.
    intros i Hi. cbv zeta. pose proof (lit_run_length (sfx i)) as L. unfold zlength.
    split. { unfold sfx in L |- *. rewrite length_skipn in L. lia. }
    split. { rewrite sfx_skipn by lia. reflexivity. }
    split.
    - intros j Hj.
      assert (E : nth_error (lit_run (sfx i)) (Z.to_nat j) = Some (znth fmt (i + j))).
      { rewrite lit_run_firstn. rewrite nth_error_firstn. destruct (Nat.ltb_spec0 (Z.to_nat j) (length (lit_run (sfx i)))); [|lia].
        unfold sfx. rewrite nth_error_skipn. replace (Z.to_nat i + Z.to_nat j)%nat with (Z.to_nat (i + j)) by lia.
        apply znth_nth_error. unfold sfx in *. rewrite length_skipn in L. unfold zlength. lia. }
      exact (lit_run_in _ _ _ E).
    - rewrite Nat2Z.id. apply lit_run_firstn.
  Qed.
End Sfx.

Lemma land_M64_id : forall x, (0 <= x < 2^64)%Z -> Z.land x 18446744073709551615 = x.
Proof. intros x Hx. change 18446744073709551615%Z with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.

Lemma landM64_zero : forall p, (-2^63 <= p < 2^63)%Z -> (Z.land p 18446744073709551615 = 0 <-> p = 0)%Z.
Proof.
  intros p Hp. change 18446744073709551615%Z with (Z.ones 64). rewrite Z.land_ones by lia.
  split; intros H; [|subst p; reflexivity]. Z.div_mod_to_equations. nia.
Qed.
Lemma if_false_Z : forall a b : Z, (if false then a else b) = b. Proof. reflexivity. Qed.
Lemma if_true_Z : forall a b : Z, (if true then a else b) = a. Proof. reflexivity. Qed.

Lemma div10_magic : forall x, (0 <= x < 2^64)%Z ->
  Z.shiftr (Z.shiftr (x * 14757395258967641293) 64) 3 = (x / 10)%Z.
Proof.
  intros x Hx. rewrite !Z.shiftr_div_pow2 by lia. rewrite Z.div_div by lia. change (2^64 * 2^3)%Z with (2^67)%Z.
  pose proof (Z.div_mod x 10 ltac:(lia)) as E. pose proof (Z.mod_pos_bound x 10 ltac:(lia)) as R.
  pose proof (Z.div_pos x 10 ltac:(lia) ltac:(lia)) as Q0. pose proof (Z.div_lt_upper_bound x 10 (2^64) ltac:(lia) ltac:(lia)) as Q1.
  set (q := (x / 10)%Z) in *. set (s := (x mod 10)%Z) in *. clearbody q s. subst x.
  symmetry. apply (Z.div_unique_pos _ _ _ (2 * q + s * 14757395258967641293)%Z).
  - change (2^67)%Z with 147573952589676412928%Z. change (2^64)%Z with 18446744073709551616%Z in Q1. lia.
  - change (2^67)%Z with 147573952589676412928%Z. lia.
Qed.
Lemma lor48_digit : forall d, (0 <= d < 10)%Z -> Z.lor d 48 = (48 + d)%Z.
Proof.
  intros d Hd.
  assert (H : (d = 0 \/ d = 1 \/ d = 2 \/ d = 3 \/ d = 4 \/ d = 5 \/ d = 6 \/ d = 7 \/ d = 8 \/ d = 9)%Z) by lia.
  destruct H as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]]; reflexivity.
Qed.
Lemma le1_small : forall v, (0 <= v < 256)%Z -> le1 (Z_to_bv 64 v) = [Z_to_bv 8 v].
Proof. intros v Hv. unfold le1. rewrite unsigned_lit by lia. cbn [Z_to_le_bytes]. reflexivity. Qed.

Lemma digits_aux_S : forall f b d y acc,
  digits_aux (S f) b d y acc = if y =? 0 then acc else digits_aux f b d (y / b) (d (y mod b) :: acc).
Proof. reflexivity. Qed.
Lemma digits_aux_acc : forall f b d y acc, digits_aux f b d y acc = digits_aux f b d y [] ++ acc.
Proof.
  induction f as [|f IH]; intros b d y acc; [reflexivity|]. rewrite !digits_aux_S.
  destruct (y =? 0)%Z; [reflexivity|]. rewrite (IH _ _ _ (d (y mod b)%Z :: acc)), (IH _ _ _ [d (y mod b)%Z]). rewrite <- app_assoc. reflexivity.
Qed.
Lemma digits_aux_fuel : forall b f d y acc, (1 < b)%Z -> (0 <= y < b ^ Z.of_nat f)%Z ->
  digits_aux f b d y acc = digits_aux (S f) b d y acc.
Proof.
  intros b. induction f as [|f IH]; intros d y acc Hb Hy.
  - rewrite digits_aux_S. rewrite Z.pow_0_r in Hy. replace y with 0%Z by lia. reflexivity.
  - rewrite !digits_aux_S. destruct (Z.eqb_spec y 0); [reflexivity|].
    apply IH; [lia|]. rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hy by lia. split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|]. rewrite Z.mul_comm. lia.
Qed.
Lemma dec_digits_0 : dec_digits 0 = [].
Proof. reflexivity. Qed.
Lemma dec_digits_small : forall x, (1 <= x <= 9)%Z -> dec_digits x = [48 + x]%Z.
Proof.
  ltac2:(KReplay.run1z (kr_t_F_printf_core_common ()) [] "#%9>p%1p%2p%3p%4p'2g0000S10g000NS11g000iS12g005HS13g005fS14O1f0O2Q12f0Q!s<$eZS15g00f?S16Q16Q14O1!s$%S17O2O2S18g003TS19g006eS1:Q10O1g00i]S1;Q!s6+12RS1<f1g001ES1=O2S1>g00GFS1?!sJ+oS1@g009US1AQ!s%Xg00GfS1B!ts%CO1S1DO1S1EO1S1FO1S1GO1S1HO1S1IO1S1JO1S1KO1S1LO1S1MO1S1NO1S1OO1S1PO1S1QO1S1RO1S1SO1S1TQ13!v+$5!v23UQ!w+$M[S1V!sK'!s%+5!sQ-!sU%Wf0O2S1Xi201vpB0120S1Yg014MS1Zf1Q1UO2S1[g007cS1\Q10Q1VQ1Wg014jS1]!sI&O2Q!vb&O3S1^O5S1_n010!s#$20001!wN,06KS1`!s6'f0Q!s}-f!sp2aO3i211l!ti$1Q19!s]'Q!xH,Q1<Q1[Q1=O2Q1^Q1@Q1SQ1UQ1YQ1Z!s@$!u:$b!t6/Q1]!s@'!s\$O3S1cO5S1d!u+9Q!u#,!tH1f2!tG$S1e!u,'f0!si00Q1aO3!u6Db!u6&c!u6$R!u6-b!u6&f!u64b!u6+cO3S1gO5S1h!tK-1!u6E!u++!t^3Zf2!tF&i!uW&j!tN2!sG&!wv1k!ut3!v&Wf!v&&g!v&$Q!v&-f!tb&l!v&4f!t[+gO3S1mO5S1n!v&gjQ1k!v;4Q1i!tX&o!v<&p!t`4i!t`+kO3S1q!v801!v821!z53!vFGl!vF&m!vF$P!vF-l!tl&r!td4l!td+mO3S1sO5S1t!vFxpQ1q!vW6o!ti&u!vW&v!tq4o!tq+qO3S1w!vW>1!vW3!veWr!ve&s!ve$O!ve-r!tz&x!tr4r!tr+sO3S1yO5S1z!ve~!ve-vQ1w!vv6u!tz&{!vv&|!u&4u!u&+wO3S1}!vvL!w+hx!w+&y!w+$N!w+-x!u0&~!u$4x!u$+yO3S20O5S21!w+~!w+?|Q1}!w=6{!u3%2!#8U%23!u;4{!u;+}O3S24!w=Z!wKh~!wK%20!wK$M!wK-~!u>&5!u64~!u6'20O3S26O5S27!wK~!wKO23Q24!w\52!#:Z%28!w\&9!uL32!#:['24O3S2:!w\h!wjg25!wj&6!wj$L!wj,25!uL&;!uD45!uD+6O3S2<O5S2=!wj~!wj`29Q2:!w{68!uU&>!w{&?!u]48!u]+:O3S2@!w{v!x1h;!x1&<!x1$K!x1-;!uZ&A!uR4;!uR+<O3S2BO5S2C!x1~!x1q2?Q2@!xB6>!uf&D!xB&E!un4>!un+@O3S2F!xB~!xB%!xPhA!xP&B!xP$J!xP-A!uh&G!u`4A!u`+BO3S2HO5S2I!xP~!xP~!s7$EQ2F!xa6D!uw&J!xa&K!v#4D!v#+FO3S2L!xa~!xa7!xohG!xo&H!xo$I!xo-G!uv&M!un4G!un+HO3S2NO5S2O!xo~!xo~!xo82KQ2L!y$6J!v0&P!y$&Q!v84J!v8+LO3S2R!y$~!y$E!y6hM!y6&N!y6$H!y6-M!v+&S!u|4M!u|+NO3S2TO5S2U!y6~!y6~!y6I2QQ2R!yG6P!vA&V!yG&W!vI4P!vI+RO3S2X!yG~!yGS!yUhS!yU&T!yU$G!yU-S!v:&Y!v24S!v2+TO3S2ZO5S2[!yU~!yU~!yUZ2WQ2X!yf6V!vR&\!yf&]!vZ4V!vZ+XO3S2^!yf~!yfa!ythY!yt&Z!yt$F!yt-Y!vH&_!v@4Y!v@+ZO3S2`O5S2a!yt~!yt~!ytk2]Q2^!z,6\!vc&!#fR$S2c!vk4\!vk+^O3S2d!z,~!z,o!z;h_!z;&`!z;$E!z;-_!vV&e!vN4_!vN+`O3S2fO5S2g!z;~!z;~!z;|2cQ2d!zL6!#mV%2h!zL&i!v|4!#m^'2dO3S2j!zL~!zL}!zZhe!zZ&f!zZ$D!zZ-e!vd&k!v\4e!v\+fO3S2lO5S2m!zZ~!zZ~!zZ~!zZ22iQ2j!wD21ZQ2h!w,&n!zk&o!w54h!w5+jO3S2p!zk~!zk~!zk0!zyhk!zy&l!zy$C!zy-k!vr&q!vj4k!vj+lO3S2rO5S2s!tg1!t2,!zy~!zy~!zy~!zy'2oQ2p!uB0!{2%n!w>&t!{2&u!wF4n!wF+pO3S2v!{2~!{2~!{2>!{@hq!{@&r!{@$AQ1BO1!{E-q!w,&w!v}4q!v}+rO3S2xO5S2y!tl1!t7,!{E~!{E~!{E~!{E<2uQ2v!uS0!{V%t!wO&z!{V&{!wW4t!wW+vO3S2|!{V~!{V~!{VL!{dhw!{d&x!{d$B!{_-w!vl$!w'4w!w'+xO3O5!t^1!t%,!{V~!{V~!{V~!{VM2{Q2|!ud0!{g%z!wW&=!w\6z!w\+|O3!{^~!{^~!{^Z!{lMg015Jf1!v_$g015lS2}!zg$0!s;%3Q1>O2!zc$;Q!sA+3!sA&!{77f1!{68<Q1Zf!#|<&~!ww7!sD'30O!$:>-3!sn5Q2!$%q%3!xh:!$%v'3!sh$3!sh53!$$=%34!sh83!$$:'33O3S35!sh64!sh&6!sh94!sh+5O3S37!sh66!sh&8!sh96!sh+7O3S39!sh6!#}V%3:!sh9!#}S'39O3S3;!sh6:!sh&<!sh9:!sh+;O3S3=!sh6<!sh&>!sh9<!sh+=O3S3?!sh6!#zP%3@!sh9!#zM'3?O3S3A!sh6@!sh&B!sh9@!sh+AO3S3C!sh6B!sh&D!sh9B!sh+CO3S3E!sh6!#w'%3F!sh9!#w$'3EO3S3G!sh6F!sh&H!sh9F!sh+GO3S3I!sh6H!sh&J!sh9H!sh+IO3S3K!sh6!#s?%3L!sh9!#s<'3KO3S3M!sh6L!sh&N!sh9L!sh+MO3S3O!sh6N!sh&P!sh9N!sh+OO3S3Q!sh6!#o4%3R!sh9!#o1'3QO3S3S!sh6R!sh&T!sh9R!sh+SO3S3U!#>h23T!sG$!s^4T!s^+U!#>h4!s4~!s4~!s4f!#:@5!vV,f5O!#8^/VO3f!#B'$0f4Q1=O3S3Wp-0p-0!sZ$?g00VkS3XO1Q1:Q3XO1g00\GQ10f1O2S3Yg00]CS3Z!sy$g00]aS3[g00^ES3\!s;'_0S3]g00_OS3^Q3^g00_oS3_g00b;S3`Q!sQ&Q3]Q!sG$Q!sB%_S3a!$U#$cJ!t^$4O2S3bg00cmg00fdS3c!s>$=O2S3dO4g00gGS3eO7g00ggS3fQ3^O1Q3[!t1:a3S3g!sB7Q!td9Q!t_$Q!tE&3!$VO$2g00mbS3hQ3bO4Q3eO7S3ig00aWS3j!sm7f3O6O7Q!tm+!sK94O6O8O8g00hI!sG,_O2S3kg00hkf0f2g00I>S3lQ1;g00j=S3mO2!xA$!s6$]f0f!|2$mO3dg00kI!vO%f1O3O4S3ni224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__p!s4%6i274__p2!s4$7!y]-!yv$!wm$3Q11Q12!vY'f1O2f2O2f4pB1000!s++125!s+$6!s+$7f0!#AW/!#AJ&!{?-6!{?1oO3Q12f6Q17O2f6f1f5O5i287__arith!uC$8i291e!t|$9f!$^>$6OQ3WO!#L?$0Q1=!u5'!tH'!#52-!uH%!#4F2f!#?Q'!t]-!#YV4f0!#5k%q!sk80!#52'pO3S3r!#6T5!#V7%3s!#6T8!#V<'3rO3S3t!sh6s!sh&u!sh9s!sh+tO3S3!#S:53!$N4%3w!sh9!$N1'3vO3S3x!sh6!#OU$S3y!sh9!#Ot'3xO3S3z!sh6y!sh&{!sh9y!sh+zO3S3!#Lg53!$L3%3}!sh9!$L0'3|O3S3~!sh6}!sh%4!y$8!sE'O2Q3~O3S4!#HT54!x}&4!#HT84!x~+41O3S4!#HT54!#HT%4!#HT84!#HT'43O3S4!#HT54!#HT%4!#HT84!#HT'45O3S4!#HT54!#HT%4!#HT84!|%+47O3S4!#HT54!#HT%4!#HT84!#HT'49O3S4!#HT54!#HT%4!#HT84!#HT'4;O3S4!#HT54!#HT%4!#HT84!#HT'4=O3S4!#HT54!#HT%4!#HT84!#HT'4?O3S4!#HT54!#HT%4!#HT84!#HT'4AO3S4!#HT54!#HT%4!#HT84!#HT'4CO3S4E!#BT24!#H3$!s^4!#HJ'4E!#BT~!#BT~!#BTg!#BF43oO3i2:1zpB012:!#9:$f5!v]$!#99,!vn%X!#8m+!s_$!sZ&3l!sO+3VO2Q30g016hf5!w_$0Q1?Q!#Bk-Q3YQ!#BZ%!#@r9Q!#@m:i!#@pAbQ3h!#@v&7O2!#@f%!#@C-!#AnVdQ!#A\-!tQCg017K!tS'U!tS-O8Q3kQ3n!#@C$!#@7$!#@-$!#?~$!sW$8!#?R&=f!#C&$1c!$qe'!#?O-f0f6f5O!sm%8S4FO3O6!#>4;Q1=!|_%!#YC61=!}'&G!}'8!sE&O!#YC%4H!}m6!$Gf%4I!}m9!$Gk'4HO3S4J!sh6I!sh&K!sh9I!sh+JO3S4!$F054K!sh&M!sh9K!sh+LO3S4N!sh6!$Cl%4O!sh9!$Cq'4NO3S4P!sh6O!sh&Q!sh9O!sh+PO3S4!$A}54Q!sh&S!sh9Q!sh+RO3S4T!sh6!$?S%4U!sh9!$?X'4TO3S4V!sh6U!sh&W!sh9U!sh+VO3S4!$=S54W!sh&Y!sh9W!sh+XO3S4Z!sh6!$:s%4[!sh9!$:x'4ZO3S4\!sh6!$y:%4]!sh9!$y?'4\O3S4!$8b54]!sh&_!sh9]!sh+^O3S4`!sh6!$5t%4a!sh9!$5y'4`O3S4b!sh6a!sh&c!sh9a!sh+bO3S4!$3R54c!sh&e!sh9c!sh+dO3S4f!sh6!$0V%4g!sh9!$0['4fO3S4h!sh6g!sh&i!sh9g!sh+hO3S4j!#=m3!$w>$!s^4!$wU'4j!#=m~!#=m~!#=mzVO3eQ2~g0182!#<w$!#8q$i2;1npB012;f0O1i2<1bi2=1rn10212<12=0102111291112;pB212<!s+$=Q2yg018US4k!wf,2wQ2xO5O6Q2sQ4k!#~l12qQ2r!sD%m!sD$!$/L&2kQ2l!s?%g!s?$!$7`&2eQ2f!s?%a!s?$!$?U&2_Q2`!s?%[!s?$!$G'&2YQ2Z!s?%U!s?$!$N:&2SQ2T!s?%O!s?$!$U&&2MQ2N!s?%I!s?$!$[S&2GQ2H!s?%C!s?$!$a]&2AQ2B!s?%=!s?$!$gH&2;Q2<!s?%7!s?$!$ll&25Q26!s?%1!s?$!$qq'~Q20!s?$1z!s?$!$vW'xQ1y!s?%t!s?$!$zv'rQ1s!s?%n!s?$!$~v'lQ1m!s?%h!s?$!%&W'fQ1g!s?%d!s?$!%,t'bQ1c!s?%_!s?$!%0E'[Q1^!s?%!$'x$T!x2'!#r/+O5!sY$T!s>5!#?b/g01:;f1O!#X;01O!#V\,O3ei2>2Hx!zI$>i2?1!s1%?o").
Qed.
Lemma dec_digits_step : forall x, (10 <= x < 2^64)%Z -> dec_digits x = dec_digits (x / 10) ++ [48 + x mod 10]%Z.
Proof.
  intros x Hx. unfold dec_digits at 1. change 20%nat with (S 19). rewrite digits_aux_S.
  destruct (Z.eqb_spec x 0); [lia|]. rewrite digits_aux_acc. apply (f_equal2 (@app Z)); [|reflexivity]. unfold dec_digits. apply digits_aux_fuel; [lia|].
  split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|].
  apply Z.lt_trans with (2^64)%Z; [lia|]. vm_compute. reflexivity.
Qed.
Lemma digits_aux_length : forall f b d y acc, (length (digits_aux f b d y acc) <= f + length acc)%nat.
Proof.
  induction f as [|f IH]; intros b d y acc; [cbn; lia|]. rewrite digits_aux_S.
  destruct (y =? 0)%Z; [cbn; lia|]. specialize (IH b d (y / b)%Z (d (y mod b)%Z :: acc)). cbn [length] in IH. lia.
Qed.
Lemma dec_digits_length : forall x, (length (dec_digits x) <= 20)%nat.
Proof. intros x. unfold dec_digits. pose proof (digits_aux_length 20 10 (fun v => 48 + v)%Z x []) as L. cbn [length Nat.add] in L. exact L. Qed.
Lemma dec_digits_range : forall x, Forall (fun c => 48 <= c < 58)%Z (dec_digits x).
Proof.
  intros x. unfold dec_digits.
  assert (G : forall f y acc, Forall (fun c => 48 <= c < 58)%Z acc -> Forall (fun c => 48 <= c < 58)%Z (digits_aux f 10 (fun v => 48 + v)%Z y acc)).
  { induction f as [|f IH]; intros y acc Ha; [exact Ha|]. rewrite digits_aux_S.
    destruct (Z.eqb_spec y 0); [exact Ha|]. apply IH. constructor; [|exact Ha]. pose proof (Z.mod_pos_bound y 10 ltac:(lia)). lia. }
  apply G. constructor.
Qed.

Lemma rw_CB_length : forall m A n (bs : list byte), rw_cells asegs m A [CB n bs] -> length bs = n.
Proof. intros m A n bs [[[H _] _] _]. exact H. Qed.
Lemma upd_firstn_part : forall {X} (l : list X) i x n, (n <= i < length l)%nat -> firstn n (upd l i x) = firstn n l.
Proof.
  intros X l i x n H. rewrite upd_firstn_skipn by lia. rewrite firstn_app, firstn_firstn, length_firstn.
  replace (Nat.min n i) with n by lia. replace (n - Nat.min i (length l))%nat with 0%nat by lia. cbn. apply app_nil_r.
Qed.
Lemma upd_skipn_at : forall {X} (l : list X) i x, (i < length l)%nat -> skipn i (upd l i x) = x :: skipn (S i) l.
Proof.
  intros X l i x H. rewrite upd_firstn_skipn by lia. rewrite skipn_app, length_firstn.
  replace (Nat.min i (length l)) with i by lia. rewrite Nat.sub_diag, skipn_all2 by (rewrite length_firstn; lia). reflexivity.
Qed.

Lemma hex_digits_0 : forall l, hex_digits l 0 = [].
Proof. reflexivity. Qed.
Lemma hex_digits_step : forall l x, (0 < x < 2^64)%Z ->
  hex_digits l x = hex_digits l (x / 16) ++ [Z.lor (znth XDIGITS (x mod 16)) l].
Proof.
  intros l x Hx. unfold hex_digits at 1. change 16%nat with (S 15). rewrite digits_aux_S.
  destruct (Z.eqb_spec x 0); [lia|]. rewrite digits_aux_acc. apply (f_equal2 (@app Z)); [|reflexivity]. unfold hex_digits. apply digits_aux_fuel; [lia|].
  split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|].
  change (16 * 16 ^ Z.of_nat 15)%Z with (2^64)%Z. lia.
Qed.
Lemma hex_digits_length : forall l x, (length (hex_digits l x) <= 16)%nat.
Proof. intros l x. unfold hex_digits. pose proof (digits_aux_length 16 16 (fun v => Z.lor (znth XDIGITS v) l) x []) as L. cbn [length Nat.add] in L. exact L. Qed.
Lemma hexchar_ok0 : forall n, (0 <= n < 0 + Z.of_nat 16)%Z -> ((48 <=? Z.lor (znth XDIGITS n) 0) && (Z.lor (znth XDIGITS n) 0 <? 103))%Z = true.
Proof. apply Zrange_forallb. vm_compute. reflexivity. Qed.
Lemma hexchar_ok32 : forall n, (0 <= n < 0 + Z.of_nat 16)%Z -> ((48 <=? Z.lor (znth XDIGITS n) 32) && (Z.lor (znth XDIGITS n) 32 <? 103))%Z = true.
Proof. apply Zrange_forallb. vm_compute. reflexivity. Qed.
Lemma hexchar_range : forall l v, (l = 0 \/ l = 32)%Z -> (0 <= v < 16)%Z -> (48 <= Z.lor (znth XDIGITS v) l < 103)%Z.
Proof.
  intros l v [-> | ->] Hv.
  - pose proof (hexchar_ok0 v ltac:(cbn; lia)) as E. apply andb_true_iff in E. destruct E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2. lia.
  - pose proof (hexchar_ok32 v ltac:(cbn; lia)) as E. apply andb_true_iff in E. destruct E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2. lia.
Qed.
Lemma hex_digits_range : forall l x, (l = 0 \/ l = 32)%Z -> Forall (fun c => 48 <= c < 103)%Z (hex_digits l x).
Proof.
  intros l x Hl. unfold hex_digits.
  assert (G : forall f y acc, Forall (fun c => 48 <= c < 103)%Z acc -> Forall (fun c => 48 <= c < 103)%Z (digits_aux f 16 (fun v => Z.lor (znth XDIGITS v) l) y acc)).
  { induction f as [|f IH]; intros y acc Ha; [exact Ha|]. rewrite digits_aux_S.
    destruct (Z.eqb_spec y 0); [exact Ha|]. apply IH. constructor; [|exact Ha]. apply hexchar_range; [exact Hl|]. pose proof (Z.mod_pos_bound y 16 ltac:(lia)). lia. }
  apply G. constructor.
Qed.

Lemma ift : forall (X : Type) (a b : X), (if true then a else b) = a. Proof. reflexivity. Qed.
Lemma iff : forall (X : Type) (a b : X), (if false then a else b) = b. Proof. reflexivity. Qed.

Lemma lo64_range : forall y, (0 <= lo64 y < 2^64)%Z.
Proof. intros y. unfold lo64. rewrite SoftFloat.wrap64_mod. apply Z.mod_pos_bound. lia. Qed.
Lemma hi64_range : forall y, (0 <= hi64 y < 2^64)%Z.
Proof. intros y. unfold hi64. rewrite SoftFloat.wrap64_mod. apply Z.mod_pos_bound. lia. Qed.
Lemma lo64_hi64 : forall y, (0 <= y < 2^128)%Z -> (lo64 y + 2^64 * hi64 y)%Z = y.
Proof.
  intros y Hy. unfold lo64, hi64. rewrite !SoftFloat.wrap64_mod. rewrite Z.shiftr_div_pow2 by lia.
  rewrite (Z.mod_small (y / 2^64)) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; [lia|]; change (2^64 * 2^64)%Z with (2^128)%Z; lia]).
  pose proof (Z.div_mod y (2^64) ltac:(lia)). lia.
Qed.

Section Ranges128.
  Local Open Scope Z_scope.
  Lemma mk128_range : forall hi lo, 0 <= hi < 2^64 -> 0 <= lo < 2^64 -> 0 <= mk128 hi lo < 2^128.
  Proof.
    intros hi lo Hh Hl. unfold mk128. apply Bytes.lor_lt_pow2; [|lia].
    rewrite Z.shiftl_mul_pow2 by lia. change (2^128) with (2^64 * 2^64). nia.
  Qed.
  Lemma shr64_range64 : forall a k, 0 <= a < 2^64 -> 0 <= k -> 0 <= Z.shiftr a k < 2^64.
  Proof. intros. apply PropExec.Z_shiftr_range; lia. Qed.
  Lemma sra63_range : forall x, 0 <= sra63 x < 2^64.
  Proof. intros x. unfold sra63, ONES64. destruct (is_neg64 x); cbn; lia. Qed.
  Lemma f128_of_d_range : forall d, 0 <= f128_of_d d < 2^128.
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_printf_core_common ()) [] "#$,|p%1p%2p%3p'2g0000S10g01;YS11f0O1Q!s5$<nS12g01=NS13f0g005HS14g005fS15O1O2Q!s5$eZS16g00f?S17Q16Q!s+&5O1O1S18O1!s$%S19O2Q10Q12Q13f1Q14!sQ$8O1S1:O1S1;O2Q!s'%0Q13Q12f2!sK$6!s%1!t#&<O1S1=!s2%>O1S1?O2Q!s'%0g01>dS1@f4O1g000NS1Ag000iS1Bg001ES1CQ11f4O1O2g001cS1D!s7&g01@AS1E!tn'!t=&F!s6'!s%2!sE&G!u],HO1S1IO2S1JO2O2eQ1AQ1BQ1Cf3O2Q1Df3Q!s@%g01@^S1KQ13f4!up&;Q1@g01BOS1L!s;&!u9$I>S1M!v7,4Q!ue+S1N!u:$6KS1OQ10f1Q1NO3S1PeQ1PQ!s\&!w:$5!u:$!x&&9O2S1QO2Q!s\%4Q1QO3S1ReQ1R!s\'1f7!sS%!sI$6!s7'3S1SeQ1Sg01BoQ1FQ!ue%TQ1DQ1CQ1FO2S1U!uk%!sB$!s?'JO2S1VpB1!z4$W!s/'X!sQ'!s_$Yg01CWS1Zg01D3!t,%f1O3pB0000i202HapB0120S1[Q1YQ1Z!sf'JO2!sz%pB1!sF$\f1Q1Mg01DWg01E=!t4'O2Q1UeO1S1]Q1Wg00GFS1^g00VkS1_!w8$6eS1`Q!s3&\eS1aQ10!s3$]CS1b!s3'b;S1cg00^ES1d!s;'_0S1eg00_OS1fQ1fg00_oS1gg00b_S1h!za$0fdS1i!w-$CO2S1jg00mbS1kQ!s<&;O2O4g00gGS1lO7g00hIQ!t3&Q1gO2S1mg00hkf0f2!u]$0i]S1ng00j=S1o!x#&!s6$]f0f!ul$oO3dg00kI!tG%f1O3O4S1pi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3!w8';O2f0i247__arith!sD$4i256__sat1!s6$5i26!s6%0!s6$6!s<'78heq_aRe!t3%7i28!s8%Ex!s8%8i29:heq_signHi!s:$9O4!|a,2O2S1qQ1Df2!|d&S1rQ1@Q1LQ12f5!|6,O1Q1rQ!|S/6!|S/s!{M+3Q1sO3S1teQ1t!|N07!}['O2S1u!sW+5Q1uO3S1veQ1v!sW08!}#4w!s\+7Q1wO3S1xeQ1x!}#,:!}#-9!s7'3S1yeQ1yQ1TQ1XQ1[Q1\Q!zy$Q1^!zb$Q!zj&Q!ze&Q!z`,a3S1z!yN,eQ!zQ$Q1gQ1c!s=9h!tZ$jQ!zI,!#5Q7!s%~!s%F6!s%=>!#73&O1S1{!s3,!s$~!s$$S1|O2S1}O4Q1lO7!v~B}g017KS1~g01E^!s9$!w3%FO2g01FAQ1H!xj$20!sw&O7Q1mQ1!|%%!|i%2!}E'!{w&Q1|!#6m%|!{v&f!}&%4!}&%!}6/!}&%!|v':!}0%Sig!s8$:!|z%!t#+g01F_S2!z[$DQ21!||'22eQ22!|f07!|f-23!{4+4Q23O3S24eQ24!|53!|f+25!sW+6Q25O3S26eQ26!sW09!|f327!s\+8Q27O3S28eQ28!|f,;!|f-:!s7'3S29eQ29!|fUQ!|a~!|a~!|a/HO1S2:!{<E!s$US2!x8$<!{nH2<Q1~Q!{JP2;!zD&;!{JP!{>;H6S2=!sx&=!{>+>eQ2>!wp$0!#9e+1O2S2?Q1Df!{g,@Q2@g01IRS2Ag01JcS2Bf3f!sB$Cf9Q2Af3f!|01<!|0/D!#8>,2DO3S2EeS2FQ2E!{Z0=!|3/G!sZ+;Q2GO3S2HeS2IQ2H!sZ0>!|64J!s_+=Q2JO3S2KeS2LQ2K!|9,@!|9-?!s7'3S2MeS2NQ2M!|<70!|?3g00\GQ10!vQ%O!#:-,]aS2P!y#9!|b[g00cJ!s4$5O2S2Q!yb&S2R!z:BQ!z:2S2Sg00ggS2TQ1fO1Q2SO8!zO;i2;4__x1pB012;S2U!yA00O2S2VQ1Df0!yA&Q2@!#Et,;S2Wf0f;f9O2!z|T!y5%!x_%!x+%!w`;2UQ!t6$:f8!t6UO4!t8VAf>!t8=S2X!t;=i2<2Hs!vm$<i2=2He!s2$=i2>1!s=%>i2?1!s<%?!}R&!}6$!~z-BQ2Cf!{R$Y!~2&Y!wF&!wC+!wI'>!s+$?g01K@S2Zg012RS2[f8!#H`$2\O1S2]Q1n!s%$!#<P'nQ10f0!s-%Q2ZQ2[f:!|w${O1S2^!#Np$1K^S2_!t]$BQ13g01M4S2`!sP&!#7@@!#R4$2a!#6N+b!#6[-cO2S2d!sn-:O1S2e!sC%fO2S2gQ12!#;k%GO1S2hO2S2iO2f8O2S2j!#<1'2aO1S2kO2S2lO2Q!t~+21Q!sU,mQ2lO2n010!s#$2010!us+[f9!vJ$!sa,13!wL$!tU$n!vf&o!so%pf9!sP1g01NJS2q!uA-6Q16Q!ue1rg01O`S2sf9O1O2S2t!t,&ug01Q=S2v!wQ+g01Q[S2wQ2qQ!sV%!t%$=O1S2xO2S2y!sy%z!ux$g01S4S2{Q2y!#J@$2Q12!vX,!#65$2{g01SRS2|Q!tw,<!sm%}!t3&!#J{$!sh$!vE-000S2~Q2=O2S30!vl&31!sx%TiS32Q2yO1S33!wV%2{Q2`!u,/6Q!xC&34!#8{&35O2S36O2S37!t;21!wh01S38!{e%38Q1EQ!#Wf$2:!v`$39!#;{$!z{&9Q!zs%!{O;!xJ/2`f;Q2cO2!wJ$Q12f:Q!yu$3:O2!xN$13f:Q!yj$3;!yj2!sJ+3;!yg3S3<!t}&<Q!tm'g01V?S3=Q2jQ2lf2Q2gQ2i!#OC%2d!tP$O1Q1Kf9Q2h!#<O/;!#<O,3>!#:l'8Q3>O3S3?eS3@Q3?!#;s/<!#<O,3A!sZ+:Q3AO3S3BeS3CQ3B!#='2!#<O03!#=d+<Q3DO3S3EeS3FQ3!#=d'1f?!#<O,>!s7'3S3GeS3HQ3GQ!#5{<S3IQ!u1%!t[%!t$%!s\%!#FCU!#F+J2hO2!#CT'!#B}:!#6~$h!#BmVO4S3JO4!xJ%f9!yV$O1S3KO4Q3=Q2m!xo&1Q2if4Q!sR$3KO4i2@1bn0112@01!{_%!sw$@Q2\!{5Bof9O2f:!#4j12qQ2rQ2s!#T6%!{K$!#3g,Q!#3b':O1Q2xO2S3LO1O1!{]&{Q3L!z4&M!#3U':!y;,S3N!~F$|!sl$}!t7+!#3F%S3O!#3I2Q2=!{t$9O2!t,$2Q3L!t=-!#38$:O1Q!#3''O2S3P!#4:31S3Q!|p&Q!|p+!vz$pf9f2Q2n!vB$!#Y/$C!|j'!z%n!#MF\j!#SVHj!#JfS1CO2Q1V!zoYQ3I!z[%31Q37f2Q2uQ30!#4L&!#:B$O1g01WnQ2~Q2=Q2z!#?1;3f;!x<$!yq$;!yq&!#:30;!#:3/!yY0;!yY%S3R!#9|83S!xh&S!#MF'!|x&:Q3M!#6C%Q3NQ3OQ1K!zn,!#D'UBf?!#FM~!#5$l!vk+!#5,H!sU+!yAX1!#PT/Q2{f1f0O2O2g00VQS3TQ1qQ2!~_$U!#Ev$Q3TQ2?Q2VO2!s[,2f1!#FF+S3VQ3U!sC,3f2!sC,g01Y@!t3%f0n20!x~'1!y#$000pB012@i2A1!#jj$A!tr&3VpB112@!s+$Af0Q!yj$!#<J/=!#<J-W!#;n-WO3S3XeQ3X!#Q<2!#<G+Y!#;f-YO3S3ZeQ3Z!sW0?!#<D3[!#;v,3[O3S3\eQ3\!#<A+A!#<A,@!s7'3S3]eQ3]!y^5p-0!#dhE`O!yc7g00aWS3^!sB7f2O6!zBN?!z=+!z?=i2B4__p!#Pt$Bp-0Q3Tf0!zU'?!xb&12B!s;+!~y/C!~y%O2O1!zvT3i2C1H!s3$CO4!#<T,0!#<T&f3O4O4g01YeQ33Q36Q1Ig01[=Q2yO1!#=d'!#F4$!w&$!#Yl+\lS3`Q3_O1S3a!#4N%a!#S0'!~oK!x7$!x:5!#Vo+Q!#VjP2RQ!xH:3O6O7Q!#Un'R!#Un<!#Uf$!wv,!~Y%2Vf1O2Q2?!#UZ-!x$,DQ3`Q1LfB!#=l+B!#=l0O1S3b!v?$Q3bf8O3!x?S!y5&3PO2e!xD&5!xF0!#At'!#B07!#:T0Q!#Rw%!#Jc&8!#Jc&!#JL18!#JL07!#JL%cO2f6O!#pd%!#JL$d!#JL2!sJ'3d!#Q5<7!#Q5/of6O2f7!#CZ:7!#CZA7!#CZ'e!#CZ&7Q2{Q3e!#<y07!#<y<7O!#Ot<!#CQ&6!#CQ+e!t4-!xc%7!xc22!#OMBf!|J&f!#C\%ei2D1G!wz$Di2E4RIMP!s4$Ei2F4RINF!s4$Fi2G7R!#vU,Gi2H5R!#ln'Hi2I5R!#wA'Ii2J6!sT-Ji2K4!sS+Ki2L4!#w['Li2M4!s`+M!~S/^CS3gf0!#7S$DQ!s2%!u/,N1d!|E$No").
Qed.
End Ranges128.

Lemma sx32_int : forall (slot : word) i, (-2^31 <= i < 2^31)%Z -> (bv_unsigned slot mod 2^32 = i mod 2^32)%Z ->
  sx32 slot = Z_to_bv 64 (i mod 2^64).
Proof.
  intros slot i Hi E. unfold sx32. rewrite Z_to_bv_mod64. apply Z_to_bv_eqm. f_equal.
  change (2^32)%Z with 4294967296%Z in E.
  rewrite swrap32_eq. rewrite <- Zplus_mod_idemp_l, E, Zplus_mod_idemp_l.
  rewrite Z.mod_small by lia. lia.
Qed.
Lemma zx32_uint : forall (slot : word) u, (bv_unsigned slot mod 2^32 = u)%Z -> zx32 slot = Z_to_bv 64 u.
Proof. intros slot u E. unfold zx32. rewrite E. reflexivity. Qed.

Lemma land_land_same : forall a m, Z.land (Z.land a m) m = Z.land a m.
Proof. intros. rewrite <- Z.land_assoc, Z.land_diag. reflexivity. Qed.

Lemma le8_of_bytes : forall bs : list byte, length bs = 8%nat -> le8 (le_bytes_to_word bs) = bs.
Proof.
  intros bs HL. unfold le8, word_to_le_bytes, le_bytes_to_word.
  pose proof (bytes_le_to_Z_range bs) as HR. rewrite HL in HR. change (2 ^ (8 * Z.of_nat 8))%Z with (2^64)%Z in HR.
  rewrite unsigned_lit by lia. rewrite <- HL. apply Z_to_le_bytes_to_Z.
Qed.
Lemma cb8_c8_in : forall m A pre post bs, rw_cells asegs m A (pre ++ CB 8 bs :: post) -> rw_cells asegs m A (pre ++ C8 (le_bytes_to_word bs) :: post).
Proof.
  intros m A pre post bs [[Hwf Hb] Hw].
  apply cells_wf_app in Hwf. destruct Hwf as [H1 [H2 H3]]. cbn in H2.
  split; [split|].
  - apply cells_wf_app. split; [exact H1|]. split; [exact I | exact H3].
  - rewrite !cells_bytes_app in *. cbn [cells_bytes cbytes] in Hb |- *. rewrite le8_of_bytes by exact H2. exact Hb.
  - rewrite !cells_size_app in *. cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.
Ltac c8ify H := lazymatch type of H with rw_cells _ ?m ?A ?cs =>
  let rec go pre l := lazymatch l with
     | CB 8 ?b :: ?post => apply (cb8_c8_in m A pre post b) in H; cbn [app] in H
     | ?c :: ?l' => go constr:(pre ++ [c]) l'
     | [] => idtac end in
  go constr:(@nil cell) cs end.

Lemma printf_loop_S : forall {St : Type} (OUT : list Z -> M St unit) (OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z) fuel s args cnt,
  printf_loop OUT OUTFP (S fuel) s args cnt =
      match s with
      | [] => munr
      | c :: _ =>
        if (c =? 0)%Z then mret cnt else
        let lit := lit_run s in
        let l := zlength lit in
        let s1 := skipn (Datatypes.length lit) s in
        match s1 with
        | [] => munr
        | c1 :: s2 =>
          if ((c1 =? 37) && match s2 with [] => true | c2 :: _ => (c2 =? 37) end)%Z
          then munr
          else if (0 <? l)%Z then
            (if (INT_MAX - cnt <? l)%Z then munr
             else OUT lit ;;; printf_loop OUT OUTFP fuel s1 args (cnt + l))
          else
            match parse_dir s2, args with
            | Some (d, s3), a :: args' =>
                OUT [] ;;;
                cnt' <- conv OUT OUTFP cnt d a ;;
                printf_loop OUT OUTFP fuel s3 args' cnt'
            | _, _ => munr
            end
        end
      end.
Proof. reflexivity. Qed.
Lemma fp_calls_S : forall fuel s args,
  fp_calls (S fuel) s args =
    match s with
    | [] => []
    | c :: _ =>
      if (c =? 0)%Z then [] else
      let lit := lit_run s in
      let s1 := skipn (Datatypes.length lit) s in
      if (0 <? zlength lit)%Z then fp_calls fuel s1 args
      else match s1 with
           | _ :: s2 =>
             match parse_dir s2, args with
             | Some (d, s3), a :: args' =>
                 match a with
                 | PA_g dd =>
                     let fl := (if Z.land (d_fl d) LEFT_ADJ =? 0 then d_fl d else Z.land (d_fl d) (Z.lnot ZERO_PAD))%Z in
                     (f128_of_d dd, d_w d, d_p d, fl, d_t d) :: fp_calls fuel s3 args'
                 | _ => fp_calls fuel s3 args'
                 end
             | _, _ => []
             end
           | _ => []
           end
    end.
Proof. reflexivity. Qed.

Lemma In_firstn_w : forall {A} (x : A) n l, In x (firstn n l) -> In x l.
Proof. intros A x n l. revert n. induction l as [|y l IH]; intros [|n] H; cbn in H; try contradiction. destruct H as [->|H]; [left; reflexivity | right; eapply IH; exact H]. Qed.
Lemma In_skipn_w : forall {A} (x : A) n l, In x (skipn n l) -> In x l.
Proof. intros A x n l. revert n. induction l as [|y l IH]; intros [|n] H; cbn in H; try contradiction; [exact H|]. right. eapply IH. exact H. Qed.
Lemma Forall_sub : forall {A} (P : A -> Prop) (l : list A) n k, Forall P l -> Forall P (firstn n (skipn k l)).
Proof.
  intros A P l n k H. apply Forall_forall. intros x Hx. apply (proj1 (Forall_forall P l) H).
  eapply In_skipn_w. eapply In_firstn_w. exact Hx.
Qed.
Lemma zb_firstn : forall n l, zb (firstn n l) = firstn n (zb l).
Proof. intros. unfold zb. rewrite firstn_map. reflexivity. Qed.
Lemma zb_skipn : forall n l, zb (skipn n l) = skipn n (zb l).
Proof. intros. unfold zb. rewrite skipn_map. reflexivity. Qed.
Lemma bytes_at_sub : forall m A (l : list byte) k n,
  bytes_at asegs m A l -> (k <= length l)%nat ->
  bytes_at asegs m (A + Z.of_nat k) (firstn n (skipn k l)).
Proof.
  intros m A l k n H Hk.
  rewrite <- (firstn_skipn k l) in H. apply bytes_at_app in H. destruct H as [_ H]. rewrite length_firstn, Nat.min_l in H by lia.
  rewrite <- (firstn_skipn n (skipn k l)) in H. apply bytes_at_app in H. destruct H as [H _]. exact H.
Qed.

Definition dir_tyok (d : dir) : Prop :=
  (conv_type (d_t d) = Some (d_ty d) /\ d_t d <> 122%Z) \/ (d_t d = 117%Z /\ d_ty d = T_SIZET)
  \/ ((d_t d = 100 \/ d_t d = 105)%Z /\ d_ty d = PrintfModel.T_LLONG).

Lemma conv_state_tyok : forall s2 ty ps n, conv_state s2 = Some (ty, ps, n) ->
  let t := nth (n - 1)%nat s2 0%Z in (conv_type t = Some ty /\ t <> 122%Z) \/ (t = 117%Z /\ ty = T_SIZET) \/ ((t = 100 \/ t = 105)%Z /\ ty = PrintfModel.T_LLONG).
Proof.
  intros s2 ty ps n CS. destruct (conv_state_cases _ _ _ _ CS) as [(t & s' & -> & NE & CT & _ & ->) | [(t2 & s' & -> & CZ & _ & ->) | (t3 & s' & -> & CL & _ & ->)]]; cbn.
  - left. split; [exact CT | exact NE].
  - right. left. exact (conv_type_z_inv _ _ CZ).
  - right. right. exact (conv_type_ll_inv _ _ CL).
Qed.

Lemma parse_dir_conv_type : forall s d rest, parse_dir s = Some (d, rest) -> dir_tyok d.
Proof.
  intros s d rest PD. destruct (parse_dir_shape _ _ _ PD) as (_ & SH). destruct (parse_flags s 0) as [fl0 s1'].
  destruct SH as (_ & c1 & s1b & _ & _ & s2 & _ & c2 & s2b & _ & ps & n & PX). unfold dir_tyok.
  destruct PX as [(_ & _ & _ & CS & Ht & _) | (_ & _ & c3 & s3b & _ & _ & s3 & _ & CS & Ht & _)]; rewrite Ht; exact (conv_state_tyok _ _ _ _ CS).
Qed.

Lemma parse_dir_xp : forall s d rest, parse_dir s = Some (d, rest) ->
  ((d_xp d = false /\ d_p d = -1) \/ (d_xp d = true /\ 0 <= d_p d <= INT_MAX))%Z.
Proof.
  intros s d rest PD. destruct (parse_dir_shape _ _ _ PD) as (_ & SH). destruct (parse_flags s 0) as [fl0 s1'].
  destruct SH as (_ & c1 & s1b & _ & _ & s2 & _ & c2 & s2b & _ & ps & n & PX).
  destruct PX as [(_ & Hp & Hx & _) | (_ & Hx & c3 & s3b & _ & _ & s3 & G & _)].
  - left. split; [exact Hx | exact Hp].
  - right. split; [exact Hx|]. eapply getint_some_range; [|exact G]. unfold INT_MAX. lia.
Qed.

Lemma dir_ps_cases : forall d, dir_tyok d ->
  (dir_ps d = 0%Z /\ conv_type (d_t d) = Some (d_ty d)) \/ (dir_ps d = ZTPRE /\ d_t d = 117%Z /\ d_ty d = T_SIZET)
  \/ (dir_ps d = LLPRE /\ (d_t d = 100 \/ d_t d = 105)%Z /\ d_ty d = PrintfModel.T_LLONG).
Proof.
  intros d [[CT NE] | [[Ht Hty] | [Ht Hty]]]; unfold dir_ps, PrintfModel.T_SIZET, F_pop_arg.T_SIZET, PrintfModel.T_LLONG.
  - left. pose proof (conv_type_ty _ _ CT) as TY. destruct (Z.eqb_spec (d_ty d) 20); [lia|]. destruct (Z.eqb_spec (d_ty d) 19); [lia|]. split; [reflexivity | exact CT].
  - right. left. rewrite Hty. cbn. auto.
  - right. right. rewrite Hty. cbn. auto.
Qed.

Lemma c8_read4 : forall m A pre (w : word) post a,
  rw_cells asegs m A (pre ++ C8 w :: post) -> a = wa (A + Z.of_nat (cells_size pre)) ->
  ov_read_bytes asegs m a 4 = Some (le4 w).
Proof.
  intros m A pre w post a H ->.
  apply (proj1 (rw_cells_app asegs m A pre (C8 w :: post))) in H. destruct H as [_ H].
  pose proof (rw_cells_bytes_at' _ _ _ _ H) as Hb. cbn [cells_bytes cbytes] in Hb.
  pose proof (bytes_at_ov_read asegs m _ _ 0 4 Hb) as R. rewrite Z.add_0_r in R.
  rewrite R. 2:{ cbn [skipn]. rewrite length_app, length_le8. lia. }
  change (skipn 0 (le8 w ++ cells_bytes post)) with (le8 w ++ cells_bytes post).
  rewrite firstn_app, length_le8. change (4 - 8)%nat with 0%nat. rewrite firstn_O, app_nil_r, firstn4_le8. reflexivity.
Qed.

Lemma bytes_at_nil : forall m a, (0 <= a)%Z -> (a <= 2^64)%Z -> bytes_at asegs m a [].
Proof. intros m a H0 H1. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia. Qed.

Definition aext (m : word -> option byte) (lo q A : Z) (fmt : list Z) (B BS : Z) : Prop :=
  (kHighShadowEnd + 8 <= lo)%Z /\ ictx m /\ (forall p n, lo <= p -> p + n <= q -> chkr m p n)%Z
  /\ chkr m A (zlength fmt) /\ rod_chk m /\ chkr m B BS.

Lemma strnlen_chk_cstr : forall s slack n, Forall (fun c => 0 < c < 256)%Z s -> (0 <= n)%Z ->
  (0 <= strnlen_chk n (zb s ++ Z_to_bv 8 0 :: slack) <= zlength s + 1)%Z.
Proof.
  intros s slack n HF Hn. unfold strnlen_chk, memchr_chk.
  assert (NT : forall k, (length s < k)%nat -> nth_error (firstn k (zb s ++ Z_to_bv 8 0 :: slack)) (length s) = Some (Z_to_bv 8 0)).
  { intros k Hk. rewrite nth_error_firstn. replace (Nat.ltb (length s) k) with true by (symmetry; apply Nat.ltb_lt; exact Hk).
    rewrite nth_error_app2 by (unfold zb; rewrite length_map; lia). unfold zb. rewrite length_map, Nat.sub_diag. reflexivity. }
  destruct (find_byte 0 (firstn (Z.to_nat n) (zb s ++ Z_to_bv 8 0 :: slack))) as [i|] eqn:FB.
  - destruct (find_byte_Some _ _ _ FB) as (Hi & _ & Hmin).
    assert (Ci : (i <= length s)%nat).
    { destruct (Nat.le_gt_cases i (length s)) as [L|L]; [exact L|]. exfalso.
      rewrite length_firstn in Hi.
      apply (Hmin (length s) (Z_to_bv 8 0) L (NT (Z.to_nat n) ltac:(lia))). reflexivity. }
    unfold zlength. lia.
  - assert (Hn' : (Z.to_nat n <= length s)%nat).
    { destruct (Nat.le_gt_cases (Z.to_nat n) (length s)) as [L|L]; [exact L|]. exfalso.
      exact (find_byte_None _ _ FB (length s) (Z_to_bv 8 0) (NT (Z.to_nat n) L) eq_refl). }
    unfold zlength. lia.
Qed.

Section PrintfCore.
  Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
  Context {St : Type}.
  Variables (Fp B BS : Z) (SINK : (word -> option byte) -> St -> Prop) (TOPOK : Z -> Prop)
            (OUT : list Z -> M St unit) (OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z).
  Hypothesis SFR : sink_frame_stmt Fp B BS SINK.
  Hypothesis SFL : sink_flags_stmt Fp SINK.
  Hypothesis TOK : topok_stmt TOPOK.
  Hypothesis HOUT : out_stmt Fp B BS SINK TOPOK OUT.
  Variables (ra : word) (q : Z) (gp tp : word) (s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e : word)
            (F : bvmap 5 word) (fc0 : fcsr0) (m0 : word -> option byte)
            (lo : Z) (canary : word) (A : Z) (fmt : list Z) (AP VA : Z) (slots : list word) (nla nlt : word).
  Hypothesis HF : Forall (fun c => 0 <= c < 256)%Z fmt.
  Hypothesis LO : (lo <= q - PC_DEPTH)%Z.
  Hypothesis GLO : (GLOBALS_TOP <= lo)%Z.
  Hypothesis QHI : (q < 2^63)%Z.
  Hypothesis TQ : TOPOK q.
  Hypothesis FRM0 : frm0 fc0.
  Hypothesis HA : (A + zlength fmt <= 806912 \/ (VA <= A /\ A + zlength fmt <= 2^63))%Z.
  Hypothesis SEP_F : ((828632 <= Fp /\ Fp + 232 <= 836160) \/ (AP + 8 <= Fp /\ Fp + 232 <= VA))%Z.
  Hypothesis SEP_B : ((6431840 <= B /\ B + BS <= lo /\ B + BS <= 6438912) \/ (AP + 8 <= B /\ B + BS <= VA))%Z.
  Hypothesis HAP : (q <= AP)%Z.
  Hypothesis HVA : (AP + 8 <= VA)%Z.
  Hypothesis A0 : (0 <= A)%Z.
  Hypothesis VAHI : (VA + 8 * zlength slots <= 2^64)%Z.
  Hypothesis BS0 : (0 <= BS)%Z.
  Hypothesis RIP : rip_stmt.
  Hypothesis HA0 : aext m0 lo q A fmt B BS.

  Notation sfx := (sfx fmt).
  Definition ctx_all : unit :=
    let _ := (ra, q, gp, tp, s0e, s1e, s2e, s3e, s4e, s5e, s6e, s7e, s8e, s9e, s10e, s11e, F, fc0, m0,
              lo, canary, A, fmt, AP, VA, slots, nla, nlt) in tt.

  Definition W : list (Z * Z) := [(lo, q); (AP, AP + 8); (Fp, Fp + 232); (B, B + BS)]%Z.
  Notation qq := (q + -544)%Z.
  Notation SPv := (Z_to_bv 64 (q + -544)).
  Notation FPv := (Z_to_bv 64 Fp).

  Definition Fokd (F1 F2 : bvmap 5 word) : Prop := forall k : reg, bv_unsigned k <> 10%Z -> reg_get F2 k = reg_get F1 k.
  Definition Fok (Ft : bvmap 5 word) : Prop := forall k : reg, bv_unsigned k <> 10%Z -> reg_get Ft k = reg_get F k.
  Lemma Fok_refl : Fok F. Proof. intros k _. reflexivity. Qed.
  Lemma Fok_trans : forall F1 F2, Fok F1 -> (forall k : reg, bv_unsigned k <> 10%Z -> reg_get F2 k = reg_get F1 k) -> Fok F2.
  Proof. intros F1 F2 H1 H2 k Hk. rewrite (H2 k Hk). apply H1. exact Hk. Qed.

  Definition POST : Z -> St -> machine_state -> Prop :=
    fun r st' ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Ft : bvmap 5 word) (fc' : fcsr0) (apv : word) (m' : word -> option byte),
      ms' = MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0e s1e (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e t3 t4 t5 t6)
               Ft (ret_pc ra) fc' None m' (seg_rom asegs)
      /\ munch W m0 m' /\ wmono asegs m0 m' /\ mem_inv asegs m'
      /\ frm0 fc' /\ Fok Ft
      /\ stk asegs m' lo q
      /\ SINK m' st'
      /\ ssp_cells m' canary
      /\ rw_cells asegs m' AP [C8 apv]
      /\ (0 <= r <= INT_MAX)%Z.

  Definition hi_cells : list cell :=
    [C8 canary; C8 s11e; C8 s10e; C8 s9e; C8 s8e; C8 s7e; C8 s6e; C8 s5e; C8 s4e; C8 s3e; C8 s2e; C8 s1e; C8 s0e; C8 ra].

  Definition lo_cells (pfx s2s za pl plp l10n alo ahi : word) (j128 : list byte) : list cell :=
    [C8 pfx; C8 s2s; C8 za; C8 pl; C8 plp; C8 (Z_to_bv 64 18446744072850558157); C8 (Z_to_bv 64 18446744073709486079);
     C8 nla; C8 nlt; C8 (Z_to_bv 64 AP); C8 (Z_to_bv 64 75913); C8 l10n; C8 (Z_to_bv 64 ssp_guard); C8 (Z_to_bv 64 214748364);
     C8 alo; C8 ahi; CB 24 j128].

  Definition finv (m : word -> option byte) : Prop :=
    mem_inv asegs m /\ munch W m0 m /\ wmono asegs m0 m
    /\ rw_cells asegs m (q + -112) hi_cells
    /\ stk asegs m lo (q + -544)
    /\ bytes_at asegs m A (zb fmt)
    /\ va_area m VA slots
    /\ ro_cells asegs m got_ssp [C8 (Z_to_bv 64 ssp_guard)] /\ ro_cells asegs m ssp_guard [C8 canary].
  Ltac hush := idtac.
  Ltac seps := idtac.
  Ltac seps_all := idtac.
  Ltac zs := hush; zstep; try (fix_litstore; mem_after_store_opt).
  Ltac zst := hush; seps; zstep; try (fix_litstore; mem_after_store_opt); hush.

  Ltac dest_finv H := let MI := fresh "MI" in let MU := fresh "MU" in let WM := fresh "WM" in let FRhi := fresh "FRhi" in
    let ST := fresh "ST" in let BY := fresh "BY" in let VAA := fresh "VAA" in let SSP1 := fresh "SSP1" in let SSP2 := fresh "SSP2" in
    destruct H as (MI & MU & WM & FRhi & ST & BY & VAA & SSP1 & SSP2); unfold W in MU; unfold hi_cells in FRhi;
    unfold got_ssp, ssp_guard in SSP1, SSP2; unfold va_area in VAA;
    unfold PC_DEPTH, GLOBALS_TOP in LO, GLO;
    try (let LT := fresh "LZB" in pose proof (zb_length fmt) as LT;
         lazymatch goal with _ : length (zb fmt) = length fmt, _ : length (zb fmt) = length fmt |- _ => clear LT | _ => idtac end);
    try (let LT := fresh "LU" in pose proof (u64s_length slots) as LT;
         lazymatch goal with _ : length (u64s slots) = _, _ : length (u64s slots) = _ |- _ => clear LT | _ => idtac end);
    unfold zlength in *; hush.
  Ltac hyp :=
    lazymatch goal with
    | |- rw_cells _ ?m ?A ?cs =>
        match goal with H : rw_cells _ ?m' ?A' ?cs' |- _ => constr_eq m' m; constr_eq A' A; unify cs' cs; exact H end
    | |- ?G => match goal with H : ?T |- _ => constr_eq T G; exact H end
    end.
  Ltac mk_finv := unfold finv, W, hi_cells, got_ssp, ssp_guard, va_area;
    split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [first [hyp | hyp_cells] |]; split; [hyp|]; split; [hyp|]; split; hyp.

  Ltac at_pc p := lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?q0) _ _ _ _) => constr_eq q0 p end.
  Ltac zsto p := repeat (tryif at_pc p then fail else
                   lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 _) _ _ _ _) => zs end).

  Lemma u8_lit : forall c, (0 <= c < 256)%Z -> bv_unsigned (Z_to_bv 8 c) = c.
  Proof. intros c Hc. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. apply Z.mod_small. cbn. lia. Qed.
  Lemma fmt_rng : forall i, (0 <= i < zlength fmt)%Z -> (0 <= znth fmt i < 256)%Z.
  Proof. intros i Hi. exact (Forall_znth _ fmt i HF Hi). Qed.
  Ltac fix_u8 i := cbv beta; rewrite (u8_lit (znth fmt i)) by (apply fmt_rng; unfold zlength in *; lia).

  Ltac rd_fmt idx :=
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m _) =>
      match goal with BYH : bytes_at _ m A (zb fmt) |- _ =>
        let RD := fresh "RD" in let RG := fresh "RG" in
        pose proof (zbytes_read m A fmt idx _ BYH ltac:(unfold zlength in *; lia) eq_refl) as RD;
        pose proof (fmt_rng idx ltac:(unfold zlength in *; lia)) as RG;
        repeat match type of RD with context [(?a + (?b + ?c))%Z] =>
          replace (a + (b + c))%Z with (a + b + c)%Z in RD by lia end
      end end.

  Lemma states0_bytes : forall m, mem_inv asegs m -> bytes_at asegs m 0x265b0 (zb STATES0).
  Proof.
    clear. intros m MI. apply ro_bytes_at. { exact MI. } { lia. } { cbn. lia. }
    apply ro_bytes_b_sound. vm_compute. reflexivity.
  Qed.
  Lemma states0_read : forall m t ty, mem_inv asegs m -> conv_type t = Some ty ->
    ov_read_bytes asegs m (wa (t + 157104 + -65)) 1 = Some [Z_to_bv 8 ty].
  Proof.
    clear. intros m t ty MI CT. pose proof (conv_type_range t ty CT) as R.
    rewrite <- (states0_conv t ty CT).
    eapply (zbytes_read m 0x265b0 STATES0 (t - 65)); [apply states0_bytes; exact MI | change (zlength STATES0) with 58%Z; lia | f_equal; lia].
  Qed.
  Lemma states0_read_z : forall m t, mem_inv asegs m -> t = 122%Z ->
    ov_read_bytes asegs m (wa (t + 157104 + -65)) 1 = Some [Z_to_bv 8 ZTPRE].
  Proof.
    clear. intros m t MI ->.
    eapply (zbytes_read m 0x265b0 STATES0 (122 - 65)); [apply states0_bytes; exact MI | change (zlength STATES0) with 58%Z; lia | f_equal; lia].
  Qed.
  Lemma states6_bytes : forall m, mem_inv asegs m -> bytes_at asegs m 0x2670c (zb STATES6).
  Proof.
    clear. intros m MI. apply ro_bytes_at. { exact MI. } { lia. } { cbn. lia. }
    apply ro_bytes_b_sound. vm_compute. reflexivity.
  Qed.
  Lemma states6_read : forall m t ty a, mem_inv asegs m -> conv_type_z t = Some ty ->
    a = wa (t + 157452 + -65) ->
    ov_read_bytes asegs m a 1 = Some [Z_to_bv 8 ty].
  Proof.
    clear. intros m t ty a MI CT ->. destruct (conv_type_z_inv t ty CT) as [-> ->].
    eapply (zbytes_read m 0x2670c STATES6 (117 - 65)); [apply states6_bytes; exact MI | change (zlength STATES6) with 58%Z; lia | f_equal; lia].
  Qed.

  Lemma states0_read_l : forall m t, mem_inv asegs m -> t = 108%Z ->
    ov_read_bytes asegs m (wa (t + 157104 + -65)) 1 = Some [Z_to_bv 8 LPRE].
  Proof.
    clear. intros m t MI ->.
    eapply (zbytes_read m 0x265b0 STATES0 (108 - 65)); [apply states0_bytes; exact MI | change (zlength STATES0) with 58%Z; lia | f_equal; lia].
  Qed.
  Lemma states1_bytes : forall m, mem_inv asegs m -> bytes_at asegs m 0x265ea (zb STATES1).
  Proof.
    clear. intros m MI. apply ro_bytes_at. { exact MI. } { lia. } { cbn. lia. }
    apply ro_bytes_b_sound. vm_compute. reflexivity.
  Qed.
  Lemma states1_read_l : forall m t a, mem_inv asegs m -> t = 108%Z ->
    a = wa (t + 157162 + -65) ->
    ov_read_bytes asegs m a 1 = Some [Z_to_bv 8 LLPRE].
  Proof.
    clear. intros m t a MI -> ->.
    eapply (zbytes_read m 0x265ea STATES1 (108 - 65)); [apply states1_bytes; exact MI | change (zlength STATES1) with 58%Z; lia | f_equal; lia].
  Qed.
  Lemma states2_bytes : forall m, mem_inv asegs m -> bytes_at asegs m 0x26624 (zb STATES2).
  Proof.
    clear. intros m MI. apply ro_bytes_at. { exact MI. } { lia. } { cbn. lia. }
    apply ro_bytes_b_sound. vm_compute. reflexivity.
  Qed.
  Lemma states2_read : forall m t ty a, mem_inv asegs m -> conv_type_ll t = Some ty ->
    a = wa (t + 157220 + -65) ->
    ov_read_bytes asegs m a 1 = Some [Z_to_bv 8 ty].
  Proof.
    clear. intros m t ty a MI CT ->. rewrite <- (states2_conv t ty CT).
    destruct (conv_type_ll_inv t ty CT) as [[-> | ->] _];
      (eapply (zbytes_read m 0x26624 STATES2); [apply states2_bytes; exact MI | change (zlength STATES2) with 58%Z; lia | f_equal; lia]).
  Qed.

  Definition NULLSLACK : list Z := [37; 42; 108; 108; 100; 0; 0]%Z.
  Lemma nullstr_bytes : forall m, mem_inv asegs m -> bytes_at asegs m A_NULLSTR (zb NULLSTR ++ Z_to_bv 8 0 :: zb NULLSLACK).
  Proof.
    clear. intros m MI. apply ro_bytes_at. { exact MI. } { unfold A_NULLSTR. lia. } { unfold A_NULLSTR. cbn. lia. }
    apply ro_bytes_b_sound. vm_compute. reflexivity.
  Qed.
  Lemma nullstr_arg_ok : forall m (w : word), mem_inv asegs m -> bv_unsigned w = 0%Z ->
    exists slack : list byte,
        bytes_at asegs m A_NULLSTR (zb NULLSTR ++ Z_to_bv 8 0 :: slack)
        /\ Forall (fun c => 0 < c < 256)%Z NULLSTR
        /\ ((- (A_NULLSTR + zlength NULLSTR + 1)) mod 8 <= zlength slack)%Z
        /\ (A_NULLSTR + zlength NULLSTR + 1 + zlength slack <= lo \/ q <= A_NULLSTR)%Z
        /\ (A_NULLSTR + zlength NULLSTR + 1 + zlength slack <= Fp \/ Fp + 232 <= A_NULLSTR)%Z
        /\ (A_NULLSTR + zlength NULLSTR + 1 + zlength slack <= B \/ B + BS <= A_NULLSTR)%Z.
  Proof.
    clear - GLO LO SEP_F SEP_B HAP. intros m w MI _. exists (zb NULLSLACK). split; [apply nullstr_bytes; exact MI|].
    replace NULLSTR with [40; 110; 117; 108; 108; 41]%Z by (vm_compute; reflexivity).
    unfold NULLSLACK, A_NULLSTR, GLOBALS_TOP, PC_DEPTH in *. unfold zlength. cbn [zb map length Z.of_nat Pos.of_succ_nat Pos.succ].
    split; [repeat constructor|]. lia.
  Qed.

  Definition PFXSTR : list Z := [45; 43; 32; 32; 32; 48; 88; 48; 120]%Z.
  Lemma pfx_bytes : forall m, mem_inv asegs m -> bytes_at asegs m 68460 (zb PFXSTR).
  Proof.
    clear. intros m MI. apply ro_bytes_at. { exact MI. } { lia. } { cbn. lia. }
    apply ro_bytes_b_sound. vm_compute. reflexivity.
  Qed.
  Lemma pfx_sub : forall m k n, mem_inv asegs m -> (k + n <= 9)%nat ->
    bytes_at asegs m (68460 + Z.of_nat k) (zb (firstn n (skipn k PFXSTR))).
  Proof.
    clear. intros m k n MI Hk. rewrite zb_firstn, zb_skipn. apply bytes_at_sub; [apply pfx_bytes; exact MI|]. cbn. lia.
  Qed.
  Lemma xdigits_bytes : forall m, mem_inv asegs m -> bytes_at asegs m 157568 (zb XDIGITS).
  Proof.
    clear. intros m MI. apply ro_bytes_at. { exact MI. } { lia. } { cbn. lia. }
    apply ro_bytes_b_sound. vm_compute. reflexivity.
  Qed.
  Lemma xdigits_read : forall m v, mem_inv asegs m -> (0 <= v < 16)%Z ->
    ov_read_bytes asegs m (wa (157568 + v)) 1 = Some [Z_to_bv 8 (znth XDIGITS v)].
  Proof.
    clear. intros m v MI Hv. eapply (zbytes_read m 157568 XDIGITS v); [apply xdigits_bytes; exact MI | change (zlength XDIGITS) with 16%Z; lia | reflexivity].
  Qed.

  Definition JT1 : list Z := [160; 92; 9; 0; 32; 93; 9; 0; 64; 94; 9; 0; 32; 93; 9; 0; 160; 92; 9; 0; 160; 92; 9; 0; 160; 92; 9; 0; 32; 93; 9; 0; 32; 93; 9; 0; 32; 93; 9; 0; 32; 93; 9; 0; 32; 93; 9; 0; 32; 93; 9; 0; 32; 93; 9; 0; 32; 93; 9; 0; 32; 93; 9; 0; 32; 93; 9; 0; 32; 93; 9; 0; 4; 95; 9; 0; 32; 93; 9; 0; 32; 93; 9; 0; 32; 93; 9; 0; 32; 93; 9; 0; 160; 94; 9; 0; 32; 93; 9; 0; 32; 93; 9; 0; 32; 93; 9; 0; 32; 93; 9; 0; 32; 93; 9; 0; 32; 93; 9; 0; 32; 93; 9; 0; 32; 93; 9; 0; 160; 92; 9; 0; 32; 93; 9; 0; 96; 94; 9; 0; 240; 92; 9; 0; 160; 92; 9; 0; 160; 92; 9; 0; 160; 92; 9; 0; 32; 93; 9; 0; 240; 92; 9; 0; 32; 93; 9; 0; 32; 93; 9; 0; 32; 93; 9; 0; 76; 93; 9; 0; 236; 93; 9; 0; 152; 93; 9; 0; 140; 94; 9; 0; 32; 93; 9; 0; 32; 93; 9; 0; 56; 93; 9; 0; 32; 93; 9; 0; 40; 94; 9; 0; 32; 93; 9; 0; 32; 93; 9; 0; 160; 94; 9; 0]%Z.
  Lemma jt1_bytes : forall m, mem_inv asegs m -> bytes_at asegs m 156776 (zb JT1).
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_printf_core_common ()) [] "##EWp%1p'2g01_]S10g01FAS11g00f?S12Q!s%1g005fS13O1O1S14O1S15O1!s4%6O1S17O1g00;\Q10Q11Q!sD%S18O1pB1000g01`@g01aQS19f0O2g01bdQ19f1g005HS1:!t;/eZS1;!s4$;Q!s/&2!s5'2!s>-4!tS%!s$=S1<g01d9S1=g01eGS1>O1f0g00GFS1?g00VkS1@!u4$6eS1AQ!s3&\eS1Bg0000S1C!s8$]CS1DQ!s3&b;S1Eg00^ES1F!s;'_0S1Gg00_OS1HQ1Hg00_oS1Ig00b_S1JQ1Cg00fdS1K!s1%1ES1LO2g00mbS1MQ!s>$Q1<O2S1NO4g00gGS1OO7g00hIQ!t8&Q1IO2S1Pg00hkf0f2g00I>S1Qg00i]S1Rg00j=S1SO2S1Tg006KS1UQ!s>%]f0f2O2Q1SO3dg00kI!tA$Lf1O3O4S1Vi204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g000iS1WQ1L!u/$f0i237__arith!sI$3g00L6Q1Wg00M[S1XQ1<g00N8S1Yg009US1ZQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%Bg00Gf!#3oB!s$~!s$~!s$~!s$~!s$WS1[O1S1\O2S1]g01@AQ!#9i%!#:s%^!s6$6O1S1_O2S1`O2Q1WQ1XQ1<Q!#:<,!#9w03!t65aO2S1bQ1`O2S1cg00NXQ1C!s%$WQ1Cf0i241xpB0124!s9%Q1Cg01foQ1Wf1f0O2O1i251y!sJ$5!sP']Q1bg00P=!st'!s%/X!t$$!sQ'!s19!tU+Q!t?%gM!tJ+h0Q1X!tJ&4O2i261m!s]$6i271n!s1$7!v#$<!se%Q1<O2Q1\Q1ag00Qjg0042S1d!ta-Y!s%$!tY9d!sl'Yf0O1O2!s>'[Q1a!sA'aO2O<OBQ1`!s%$!s;%`O2O<g01BoQ1^Q1_O2g001cS1eQ1LQ1^!w{&L!sA$Q!s<&`O2!#?l$!s+%!sH'^O2S1fg01CWS1gg01D3!s{%f1O3pB0000i282Ha!tl$8Q1fQ1g!sc'!sz/!sC$?Q1@O1Q!#?$%Q1B!#=B%!#>q$Q1E!#=U+GQ1H!s%$IQ!#>S&e7!uU$N!#>A&aO2O3Q1Mg01E^!s8$!s>%!uW$7O3O4Q1OO7Q1PQ1V!#=A$!#=5$!#=+$Q1cf!s7%3i296__sat!s6%9i2:!s6%!sQ%:O4!{M-Yg00?NQ18Q1=Q1>O1O2O1O2!ue$eg01hTQ19!sB'!sX$TQ!#?A%1j0!sB$<!sa+3!#?K$O4O8i2;2MI!vf$;!yn%o").
Qed.
  Lemma jt1_read_lit : forall m (t : Z) bs, mem_inv asegs m -> (65 <= t <= 120)%Z ->
    firstn 4 (skipn (Z.to_nat (4 * (t - 65))) (zb JT1)) = bs ->
    ov_read_bytes asegs m (wa (156776 + 4 * (t - 65))) 4 = Some bs.
  Proof.
    clear. intros m t bs MI Ht <-.
    pose proof (bytes_at_ov_read asegs m 156776 (zb JT1) (Z.to_nat (4 * (t - 65))) 4 (jt1_bytes m MI)) as R.
    rewrite Z2Nat.id in R by lia. apply R.
    rewrite zb_length. cbn [length JT1]. lia.
  Qed.
  Lemma jt1_read_s : forall m t, mem_inv asegs m -> t = 115%Z -> ov_read_bytes asegs m (wa (156776 + 4 * (t - 65))) 4 = Some [Z_to_bv 8 56; Z_to_bv 8 93; Z_to_bv 8 9; Z_to_bv 8 0].
  Proof. clear. intros m t MI ->. apply jt1_read_lit; [exact MI | lia | vm_compute; reflexivity]. Qed.
  Lemma jt1_read_d : forall m t, mem_inv asegs m -> (t = 100 \/ t = 105)%Z -> ov_read_bytes asegs m (wa (156776 + 4 * (t - 65))) 4 = Some [Z_to_bv 8 240; Z_to_bv 8 92; Z_to_bv 8 9; Z_to_bv 8 0].
  Proof. clear. intros m t MI [-> | ->]; (apply jt1_read_lit; [exact MI | lia | vm_compute; reflexivity]). Qed.
  Lemma jt1_read_u : forall m t, mem_inv asegs m -> t = 117%Z -> ov_read_bytes asegs m (wa (156776 + 4 * (t - 65))) 4 = Some [Z_to_bv 8 40; Z_to_bv 8 94; Z_to_bv 8 9; Z_to_bv 8 0].
  Proof. clear. intros m t MI ->. apply jt1_read_lit; [exact MI | lia | vm_compute; reflexivity]. Qed.
  Lemma jt1_read_x : forall m t, mem_inv asegs m -> (t = 120 \/ t = 88)%Z -> ov_read_bytes asegs m (wa (156776 + 4 * (t - 65))) 4 = Some [Z_to_bv 8 160; Z_to_bv 8 94; Z_to_bv 8 9; Z_to_bv 8 0].
  Proof. clear. intros m t MI [-> | ->]; (apply jt1_read_lit; [exact MI | lia | vm_compute; reflexivity]). Qed.
  (* the jump-table entry of %c (the arm at 0xba234) *)
  Lemma jt1_read_c : forall m t, mem_inv asegs m -> t = 99%Z -> ov_read_bytes asegs m (wa (156776 + 4 * (t - 65))) 4 = Some [Z_to_bv 8 96; Z_to_bv 8 94; Z_to_bv 8 9; Z_to_bv 8 0].
  Proof. clear. intros m t MI ->. apply jt1_read_lit; [exact MI | lia | vm_compute; reflexivity]. Qed.
  Lemma conv_type_dbl : forall t, conv_type t = Some T_DBL -> (69 <= t <= 103)%Z /\ Z.lor t 32 <> 97%Z.
  Proof.
    clear. intros t CT. unfold conv_type, T_PTR, T_INT, T_UINT, T_DBL in CT.
    repeat match type of CT with (if ?c then _ else _) = _ => destruct c eqn:?; [try discriminate CT|] end; try discriminate CT.
    repeat match goal with E : (_ || _) = true |- _ => apply orb_true_iff in E; destruct E as [E|E] | E : (_ =? _) = true |- _ => apply Z.eqb_eq in E end;
      subst; (split; [lia | discriminate]).
  Qed.
  Lemma jt1_read_fp : forall m t, mem_inv asegs m -> conv_type t = Some T_DBL -> ov_read_bytes asegs m (wa (156776 + 4 * (t - 65))) 4 = Some [Z_to_bv 8 160; Z_to_bv 8 92; Z_to_bv 8 9; Z_to_bv 8 0].
  Proof.
    clear. intros m t MI CT. unfold conv_type, T_PTR, T_INT, T_UINT, T_DBL in CT.
    repeat match type of CT with (if ?c then _ else _) = _ => destruct c eqn:?; [try discriminate CT|] end; try discriminate CT.
    repeat match goal with E : (_ || _) = true |- _ => apply orb_true_iff in E; destruct E as [E|E] | E : (_ =? _) = true |- _ => apply Z.eqb_eq in E end;
      subst; (apply jt1_read_lit; [exact MI | lia | vm_compute; reflexivity]).
  Qed.

  Lemma dir_tyok_cases : forall d, dir_tyok d ->
    (d_ty d = T_PTR /\ d_t d = 115%Z) \/ (d_ty d = T_INT /\ (d_t d = 100 \/ d_t d = 105)%Z) \/ (d_ty d = T_UINT /\ (d_t d = 117 \/ d_t d = 120 \/ d_t d = 88)%Z) \/ (d_ty d = T_SIZET /\ d_t d = 117%Z) \/ (d_ty d = T_DBL)
    \/ (d_ty d = PrintfModel.T_LLONG /\ (d_t d = 100 \/ d_t d = 105)%Z)
    \/ (d_ty d = T_INT /\ d_t d = 99%Z).   (* %c *)
  Proof.
    clear. intros d [[CT _] | [[Ht Hty] | [Ht Hty]]]; [|right; right; right; left; auto | right; right; right; right; right; left; auto].
    unfold conv_type in CT.
    repeat match type of CT with (if ?c then _ else _) = _ => destruct c eqn:?; [injection CT as <-|] end; try discriminate CT;
    repeat match goal with E : (_ || _) = true |- _ => apply orb_true_iff in E; destruct E as [E|E] | E : (_ =? _) = true |- _ => apply Z.eqb_eq in E end;
      auto 20.
  Qed.

  Lemma fl_shl50 : forall fl, (0 <= fl < 131072)%Z ->
    (Z.land (Z.shiftl fl 50) 18446744073709551615 < 9223372036854775808 <-> Z.land fl 8192 = 0)%Z.
  Proof.
    clear. intros fl Hfl. rewrite Z.shiftl_mul_pow2 by lia.
    change 8192%Z with (2^13)%Z. rewrite zb_land_pow2 by lia.
    change 18446744073709551615%Z with (Z.ones 64). rewrite Z.land_ones by lia.
    split; intros H; Z.div_mod_to_equations; nia.
  Qed.
  Lemma nzmask_bits' : forall n, (0 <= n < 0 + Z.of_nat 64)%Z -> Bool.eqb (Z.testbit 18446744073709486079 n) (negb (Z.testbit 65536 n)) = true.
  Proof. clear. apply Zrange_forallb. vm_compute. reflexivity. Qed.
  Lemma nzmask_eq : forall fl, (0 <= fl < 131072)%Z -> Z.land fl 18446744073709486079 = Z.land fl (Z.lnot 65536).
  Proof.
    clear. intros fl Hfl. apply Z.bits_inj'. intros n Hn. rewrite !Z.land_spec, Z.lnot_spec by lia.
    destruct (Z.lt_ge_cases n 64).
    - pose proof (nzmask_bits' n ltac:(cbn; lia)) as E. destruct (Z.testbit 18446744073709486079 n), (Z.testbit 65536 n); cbn in E; try discriminate; reflexivity.
    - replace (Z.testbit fl n) with false; [reflexivity|]. symmetry.
      destruct (Z.eq_dec fl 0) as [->|]; [apply Z.bits_0|]. apply Z.bits_above_log2; [lia|].
      apply Z.lt_le_trans with 17%Z; [apply Z.log2_lt_pow2; cbn in *; lia|lia].
  Qed.
  Lemma land_bound' : forall a m, (0 <= a)%Z -> (0 <= m)%Z -> (0 <= Z.land a m <= a)%Z.
  Proof.
    clear. intros a m Ha Hm. split; [apply Z.land_nonneg; left; exact Ha|].
    pose proof (Z.sub_land_same_l a m) as E.
    assert (0 <= Z.land a (Z.lnot m))%Z by (apply Z.land_nonneg; left; exact Ha). lia.
  Qed.

  Lemma sextw_small : forall p, (-2147483648 <= p < 2147483648)%Z -> bv_swrap 32 (Z.land p 18446744073709551615 + 0) = p.
  Proof.
    clear. intros p Hp. rewrite Z.add_0_r. change 18446744073709551615%Z with (Z.ones 64). rewrite Z.land_ones by lia.
    rewrite swrap32_eq.
    replace (p mod 2 ^ 64)%Z with (p + 2^64 * (- (p / 2^64)))%Z by (Z.div_mod_to_equations; lia).
    change (2^64)%Z with (4294967296 * 4294967296)%Z.
    set (kq := (- (p / (4294967296 * 4294967296)))%Z). clearbody kq. Z.div_mod_to_equations. nia.
  Qed.

  Lemma pad_test_xor : forall fl b, Z.land b 73728 = b ->
    (Z.land (Z.lxor fl b) 73728 =? 0)%Z = (Z.land fl 73728 =? b)%Z.
  Proof.
    clear. intros fl b Hb. rewrite land_lxor_distr, Hb.
    destruct (Z.eqb_spec (Z.lxor (Z.land fl 73728) b) 0) as [E|E]; destruct (Z.eqb_spec (Z.land fl 73728) b) as [E2|E2]; try reflexivity; exfalso.
    - apply E2. apply Z.lxor_eq. exact E.
    - apply E. rewrite E2. apply Z.lxor_nilpotent.
  Qed.

  Ltac the_mi k := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m _) => match goal with M : mem_inv _ m |- _ => k M end end.

  Ltac mseq := cbv delta [mkR]; repeat first [ reflexivity | zl | progress f_equal ].
  Tactic Notation "jump" tactic3(tac) := eapply evt_eq; [ | tac ]; [ mseq | .. ].
  Lemma implM_eq_ms : forall {X} (c : M St X) s Q ms ms', ms = ms' -> implM asegs c s Q ms' -> implM asegs c s Q ms.
  Proof. intros X c s Q ms ms' -> H. exact H. Qed.
  Tactic Notation "jumpM" tactic3(tac) :=
    (lazymatch goal with |- evt _ _ _ => apply evt_done | _ => idtac end);
    eapply implM_eq_ms; [ | tac ]; [ mseq | .. ].

  Ltac stmt H := let NX := fresh "NX" in pose proof H as NX; let T := type of NX in let T' := eval red in T in change T' in NX.
  Tactic Notation "stmt" constr(H) "as" ident(NX) := pose proof H as NX; let T := type of NX in let T' := eval red in T in change T' in NX.

  Lemma sink_store : forall m st a (bs : list byte),
    SINK m st -> (0 <= a)%Z -> (a + Z.of_nat (length bs) <= 2^64)%Z ->
    (a + Z.of_nat (length bs) <= Fp \/ Fp + 232 <= a)%Z -> (a + Z.of_nat (length bs) <= B \/ B + BS <= a)%Z ->
    SINK (write_to_mem m (wa a) bs) st.
  Proof.
    intros m st a bs HS Ha Hb D1 D2.
    apply (SFR [(a, a + Z.of_nat (length bs))]%Z m _ st HS).
    - apply munch_write; [apply munch_refl | lia | lia | cbn; lia].
    - apply wmono_write. apply wmono_refl.
    - constructor; [cbn; lia | constructor].
    - constructor; [cbn; lia | constructor].
  Qed.
  Lemma sink_call : forall Wc m m' st,
    SINK m st -> munch Wc m m' -> wmono asegs m m' ->
    Forall (fun iv => snd iv <= Fp \/ Fp + 232 <= fst iv)%Z Wc ->
    Forall (fun iv => snd iv <= B \/ B + BS <= fst iv)%Z Wc ->
    SINK m' st.
  Proof. intros Wc m m' st HS MU WM D1 D2. exact (SFR Wc m m' st HS MU WM D1 D2). Qed.

  Lemma W_avoids_shadow : forall x, (SHADOW_LO <= x < SHADOW_HI)%Z -> outside W x.
  Proof using HA0 SEP_F SEP_B HAP LO.
    clear - HA0 SEP_F SEP_B HAP LO. intros x Hx. destruct HA0 as (HSH & _).
    unfold W, SHADOW_LO, SHADOW_HI, kHighShadowEnd, PC_DEPTH in *. cbn [outside]. lia.
  Qed.
  Lemma W_avoids_icr : forall x, in_rl ICR x -> outside W x.
  Proof using HA0 SEP_F SEP_B HAP LO.
    clear - HA0 SEP_F SEP_B HAP LO. intros x Hx. destruct HA0 as (HSH & _).
    unfold W, ICR, kHighShadowEnd, PC_DEPTH in *. cbn [in_rl outside] in *. lia.
  Qed.
  Lemma chkr_W : forall m m' p n, chkr m p n -> munch W m m' -> chkr m' p n.
  Proof using HA0 SEP_F SEP_B HAP LO.
    intros m m' p n C MU. exact (chkr_munch W m m' p n C MU W_avoids_shadow).
  Qed.
  Lemma ictx_W : forall m m', ictx m -> munch W m m' -> wmono asegs m m' -> ictx m'.
  Proof using HA0 SEP_F SEP_B HAP LO.
    intros m m' C MU WM. exact (ictx_munch W m m' C MU WM W_avoids_icr).
  Qed.
  Lemma hsh : (kHighShadowEnd + 8 <= lo)%Z.
  Proof using HA0. destruct HA0 as (H & _). exact H. Qed.
  Lemma chkr_stack0 : forall p n, (lo <= p)%Z -> (p + n <= q)%Z -> chkr m0 p n.
  Proof using HA0. intros p n H1 H2. destruct HA0 as (_ & _ & H & _). exact (H p n H1 H2). Qed.
  Lemma chkr_fmt0 : forall p n, (A <= p)%Z -> (p + n <= A + zlength fmt)%Z -> (0 <= n)%Z -> chkr m0 p n.
  Proof using HA0. intros p n H1 H2 H3. destruct HA0 as (_ & _ & _ & H & _). exact (chkr_sub m0 A (zlength fmt) p n H H1 H2 H3). Qed.
  Lemma chkr_pfx0 : forall p n, (PFX_A <= p)%Z -> (p + n <= PFX_A + 10)%Z -> (0 <= n)%Z -> chkr m0 p n.
  Proof using HA0. intros p n H1 H2 H3. destruct HA0 as (_ & _ & _ & _ & (H & _) & _). exact (chkr_sub m0 PFX_A 10 p n H H1 H2 H3). Qed.
  Lemma chkr_xdig0 : forall p n, (XDIG_A <= p)%Z -> (p + n <= XDIG_A + 16)%Z -> (0 <= n)%Z -> chkr m0 p n.
  Proof using HA0. intros p n H1 H2 H3. destruct HA0 as (_ & _ & _ & _ & (_ & H & _) & _). exact (chkr_sub m0 XDIG_A 16 p n H H1 H2 H3). Qed.
  Lemma chkr_nulls0 : chkr m0 A_NULLSTR (zlength NULLSTR + 1).
  Proof using HA0. destruct HA0 as (_ & _ & _ & _ & (_ & _ & H) & _). exact H. Qed.
  Lemma chkr_buf0 : chkr m0 B BS.
  Proof using HA0. destruct HA0 as (_ & _ & _ & _ & _ & H). exact H. Qed.
  Lemma ro_low_W : forall m a cs, ro_cells asegs m0 a cs -> (a + Z.of_nat (cells_size cs) <= SFILE_LO)%Z -> munch W m0 m -> ro_cells asegs m a cs.
  Proof using SEP_F SEP_B HAP LO GLO.
    clear - SEP_F SEP_B HAP LO GLO. intros m a cs H HL MU. apply (ro_cells_transport asegs W m0 m a cs H MU).
    unfold W, SFILE_LO, PC_DEPTH, GLOBALS_TOP in *. cbn [disjoint_from]. lia.
  Qed.
  Lemma arg_ok_chk : forall m lo' sp' ap' slot s, arg_ok Fp B BS m lo' sp' ap' slot (PA_s s) -> chkr m (bv_unsigned slot) (zlength s + 1).
  Proof. clear. intros m lo' sp' ap' slot s H. cbn [arg_ok] in H. destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H). exact H. Qed.
  Ltac chk0_tac :=
    first [ apply chkr_stack0; try unfold zrepeat; unfold zlength in *; rewrite ?repeat_length, ?Z2Nat.id by lia; lia
          | apply chkr_fmt0; lia
          | apply chkr_pfx0; unfold PFX_A, zlength in *; lia
          | apply chkr_xdig0; unfold XDIG_A, zlength in *; lia
          | match goal with H : chkr m0 ?b ?n |- chkr m0 _ _ => apply (chkr_sub m0 b n _ _ H); lia end ].

  Lemma arg_ok_W : forall m m' w a, arg_ok Fp B BS m lo q AP w a -> munch W m m' -> arg_ok Fp B BS m' lo q AP w a.
  Proof.
    intros m m' w a H MU. destruct a as [s| |i|u|u|d|v]; cbn in H |- *; try exact H.
    destruct H as (slack & BYs & Hs & PAD & NZ & D1 & D2 & D3 & D4 & CK). exists slack.
    split; [|repeat (split; [assumption|]); exact (chkr_W m m' _ _ CK MU)].
    eapply bytes_at_transport; [exact BYs | exact MU |].
    unfold W. cbn [disjoint_from]. rewrite length_app, zb_length. cbn [length]. unfold zlength in *. lia.
  Qed.
  Lemma args_ok_W : forall m m' ws args, args_ok Fp B BS m lo q AP ws args -> munch W m m' -> args_ok Fp B BS m' lo q AP ws args.
  Proof.
    intros m m' ws args. revert ws. induction args as [|a args IH]; intros ws H MU; [destruct ws; exact I|].
    cbn [args_ok] in H |- *.
    destruct ws as [|w ws]; [exact H|]. destruct H as [H1 H2]. split; [eapply arg_ok_W; eauto | apply IH; assumption].
  Qed.

  Definition lo_cells14 (pfx s2s za pl plp l10n : word) : list cell :=
    [C8 pfx; C8 s2s; C8 za; C8 pl; C8 plp; C8 (Z_to_bv 64 18446744072850558157); C8 (Z_to_bv 64 18446744073709486079);
     C8 nla; C8 nlt; C8 (Z_to_bv 64 AP); C8 (Z_to_bv 64 75913); C8 l10n; C8 (Z_to_bv 64 ssp_guard); C8 (Z_to_bv 64 214748364)].
  Lemma lo_split : forall m pfx s2s za pl plp l10n alo ahi j128,
    rw_cells asegs m (q + -544) (lo_cells pfx s2s za pl plp l10n alo ahi j128) ->
    rw_cells asegs m (q + -544) (lo_cells14 pfx s2s za pl plp l10n) /\
    rw_cells asegs m (q + -544 + 112) [C8 alo; C8 ahi] /\ rw_cells asegs m (q + -544 + 128) [CB 24 j128].
  Proof.
    clear. intros. unfold lo_cells in H.
    apply (proj1 (rw_cells_app asegs m _ [_;_;_;_;_;_;_;_;_;_;_;_;_;_] _)) in H. destruct H as [H1 H2]. cbn [cells_size csize Nat.add app] in H2.
    change (Z.of_nat 112) with 112%Z in H2.
    apply (proj1 (rw_cells_app asegs m _ [_;_] _)) in H2. destruct H2 as [H2 H3]. cbn [cells_size csize Nat.add app] in H3.
    change (Z.of_nat 16) with 16%Z in H3.
    split; [exact H1|]. split; [exact H2|]. replace (q + -544 + 128)%Z with (q + -544 + 112 + 16)%Z by lia. exact H3.
  Qed.
  Lemma lo_join : forall m pfx s2s za pl plp l10n alo ahi j128,
    rw_cells asegs m (q + -544) (lo_cells14 pfx s2s za pl plp l10n) ->
    rw_cells asegs m (q + -544 + 112) [C8 alo; C8 ahi] -> rw_cells asegs m (q + -544 + 128) [CB 24 j128] ->
    rw_cells asegs m (q + -544) (lo_cells pfx s2s za pl plp l10n alo ahi j128).
  Proof.
    clear. intros. unfold lo_cells.
    apply (proj2 (rw_cells_app asegs m _ [_;_;_;_;_;_;_;_;_;_;_;_;_;_] _)). split; [exact H|]. cbn [cells_size csize Nat.add app].
    change (Z.of_nat 112) with 112%Z.
    apply (proj2 (rw_cells_app asegs m _ [_;_] _)). cbn [cells_size csize Nat.add app]. change (Z.of_nat 16) with 16%Z. split; [exact H0|].
    replace (q + -544 + 112 + 16)%Z with (q + -544 + 128)%Z by lia. exact H1.
  Qed.

  Ltac transport_chunks segs m a bs ::=
    repeat match goal with
    | H : bytes_at segs m ?A2 ?bs2 |- _ =>
        first [ apply (bytes_at_write_other segs m a bs A2 bs2) in H;
                [ | lia | simpl_sizes; slia | simpl_sizes; simpl_arr_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
    | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_write segs m A2 n2 (wa a) bs) in H
    | H : rw_cells segs m ?A2 ?cs2 |- _ =>
        first [ apply (rw_cells_frame segs m A2 cs2 a bs) in H;
                [ | lia | simpl_sizes; slia | simpl_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
    | H : ro_cells segs m ?A2 ?cs2 |- _ =>
        first [ apply (ro_cells_frame segs m A2 cs2 a bs) in H;
                [ | lia | simpl_sizes; slia | simpl_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
    | H : u8arr segs m ?A2 ?xs |- _ =>
        first [ apply (u8arr_frame segs m A2 xs a bs) in H;
                [ | lia | simpl_sizes; slia | simpl_sizes; simpl_arr_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
    | H : u8ro segs m ?A2 ?xs |- _ =>
        first [ apply (u8ro_frame segs m A2 xs a bs) in H;
                [ | lia | simpl_sizes; slia | simpl_sizes; simpl_arr_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
    | H : SINK m ?st |- _ =>
        first [ apply (sink_store m st a bs) in H; [ | lia | simpl_sizes; slia | simpl_sizes; slia | simpl_sizes; slia ]
              | idtac "note: dropping SINK hypothesis (not provably disjoint from store):" H; clear H ]
    end.
  Ltac transport_after_call segs m m' MU WM ::=
    let W := lazymatch type of MU with munch ?W _ _ => W end in
    repeat match goal with
    | H : bytes_at segs m ?A2 ?bs2 |- _ =>
        first [ apply (bytes_at_transport segs W m m' A2 bs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_transport segs m m' A2 n2) in H; [ | exact WM ]
    | H : rw_cells segs m ?A2 ?cs2 |- _ =>
        first [ apply (rw_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    | H : ro_cells segs m ?A2 ?cs2 |- _ =>
        first [ apply (ro_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    | H : u8arr segs m ?A2 ?xs |- _ =>
        first [ apply (u8arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    | H : u8ro segs m ?A2 ?xs |- _ =>
        first [ apply (u8ro_transport segs W m m' A2 xs) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    | H : SINK m ?st |- _ =>
        first [ eapply (sink_call W m m' st) in H;
                [ | exact MU | exact WM
                | repeat (apply Forall_cons; [ cbn [fst snd]; slia | ]); apply Forall_nil
                | repeat (apply Forall_cons; [ cbn [fst snd]; slia | ]); apply Forall_nil ]
              | idtac "note: dropping SINK hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    | H : stk segs m ?loq ?hiq |- _ =>
        first [ apply (stk_transport_disjoint segs W m m' loq hiq) in H; [ | exact MU | exact WM | cbn [disjoint_from]; slia ]
              | clear H ]
    | H : munch ?Wq ?mq m |- _ =>
        first [ apply (munch_trans Wq mq m m') in H; [ | eapply (munch_weaken W Wq m m'); [ unfold sub_fp; cbn [outside]; intros; slia | exact MU ] ]
              | fail 100 "callee footprint not inside caller footprint" ]
    | H : wmono segs ?mq m |- _ => apply (wmono_trans segs mq m m') in H; [ | exact WM ]
    end.

  Lemma pop_arg_callq : forall ra' t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (a0v k ty : Z) (slot x y : word),
    a0v = (q + -544 + 112)%Z ->
    rw_cells asegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] ->
    va_area m VA slots -> nth_error slots (Z.to_nat k) = Some slot -> (0 <= k)%Z ->
    rw_cells asegs m (q + -544 + 112) [C8 x; C8 y] ->
    stk asegs m lo (q + -544) ->
    mem_inv asegs m ->
    (ty = T_PTR \/ ty = T_INT \/ ty = T_UINT \/ ty = F_pop_arg.T_SIZET \/ ty = T_DBL \/ ty = F_pop_arg.T_LLONG)%Z ->
    evt asegs (fun ms' => exists t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' Ft' m',
                 ms' = MS (mkR ra' SPv gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                          Ft' (ret_pc ra') fc None m' (seg_rom asegs)
                 /\ munch [(q + -544 - 16, q + -544); (AP, AP + 8); (q + -544 + 112, q + -544 + 112 + 16)]%Z m m'
                 /\ wmono asegs m m' /\ mem_inv asegs m'
                 /\ stk asegs m' lo (q + -544)
                 /\ rw_cells asegs m' AP [C8 (Z_to_bv 64 (VA + 8 * (k + 1)))]
                 /\ rw_cells asegs m' (q + -544 + 112) [C8 (F_pop_arg.pop_arg_lo ty slot); C8 (F_pop_arg.pop_arg_hi ty slot y)]
                 /\ Fokd Ft Ft')
      (MS (mkR ra' SPv gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 a0v) (Z_to_bv 64 ty) (Z_to_bv 64 AP) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          Ft (Z_to_bv 64 0xbc9f0) fc None m (seg_rom asegs)).
  Proof.
    clear SFR SFL TOK HOUT HF.
    intros until y. intros -> APC VAA NTH Hk ARGC ST MI TY. unfold PC_DEPTH, GLOBALS_TOP in *.
    pose proof (va_area_bound _ _ _ VAA) as VB. unfold zlength in *.
    destruct (stk_split _ _ _ (q + -544 - 16) _ ST ltac:(lia)) as [ST1 ST2].
    assert (Eq : bv_unsigned SPv = (q + -544)%Z) by (apply unsigned_lit; lia).
    assert (Ea : bv_unsigned (Z_to_bv 64 (q + -544 + 112)) = (q + -544 + 112)%Z) by (apply unsigned_lit; lia).
    assert (Ep : bv_unsigned (Z_to_bv 64 AP) = AP) by (apply unsigned_lit; lia).
    assert (IL : (Z.to_nat k < length slots)%nat) by (apply nth_error_Some; rewrite NTH; discriminate).
    eapply evt_mono.
    { eapply (pop_arg_spec ra' SPv gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (q + -544 + 112)) (Z_to_bv 64 ty) (Z_to_bv 64 AP) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 Ft fc m VA slots k ty slot x y);
        rewrite ?Eq, ?Ea, ?Ep.
      all: first [exact ST2 | exact APC | exact VAA | exact NTH | exact ARGC | exact MI | exact TY | reflexivity | lia]. }
    cbv beta. intros ms' P. unfold pop_arg_post in P. rewrite !Eq, !Ea, !Ep in P.
    destruct P as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & Ft' & m' & -> & MU & WM & MI' & ST' & APC' & ARGC' & VAA' & HF).
    repeat (lazymatch goal with |- ex _ => eexists end).
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI'|].
    split.
    { eapply stk_merge; [ eapply stk_transport_disjoint; [exact ST1 | exact MU | exact WM | cbn [disjoint_from]; lia] | exact ST' | lia ]. }
    split; [exact APC'|]. split; [exact ARGC'|]. exact HF.
  Qed.

  Lemma strnlen_callq : forall ra' t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (P n : Z) (buf : list byte) (L : Z),
    stk asegs m lo (q + -544) ->
    bytes_at asegs m P buf ->
    memchr_ok P 0 n buf ->
    mem_inv asegs m ->
    (P + Z.of_nat (length buf) <= lo \/ q <= P)%Z -> (0 < P < 2^64)%Z -> (0 <= n < 2^40)%Z ->
    munch W m0 m -> wmono asegs m0 m -> chkr m0 P L -> (0 < L)%Z -> (strnlen_chk n buf <= L)%Z ->
    evt asegs (fun ms' => exists t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m',
                 ms' = MS (mkR ra' SPv gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (strnlen_res n buf)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                          Ft (ret_pc ra') fc None m' (seg_rom asegs)
                 /\ munch [(q + -544 - 4384, q + -544)]%Z m m'
                 /\ wmono asegs m m' /\ mem_inv asegs m'
                 /\ stk asegs m' lo (q + -544)
                 /\ bytes_at asegs m' P buf)
      (MS (mkR ra' SPv gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 P) (Z_to_bv 64 n) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          Ft (Z_to_bv 64 0x47184) fc None m (seg_rom asegs)).
  Proof using HA0 RIP SEP_F SEP_B HAP LO GLO QHI.
    ltac2:(KReplay.run1z (kr_t_F_printf_core_common ()) [] "#,cHp%1p%2p%3p%4p%5p'2p'3g01_]S10g01FAS11g00f?S12Q!s%1g005fS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%mg01kFQ!te$eZS1;!t\$!tT&<O1S1=Q1:O2g01l2!sU$0;\S1>Q10Q11Q15!sP%?O1pB1000S1@g0!s-$AQ1Ag006eS1BQ1?O1!s6$1mFS1Cg01aQS1Df4p,2log00M[S1Ep,1qg00Z6!v:2Q1;!t8$S1F!t=%GO1!s$%S1HO2S1IO4S1Jg01nUS1KQ1Df5f4f2O4g01ogf5g001ES1Lf4f3!s;$`@S1MQ1Df7O2g00VQS1Ng000iS1OQ1Ef7g00N8S1Pg00?NS1QQ1?f5O2O1O2!u%$O2Q1Op,1qf7O2!sj$0NS1Rg001cS1SQ1Lf8O2Q1Sf8g01@AS1Tg005HS1U!w$/VQ1UQ!xH%WO2S1XO2O2Q1RQ1O!si/Q1TQ!sR&!v1+!wc$Y!sm%ZO1S1[O2S1\!t\%21>S1]g022Op,2m0f;O3g0245S1^Q1D!s:%<!s:$5FS1_!s7&f9O3Q!u4%:!uX$g026VS1`f=f<O2f;!t&$7oS1a!tp$Eg029W!tf$!we$b!v<+S1cp,3HA0g02;0!t,$!s@$p,1qp,1Ap,3fmtp,1Bp,2BSO7!uk$cQ1Rg02<NS1d!sZ$O1!s>$A!s%$O!sh$f1!th$Q1Ef2f!wU$1qO2Q!u:'3f2O3!zJ%!s+%i201npB1120i211p!s1$!s}%!sY%p,!zg$2?Q!te'O2O3!tX%=^!tU+!sS+!u$&3O2O2O2S1eO2S1fg02?1S1gQ1Dg02@?S1hg00>WS1i!|z'!s/~!s/@@!s%$Rg006KS1jQ1hf?g02AFS1kg02BUS1lfog02CdS1mQ19Q1IO2S1np,2gpp,2tpf>f=f<fkfjQ!sH$g02DJS1ofQfPO2O2f;f:f9f8f7f6f5fcfbfaf`f_f^f]f\f[fZf4f3!ww$OfUg02EcS1pfoO1g02G6S1qfTO1g00ggS1rQ1:O1S1sf0g02HFS1tQ1DO1O7!w]$Q1]g007cS1ug02IZS1v!y8%O2S1wg02J:S1xQ!#4/&M>S1yQ1I!|L1!#3]'!#3Q'!#3W&zO2Q1IO4g00GFS1{Q1wO1S1|O3S1}fSf0!tS&^Q1D!s5-MQ1Df0O2S1~!s6$C!s6$!zp$!su$S20Q!#4I$0fRfPO4!yU%O2O2i222m'pB012!s4$33t6!s5%3O2i243t5!s5%4O2i253t4!s5%5O2i263t3!s5%6O2i273a7!s5%7O2i283a!sq&8O2i293a!sq&9O2i2:3a!sq&:O2i2;3a!sq&;O2i2<3a2!s5%<O2i2=3a1!s5%=O2i2>3t!sD&>O2i2?3t!sD&?O2i2@3t0!s5%@O2i2A3ms!s5%AQ1kQ1lf_Q!yu0!y=+!yu%fBO2!s0&AO2fYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFOOfE!s\%!xZ-;!x`4;!s54F!xj&2!xy0!y,022O2S23Q1qfDO1Q1sfCQ!zU-f0Q1cQ1f!xi$!#4i+eQ!~o$Q1hQ!~e~!~eQQ!~`&!wO&sQ!~F6ofn!vg'ofUfT!~A6gfffefd!~I0!~A,YQ1pfsO1Q1qfX!vN%0Q!}}4Q1}fW!|_1!s5,!|U$!|C-VfT!|C/!|='!|6'!|/'!|$'!{y'!{r'!{k'!{d'!{]'!{V'!{O'!{H'!{A'!{:'!{3'!{+0c!v[1!v$+!zz&F!{++EO2!#5_'!{4BOOfIQ!z$%H!vX%G!z$3!yw-g02JZ!#;@$Jf1f>f=O5Q1dfJO1!#:`$LES24fK!s5'MZS25!s5,O2S26fKO1g02PKS27fKO1!#?j$!zw~!zwhx!zw7tfs!zw,ZfY!zw6lfkfjfifh!{%-!zw,^Q1pfx!zw%]!zw@\!zw1\!zw<[fY!zw~!zwYh!v[1!v$+!zm&K!zw+JO2!#=b5!{%8OOfN!zw&M!vX%L!zw224!s@%RQ25fN!s0&6!s0$27fN!z8'!sE$O!sE+O!sE%OO1!zU~!zUl|!zU7xfw!zU,^f]!zU6pfofnfm!z]0!zU,bQ1pf|!zU%a!zU@`!zU1`!zU<_f]!zU~!zUYl!v[1!v$+!zK&O!zU+NO2!#9v5!z]8OOfR!zU&Q!vX%P!zU35!s@%!z+$R!z+%R!z+%!s9$S!s9%SO1!z=~!z=ip+01A!z@7|f{!z@,bfa!z@6tfsfrfq!zH0!z@,fQ1p!t+$!zC%e!zC@d!zC1d!zC<cfa!zC~!zCYp!v^1!v'+!z9&S!zC+RO2!#9@3!zK:OOfV!zC&U!vX%T!zC36!s@$27fVO1g02Q!#R-%WfVfSfIfKO6Q1_!s5%O3g02SJQ1Lg02TaQ1?g004hfVO1fUO3O2Q1>g0042S28O1Q1>Q28!#VP$!s2'Af0Q1EQ1Pf0O1Q1U!#W7$2fXi2B1xi2C1in10112B00021012C00O2f0Q28g00UJS29!sa%!s|%!sn$O2g01BoS2:!#WS&;!s%1!#XC$2;O1S2<!s2%=O1S2>O2S2?!#Vw$Q1VO2S2@!t$&2>O2!s?'TQ1V!s7$S2AO2!#U:-S2B!tX'!sd$Cg01CWS2Dg01D3S2E!s`%f1O3pB0000i2D2Ha!xe$DS2FQ2CQ2D!tA'!t'/!sF$GQ!uI&[O2S2HQ!tl+1[!tl,\!ta3I!s|&!tL%1[!tL,!tF'J!tF0!sh0!sF$K!tF'WO2S2L!tF-W!tF,X!tF3M!tF1W!tF5N!tF1X!tF3OQ1AQ1{g00VkS2PO1Q1BQ2PO1g00\GS2QQ1Af1O2S2Rg00]CS2SQ1A!sE$]aS2Tg00^ES2U!s;'_0S2Vg00_OS2WQ2Wg00_oS2Xg00b;S2YQ!sQ&Q2VQ!sG$Q!sB%_S2Z!#Ts$fdS2[!td$LO2S2\g00mbS2]g00cJS2^!sA$3O2S2_O4g00gGS2`O7S2aQ1rQ2WO1Q!t59Q!t0$Q2\Q!ss$e7S2b!s7$_Q!t?&!|&'O3O4Q2`O7O8g00hI!st,XO2S2cg00hkf0f2g00I>S2dg00i]S2eg00j=S2fO2Q1jQ!s6%]f0f2O2Q2fO3dg00kI!uS%f1O3O4S2gi2E4__ffpB212Ei2F8__varmap!s8$Fi2G5__wit!s5$Gi2H4__x1!xP$H!#^l$Q1Lf0O2S2h!xW'Ef!~J-!xc0Hf0Q1Pf8O1f7O2i2I7__arith!t,$Ii2J7__sat12!s7$Ji2K!s7&3!s7$Ki2L!s7&4!s7$Li2M!s7&5!s7$Mi2N!s7&6!s7$Ni2O!s7&7!s7$Oi2P4cstr!s4$Pi2Q2n!zq%Qf0O1Q2?Q2BQ2FQ2GQ2HQ2IQ2JQ2KQ2LQ2MQ2NQ2Op-0!zy%Q!zt/Q2RQ!z`&Q2T!z':a3S2i!y89ag00aWS2j!sE7f3O6O7!y|,aO8Q2cQ2g!x$%!wt%!wk%!wc%i2R4__p!wq%R!u$'RQ2h!#c`'L!|k%k!wg/!s+$Rf0Q1Sf^Q1\O2f^fUO!wE%I!w\%!wQ%!wF%!w;%!w0%!v}'S1o!#7|$S00021112001!sC$S!y9'`fVfUO2O2S2leQ2lg02U@fYfXQ1`fWfVO2S2mg02VWfYfXfUfXQ2mf1g02WkfX!wlI!#fN&!wo4g00[iS2n!}7$QQ1Af!tW$of1!s5&!~@$pO4!x=B!~JB!#34$!#kK%2S2qQ2]!s<';!s<+r!~M&!#3GI!#3<'qO3S2s!sy$!s:+r!#3C,!y4CT4__x!#?x$Ti2U4__x3!s4$U!vV-Of1f2!yD&E!s2%S2t!s2%3!~:3!s+$T!s+$Uf0f\Q1`!#KK$f_fPO4!yXMf0O9O4g02XL!y%$2mO3f2Q1_fZfYfV!#jS&Y]S2uQ1Df[fZfWO4Q1R!{J+Q1Sf0f!#oM%!#FM%g02ZlS2vQ1Df^g02\?S2wg02]MS2xQ1Ef]f2O2O1O1Q1ug02^]S2yg02_o!#?i${Q2yO1O3S2zO4i2V1w!vN$V!u|0C!tj%aAS2{!te$2Q1OfW!|X$O!#X?~!#X?jp+01I!#IQ5p+01Ep+01D!#IW+jfi!#IW5|f{fzfyfxfwfvfuftfs!#IW,n!#IW%I!#IW$m!#IW?l!#IW0l!#IW;kfi!#IW~!#IWW!#\$1!v'+!#IM%[!#IW'ZO2!#M$3!#Ig9OOf^!#IW%!#[}%\!#IW2!{y$]f\fY!{y7[!{y0Q!{t%aQ2wQ!{j%`!{j+2zO4!uF$!{G5Q2{f]fZ!{B%Z!{B-!t<3\!t<7b!t<,a!t<K^!vM%Of[!t<&!|V~!|VmM!|V:Ip+01H!|V,nfm!|V5p+01Ap+01@f~f}!|d0!|\,r!|\&M!|\%q!|\@p!|\1p!|\<ofm!|\~!|\Y!#^/1!v'+!|R&_!|\+^O2!#3}'!|dBOOfb!|\&!#^+%`!#iz2!{50^!{57d!{5,c!{5Kaf^!{5%^!{5+!s>$b!u>%Of_!s>$!{K~!{KmQ!{K:Mp+01L!{K,rfq!{K9!#9L$p+01Cp+01B!{_6!{W,v!{W&Q!{W%u!{W@t!{W1t!{W<sfq!{W~!{WXp!#_I3!v10!{S&c!{]+bO2!#<d3!{e:OOff!{]&!#_F%d!#9;2{fdfa!zI%b!zI$g02b\Q1D!|K$dfaO5!vg$OQ1LffO!#DP&fQ1PQ!$44$d!$44$Q!$32$g02d4Q1IQ29!sF&eO2S2|!#Zy,Q2|!sW$!#IPMuQ2Pg00WWS2}g00XCS2~!#Tw$ZTS30!s1%9US31Q!s%$g00GfS3!}Y$S3!#HO$34Q!s[$Q!sV$!sN$!u/$S35!s9'2O2S36O3S37O3g00[=S38O2!#Ju&O3!#Oh+!#Jr$of1g00\eS39Q1AO1O4S3:!#Jk`!#IZ$!#V%';!s%O2!sVU!s%58O1!s$oS3;O2!uG'bO2S3<O3Q2]Q2q!#M#3!vNW_g017KS3=g01E^S3>!v^-VO2S3?Q11Q2=O1O3S3@!tB&S3A!tEaq!#Z~$dTS3BQ!#Z~2!vs5;Q1Z!v85CO2S3D!#O2'!t`,i!t`V\!#P10!t[%HO2S3EO3S3F!t3'!sl@3FQ3=Q!vc%3?Q19!#Pw+7O8O8!#P}B!s+$TQ!#Pd&Q1EQ3;!xf$!#W3$Sf1Q2A!#3v$3Q1yf2Q3CO!$?J-Q1Ef3!u/&G!sY$Q3G!#3c%!#bv-!#QG4f!$=h+f_p,3QHIp,2LOO5!#QHL!s+$PO2Q1jQ1Ag02eMQ19Q1nO2S3HQ1IO3g02f7!#=D~!#=DhV!#=D9R!#=a%!#=D&wfv!#=D8Jp!#F?'p+01Gp+01Fp!#=]:!#=P,{!#=P%V!#=P$z!#=P?y!#=P0y!#=P;xfv!#=P~!#=PPS3I!w,&F!#=P3!v=8!#=R%hO2S3J!s3&gO2S3Kp!#Io7!#=o7OOS3Lfk!#=h%j!vv%i!vv'g02gQS3MQ11Q17O1S3N!#9832!#8H?!s%;;!s/73!#896O!s;5!sC,P!s95Qg02h4S3RQ3NQ3QO2O3S3Sg02hgQ3MQ1=Q1LQ3R!s/$UQ!sh$2O3Q!u[&;Q!$K6%3T!sE$OO1S3UQ3RQ3TQ3U!st%VO2S3!$J1$4O1S3XQ1kQ!ve$!{i&U!u`4;!uc3!$<v=3YO2S3Z!wW7O7S3[Q2dQ!$QT$3NO1S3\O1S3]g00<\S3^Q3\Q3SO2S3_!#3z$3]g02iSQ1DQ23O2Q3_O3dQ2dQ2eg02jUS3`O!#le'2k5Q3SO1Q3`!sL&1>Q1vg02l5S3aQ1AO2S3bO1S3cQ3^Q3bQ1xQ!s?$Q3WQ3XO4O2S3d!tI&cg02la!sx&dO3dg02mR!#_6$niQ1h!#3c+G!{\4!~x8!{O&iO2Q3Jp!#RE<!{T6OOflf0Q1qfk!vu%j!#3F,2i2W1y!}A$Wg0301Q19Q23g030VQ3TQ19Q3VO3O3Q3Zg031AQ22Q3Y!y,$V!vF$AQ3YO2O5O4g032WQ1Dg033jS3e!~39!#5;%!t}7kfjQ1ofgff!$P{%fiOEQ3IQ3[g035Fp,3RIPp!#32M3JQ!~vP!#RN-!$IW$2dQ1:Q3JO2!s1'KO2g003TS3fQ1AQ1!#r~$CQ1Dfj!u+%0O4i2X1z!vu$XfdQ3Hf0O6Q!sW0!$RQ$Q1yf0Q1z!#7/'X!#Ie+fO2S3gO1S3!#s,'PQ3g!#H8$i!#IkN!#q'1!#H#b_Q2]Q!#C3%qQ!#BU7!sfLb!sl'EO3!#BI&zO2S3j!#k_K!s+$!#A`+f0Q1yf1!#AD'Of1Q1yQ1Ef2Q1HO2!w4+!#A+61q!#A0%2LO!#qxN!#@|$!xW'1a!xZ1Sf0Q2AO2S3k!xS&3hQ!x1N!#v3RQ!#Hb-!#E{E@!w0J!sY$kQ1S!#zO%HO2!$&r2H!vd'3QHIO2!v`[!v>6!$-94<!#90&lO1S3mO2S3n!$&h+3mO!$,v0!sH%oO!$&s03p!$&s/3m!$&s33q!$&s/!sh0!sF$r!#{;=!s%%!z['uQ2PQ2}!#SE&!#SN13O2S3sQ36!#6o$8O2S3t!s[&3t!#SB+!#SD4!s+$!#S@%f2!s65oO4O4f1!s9'!#wMCg00`OS3u!yQ9!#Mj9!#|s84O6!#TVG!#N,'!#xR&2;!#5@$vO3Q3<O3S3wQ2]!#U#w2=!#?v6x!s;5!sK5yO2S3z!#O@'!v;R5O6S3{!}ZB!um_!s%U!umG!s$CS3|O2S3}!#RO+!#WAa\Q3=Q3v!#X5Ji!t1[2_!#W|'~!wz;6O6S40!#VbD3~!#;MG!#Uw'1Q3lO1O3S41!#V#U!s+$Ri2Y4__p!#?1$Yi2Z4__p!$$2$Z!#4;3NQ1Rf!#be%Q1Ef0f1O2S42!#\K$43Q3y!#VN%f3Q1OQ43Q3|!#PB$!$m`%2O2S44Q1RQ44f6!#Vy%!s@$3!#W?&3o!#VmD!$/g$!s+$Y!s+$Z!$/s$rQ1XO2!#XK,UQ16O1O2frO2S45!#dz%!s3$6fofrf=fdfiO8!#9lLi2[!$4X%!s[%[i2\!s7&9!s7$\!#:6&!#=G~!zq=a!yZD!#\S/1!#^[$!#\X+S4!zf,4!#=vG!#qr+!#pv-k!#\_$!s8%!#>,0foff!#>#V!vo43nQ3pQ3qQ!#<?B!{#'!#<?4sQ37!#<%&48!sE&48!#<%>of1!#;v13!s65pO4O4!#;|CQ!#;wP!#8GB!#;_72<O2S49!#;Z&4:Q2]Q!#9wE40!t;A!so&!#7YlqQ2]Q49!#J8Ps!s[$!#5V'!#5RNU!#5X$!#5P$!y>4N!#4t'!#5B&!{@$bO2S4;!#5?,4Q1OQ4;!#5?,Of2!#4|%!$z6$3O2S4<Q!#Dv2!#4~3U!#5+-f0Q45Q46foQ1`fqfpO2frf=fcO7!|GR[!s+$!#4D%fcfb!#K00N!tv&i!#s\+g!%$j2f0!$3J$!#KQW!$=v9!#E_/!$=h$4O2f2!#EH+f1!|U$S4=!|T[!yPE!$=p'S4>!sVB!#E<$4O2S4?!sa$_!|Q,!zj'!tW:!t&D!}h$4?!#R2%!t&0!{7Oi2]4__x!$%K$]!wD1!xV$42!$>h%f3f0!zl%!s>$2t!zp-4!#lp$4@f1O!$>|=!s+$]!#Ra,!yW,nO2O1fpfh!#lmT!#O5%f?fBfCfaOgQ1hQ!#[`$!#^74!#ZW$!#Z?7lfkQ1ofhfg!#[`&jf0OFS4Ag00HEQ1AQ3!#:\$!#m]~!#m]U!$$$,X!#m]9Tp+01S!#m]+yfxO!#m]7Lp+01Kp!#mgI!#m],}!#m]%X!#m]$|!#m]5S4B!#m`&uQ1wQ!%&D&Q1yf?Q1zO2f?O4Q1|O3f{!#n#0!s5$S4C!#n&&!%%U,f?!#n#+!{+$2O2i2^2t6!s4$^O2i2_2t5!s4$_O2i2`2t!{V%`O2i2a2t!#F;$aO2i2b2a7!s4$bO2i2c2a!sl%cO2i2d2a!sl%dO2i2e2a!sl%eO2i2f2a!sl%fO2i2g2a!tZ%gO2i2h2a!$Nm$hO2i2i2t!sB%iO2i2j2t!sB%jO2i2k2t!#Ug$k!#68&f0Q1If2O6!z4~!z4Y@!z4,W!z4:Sp+01R!z4,xfw!z49!z/Lp!}t$!z4,|!z4&W!z4%{!z48D!#tn+z!y^%E!yp,!s8&F!yp&20O2S4GO!#td4^!s-&_!s-&`!s-&a!s-&b!s-&c!s-&d!s-&e!s-&fO!y%+!x{'!xu'!xo'!xi'!xZ~!xZS!}i,}!}J,4CQ!vA~!vAF!v?~!v?S!{s%B!{s,Y!{s:Up+01T!{s,zfy!{s9!$<O$!{}K!{s-~!{s&Y!{s%}!#}`?|!#6_0|!#}`;{fy!#}`~!#}`Jf0!x#j!x]gC!x],Z!x]:V!xb$!x],{fz!x]9N!xbP!x],p+01@!x`&Z!x`%~!x`@}!x`1!s5%!}~~!}~@!x8~!x8PD!x8,[!x81?!x8'W!x=$!x8,|f{!x89O!x=P!x81A!x8&[!x8$p+01@!x;@~!x;1~!x;~!x;C!x9~!x9B!xB:F!xB,]!}T:Yp!#GS$!xB'~f}O2O2S4H!xE5Qp+01Pp!xOJ!xE1C!xE&]!xE+B!xE?p+01A!#?w$I!xK+!s;-J!#7H6p+01@f}!#7K~!#7K~!#7Kd!xlKA!xl2!x[~!x[B!xL%4J!}h~!}h9!wb~!wbGG!wb,^!wb1Bf>!wb%Zp!#Az$!}P&p!$/~$!#6o8!$@k$p!wxJ!ws1D!ws&^!ws+C!}PCB!#6r/!s8,!x3~!x36!x1~!x19!xCCJ!xC,a!#6m9]p+01\!xC0!#O1$!#6s$K!xI5!#GT$p!#PS'p!xX@!xI1G!xI&a!xI+F!xICE!#6^$L!xL0!s;&M!#6s:!xq%!#6v~!#6v~!#6v[!xl1I!xl,`!xl1Df@!xl%\p!#B<$!xl-!$;A$!~49!xdLp+01K!xi1F!xi&`!xi+E!xiCD!~44D!~4~!~45!w}~!w}>!}k=EfAf=p!}k,!}T~!}TB!}E%4M!wQ~!wQ/!wO~!wO0!wjLN!wj,e!#6W9ap!}-%!|i-!#J|$!|i9!#A/$p!#LC'p!x:@!w~1K!w~&e!w~+J!|iCI!|i4I!#Ve:p!#M3&F!#6N~!#6N~!#6NR!xZ1L!xZ,!%`d1GfCf?p+01_p!#Am$!xZ-!#[I$!xZ9!xPGp!}d+!xZ1I!xZ&c!xZ+H!xZCG!xZ4G!#6E~!#6E'!wl~!wl5M!wl,d!wl1HfDf@p+01`p+01_!wl0!#ZX$!wl$<!wl3!}CLp+01O!wl1J!wl&d!wl+I!wlCH!wl4H!wl~!wl'!wj~!x6YR!x6,i!#6X9e!vx$!x60!#Jj$O2O2S4N!}#5!#;v$p+01[p!#L7'p!xR;!x91O!x9&i!x9+N!x9CM!#Et$O!x<0!s;&P!#6a:Lp!u9$!#6a~!#6a~!#6aH!xZ1O!xZ,f!xZ1JfFfBp+01bp!#A=$!xZ-!#`7$!}j$>!xW3!xHBp!}t1!xW1L!xW&f!xW+K!xWCJ!}j4J!}j~!#6Pz!w[1P!w[,g!w[1KfGfCp+01cp+01b!w[0!#Yk$!w[$?f;!w[1!}&Gp!w`+!w[1M!w[&g!w[+L!w[CK!w[4K!w[~!wYy!x-^V!x-,m!#6?9ip+01h!x-0!#?Q$!#6?$Q!#6?4!#FK$p!#@y'p!#6S?!x11S!x1&m!x1+R!x1CQ!#6&$R!x40!s;&S!#6?:Pp!u9$!#6?~!#6?~!#6??!#;jJMfIfEp!#;j+4NfAf=!#;S~!#;S:!#;D$4P!},t!vv~S!vv,j!vv1NfJfFp+01fp!#OY$!|I-!#X;$O2O2fBf>f:!w2/!|7Bp!w71!w21P!w2&j!w2+O!|FCN!#5Q3N!#5Qu!wHp!w~gZ!w~+21!#5I9mp+01l!w~0!#9e$O!#N`7!|M%p!#;2'p!#5Z?!w~1W!w~%21!w~+V!w~CU!w~4U!#T<>T!u0%!#5@~!#5@~!#5@6!x?1U!}?,!%~71PfLfHp+01hp!#@/$!x?-!#]n$!x?$Df@f<!x?/!#:ZKp+01W!x?1R!}?&l!x?+Q!x?CP!x?4P!}?p!w9u!#>u<QfMfIp!#>u+4Q!#bg$f9!#>^~!#>^6!#>O$4S!vej!vcg!wJp^!#4v+5!#4v821p+020!{]0!#97$O2O2S4T!#4y4!w|%p+01gp!#:_'p!#55:!wa1[!#4y%5!wa+Z!{`CY!#C+$U!{c0!s;&V!#5#:!}+$V!#5#~!#5#~!#5#-!x?1X!|c,o!x?1SfOfKp+01kp!#?T$!x?-!#\D$O2O2!#b@$f;!x<,!#:,Fp!}%+!x<1U!|w&o!x<+T!x<CS!#4v3S!#4vg!w$lY!|A,0!w$1TfPfLp+0!wE%k!w$0!#UU$!w$$H!#8z'!w$&!#>4Kp+01[!w$1V!|>&0!w$+U!w$CT!w$4T!w$f!v~^!s/k!wn1b!wn,9!#5195p+024!wn0!{+%!#51$W!#514!#C[$p!|T+p!#5E?!wq1_!wq&9!wq+^!wqC]!#4t$X!wt0!s;&Y!#51:!y=$Z!#51~!#51~!x64[!x6,2!x61VfRfNp+01np!#?&$!x6-!#Z}$!|~$JfF!#M=%!x3&!#:/Ap!}01!x31X!x3&2!x3+W!x3CV!|~4V!|~`!voc\!vo,3!vo1WfSf!u\$!va$n!vo0!#TJ$!vo$K!#8s,!vo$!#=}Fp!vt+!vo1Y!vo&3!vo+X!voCW!vo4W!vo^!vmU!s/t!wf1f!wf,=!#4g99p+028!wf0!vz%O!#Pj6!#CI%p!xG+p!#4x?!wf1c!wf&=!wf+b!wfCa!wf4a!#Pj>!y1$^!#4^~!#4^x!#GpJYfUfQ!wM,Q4T!#^s$!#L@%!#GY~!#GY1!#GJ$4V!|8T!v2Z_!v2,6!v21ZfVfRp+022!v7$!{00!#Ro$!{0$N!#7c-p!#<_D!vK2!vF1\!vF&6!vF+[!{0CZ!{04Z!#3pU!~oU!s/t!w^1j!w^,A!#3h9=p+02<!w^0!vw%O2O2S4Z!#3k4!#B'$p+023!xG,p!#4#:!wa1g!wa&A!wa+f!waCe!#A<$[!wd0!s;&\!#3q:!y7$b!#3q~!#3qo!w|1a!w|,8!w|1\fXfT!wE,!w|0!#XS$!|\$PfL!#KC+p!#FGNp+01c!wy1^!wy&8!wy+]!wyC\!|\4\!|\P!vMQ!#Iv<]fYfU!zq,Q4W!#\`$!#79&p!#I_T5!#I_X!#IP$4Y!uyJ!~hg!s/b!w&1n!w&,E!#3O9Ap+02@!zQ0!v\%!#3O$]!#3O4!#@k$p+027p+026p!#3c?!zT1k!wA&E!wA+j!zTCi!zT4i!#@<>!xn$f!#3I~!#3If!wm1d!wm,;!wm1_f[fW!w1,!wm0!#Vr$O2O2!#\&$!#Il&p!#DvIp!xY+f7!wj/a!wj&;!wj+`!wjC_!wj4_!#3@G!v<He!v<,<!v<1`f\fX!zL,!v<0!#P'$!v<$T!#6X-p!#H9N!vA$f8f4!v<,b!v<&<!v<+a!v<C`!v<4`!v<F!~~y!s/P!wN1r!wN,!&J:92Ep+02D!wN0!vq%O!#Lf7!#@S$!z&$p+02:p!#3d?!#3P0o!wN&I!wN+n!wNCm!wN4m!#3P>!y$$j!#3P~!#3P]!wa1g!wa,>!wa1bf^fZ!v{,!wa0!#UJ$!wa$VfR!#IC+p!#DMDp!|;1f:f6!wa,d!wa&>!wa+c!waCb!wa4b!|1@!v'?!%tz+2?!v'1cf_f[p!z,+!v'0!#Nx$!v'$W!#6N-p!#GWI!v0,f;f7f3!v''e!v'&?!v'+d!v'Cc!v'4c!v'>!~k~!~k0!#3-Kv!wF,!&Lj92Ip+02H!wF0!vn%!#3-8!#@2$!vd$!yn$p!#3B?!#3-/23!wF&M!wF'!#aQ$!wF>21!wF3!s8-!#3-4!x}%n!#3-~!#3-T!#P^Jefaf]!vm,Q4Z!#X]$!#H=&p!#PGT=f9f5!#PGT!#P8$4\!{L4!uF6k!uF,B!uF1ffbf^p!y:+!yx0!#M<$!yx$Z!#5G-p!#FCD!u_2!#h{%2!uZ%h!uZ&B!uZ+g!~@Cf!~@4f!~@6!~/~!~/B!~8:z!w>,!&OW92Mp+02L!w>/!vk&!~89!#>o$p+02C!va$p!~L@!~817!w>&Q!~8+6!~8C5!~845!~8?!xz$2!~8~!~8P!wO-m!wO,D!wO1hfdf`!v_,!{g0!#Ro$!wO$\fX!#G=+p!#O6N!{q$!#{f%4!{g%j!wO&D!{g+i!{gCh!{g4h!{g0!ua,!#Qy<ifefap!#Qy+4]!#V8$!#4l&p!#QbT!#fp%!#QbA1!#Qb=1!uM2!s8,MQ1D!&Fg$C!s0$!'Su+!ui'!~L~!~LW~!w@,U!~L:Qp+02P!~L0!w-%O2O2S4^!~O5!#>8$p+02Gp+02Fp!~c@!~O1;!wW&U!~O+:!~OC9!~O49!~O?!y@$6!~O~!~OP!wL$p!wL,!%]70fkfgfc!vT,!~I0!#Qu$!~I$_f[!#FP+p!#N&Ip!|++!#y@&!{z%m!wI&G!{z+l!wI%3!wI03f!&>Q-2H!u/1lfhfdp!xb+!u/0!#Jn$!u/$`!#4T-p!#P8N!u4$!#dw&!u/%!&sx%2H!u/+!&s{%4!u/,!u&$!#P>/5O3S4_!~/0!s;$!~/,5!~/+5!~/1S4`!~2~!~2[!%Y~+2!%Q192Up+02T!~20!w:%!uL%a!~25!#>2$p+02Kp+02Jp!~F@!~21?!w^&Y!~2+>!~24S4b!~52=!~54=!~5?!uN$:!~5,S4c!~8~!~8B!%if&!&fd$!z,-lf4!#931!s8,!z&$4O2Q!$nQ$!#;g$4_Q4!#hB~!#hBW!yw<}fyfup!yw,4afqfm!#=\$f]fYp!y`U!#>%%!y`BE!y`/dQ!yc$!xo~!xoDf0!xb,of7!{/20f8!xb/8!#3f'8!#3f0!s[01!'uc$!s['9!s[+9!s[/!yA~!yAb!%HJ0p+01Bf}fy!x=$p+02X!#4=/!#J5$!~#%efu!y]/p!#?{'p+02!y-$Np!yo@!#D`&!y[%!%Hd%2!%Hd'!#O<$sfI!y[/f!u0;!#6D+!u,&4e!#6,4!tnR!#6,/!tn<!#A9<A!#6&3A!#6&>@p!v{$!#6&,g!|9~!|9F!u+'3f;!{J/<!{J+<!{J1!sG'=!sG+=!sG,!{i~!{iba!{i4F!{n&!x^$p+02!%G:/!#C|%!wi%hfy!{n/p!#6d'p+02Sp+02Rp!z8@!#MP&!y|%!%<d%2!%<d'2!%<d%M!{l/i!u3;!{l,!u,&4h!{l5!tnR!{l0!tn<!{l=E!{l4E!{l?!sH$!%H|,S4j!{l~!{lF!{9$?!{9+@!{9,g036bS4k!z`m!{>pd!{>4Ip!%:'&Ap+02`p+02!%5Z/!#=z%!w>%lf|fxftf!#JU,Xp+02Wp+02Vp!y`E!#Jf&!yQ%!%5]%2!%5]'!#sG$!'e?/!u3;!{>,!u&&4l!{>5!tkR!{>0!tk<!{>=!%7J3!s8-!{>6Gp!vx$!#R?~!#R?GfyQ!zp~!zpA!zg:c!zg4Hp!%Tf&@p+02_p+02!%B1/!#E^%!zg%mf{fwfsfo!#TG+!xuLp+02N!#TX&!xz%!%B4%2!%B4'!#Qq$sfO!zg7!u36!zj'!u,&4m!zj5!tnR!zj0!tn<!zj=!%C|3!s8-!zj6!~d$D!zj~!zjBfu!zb~!zb9!zY:b!xL4Gp+01Cf~p+02^p!#E^$!zV-!#YO$!zV%nfzfvfrfnfjfffbp!xaOp+02Mf^!#p>$!xf%H!xf&b!xf+G!xf%N!zV7!u0<!zY$!u0&4n!zY5!tqR!zY0!tq<!zY=F!zY4F!zY?!~V$C!zY~!zY:fq!zQ~!zQ0!zH1!#Cr<!#F#9!#Cx~!#Cx=!#C+~!#C+$fm!wH~1!~a=`!w<4!#Ax$f|!w7$p+02!%dc/!#jd%!~a%o!#Ax-!#r}$!wNLp+02K!#e`&!wS%!%df%2!%df'!#p1$!+/j/!u0R!tq$!yF2!tqR!yF0!tq<!~a=!%fY3!s8-!~a6Cp!v~$!~a~!~a%fi!z/y!y~:_!wt4!#A7$f{p+02[p+02Z!y~0!#q_$!y~%p!#A7-f_p!x-Op+02J!#ni&!x3%E!x3&_!x3+!+Ee%K!y~7!u0H!tq&!y~0!tqR!y~0!tq<!y~=C!y~4C!y~?!}~$@!y~}fe!yvp!ym:^!wc4Cf~fzp+02Zp!#gR$!yj-!$$J$!yj%q!#@K-!$1R$!wrLp+02I!$1c&!ww%!%}`%2!%}`'2!%}`%J!yj7!u,E!tn+!yg-!tnR!yg0!tn<!yg=!&#P3!s8-!yg6!}g$?!ygufa!y_g!#?^1!#e@;p!#gJ5!#g3,!#eC~!#eC2!#dOdf]!vY^!}$:\!vM4Af|fxp!#WI'!}$0!$5{$!}$%r!#>j-f\p!v_Op+02G!#}L&!vd%B!vd&\!vd+A!vd%H!}$7!u,E!tn0!xT&!tnR!xT0!tn<!}$=@!}$4@!}$??p!v{$!}$dfY!y=U!y4:[!w,4@f{fwp!#Uk'!y40!$<+$!y4%s!#=x-!$L|$!w?Lp+02F!$,c&!wD%!&Ea%2!&Ea'2!&Ea%G!y47!u,E!tn25!tnV!y40!tn<!y4=?!y44?!y4?!}1$<!y4]fU!y+L!x{:!&Pd1~fzfvp!#T2'!xx0!$0Q$!xx%t!#=--!$U{$!w'Lp+02E!$Gk&!w0%!&Pm%2Z!w0+?!w0%F!xx7!u&B!tkf!xu0!tk<!xu=>!xu4>!xu?!|r$;!xuUfQ!xmC!#<A1!$gS,!$'$~!$'$&!$1bQ!$&zGfM!uj:!{G:!&ng1|fxftp!#Pp'!{G0!$8h$!{G%u!#;M-!$gO$!upLp+02C!$9s&!uu%>!uu&X!uu+=!uu%D!{G7!u&B!tkj!wb+!tk<!{G=<!{G4<!{G?;p!vx$!{GDfI!xK1!xB:!&lu1{fwfsp!#O4'!xB0!$>#$!xB%v!#:[-!$p%$!vPLp+02B!$A@&!vU%=!vU&W!vU+<!vU%C!xB7!u&B!tkl1!tkB!xB=;!xB4;!xB?!|<$8!xB=fE!x:$!x1:!'gm1zfvfrp!#MV'!x10!$C,$O2O2!#7|-fVp!v<Op+02A!$ZV&OOS4wp!$rr$!vD$V!vD+;!vD%B!x11!sTB!vr=:!vr4:!vr?!zl$7!vr5fAg037<S4x!vf3!$Mt1yfuf!th$!#Lj$Q4^!#7k-!%%P$!vMLp+02@!$Rp&!ym%!$M];A!uy,S4yQ4y!v#29fAO3S4z!v&0!s;&{!s;$MQ1DfAO2S4|!s6$C!s6$!$$z+S4}!vI&!tg$!$N,&S4~O2S50O2S51O2S52!']3%hQ4yO2Q4xQ4zQ52f9!s1${Q51f5!s1$|Q50f1!s1$}Q4~f0g037WQ1D!u%,!t7,p+023f9!'\~'!tL%2S53O!+#h,53O1S54!+#kP!'Rk@sQ35!'R`'!'~p5!'3H~4?!':O&!sSAr!'3::!';rV!'40$!'^O%rQ!'zfM!u_]!'_e/rQ3EO3S55Q!'_],!slA55!ux2g0395!sW7O5!'=`W!'5G9!'Jw%2!'5G&Of4Q1yf3!'{C-!sR%<Q1yQ4@!'`}%!s9$@f2!s2$2DO!'=SF]!'{N,!'5e'p!$B+%1p!#`I&8!'ad$6!'5sRg039Y!}0&8Q54O3eO9!'E?$!s$Ei2l3ST!,0H$li2m3MI!s3%mf1f0O2n200100001012!s/$00i2n1!w/%ni2o3WM!sX%o!sX=!sS'p3MU!sS%p!sS'1!sS:fqf0O!'1P$n!sR+1!sR9!#89%!tM'!sL-!+hm$!sL-3!sLH4!sLH5!sLH6!sLH7!sLH8!sLH9!sLH:!sLH;!sLH<!sLH=!sLH>!sLH?!sLH@!sL=i2q2PS!|P$q!sR$!s+%AQ1hQ4!'>?~!'>?R!'52$!'4~$!'4r'!#A6/fyfw!$9S~!$9SH!#5a,12AeO6OBi2r2Eq!w&$ri2s2BB!s2$s!+GC~!+GCkT!#DN0!&,X'Pp!&5V$!#H6%fuftO!$vd6!+0sG!#_s$~!#Y,+fy!#DV$!%r1$q!,3/$!#GN:fw!#GK/!s5-!y83vft!y8~!y8N!+GL0D!#s04!v:4!w0%!+F$$!s0$eO2!'|rJOOfi!+0k%h!vg%g!vg/ei2t3_H!'B|$ti2u3RIM!s3$u!#3?'!#:j;v3_H!s3%v!sS'!#:j:i2w2_!#;x$w!#4@6!sR'2!sR$x3CH!#>1$xi2y3CH!s@%yi2z3CKm!s3$zi2{3M2S!sz${i2|3IC!s3%|!u0C!u%1!sL@w!sL?2!sr+i2}3IC!s_%}!t#ii2~3HSH!s3$~i302LCpB0130i312L!sq$31i322CK!s2$2i332W!x&$33i342MU!s2$4i352H!tC$35i362P!sb%6i373SEP!s3$7i382MI!s2$8i392O!s{%9i3:3BUF!s3$:i3;2ST!s2$;i3<1L!s1$<i3=3buf!s3$=!uS$0i3>1!t$%>i3?1m!s1$?i3@2fc!s2$@i3A2Ft!s2$A!sZ$^!s+$_!s+$`!s+$ai3B3s1!zZ$3Bi3C3s1!u2%Ci3D2s9!s2$Di3E2s8!s2$Ei3F2s7!s2$Fi3G2s6!s2$Gi3H2s5!s2$Hi3I2s4!s2$Ii3J2s3!s2$Ji3K2s!}V$3!us$2b!s+$!t~$2d!s+$e!s+$!u`$2gi3L2s!tk%Li3M2s!tj%!|L%i!s+$j!s+$ki3N3ra'!sE$No").
Qed.

  Definition memset_postq (ra' : word) (Ft : bvmap 5 word) (fc : fcsr0) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (D C N : Z) (m : word -> option byte) : machine_state -> Prop :=
    fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
      ms' = MS (mkR ra' SPv gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               Ft (ret_pc ra') fc None m' (seg_rom asegs)
      /\ munch [(D, D + N); (q + -544 - 2224, q + -544)]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ rw_cells asegs m' D [CB (Z.to_nat N) (repeat (Z_to_bv 8 (C mod 256)) (Z.to_nat N))]
      /\ stk asegs m' lo (q + -544).
  Lemma memset_callq : forall ra' t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (D C N : Z) (junk : list byte),
    rw_cells asegs m D [CB (Z.to_nat N) junk] ->
    mem_inv asegs m ->
    (0 <= D)%Z -> (0 <= N < 2^64)%Z -> (D + N <= 2^64)%Z -> (0 <= C < 2^64)%Z ->
    stk asegs m lo (q + -544) -> munch W m0 m -> wmono asegs m0 m -> (q + -544 <= D)%Z -> (D + N <= q)%Z -> (0 < N)%Z ->
    evt asegs (memset_postq ra' Ft fc s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 D C N m)
      (MS (mkR ra' SPv gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 C) (Z_to_bv 64 N) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          Ft (Z_to_bv 64 0x56cdc) fc None m (seg_rom asegs)).
  Proof using HA0 RIP SEP_F SEP_B HAP LO GLO QHI.
    clear SFR SFL TOK HOUT HF.
    intros until junk. intros DST MI D0 N0 DN C0 ST MU WM DL DH NP.
    pose proof hsh as HSH. pose proof HA0 as (_ & IC0 & _).
    pose proof (ictx_W m0 m IC0 MU WM) as (_ & ICM & _ & M2S).
    pose proof (chkr_W m0 m D N (chkr_stack0 D N ltac:(unfold PC_DEPTH in *; lia) DH) MU) as CKm.
    pose proof (chkr_chk_ok m D N CKm) as CHK.
    pose proof CKm as (_ & _ & (RIM & _)).
    unfold PC_DEPTH, GLOBALS_TOP, region_in_mem, kLowMemEnd, kHighShadowEnd, kHighMemEnd in *.
    assert (Eq : bv_unsigned SPv = (q + -544)%Z) by (apply unsigned_lit; lia).
    zstep.
    eapply evt_mono.
    { eapply (imemset_spec RIP ra' SPv gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 C) (Z_to_bv 64 N) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 Ft fc m D C N junk lo);
        rewrite ?Eq.
      all: first [reflexivity | exact ST | exact DST | exact MI | exact ICM | exact M2S | exact CHK | exact hsh | lia]. }
    cbv beta. intros ms' PS. unfold imemset_post in PS. rewrite !Eq in PS.
    destruct PS as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MU' & WM' & MI' & ST' & DC).
    unfold memset_postq. repeat (lazymatch goal with |- ex _ => eexists end).
    split; [reflexivity|]. split; [exact MU'|]. split; [exact WM'|]. split; [exact MI'|]. split; [exact DC| exact ST'].
  Qed.

  Lemma zb_nonul : forall s, Forall (fun c => 0 < c < 256)%Z s -> ~ In (Z_to_bv 8 0) (zb s).
  Proof.
    clear. intros s HF IN. unfold zb in IN. apply in_map_iff in IN. destruct IN as (c & E & Hc).
    apply (proj1 (Forall_forall _ s) HF) in Hc.
    assert (E' : bv_unsigned (Z_to_bv 8 c) = bv_unsigned (Z_to_bv 8 0)) by (rewrite E; reflexivity).
    rewrite u8_lit in E' by lia. change (bv_unsigned (Z_to_bv 8 0)) with 0%Z in E'. lia.
  Qed.

  Definition out_postq (ra' : word) (Ft : bvmap 5 word) (fc : fcsr0) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (S : Z) (bs : list Z) (m : word -> option byte) : unit -> St -> machine_state -> Prop :=
    fun _ st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : word -> option byte),
      ms' = MS (mkR ra' SPv gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               Ft (ret_pc ra') fc None m' (seg_rom asegs)
      /\ munch [(lo, q + -544); (Fp, Fp + 232); (B, B + BS)]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ stk asegs m' lo (q + -544)
      /\ SINK m' st'
      /\ ssp_cells m' canary
      /\ bytes_at asegs m' S (zb bs).
  Lemma out_callq : forall ra' t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (st : St) (S L : Z) (bs : list Z),
    SINK m st -> bytes_at asegs m S (zb bs) -> Forall (fun c => 0 <= c < 256)%Z bs -> L = zlength bs ->
    stk asegs m lo (q + -544) -> ssp_cells m canary -> mem_inv asegs m ->
    (0 <= S)%Z -> (S < 2^64)%Z ->
    (S + zlength bs <= lo \/ q + -544 <= S)%Z -> (S + zlength bs <= Fp \/ Fp + 232 <= S)%Z -> (S + zlength bs <= B \/ B + BS <= S)%Z ->
    (zlength bs < 2^31)%Z ->
    munch W m0 m -> wmono asegs m0 m -> chkr m0 S (zlength bs) ->
    implM asegs (OUT bs) st (out_postq ra' Ft fc s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 S bs m)
      (MS (mkR ra' SPv gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 S) (Z_to_bv 64 L) FPv a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          Ft (Z_to_bv 64 0xbb600) fc None m (seg_rom asegs)).
  Proof using BS0 GLO HAP HOUT LO QHI SEP_B SEP_F TOK TQ fmt slots HA0.
    clear SFR SFL HF.
    intros until bs. intros HS SRC RNG -> ST SSP MI HS0 HS1 D1 D2 D3 LB MU0 WM0 CK0.
    pose proof hsh as HSH. pose proof HA0 as (_ & IC0 & _).
    pose proof (ictx_W m0 m IC0 MU0 WM0) as ICm.
    pose proof (chkr_W m0 m S (zlength bs) CK0 MU0) as CKm.
    pose proof (chkr_W m0 m B BS chkr_buf0 MU0) as CKB.
    unfold PC_DEPTH, GLOBALS_TOP in *.
    pose proof (bytes_at_bound _ _ _ _ SRC) as SB. rewrite zb_length in SB. unfold zlength in *.
    assert (Eq : bv_unsigned SPv = (q + -544)%Z) by (apply unsigned_lit; lia).
    assert (Es : bv_unsigned (Z_to_bv 64 S) = S) by (apply unsigned_lit; lia).
    pose proof HOUT as HO. unfold out_stmt in HO.
    specialize (HO ra' SPv gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 S) (Z_to_bv 64 (Z.of_nat (length bs))) FPv a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 Ft fc m st bs lo canary).
    rewrite !Eq, !Es in HO.
    eapply implM_mono.
    { apply HO; try assumption; try reflexivity; unfold OUT_DEPTH, zlength; try lia.
      eapply TOK; [|exact TQ]. lia. }
    cbv beta. intros [] st' ms' P. unfold out_post, SR in P. rewrite !Eq in P. exact P.
  Qed.

  Definition fp_postq (ra' : word) (Ft : bvmap 5 word) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (m : word -> option byte) : Z -> St -> machine_state -> Prop :=
    fun r st' ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Ft' : bvmap 5 word) (fc' : fcsr0) (m' : word -> option byte),
      ms' = MS (mkR ra' SPv gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               Ft' (ret_pc ra') fc' None m' (seg_rom asegs)
      /\ munch [(lo, q + -544); (Fp, Fp + 232); (B, B + BS)]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ frm0 fc' /\ Fokd Ft Ft'
      /\ stk asegs m' lo (q + -544)
      /\ SINK m' st'
      /\ ssp_cells m' canary.
  Lemma fp_callq : forall ra' t0 t1 t2 s0 s1 (a1 a2 a7 : word) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (st : St) (y w p fl t : Z),
    fpcall_stmt Fp B BS SINK TOPOK OUTFP m0 (y, w, p, fl, t) ->
    SINK m st -> y = (bv_unsigned a1 + 2^64 * bv_unsigned a2)%Z -> bv_unsigned a7 <> 5%Z ->
    (-2^31 <= w <= 1)%Z -> (-2^31 <= p < 2^20)%Z -> (0 <= fl < 2^32)%Z -> (0 <= t < 256)%Z -> Z.lor t 32 <> 97%Z ->
    stk asegs m lo (q + -544) -> ssp_cells m canary -> mem_inv asegs m -> frm0 fc ->
    munch W m0 m -> wmono asegs m0 m ->
    implM asegs (OUTFP y w p fl t) st (fp_postq ra' Ft s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m)
      (MS (mkR ra' SPv gp tp t0 t1 t2 s0 s1 FPv a1 a2 (Z_to_bv 64 w) (Z_to_bv 64 p) (Z_to_bv 64 fl) (Z_to_bv 64 t) a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          Ft (Z_to_bv 64 0xbcbf8) fc None m (seg_rom asegs)).
  Proof using GLO HAP LO QHI SEP_B SEP_F TOK TQ HA0.
    clear SFR SFL HOUT HF.
    intros until t. intros FPC HS Hy H7 Hw Hp Hfl Ht Hta ST SSP MI FRM MU0 WM0.
    pose proof hsh as HSH. pose proof HA0 as (_ & IC0 & _).
    pose proof (ictx_W m0 m IC0 MU0 WM0) as ICm.
    pose proof (chkr_W m0 m B BS chkr_buf0 MU0) as CKB.
    assert (STKm : forall p0 n0, (lo <= p0)%Z -> (p0 + n0 <= q + -544)%Z -> chkr m p0 n0)
      by (intros p0 n0 Hp1 Hp2; apply (chkr_W m0 m p0 n0); [apply chkr_stack0; lia | exact MU0]).
    assert (CKT : forall p0 n0, chkr m0 p0 n0 -> chkr m p0 n0) by (intros p0 n0 Hc; exact (chkr_W m0 m p0 n0 Hc MU0)).
    assert (ROT : forall a0' cs, ro_cells asegs m0 a0' cs -> (a0' + Z.of_nat (cells_size cs) <= SFILE_LO)%Z -> ro_cells asegs m a0' cs)
      by (intros a0' cs Hro Hlow; exact (ro_low_W m a0' cs Hro Hlow MU0)).
    unfold PC_DEPTH, GLOBALS_TOP in *.
    assert (Eq : bv_unsigned SPv = (q + -544)%Z) by (apply unsigned_lit; lia).
    cbn [fpcall_stmt] in FPC.
    specialize (FPC ra' SPv gp tp t0 t1 t2 s0 s1 FPv a1 a2 (Z_to_bv 64 w) (Z_to_bv 64 p) (Z_to_bv 64 fl) (Z_to_bv 64 t) a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 Ft fc m st lo canary).
    rewrite !Eq in FPC.
    eapply implM_mono.
    { apply FPC; try assumption; try reflexivity; unfold FMT_FP_DEPTH; try lia.
      eapply TOK; [|exact TQ]. lia. }
    cbv beta. intros r st' ms' P. unfold fpcall_post, SR in P. rewrite !Eq in P. exact P.
  Qed.

  Ltac out_call :=
    ileave; eapply implM_bind;
    [ eapply out_callq;
      [ match goal with H : SINK _ _ |- _ => exact H end
      | | |
      | match goal with H : stk _ _ _ _ |- _ => exact H end
      | unfold ssp_cells, got_ssp, ssp_guard; split;
        [ match goal with H : ro_cells _ _ 814560 _ |- _ => exact H end
        | match goal with H : ro_cells _ _ 6431832 _ |- _ => exact H end ]
      | match goal with H : mem_inv _ _ |- _ => exact H end
      | | | | | |
      | match goal with H : munch _ m0 _ |- _ => exact H end
      | match goal with H : wmono _ m0 _ |- _ => exact H end
      | chk0_tac ]
    | cbv beta ].
  Ltac out_ret m :=
    let st' := fresh "st" in intros [] st'; post_call asegs m;
    try (let MIn := fresh "MI" in match goal with H : mem_inv _ _ |- _ => rename H into MIn end);
    ienter;
    try (lazymatch goal with |- evt _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
           replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]) end).
  Ltac fix_rsegs := idtac.


  Definition S_EXIT : Prop :=
    forall (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (st : St) (r : Z)
           (pfx s2s za pl plp l10n alo ahi : word) (j128 digs pad : list byte) (apv : word),
      let _ := ctx_all in
      finv m ->
      rw_cells asegs m (q + -544) (lo_cells pfx s2s za pl plp l10n alo ahi j128) ->
      rw_cells asegs m (q + -392) [CB 24 digs] ->
      rw_cells asegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells asegs m AP [C8 apv] ->
      frm0 fc -> Fok Ft -> (0 <= r <= INT_MAX)%Z ->
      evt asegs (POST r st)
        (MS (mkR x1 SPv gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 r) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbc99c) fc None m (seg_rom asegs)).

  Definition S_SCAN : Prop :=
    forall (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (i n cnt' : Z) (Q : machine_state -> Prop),
      let _ := ctx_all in
      finv m ->
      (0 <= i)%Z -> (0 <= n)%Z -> (i + n < zlength fmt)%Z ->
      (forall j, 0 <= j < n -> znth fmt (i + j) <> 0 /\ znth fmt (i + j) <> 37)%Z ->
      (znth fmt (i + n) = 0 \/ (znth fmt (i + n) = 37 /\ i + n + 1 < zlength fmt /\ znth fmt (i + n + 1) <> 37))%Z ->
      (0 < n \/ znth fmt i = 37)%Z ->
      (0 <= cnt' <= INT_MAX)%Z -> (n <= INT_MAX - cnt')%Z ->
      (forall a1 a2 : word,
         evt asegs Q
           (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) (Z_to_bv 64 (A + i + n)) a1 a2 x13 x14 x15 x16 x17
                    (Z_to_bv 64 (2147483647 - cnt')) (Z_to_bv 64 cnt') x20 (Z_to_bv 64 (A + i + n)) (Z_to_bv 64 n) (Z_to_bv 64 (A + i)) x24 x25 (Z_to_bv 64 n) x27 x28 x29 x30 x31)
               Ft (Z_to_bv 64 0xbbce8) fc None m (seg_rom asegs))) ->
      evt asegs Q
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) (Z_to_bv 64 (znth fmt i)) x11 x12 x13 x14 x15 x16 x17
                 x18 (Z_to_bv 64 cnt') x20 x21 x22 (Z_to_bv 64 (A + i)) x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbbc8c) fc None m (seg_rom asegs)).

  Definition S_FLAGS : Prop :=
    forall (x1 x6 x7 x10 x11 x12 x15 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (Q : machine_state -> Prop)
           (p k fl b : Z) (w3 : word) (FL : Z) (s1 : list Z),
      let _ := ctx_all in
      finv m -> (0 <= p)%Z -> (1 <= k)%Z -> (p + k <= zlength fmt)%Z ->
      bv_unsigned w3 = b -> (0 <= fl < 131072)%Z -> (0 <= b < 131072)%Z ->
      parse_flags (sfx (p + k)) (Z.lor fl b) = (FL, s1) -> s1 <> [] ->
      (forall (k' c' : Z) (a3 a4 a5 : word),
         (p + k <= k' < zlength fmt)%Z -> s1 = sfx k' -> c' = znth fmt k' -> flag_bit c' = None -> (0 <= FL < 131072)%Z ->
         evt asegs Q
           (MS (mkR x1 SPv gp tp (Z_to_bv 64 75913) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 (Z_to_bv 64 c') (Z_to_bv 64 (A + k')) a3 a4 a5 (Z_to_bv 64 1) (Z_to_bv 64 32)
                    x18 x19 x20 x21 x22 x23 (Z_to_bv 64 FL) x25 x26 x27 x28 x29 x30 x31)
               Ft (Z_to_bv 64 0xbbda0) fc None m (seg_rom asegs))) ->
      evt asegs Q
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 75913) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 x11 x12 w3 (Z_to_bv 64 (A + p + k)) x15 (Z_to_bv 64 1) (Z_to_bv 64 32)
                 x18 x19 x20 x21 x22 x23 (Z_to_bv 64 fl) x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbbd7c) fc None m (seg_rom asegs)).

  Definition S_WLOOP : Prop :=
    forall (x1 x5 x6 x7 x10 x12 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (Q : machine_state -> Prop)
           (pos acc w : Z) (s2 : list Z) (pfx s2s za pl plp alo ahi : word) (j128 : list byte),
      let _ := ctx_all in
      finv m -> rw_cells asegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      (0 <= pos < zlength fmt)%Z -> (0 <= acc)%Z ->
      is_digit (znth fmt pos) = true -> getint (sfx pos) acc = Some (w, s2) -> s2 <> [] ->
      (forall (k2 : Z) (t0 t1 a1 a3 a4 a5 a6 a7 : word),
         (pos < k2 < zlength fmt)%Z -> s2 = sfx k2 -> is_digit (znth fmt k2) = false -> (0 <= w <= INT_MAX)%Z ->
         evt asegs Q
           (MS (mkR x1 SPv gp tp t0 t1 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 a1 (Z_to_bv 64 (A + k2)) a3 a4 a5 a6 a7
                    x18 x19 x20 x21 (Z_to_bv 64 w) x23 x24 x25 x26 x27 x28 x29 x30 x31)
               Ft (Z_to_bv 64 0xbbed0) fc None m (seg_rom asegs))) ->
      evt asegs Q
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 (Z_to_bv 64 (znth fmt pos + -48)) x12 (Z_to_bv 64 (A + pos)) x14 x15 x16 x17
                 x18 x19 x20 x21 (Z_to_bv 64 acc) x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbbe34) fc None m (seg_rom asegs)).

  Definition S_WIDTH : Prop :=
    forall (x1 x5 x6 x7 x10 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (Q : machine_state -> Prop)
           (k1 w : Z) (s2 : list Z) (pfx s2s za pl plp alo ahi : word) (j128 : list byte),
      let _ := ctx_all in
      finv m -> rw_cells asegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      (0 <= k1 < zlength fmt)%Z ->
      getint (sfx k1) 0 = Some (w, s2) -> s2 <> [] ->
      (forall (k2 : Z) (t0 t1 a1 a3 a4 a5 a6 a7 : word),
         (k1 <= k2 < zlength fmt)%Z -> s2 = sfx k2 -> is_digit (znth fmt k2) = false -> (0 <= w <= INT_MAX)%Z ->
         evt asegs Q
           (MS (mkR x1 SPv gp tp t0 t1 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 a1 (Z_to_bv 64 (A + k2)) a3 a4 a5 a6 a7
                    x18 x19 x20 x21 (Z_to_bv 64 w) x23 x24 x25 x26 x27 x28 x29 x30 x31)
               Ft (Z_to_bv 64 0xbbed0) fc None m (seg_rom asegs))) ->
      evt asegs Q
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 (Z_to_bv 64 (znth fmt k1)) (Z_to_bv 64 (A + k1)) x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbbde8) fc None m (seg_rom asegs)).

  Definition S_PLOOP : Prop :=
    forall (x1 x6 x7 x10 x13 x14 x15 x18 x19 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (Q : machine_state -> Prop)
           (pos acc p : Z) (s3 : list Z) (pfx s2s za pl plp alo ahi : word) (j128 : list byte),
      let _ := ctx_all in
      finv m -> rw_cells asegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      (0 <= pos < zlength fmt)%Z -> (0 <= acc)%Z ->
      is_digit (znth fmt pos) = true -> getint (sfx pos) acc = Some (p, s3) -> s3 <> [] ->
      (forall (k3 : Z) (a1 a3 a4 : word),
         (pos < k3 < zlength fmt)%Z -> s3 = sfx k3 -> is_digit (znth fmt k3) = false -> (0 <= p <= INT_MAX)%Z ->
         evt asegs Q
           (MS (mkR x1 SPv gp tp (Z_to_bv 64 1) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 a1 (Z_to_bv 64 (A + k3)) a3 a4 (Z_to_bv 64 (-58)) (Z_to_bv 64 58) (Z_to_bv 64 8)
                    x18 x19 x20 x21 x22 x23 x24 (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
               Ft (Z_to_bv 64 0xbc008) fc None m (seg_rom asegs))) ->
      evt asegs Q
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 1) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 (Z_to_bv 64 (znth fmt pos + -48)) (Z_to_bv 64 (A + pos)) x13 x14 x15 (Z_to_bv 64 10) (Z_to_bv 64 8)
                 x18 x19 x20 x21 x22 x23 x24 (Z_to_bv 64 acc) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbbf94) fc None m (seg_rom asegs)).

  Definition S_PREC : Prop :=
    forall (x1 x5 x6 x7 x10 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (Q : machine_state -> Prop)
           (k2 k3 p : Z) (xp : bool) (pfx s2s za pl plp alo ahi : word) (j128 : list byte),
      let _ := ctx_all in
      finv m -> rw_cells asegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      (0 <= k2 < zlength fmt)%Z ->
      ( (znth fmt k2 <> 46 /\ p = -1 /\ xp = false /\ k3 = k2)
        \/ (znth fmt k2 = 46 /\ xp = true /\ k2 + 1 < zlength fmt /\ znth fmt (k2 + 1) <> 42
            /\ getint (sfx (k2 + 1)) 0 = Some (p, sfx k3) /\ k2 + 1 <= k3 < zlength fmt) )%Z ->
      (forall (a1 a3 a4 : word),
         (-1 <= p <= INT_MAX)%Z ->
         evt asegs Q
           (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 a1 (Z_to_bv 64 (A + k3)) a3 a4 (Z_to_bv 64 (-58)) (Z_to_bv 64 58) (Z_to_bv 64 8)
                    x18 x19 x20 x21 x22 x23 x24 (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
               Ft (Z_to_bv 64 0xbc008) fc None m (seg_rom asegs))) ->
      evt asegs Q
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 x11 (Z_to_bv 64 (A + k2)) x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbbed0) fc None m (seg_rom asegs)).

  Definition S_STATE : Prop :=
    forall (x1 x5 x6 x7 x11 x13 x14 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (Q : machine_state -> Prop)
           (k3 ty ps : Z) (n : nat),
      let _ := ctx_all in
      finv m -> (0 <= k3 < zlength fmt)%Z -> conv_state (sfx k3) = Some (ty, ps, n) ->
      (forall (a2 a3 : word),
         evt asegs Q
           (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) (Z_to_bv 64 (-1)) (Z_to_bv 64 ty) a2 a3 x14 (Z_to_bv 64 (-58)) (Z_to_bv 64 58) (Z_to_bv 64 8)
                    x18 x19 x20 (Z_to_bv 64 (A + k3 + Z.of_nat n)) x22 x23 x24 x25 x26 (Z_to_bv 64 ps) x28 x29 x30 x31)
               Ft (Z_to_bv 64 0xbc088) fc None m (seg_rom asegs))) ->
      evt asegs Q
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) (Z_to_bv 64 (-1)) x11 (Z_to_bv 64 (A + k3)) x13 x14 (Z_to_bv 64 (-58)) (Z_to_bv 64 58) (Z_to_bv 64 8)
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbc008) fc None m (seg_rom asegs)).

  Definition S_DIR : Prop :=
    forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (Q : machine_state -> Prop)
           (i : Z) (d : dir) (rest : list Z) (pfx s2s za pl plp alo ahi : word) (j128 : list byte),
      let _ := ctx_all in
      finv m -> rw_cells asegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      (0 <= i)%Z -> (i + 1 <= zlength fmt)%Z ->
      parse_dir (sfx (i + 1)) = Some (d, rest) ->
      (forall (k4 : Z) (a2 a3 a4 t1 : word),
         (i + 1 < k4 <= zlength fmt)%Z -> rest = sfx k4 -> znth fmt (k4 - 1) = d_t d ->
         (0 <= d_fl d < 131072)%Z -> (0 <= d_w d <= INT_MAX)%Z -> (-1 <= d_p d <= INT_MAX)%Z ->
         evt asegs Q
           (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z (d_xp d))) t1 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                    (Z_to_bv 64 (-1)) (Z_to_bv 64 (d_ty d)) a2 a3 a4 (Z_to_bv 64 (-58)) (Z_to_bv 64 58) (Z_to_bv 64 8)
                    x18 x19 x20 (Z_to_bv 64 (A + k4)) (Z_to_bv 64 (d_w d)) x23 (Z_to_bv 64 (d_fl d)) (Z_to_bv 64 (d_p d)) x26 (Z_to_bv 64 (dir_ps d)) x28 x29 x30 x31)
               Ft (Z_to_bv 64 0xbc088) fc None m (seg_rom asegs))) ->
      evt asegs Q
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 x11 x12 x13 x14 x15 x16 x17
                 x18 x19 x20 (Z_to_bv 64 (A + i)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbbd0c) fc None m (seg_rom asegs)).


  Definition S_END : Prop :=
    forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (st : St) (r : Z)
           (pfx s2s za pl plp l10n alo ahi : word) (j128 digs pad : list byte) (apv : word),
      let _ := ctx_all in
      finv m ->
      rw_cells asegs m (q + -544) (lo_cells pfx s2s za pl plp l10n alo ahi j128) ->
      rw_cells asegs m (q + -392) [CB 24 digs] ->
      rw_cells asegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells asegs m AP [C8 apv] ->
      frm0 fc -> Fok Ft -> (0 <= r <= INT_MAX)%Z ->
      evt asegs (POST r st)
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 r) FPv x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbc844) fc None m (seg_rom asegs)).

  Definition S_HEAD (fuel : nat) : Prop :=
    forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (st : St) (i cnt l k : Z) (args : list parg)
           (pfx s2s za pl plp alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells asegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      rw_cells asegs m (q + -392) [CB 24 digs] ->
      rw_cells asegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells asegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS SINK TOPOK OUTFP m0) (fp_calls fuel (sfx i) args) ->
      frm0 fc -> Fok Ft ->
      (0 <= i)%Z -> (0 <= cnt)%Z -> (0 <= l)%Z -> (cnt + l <= INT_MAX)%Z ->
      implM asegs (printf_loop OUT OUTFP fuel (sfx i) args (cnt + l)) st POST
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 x11 x12 x13 x14 x15 x16 x17
                 x18 (Z_to_bv 64 cnt) FPv (Z_to_bv 64 (A + i)) x22 x23 x24 x25 (Z_to_bv 64 l) x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbbc70) fc None m (seg_rom asegs)).

  Definition S_CONV : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x6 x7 x12 x13 x14 x23 x26 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (st : St) (i4 k c : Z) (d : dir) (a : parg) (args : list parg)
           (pfx s2s za pl plp alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells asegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      rw_cells asegs m (q + -392) [CB 24 digs] ->
      rw_cells asegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells asegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS m0 lo q AP (skipn (Z.to_nat k) slots) (a :: args) ->
      match a with PA_g dd =>
        fpcall_stmt Fp B BS SINK TOPOK OUTFP m0
          (f128_of_d dd, d_w d, d_p d, (if Z.land (d_fl d) LEFT_ADJ =? 0 then d_fl d else Z.land (d_fl d) (Z.lnot ZERO_PAD))%Z, d_t d)
      | _ => True end ->
      Forall (fpcall_stmt Fp B BS SINK TOPOK OUTFP m0) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (1 <= i4 <= zlength fmt)%Z -> znth fmt (i4 - 1) = d_t d -> dir_tyok d ->
      (0 <= d_fl d < 131072)%Z -> (0 <= d_w d <= INT_MAX)%Z -> (-1 <= d_p d <= INT_MAX)%Z ->
      ((d_xp d = false /\ d_p d = -1) \/ (d_xp d = true /\ 0 <= d_p d <= INT_MAX))%Z ->
      (0 <= c <= INT_MAX)%Z ->
      implM asegs (cnt' <- conv OUT OUTFP c d a ;; printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z (d_xp d))) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 (Z_to_bv 64 (-1)) (Z_to_bv 64 (d_ty d)) x12 x13 x14 (Z_to_bv 64 (-58)) (Z_to_bv 64 58) (Z_to_bv 64 8)
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 (d_w d)) x23 (Z_to_bv 64 (d_fl d)) (Z_to_bv 64 (d_p d)) x26 (Z_to_bv 64 (dir_ps d)) x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbc088) fc None m (seg_rom asegs)).

  Definition body_loc (BA n : Z) : Prop :=
    ((q + -392 <= BA /\ BA + n <= q + -368)
     \/ ((BA + n <= lo \/ q <= BA) /\ (BA + n <= Fp \/ Fp + 232 <= BA) /\ (BA + n <= B \/ B + BS <= BA)))%Z.

  Definition S_TAIL : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x5 x6 x7 x10 x12 x13 x14 x15 x16 x17 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p : Z) (prefix body : list Z) (BA PFXA : Z)
           (s2s za plp alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells asegs m (q + -544) (lo_cells (Z_to_bv 64 PFXA) s2s za (Z_to_bv 64 (zlength prefix)) plp (Z_to_bv 64 0) alo ahi j128) ->
      rw_cells asegs m (q + -392) [CB 24 digs] ->
      rw_cells asegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells asegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS SINK TOPOK OUTFP m0) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      bytes_at asegs m BA (zb body) -> Forall (fun c => 0 <= c < 256)%Z body -> body_loc BA (zlength body) -> (BA + zlength body < 2^64)%Z -> (zlength body <= INT_MAX)%Z ->
      (forall m', mem_inv asegs m' -> bytes_at asegs m' PFXA (zb prefix)) -> Forall (fun c => 0 <= c < 256)%Z prefix ->
      (68460 <= PFXA)%Z -> (PFXA + zlength prefix <= 68470)%Z -> (zlength prefix <= 2)%Z ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (-1 <= p <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      chkr m0 BA (zlength body) ->
      implM asegs (cnt' <- conv_tail OUT c fl w p prefix body ;; printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 (Z_to_bv 64 (BA + zlength body)) x12 x13 x14 x15 x16 x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) (Z_to_bv 64 BA) (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbc50c) fc None m (seg_rom asegs)).

  Definition tregs (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s8 s9 t3 t4 t5 t6 : word) (i4 c w BA wq pq : Z) : bvmap 5 word :=
    mkR xra SPv gp tp t0 t1 t2 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) a0 a1 a2 a3 a4 a5 a6 a7
        s2 (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) (Z_to_bv 64 BA) s8 s9 (Z_to_bv 64 wq) (Z_to_bv 64 pq) t3 t4 t5 t6.
  Ltac mseq ::= cbv delta [mkR tregs]; repeat first [ reflexivity | zl | progress f_equal ].
  Definition tinv (m : word -> option byte) (st : St) (k i4 : Z) (args : list parg) (fuel : nat)
      (PFXA fl n pl pq BA : Z) (prefix body : list Z) (alo ahi : word) (j128 digs pad : list byte) : Prop :=
    finv m
    /\ rw_cells asegs m (q + -544) (lo_cells (Z_to_bv 64 PFXA) (Z_to_bv 64 (Z.land fl 73728)) (Z_to_bv 64 n) (Z_to_bv 64 pl) (Z_to_bv 64 (pl + pq)) (Z_to_bv 64 0) alo ahi j128)
    /\ rw_cells asegs m (q + -392) [CB 24 digs]
    /\ rw_cells asegs m (q + -368) [CB 256 pad]
    /\ SINK m st /\ rw_cells asegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] /\ (0 <= k)%Z
    /\ args_ok Fp B BS m0 lo q AP (skipn (Z.to_nat k) slots) args
    /\ Forall (fpcall_stmt Fp B BS SINK TOPOK OUTFP m0) (fp_calls fuel (sfx i4) args)
    /\ bytes_at asegs m BA (zb body) /\ Forall (fun c => 0 <= c < 256)%Z body /\ body_loc BA n /\ (BA + n < 2^64)%Z /\ n = zlength body
    /\ (forall m', mem_inv asegs m' -> bytes_at asegs m' PFXA (zb prefix)) /\ Forall (fun c => 0 <= c < 256)%Z prefix
    /\ (68460 <= PFXA)%Z /\ (PFXA + pl <= 68470)%Z /\ pl = zlength prefix /\ (pl <= 2)%Z
    /\ (0 <= i4 <= zlength fmt)%Z /\ (0 <= fl < 131072)%Z /\ (0 <= n <= INT_MAX)%Z /\ (n <= pq)%Z /\ (pl + pq <= INT_MAX)%Z
    /\ chkr m0 BA n.

  Ltac dest_tinv H body prefix :=
    let FI := fresh "FI" in
    destruct H as (FI & LOW & DIG & PAD & HS & APC & Hk & AOK & FPC & BODY & BRNG & BLOC & BHI & Hn & HPFX & PRNG & PF0 & PF1 & Hpl & PL2 & Hi4 & Hfl & HnI & Hnp & Hplp & BCHK);
    pose proof FI as FI'; dest_finv FI; unfold lo_cells, ssp_guard in LOW; unfold body_loc in BLOC; unfold INT_MAX in *;
    pose proof (zb_length body) as LB; pose proof (zb_length prefix) as LP;
    let BB := fresh "BB" in pose proof (bytes_at_bound _ _ _ _ BODY) as BB; rewrite LB in BB.
  Ltac mk_tinv :=
    lazymatch goal with |- tinv ?m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      unfold tinv, body_loc;
      split; [mk_finv|];
      split; [unfold lo_cells, ssp_guard; first [hyp | hyp_cells] |];
      split; [match goal with H : rw_cells _ m (q + -392)%Z _ |- _ => exact H end |];
      split; [match goal with H : rw_cells _ m (q + -368)%Z _ |- _ => exact H end |];
      split; [match goal with H : SINK m _ |- _ => exact H end |];
      split; [match goal with H : rw_cells _ m AP _ |- _ => exact H end |];
      split; [lia|];
      split; [assumption|];
      split; [assumption|];
      split; [match goal with H : bytes_at _ m _ (zb _) |- _ => exact H end |];
      repeat (split; [first [assumption | reflexivity | lia | zl | unfold INT_MAX in *; zl] |]); first [assumption | reflexivity | lia | zl | unfold INT_MAX in *; zl]
    end.

  Definition S_T6 : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 s9 t3 t4 t5 t6 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (st : St) (k i4 c w wq pq : Z) (args : list parg)
           (PFXA fl n pl BA : Z) (prefix body : list Z) (alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      tinv m st k i4 args fuel PFXA fl n pl pq BA prefix body alo ahi j128 digs pad ->
      frm0 fc -> Fok Ft -> (0 <= c)%Z -> (0 <= w <= wq)%Z -> wq = Z.max w (pl + pq) -> (c + wq <= INT_MAX)%Z ->
      implM asegs (mpad OUT 32 wq (pl + pq) (Z.lxor fl LEFT_ADJ) ;;; printf_loop OUT OUTFP fuel (sfx i4) args (c + wq)) st POST
        (MS (tregs xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (Z.land fl 73728)) s8 s9 t3 t4 t5 t6 i4 c w BA wq pq)
            Ft (Z_to_bv 64 0xbc728) fc None m (seg_rom asegs)).

  Definition S_T5 : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 s9 t3 t4 t5 t6 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (st : St) (k i4 c w wq pq : Z) (args : list parg)
           (PFXA fl n pl BA : Z) (prefix body : list Z) (alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      tinv m st k i4 args fuel PFXA fl n pl pq BA prefix body alo ahi j128 digs pad ->
      frm0 fc -> Fok Ft -> (0 <= c)%Z -> (0 <= w <= wq)%Z -> wq = Z.max w (pl + pq) -> (c + wq <= INT_MAX)%Z ->
      implM asegs (OUT body ;;; mpad OUT 32 wq (pl + pq) (Z.lxor fl LEFT_ADJ) ;;; printf_loop OUT OUTFP fuel (sfx i4) args (c + wq)) st POST
        (MS (tregs xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (Z.land fl 73728)) s8 s9 t3 t4 t5 t6 i4 c w BA wq pq)
            Ft (Z_to_bv 64 0xbc70c) fc None m (seg_rom asegs)).

  Definition S_T4 : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 t3 t4 t5 t6 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (st : St) (k i4 c w wq pq : Z) (args : list parg)
           (PFXA fl n pl BA : Z) (prefix body : list Z) (alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      tinv m st k i4 args fuel PFXA fl n pl pq BA prefix body alo ahi j128 digs pad ->
      frm0 fc -> Fok Ft -> (0 <= c)%Z -> (0 <= w <= wq)%Z -> wq = Z.max w (pl + pq) -> (c + wq <= INT_MAX)%Z ->
      implM asegs (mpad OUT 48 pq n 0 ;;; OUT body ;;; mpad OUT 32 wq (pl + pq) (Z.lxor fl LEFT_ADJ) ;;; printf_loop OUT OUTFP fuel (sfx i4) args (c + wq)) st POST
        (MS (tregs xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (Z.land fl 73728)) s8 (Z_to_bv 64 pq) t3 t4 t5 t6 i4 c w BA wq pq)
            Ft (Z_to_bv 64 0xbc688) fc None m (seg_rom asegs)).

  Definition S_T3 : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 t3 t4 t5 t6 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (st : St) (k i4 c w wq pq : Z) (args : list parg)
           (PFXA fl n pl BA : Z) (prefix body : list Z) (alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      tinv m st k i4 args fuel PFXA fl n pl pq BA prefix body alo ahi j128 digs pad ->
      frm0 fc -> Fok Ft -> (0 <= c)%Z -> (0 <= w <= wq)%Z -> wq = Z.max w (pl + pq) -> (c + wq <= INT_MAX)%Z ->
      implM asegs (mpad OUT 48 wq (pl + pq) (Z.lxor fl ZERO_PAD) ;;; mpad OUT 48 pq n 0 ;;; OUT body ;;; mpad OUT 32 wq (pl + pq) (Z.lxor fl LEFT_ADJ) ;;; printf_loop OUT OUTFP fuel (sfx i4) args (c + wq)) st POST
        (MS (tregs xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (Z.land fl 73728)) s8 (Z_to_bv 64 pq) t3 t4 t5 t6 i4 c w BA wq pq)
            Ft (Z_to_bv 64 0xbc600) fc None m (seg_rom asegs)).

  Definition S_T2 : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 t3 t4 t5 t6 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (st : St) (k i4 c w wq pq : Z) (args : list parg)
           (PFXA fl n pl BA : Z) (prefix body : list Z) (alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      tinv m st k i4 args fuel PFXA fl n pl pq BA prefix body alo ahi j128 digs pad ->
      frm0 fc -> Fok Ft -> (0 <= c)%Z -> (0 <= w <= wq)%Z -> wq = Z.max w (pl + pq) -> (c + wq <= INT_MAX)%Z ->
      implM asegs (OUT prefix ;;; mpad OUT 48 wq (pl + pq) (Z.lxor fl ZERO_PAD) ;;; mpad OUT 48 pq n 0 ;;; OUT body ;;; mpad OUT 32 wq (pl + pq) (Z.lxor fl LEFT_ADJ) ;;; printf_loop OUT OUTFP fuel (sfx i4) args (c + wq)) st POST
        (MS (tregs xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (Z.land fl 73728)) s8 (Z_to_bv 64 pq) t3 t4 t5 t6 i4 c w BA wq pq)
            Ft (Z_to_bv 64 0xbc5e4) fc None m (seg_rom asegs)).

  Definition S_T1 : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 t3 t4 t5 t6 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (st : St) (k i4 c w wq pq : Z) (args : list parg)
           (PFXA fl n pl BA : Z) (prefix body : list Z) (alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      tinv m st k i4 args fuel PFXA fl n pl pq BA prefix body alo ahi j128 digs pad ->
      frm0 fc -> Fok Ft -> (0 <= c)%Z -> (0 <= w <= wq)%Z -> wq = Z.max w (pl + pq) -> (c + wq <= INT_MAX)%Z ->
      Z.land fl 73728 = 0%Z ->
      implM asegs (mpad OUT 32 wq (pl + pq) fl ;;; OUT prefix ;;; mpad OUT 48 wq (pl + pq) (Z.lxor fl ZERO_PAD) ;;; mpad OUT 48 pq n 0 ;;; OUT body ;;; mpad OUT 32 wq (pl + pq) (Z.lxor fl LEFT_ADJ) ;;; printf_loop OUT OUTFP fuel (sfx i4) args (c + wq)) st POST
        (MS (tregs xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 0) s8 (Z_to_bv 64 pq) t3 t4 t5 t6 i4 c w BA wq pq)
            Ft (Z_to_bv 64 0xbc564) fc None m (seg_rom asegs)).

  Definition S_INTC2 : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p argi : Z) (prefix body : list Z) (BA PFXA : Z)
           (s2s za plp ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells asegs m (q + -544) (lo_cells (Z_to_bv 64 PFXA) s2s za (Z_to_bv 64 (zlength prefix)) plp (Z_to_bv 64 0) (Z_to_bv 64 argi) ahi j128) ->
      rw_cells asegs m (q + -392) [CB 24 digs] ->
      rw_cells asegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells asegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS SINK TOPOK OUTFP m0) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      bytes_at asegs m BA (zb body) -> Forall (fun c => 0 <= c < 256)%Z body -> (BA + zlength body = q + -368)%Z -> (zlength body <= 24)%Z ->
      (forall m', mem_inv asegs m' -> bytes_at asegs m' PFXA (zb prefix)) -> Forall (fun c => 0 <= c < 256)%Z prefix ->
      (68460 <= PFXA)%Z -> (PFXA + zlength prefix <= 68470)%Z -> (zlength prefix <= 2)%Z ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (-1 <= p <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      (0 <= argi < 2^64)%Z ->
      implM asegs (cnt' <- (if ((argi =? 0) && (p =? 0))%Z then conv_tail OUT c fl w p prefix []
                            else conv_tail OUT c fl w (Z.max p (zlength body + (if (argi =? 0)%Z then 1 else 0))) prefix body) ;;
                   printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 x11 x12 x13 x14 x15 x16 x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) (Z_to_bv 64 BA) (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbc4d4) fc None m (seg_rom asegs)).

  Definition S_INTC : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p : Z) (xp : bool) (argi : Z) (prefix body : list Z) (BA PFXA : Z)
           (s2s za plp ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells asegs m (q + -544) (lo_cells (Z_to_bv 64 PFXA) s2s za (Z_to_bv 64 (zlength prefix)) plp (Z_to_bv 64 0) (Z_to_bv 64 argi) ahi j128) ->
      rw_cells asegs m (q + -392) [CB 24 digs] ->
      rw_cells asegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells asegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS SINK TOPOK OUTFP m0) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      bytes_at asegs m BA (zb body) -> Forall (fun c => 0 <= c < 256)%Z body -> (BA + zlength body = q + -368)%Z -> (zlength body <= 24)%Z ->
      (forall m', mem_inv asegs m' -> bytes_at asegs m' PFXA (zb prefix)) -> Forall (fun c => 0 <= c < 256)%Z prefix ->
      (68460 <= PFXA)%Z -> (PFXA + zlength prefix <= 68470)%Z -> (zlength prefix <= 2)%Z ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      (0 <= argi < 2^64)%Z ->
      implM asegs (cnt' <- conv_int OUT c fl w p xp argi prefix body ;; printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 x11 x12 x13 x14 x15 x16 x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) (Z_to_bv 64 BA) (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbc4bc) fc None m (seg_rom asegs)).

  Definition dloop_post (x1 x5 x6 x7 x8 x9 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (Ft : bvmap 5 word) (fc : fcsr0) (x j : Z) (ds : list byte) (m : word -> option byte) : machine_state -> Prop :=
    fun ms' => exists (a2 a3 : word) (xq : Z) (W : list Z) (m' : word -> option byte),
      ms' = MS (mkR x1 SPv gp tp x5 x6 x7 x8 x9 (Z_to_bv 64 xq) (Z_to_bv 64 (q + -392 + (j - zlength W))) a2 a3
                    (Z_to_bv 64 10) (Z_to_bv 64 18446744072850558157) (Z_to_bv 64 99) x17
                    x18 x19 x20 x21 x22 (Z_to_bv 64 (q + -392 + (j - zlength W))) x24 x25 x26 x27 x28 x29 x30 x31)
               Ft (Z_to_bv 64 0xbc4a4) fc None m' (seg_rom asegs)
      /\ munch [(q + -392, q + -368)]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ rw_cells asegs m' (q + -392) [CB 24 (firstn (Z.to_nat (j - zlength W)) ds ++ zb W ++ skipn (Z.to_nat j) ds)]
      /\ (1 <= xq <= 9)%Z /\ dec_digits x = (48 + xq)%Z :: W /\ (zlength W + 1 <= j)%Z.
  Definition S_DLOOP : Prop :=
    forall (x1 x5 x6 x7 x8 x9 x11 x12 x13 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (x j : Z) (ds : list byte),
      let _ := ctx_all in
      mem_inv asegs m -> rw_cells asegs m (q + -392) [CB 24 ds] ->
      (10 <= x < 2^64)%Z -> (zlength (dec_digits x) <= j <= 24)%Z -> x11 = Z_to_bv 64 (q + -392 + j) ->
      evt asegs (dloop_post x1 x5 x6 x7 x8 x9 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 Ft fc x j ds m)
        (MS (mkR x1 SPv gp tp x5 x6 x7 x8 x9 (Z_to_bv 64 x) x11 x12 x13
                 (Z_to_bv 64 10) (Z_to_bv 64 18446744072850558157) (Z_to_bv 64 99) x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbc46c) fc None m (seg_rom asegs)).

  Definition S_FMTU2 : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x6 x7 x11 x12 x13 x14 x15 x16 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p : Z) (xp : bool) (x d jj : Z) (W prefix : list Z) (PFXA : Z)
           (pfx s2s za plp ahi : word) (j128 pre pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells asegs m (q + -544) (lo_cells pfx s2s za (Z_to_bv 64 (zlength prefix)) plp (Z_to_bv 64 0) (Z_to_bv 64 x) ahi j128) ->
      rw_cells asegs m (q + -392) [CB 24 (pre ++ zb W)] -> zlength pre = jj -> (1 <= jj)%Z ->
      ((d = 0 /\ W = [] /\ dec_digits x = []) \/ (1 <= d <= 9 /\ dec_digits x = (48 + d) :: W))%Z ->
      rw_cells asegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells asegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS SINK TOPOK OUTFP m0) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (forall m', mem_inv asegs m' -> bytes_at asegs m' PFXA (zb prefix)) -> Forall (fun c => 0 <= c < 256)%Z prefix ->
      (68460 <= PFXA)%Z -> (PFXA + zlength prefix <= 68470)%Z -> (zlength prefix <= 2)%Z ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      (0 <= x < 2^64)%Z ->
      implM asegs (cnt' <- conv_int OUT c fl w p xp x prefix (dec_digits x) ;; printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 (Z_to_bv 64 d) x11 x12 x13 x14 x15 x16 (Z_to_bv 64 PFXA)
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) (Z_to_bv 64 (q + -392 + jj)) (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbc4a4) fc None m (seg_rom asegs)).

  Definition S_FMTU : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x6 x7 x11 x12 x13 x15 x16 x23 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p : Z) (xp : bool) (x : Z) (prefix : list Z) (PFXA : Z)
           (pfx s2s za plp ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells asegs m (q + -544) (lo_cells pfx s2s za (Z_to_bv 64 (zlength prefix)) plp (Z_to_bv 64 0) (Z_to_bv 64 x) ahi j128) ->
      rw_cells asegs m (q + -392) [CB 24 digs] ->
      rw_cells asegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells asegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS SINK TOPOK OUTFP m0) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (forall m', mem_inv asegs m' -> bytes_at asegs m' PFXA (zb prefix)) -> Forall (fun c => 0 <= c < 256)%Z prefix ->
      (68460 <= PFXA)%Z -> (PFXA + zlength prefix <= 68470)%Z -> (zlength prefix <= 2)%Z ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      (0 <= x < 2^64)%Z ->
      implM asegs (cnt' <- conv_int OUT c fl w p xp x prefix (dec_digits x) ;; printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 (Z_to_bv 64 x) x11 x12 x13 (Z_to_bv 64 10) x15 x16 (Z_to_bv 64 PFXA)
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) x23 (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbc45c) fc None m (seg_rom asegs)).

  Definition S_CV_D : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x23 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p : Z) (xp : bool) (i : Z)
           (pfx s2s za pl plp ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells asegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) (Z_to_bv 64 (i mod 2^64)) ahi j128) ->
      rw_cells asegs m (q + -392) [CB 24 digs] ->
      rw_cells asegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells asegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS SINK TOPOK OUTFP m0) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      (-2^63 <= i < 2^63)%Z ->
      implM asegs (cnt' <- (let '(argi, prefix) :=
                               (if INTMAX_MAX <? i mod 2^64 then ((- (i mod 2^64)) mod 2^64, [45])
                                else if negb (Z.land fl MARK_POS =? 0) then (i mod 2^64, [43])
                                else if negb (Z.land fl PAD_POS =? 0) then (i mod 2^64, [32])
                                else (i mod 2^64, []))%Z in
                            conv_int OUT c fl w p xp argi prefix (dec_digits argi)) ;;
                   printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 x11 x12 x13 x14 x15 x16 x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) x23 (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbc158) fc None m (seg_rom asegs)).

  Definition S_CV_U : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x23 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p : Z) (xp : bool) (u : Z)
           (pfx s2s za pl plp ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells asegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) (Z_to_bv 64 u) ahi j128) ->
      rw_cells asegs m (q + -392) [CB 24 digs] ->
      rw_cells asegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells asegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS SINK TOPOK OUTFP m0) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      (0 <= u < 2^64)%Z ->
      implM asegs (cnt' <- conv_int OUT c fl w p xp u [] (dec_digits u) ;; printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 x11 x12 x13 x14 x15 x16 x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) x23 (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbc290) fc None m (seg_rom asegs)).

  Definition xloop_post (x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (Ft : bvmap 5 word) (fc : fcsr0) (l x j : Z) (ds : list byte) (m : word -> option byte) : machine_state -> Prop :=
    fun ms' => exists (a2 a3 : word) (m' : word -> option byte),
      let H := hex_digits l x in
      ms' = MS (mkR x1 SPv gp tp x5 x6 x7 x8 x9 (Z_to_bv 64 0) (Z_to_bv 64 l) a2 a3 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 (Z_to_bv 64 (q + -392 + (j - zlength H))) x24 x25 x26 x27 x28 x29 x30 x31)
               Ft (Z_to_bv 64 0xbc348) fc None m' (seg_rom asegs)
      /\ munch [(q + -392, q + -368)]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ rw_cells asegs m' (q + -392) [CB 24 (firstn (Z.to_nat (j - zlength H)) ds ++ zb H ++ skipn (Z.to_nat j) ds)]
      /\ (zlength H <= j)%Z.
  Definition S_XLOOP : Prop :=
    forall (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (l x j : Z) (ds : list byte),
      let _ := ctx_all in
      mem_inv asegs m -> rw_cells asegs m (q + -392) [CB 24 ds] ->
      (0 < x < 2^64)%Z -> (l = 0 \/ l = 32)%Z -> (zlength (hex_digits l x) <= j <= 24)%Z -> x23 = Z_to_bv 64 (q + -392 + j) ->
      evt asegs (xloop_post x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 Ft fc l x j ds m)
        (MS (mkR x1 SPv gp tp x5 x6 x7 x8 x9 (Z_to_bv 64 x) (Z_to_bv 64 l) x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbc320) fc None m (seg_rom asegs)).

  Definition S_CV_X : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x6 x7 x10 x11 x12 x13 x14 x15 x17 x23 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p : Z) (xp : bool) (u t : Z)
           (pfx s2s za pl plp ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells asegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) (Z_to_bv 64 u) ahi j128) ->
      rw_cells asegs m (q + -392) [CB 24 digs] ->
      rw_cells asegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells asegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS SINK TOPOK OUTFP m0) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      (0 <= u < 2^32)%Z -> (t = 120 \/ t = 88)%Z ->
      implM asegs (cnt' <- conv_int OUT c fl w p xp u
                              (if negb (u =? 0) && negb (Z.land fl ALT_FORM =? 0) then (if t =? 120 then [48; 120] else [48; 88]) else [])%Z
                              (hex_digits (Z.land t 32) u) ;;
                   printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 x11 x12 x13 x14 x15 (Z_to_bv 64 t) x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) x23 (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbc308) fc None m (seg_rom asegs)).

  Definition S_CV_S2 : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p fl10 : Z) (xp : bool) (P : Z) (s : list Z) (slack : list byte)
           (pfx s2s za pl plp alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells asegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      rw_cells asegs m (q + -392) [CB 24 digs] ->
      rw_cells asegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells asegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS SINK TOPOK OUTFP m0) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      bytes_at asegs m P (zb s ++ Z_to_bv 8 0 :: slack) -> Forall (fun c => 0 < c < 256)%Z s ->
      ((- (P + zlength s + 1)) mod 8 <= zlength slack)%Z -> (0 < P)%Z ->
      (P + zlength s + 1 + zlength slack <= lo \/ q <= P)%Z ->
      (P + zlength s + 1 + zlength slack <= Fp \/ Fp + 232 <= P)%Z ->
      (P + zlength s + 1 + zlength slack <= B \/ B + BS <= P)%Z ->
      (fl10 = Z.land fl (Z.lnot 65536))%Z ->
      chkr m0 P (zlength s + 1) ->
      implM asegs (cnt' <- (if (p <? 0) && (INT_MAX <=? zlength s) then munr
                            else conv_tail OUT c (Z.land fl (Z.lnot ZERO_PAD)) w (if p <? 0 then zlength s else Z.min (zlength s) p) []
                                           (firstn (Z.to_nat (if p <? 0 then zlength s else Z.min (zlength s) p)) s))%Z ;;
                   printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 x11 x12 x13 x14 x15 x16 x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) (Z_to_bv 64 P) (Z_to_bv 64 fl) (Z_to_bv 64 p) (Z_to_bv 64 fl10) x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbc1c4) fc None m (seg_rom asegs)).

  Definition S_CV_S : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x23 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p fl10 : Z) (xp : bool) (PV P : Z) (s : list Z) (slack : list byte)
           (pfx s2s za pl plp ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells asegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) (Z_to_bv 64 PV) ahi j128) ->
      rw_cells asegs m (q + -392) [CB 24 digs] ->
      rw_cells asegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells asegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS SINK TOPOK OUTFP m0) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      bytes_at asegs m P (zb s ++ Z_to_bv 8 0 :: slack) -> Forall (fun c => 0 < c < 256)%Z s ->
      ((- (P + zlength s + 1)) mod 8 <= zlength slack)%Z -> ((PV = P /\ 0 < P) \/ (PV = 0 /\ P = A_NULLSTR))%Z ->
      (P + zlength s + 1 + zlength slack <= lo \/ q <= P)%Z ->
      (P + zlength s + 1 + zlength slack <= Fp \/ Fp + 232 <= P)%Z ->
      (P + zlength s + 1 + zlength slack <= B \/ B + BS <= P)%Z ->
      (fl10 = Z.land fl (Z.lnot 65536))%Z ->
      chkr m0 P (zlength s + 1) ->
      implM asegs (cnt' <- (if (p <? 0) && (INT_MAX <=? zlength s) then munr
                            else conv_tail OUT c (Z.land fl (Z.lnot ZERO_PAD)) w (if p <? 0 then zlength s else Z.min (zlength s) p) []
                                           (firstn (Z.to_nat (if p <? 0 then zlength s else Z.min (zlength s) p)) s))%Z ;;
                   printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 x11 x12 x13 x14 x15 x16 x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) x23 (Z_to_bv 64 fl) (Z_to_bv 64 p) (Z_to_bv 64 fl10) x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbc1a0) fc None m (seg_rom asegs)).

  (* the %c arm (0xba234): the argument's low byte goes to the end of the digit buffer, prefix "", p = 1,
     fl &= ~ZERO_PAD, then the shared tail (c3's S_CV_C at the A side) *)
  Definition S_CV_C : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x23 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p fl10 : Z) (xp : bool) (i : Z)
           (pfx s2s za pl plp ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells asegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) (Z_to_bv 64 (i mod 2^64)) ahi j128) ->
      rw_cells asegs m (q + -392) [CB 24 digs] ->
      rw_cells asegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells asegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS SINK TOPOK OUTFP m0) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      (fl10 = Z.land fl (Z.lnot 65536))%Z ->
      implM asegs (cnt' <- conv_tail OUT c (Z.land fl (Z.lnot ZERO_PAD)) w 1 [] [i mod 256] ;;
                   printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 x11 x12 x13 x14 x15 x16 x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) x23 (Z_to_bv 64 fl) (Z_to_bv 64 p) (Z_to_bv 64 fl10) x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbc2c8) fc None m (seg_rom asegs)).

  Definition S_CV_FP : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x6 x7 x10 x11 x12 x13 x14 x15 x17 x23 x26 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p : Z) (xp : bool) (y t : Z)
           (pfx s2s za pl plp : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells asegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) (Z_to_bv 64 (lo64 y)) (Z_to_bv 64 (hi64 y)) j128) ->
      rw_cells asegs m (q + -392) [CB 24 digs] ->
      rw_cells asegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells asegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      fpcall_stmt Fp B BS SINK TOPOK OUTFP m0 (y, w, p, fl, t) ->
      Forall (fpcall_stmt Fp B BS SINK TOPOK OUTFP m0) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      (0 <= y < 2^128)%Z -> conv_type t = Some T_DBL ->
      implM asegs (cnt' <- (if xp && (p <? 0) then munr
                            else if (1 <? w) || (2^20 <=? p) then munr
                            else r <- OUTFP y w p fl t ;; if (r <? 0) || (INT_MAX - c <? r) then munr else mret (c + r))%Z ;;
                   printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 x11 x12 x13 x14 x15 (Z_to_bv 64 t) x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) x23 (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 (Z_to_bv 64 0) x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbc108) fc None m (seg_rom asegs)).

  Definition POST1 : Z -> machine_state -> Prop :=
    fun r ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : word -> option byte),
      ms' = MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0e s1e (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e t3 t4 t5 t6)
               F (ret_pc ra) fc0 None m' (seg_rom asegs)
      /\ munch [(lo, q)] m0 m' /\ wmono asegs m0 m' /\ mem_inv asegs m'
      /\ stk asegs m' lo q
      /\ ssp_cells m' canary.

  Definition S_EXIT1 : Prop :=
    forall (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (m : word -> option byte) (r : Z)
           (pfx s2s za pl plp l10n alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m -> munch [(lo, q)] m0 m ->
      rw_cells asegs m (q + -544) (lo_cells pfx s2s za pl plp l10n alo ahi j128) ->
      rw_cells asegs m (q + -392) [CB 24 digs] ->
      rw_cells asegs m (q + -368) [CB 256 pad] ->
      (0 <= r < 2^64)%Z ->
      evt asegs (POST1 r)
        (MS (mkR x1 SPv gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 r) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 0xbc99c) fc0 None m (seg_rom asegs)).

  Definition S_P1 : Prop :=
    forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word)
           (m : word -> option byte) (pfx s2s za pl plp alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m -> munch [(lo, q)] m0 m ->
      rw_cells asegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      rw_cells asegs m (q + -392) [CB 24 digs] ->
      rw_cells asegs m (q + -368) [CB 256 pad] ->
      pass1_ok fmt = true ->
      evt asegs (POST1 0)
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 x11 x12 x13 x14 x15 x16 x17
                 x18 (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 A) x22 x23 x24 x25 (Z_to_bv 64 0) x27 x28 x29 x30 x31)
            F (Z_to_bv 64 0xbbc70) fc0 None m (seg_rom asegs)).

  Definition S_PRO : Prop :=
    forall (x5 x6 x7 x15 x16 x17 x28 x29 x30 x31 : word) (f : Z) (Q : machine_state -> Prop),
      let _ := ctx_all in
      stk asegs m0 lo q -> mem_inv asegs m0 -> bytes_at asegs m0 A (zb fmt) -> va_area m0 VA slots -> ssp_cells m0 canary ->
      (0 <= f < 2^64)%Z ->
      (forall (m : word -> option byte) (pfx s2s za pl plp alo ahi : word) (j128 digs pad : list byte) (a0 a1 a2 a3 : word),
         finv m -> munch [(q + -544, q)]%Z m0 m ->
         rw_cells asegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
         rw_cells asegs m (q + -392) [CB 24 digs] ->
         rw_cells asegs m (q + -368) [CB 256 pad] ->
         evt asegs Q
           (MS (mkR ra SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) a0 a1 a2 a3 nlt x15 x16 x17
                    s2e (Z_to_bv 64 0) (Z_to_bv 64 f) (Z_to_bv 64 A) s6e s7e s8e s9e (Z_to_bv 64 0) s11e x28 x29 x30 x31)
               F (Z_to_bv 64 0xbbc70) fc0 None m (seg_rom asegs))) ->
      evt asegs Q
        (MS (mkR ra (Z_to_bv 64 q) gp tp x5 x6 x7 s0e s1e (Z_to_bv 64 f) (Z_to_bv 64 A) (Z_to_bv 64 AP) nla nlt x15 x16 x17
                 s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e x28 x29 x30 x31)
            F (Z_to_bv 64 0xbbbc0) fc0 None m0 (seg_rom asegs)).

End PrintfCore.
