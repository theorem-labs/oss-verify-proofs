(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_ondemand/proofs/lib/B/F_printf_core_common.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, addresses and numbers changed; 46 of its 1806 lines of code are new or changed and 56 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 5 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import SFModel Arr SysStep ImageA FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Bytes PropExec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim Monad PrintfModel StrFun.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Printf_mlib Printf_zfacts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import FX_lib F_memset F_memcpy F_memchr I_strnlen F_fwritex F_pop_arg F_printf_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import R_m2s. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import I_consts I_qck. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import IcptSpec. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import I_memsetw I_strnlenw F_achk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_F_printf_core_common () := KReplay.lz_vm "##w/I47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>tC99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Prelim7zlengthC!u=78eq_ind_r!u[29Datatypes3nat00!sc23Nat3add!u<<6to_nat!uz@2!sD=8positive03!wD82eq!w^4!u%,4lis!u&05Lists7ListDef5skipnK!sdA2!wKq4znthK!w&@!t@f1BDF_printf_core_common>znth_nth_erro!xY=6option00C4!xE&!vW%4List9!sf+K!sfC1!u@e3Lib3Arr?!tD+_split!x|:x!z`4!v{-app!sC<6!|&37Classes9MorphismsMtrans_co_!|:$v_impl_m!sE&!s`5?Relation!s6&=eq_Tran!{7%!t8?NReflexive_partial_app!t9>!sa,:respectful!sM?@r!t0,roper!sS?I!sS,!s]0xy!s\?J!sR,eq_dom!sc,!vJE<eq_R!sU=!t4,?eq!u8&!t`3!#4N+sub!~CB1!}HA1!#6176!#61$C35stdpp7tactics<f_equal_helpK!ze9q!sy/!xn6!z$%sym_co!z%W?Equivalence_PER!sXE>eq_e!s[,!~W+9micromega;Zify!sT&;rew_iff_rev!#8I;3max!sC=sub!sC=!#9H?of_nat!tpB5mkrel!w~87iff_sym!t034Znat5Nat2Z7inj_iff!t3B6mkapp2!so+5!sn$8PeanoNa!z;+!t7>;inj_sub_max!uHEapp!sr>8!sr%cc!so68ZifyInst@!v\%_!#=,$_eq!u3@!wN6!vD3add!u/B7!yC&!sp>9is_nonneg!xe<8max_spec!#8H8or00I!tV5:ZM!ta,!sw$Proof00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol!#4>-!#Af53!t6K2!u\N1!sR66VarMap1t!tA8!sD,2!sD@1I!sD?!wP75Tauto8GFormula08I!ugC7!sQ'0C!su;5eKind!#DZ<uni!t\?4kind!vD8!t|36!sJF5!sJF3!sJF4K!v8L1!z3>5PExpr!{PF3Op2!spG4!sIE3!#IlF1!sKG2!t;E!#=w<!xf%1!#FJC2!yo<8B!w%&!sH6!||-CZ!sT$Checker_sou!zL?bool00K!sFA1!t@A=!t@0!sR6!}<&4find!#Ia6:!#G;$_app!sE8skipn_all2!#7;2Peano2le!#Rx4!#8D,6inj_le!z3I3!#KR7!tP&!tn99app_assoc!#;'>8sub_diag!sK?7add_1_r!uD9Z2Nat!#;T':!#N|y3Sfx3sf!#B2=eqb!#Qdi;P!tM$Model:digits_au!tI>di!#D7<6modulo!#=q<eqb!#=q6!{U,7reflec!#V~4!#Yz%not!t+<9mod_small!z#I5!sp=div!sp%!#TP{<!w2,_S!x:xec_!t2%I4!#K~$9bitvector;definitions2bv!#4,-!#?l3N!#WMf3Lib3Mem7mem_inv!sxi6ImageA5bsegs!tsm;ro_bytes_a!#`#e1B6FX_lib2zb!#38{:!xh%Core3JT!#bI<3pow!|g88!#OJ$fl!#IYA3inj!#K<>7Inj_Z_Z!tP<>pow_po!#I|&!#IZ74True!#eA=:pow!sf&!#>OD7!y/i5!z&$@!y1+b!#=n$!t'o:!t',!wj,!#cO06firstn!xN=mulC4ELinuxProcessSemantics?!s<2>Riscv!sE+=ov_read!tQ%!|\m2wa!ssm@!}N'_!t|&!|`~!|`+9jt1!v4&!#>S<2idK!#C&?!#NB/3!zvE5!#9q{9zb_!#m7=3!#Tp5!yw+4land!#^&73and!#oK=7div_mo!#[4<=mod!~w$b!|f$!sM@neg!sM25!#45$PreOmega1Z;div_0_r_ext!sL>mod!sL'!#>sC!#Sr%5!sOK7!#O=E7!#5W75Fals!#5X>4on!zL5!#@M+land_!sI$!#:]l<zb_!s~$pow2!tI<6shiftl!sF<?!sF%_mul!so$".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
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
               lazymatch goal with |- ITree.impl _ _ (?c ?s) (epost (fun p => ?Q (fst p) (snd p))) ?ms => change (Monad.implM bsegs c s Q ms) | _ => idtac end.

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
  bytes_at bsegs m A (zb l) -> (0 <= i < zlength l)%Z -> a = wa (A + i) ->
  ov_read_bytes bsegs m a 1 = Some [Z_to_bv 8 (znth l i)].
Proof.
  intros m A l i a HB Hi ->.
  eapply (u8ro_read bsegs m A (zb l) i); [exact HB | | lia | reflexivity].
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
    ltac2:(KReplay.run1z (kr_t_F_printf_core_common ()) [] "#$%%p%1p%2p%3p'2g0000S10g000NS11g000iS12g001ES13f0O2S14g001cS15f0g002?Q10p,3fmtO2S16O2O2g003US17g0043S18g004RS19g004iS1:f1O1Q1:g005IS1;g005gS1<O1O1O2Q!sV$6LS1=g006fS1>Q10O1g007FS1?Q10Q1:f2O1!tD&3g007dS1@Q!u0$8DS1A!sA%f2O2S1BQ!s[$f!tt'3O3O3i201npB0120S1CQ17!tE%9WS1DQ!tp%O1Q1Cg00:6!st&1f0O3Q!te$;^!tb'<@!uv+!s^'3g00<^!tv$!tW'1O2S1EO2!sB$=!sY12O1Q1Bf0O5g00>ZS1FQ!ui&!s-,!s961Q1=!s4'!ss%g00?4S1GQ10f1Q!v-$!tP,4O2S1Hf0!uu%!sb$8g00?QS1I!sW$O2S1JQ1:f4O1O3O2i214post!vC$1O2i223pre!s5$2O2Q!tu\Q!tp:5O2!tm1Q!t^%5!t^%!tV'!tO%!s|-Q!y&+4!y&,!t''H!sD'D!uQ'1!xu/f0!u3j7!u3:7!u31!t4Q2!t438O2S1K!t73!x-$!wY$:f8!t>/!vC88!vC5K!vC08!vC?!tz<4!tz3:!v05!tw$4!tw%:!tw%!sx>5!sx3;O2f1!sx65!sx%;O1!s?&!ui3<!ui5!sz'<O2!us0<!us7!tn97!sr3=O2f3!tn68!tn%>!tn2!ss09!ss3?O2S1Lf5O3S1MO3S1NO3S1Og00@!yQ-!ss+O1S1Pg00@k!s8,!uw,@!uw/!s;-!tK&:!tK3@O2S1Qf6O3S1RO3S1SO3g00A[S1T!uN$!{%1i231lpB1123S1U!ur%O1g00BVS1V!{W5PQ1PO4S1W!t[%!sQ$C=S1X!t&$UpB1000S1YQ1V!s8%!sy'Q1WO4S1Zg00CjS1[Q1YQ!s4$D`S1\!sR'WQ1\!tC6g00EWS1]!v?,O4S1^O4!v3'!s7%_!v:&g00FFS1`!s|$!s8$O2!wy'Sf0O;!vS'Q!yW0@!wR%a!w6'S1b!z4-Q1S!v{%cQ1bO3S1dQ1X!sA$Ui241a!vc$4S1e!uq$0!uq'0!uq+fQ1[Q1eQ1f!u[$0!ug'!u=&@!sR&QQ1c!t$$!ut'0Q10i251i!t0$5!ws'gQ!wf/0Q10!sF%!wj$!tP%0!tP,=!vC+hO4S1i!tZ$gQ1i!w70!sl/h!tt'!sl-]!sl&!u$%A!vr-f@f@Q1`Q10f@O2O:Q1b!s%$`!t',bO2O:O9i265lemmapB0126f1Q17!sK,G!t>$!{N'?O1f9O3S1j!s:%g00G2S1k!sB&!}[&9O2S1lO2Q1M!}w%!|q4f0Q1dO3!t@$3!t>-g00GIS1m!sV&!s^4!|s&!t`+k!}3+!tG$:O2S1nO2Q1R!tG%!t218!tu+8!sz4Q!tC+!t$1f0!su60!#@s'GiS1o!svEf0!sj5g00HHS1p!s^'!x''!uk6R!{[+f!x=$!{W$!uQ'g00Hd!sR,!s-'!sW%LO2S1qQ1qf5!|i0?!|i%r!|i,sg00IAS1t!sq3!#3I$Q1qO2Q1Og00I[!sI,Pg00JV!s61KH!s6'O1O3f6!z6$!tJ%aQ1SO3Q!#5P%!#4:-!#3=&Q1_!sM$!#32$a!#3-1O7!zc>!#8K0L!wH'O3S1uO3S1v!#8P$w!w%6f6!tp+!#<W$!zX4!{p1rQ1vO3S1x!yE-r!zC%Q1vO2S1yO2f5!{d;6f0!t18!{^<f6!{`6a!t?'!#9o0Q!uo,O3O2O2f6!#<7$!{p19Q1l!sg'uO2O2S1z!{/1!tC'!|%6af0!s~20g00L9S1{!xB%Q1o!v3'!t7%DQ1oO1O2S1|O2S1}O3S1~!#4w$Q13g00LdS2!s1&MAS21g00M^S22Q!s<$f?O2S23Q1;Q1<!sn$24Q22g00N;S25Q1lO1S26!sF/7!uK$28O3g00N[S29!tf$0!z3+25!#6G+8!~,%O@!ta&25f1!sI$f0!#?Q'8!#K|$g00O]!s1$2O3i271y!uw$7i281x!s1$8S2:!uw$3Q1t!uW%O2Q1}Q28g00P@S2;!t@%!t_'0!#6I$PfS2<Q25!s%&!s@%!uu$Q21!t@&2i291m!t5$9!w?+QFQ1rQ24g00QmS2=!t%1D!sv,22f0!vB/>!t~%g00RR!#5s&23Q2!w]%!sh+:!z9$!sR%!sp'!w\$0!#GE%8S2?g00S6f?f?!uk%f?O2O<S2@O<S2AQ1|Q27Q!uo:ScS2B!uo,!xF$TCQ1lQ26!va&26O2S2C!y_'!u;'!w#'!uI'OBS2DOBO<g00Tf!zJ'l!#5I&3!xM'6Q23O3S2EQ!y,?2:!tR&2C!v<+?!s,%@O<f0O4S2FQ2Eg00UMQ1nO1S2GQ12!wx$5!s7$O2S2Hg00V2S2IQ13fAO2S2Jg00VTS2KQ11Q15!s>&!tk'0!sN+LfA!#IP'2fA!y_&!sL%LQ1!~?&S2M!s[&BO2S2N!sE$I!yM%Q2>Q22!t\$IQ10f=O2!v\,!sc%OO2Q!tX-Q!s7$!tY-!s7$S2PQ2O!t[,Q2O!t\0P!t\+!zp+Q22f!t9-S2Q!tX0>O2O1S2R!t[/O2Q10p-0p-0!y6+Q1@g00VnS2Sg00WZS2Tg00XFS2U!yT%XoS2V!s1%YX!s-%Z9!tC+Wg00ZWS2!#DI$D!#48'!sC$YO3S2ZQ!sC&oO2S2[!~@$[@S2\O2Q1@Q2SQ2TQ!t;$Q2Y!s/'V!s+$WQ!s~,!#55$2]O3Q2[O3O3Q!sh8Z!s/']!sM1mQ2SO!#NQ'>!s4$g00[lS2^!sV$^!uQ%\JS2_Q!#Q\$S2`f3g00\hS2a!#8B$4f1!sQ%Q!sL%3O2f3Q!sD+O4g00]FS2b!s7$g00]dS2cg00^HS2d!s;'_3S2eg00_RS2fQ2fg00`2S2gg00`RQ!sN&Q2eQ!sD$Q!s?$a6S2h!sB;ZS2i!sB7f5O6g00b>S2j!sb:bbS2k!ur%cMS2l!w6$<O2S2mg00d0S2ng00dW!sI%e:S2o!uu$l!s7&]g00fBS2pQ!#^U&S2qg00fgS2rQ!#3C-S2sO3Q!se-Q2pQ!s^0tQ2s!wi$4g00gJS2uO7O7Q!un9Q!ui:6O6Q!ud9Q!u_$Q2mQ2nQ!tk&3O2S2vO4Q!t:%O7g00gjS2wQ2fO1Q2c!so9!t-@t!t-$q!s{&Q!sr+!s[@v!s[$m!tX'8O8g00hL!sY,gO2S2xg00hnf0f2Q1tg00i`S2yg00j@S2z!#35$!s6%`f!#Y_$2zO3dg00kL!ue%f1O3O4S2{i2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<i2=4__x1pB012=i2>4__x!#:<$>i2?4__x!#@8$?i2@4__p!sP%@i2A4__p!sP%A!#4&22KQ11f!#9,%f0!#5+%2!yJ/|Q2QO2!#5p%f4!sQ+!#5f'!s7%2f!#Wr&!u\$2O3!#H#$!s++12=!s+$>!s+$?!s+$@!s+$Af0Q12!tJ&!#A:,!#6M/@!#6M$}!#8&0~!#7K%!#8#$~!~k%}f1f2f6O7i2B7__arith!vc$Bi2C2z1!s2$Ci2D2H!s2%Di2E2z0!s2$Ei2F2H!s2%Fi2G4cstr!s4$Gi2H5Hlen!sC%HO4Q1~Q1p!#D=&!#E2/7!#M=8f7!#E&-Q!#KT-!#Ea6o!#EZ%2!#G7&9Q1n!#74+O2f0O6i2I1H!ta$I!tP/5!#F\;rQ1z!#I5&O3eQ1yg00kk!#J}%uO3S30O6Q1xg00lJS3!#TW$rQ1v!#H'&z!#D}$liS32f0!#L6$!uH&{Q32Q1|Q1rO2!xD$7Q24O2!#?n+3!xC%2g00mCS33!#Aq&D!#Cj$Q2AO<Q2FQ2EQ2GQ2HQ2JQ2MQ!#>5$!s%&!#9C$!#9=&!#8_&`f1!#8X+S34Q!#8T%!#3KX!#4S$!#5}&!{t&35!~~&S36!#3^Io!st'sO3g00meS37!s<&35!#6n$!#3y&Q2xQ2{!~o%!~c%!~Z%!~R%!~J%!uy'!}<%f1O3S38!w/$QQ2|O2!|~5f0f1Q2Rf4O3S39!{o%!{Q%!{K%!{C%!{:+32!xN$rO2eQ1yQ30O6O4O6!#P%,w!u?$nLS3:!y0+f5!sK%!#Q[&!z9%u!y{%g00nj!yu'!sP%O2O8Q1Nf1O6!zs-!{l:!#Y_'!#^Y'Nf?O2Q1s!{#%2<!#XH'!#G-$2g00oH!#U_'O6Q1lf!{:$jQ!{5&!#[3%!zo'!#Gi'!zs%6Q23!zs7Q33!#GY43Q2@!zrT!z]E!yxLmQ37Q!zX+!y]P!yQ$f1f2!yO7Q!yDE!y0/!wH&NO3Q!y/&!w&+M!xa%i2J4Hle!#vK$Ji2K4Efm!#s<$K!#Of$n20010!s#$12!s/&!sF$I!s+$1!sL7128!sL12!sL=i2L1e!u3$Li2M1!uJ%MQ2BQ!#ya&!#6Z&g00om!s<&!yX%:Q2QO1g010Q!#In+!#<<&!#4@2_Q!#v#$!#42Ch!#4IUvQ37!#@9+S3;!#Bi:3O6!#A6,3;!y2H@!uJ'1Q14f!{x&13f1!y:6@f0Q15f2Q16O2f2f1O3!yI%!v05!#7?$!v-,!uXFs!#CH'!u'9!#QA%!#>P'f!#=0$B!zT%!#3\'g0114S3<!xO%!#3J$EQ3<!x>$O3O3ei2N2Hk!ut$Ni2O1!s1%Oo").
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
    destruct (conv_state_cases _ _ _ _ CS) as [(t & s' & Es & NE & CT & -> & ->) | (t2 & s' & Es & CZ & -> & ->)].
    - destruct (sfx_cons_inv k t s' Hk Es) as (Hk1 & Et & Es'). rewrite Es. cbn [nth Nat.sub].
      split; [lia|]. split; [lia|]. split; [rewrite Et; f_equal; lia|]. split; [reflexivity|].
      pose proof (conv_type_ty _ _ CT) as TY. unfold PrintfModel.T_SIZET. destruct (Z.eqb_spec (d_ty d) 20); [lia | reflexivity].
    - destruct (sfx_cons_inv k 122%Z (t2 :: s') Hk Es) as (Hk1 & Ez & Es'). symmetry in Es'.
      destruct (sfx_cons_inv (k + 1) t2 s' ltac:(lia) Es') as (Hk2 & Et2 & Es''). rewrite Es. cbn [nth Nat.sub].
      split; [lia|]. split; [lia|]. split; [rewrite Et2; f_equal; lia|]. split; [reflexivity|].
      destruct (conv_type_z_inv _ _ CZ) as [_ ->]. reflexivity.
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
  ltac2:(KReplay.run1z (kr_t_F_printf_core_common ()) [] "#%9>p%1p%2p%3p%4p'2g0000S10g000NS11g000iS12g005IS13g005gS14O1f0O2Q12f0Q!s<$e]S15g00fBS16Q16Q14O1!s$%S17O2O2S18g003US19g006fS1:Q10O1g00i`S1;Q!s6+12US1<f1g001ES1=O2S1>g00GIS1?!sJ'32S1@g009WS1AQ!s%Xg00GiS1B!ts%CO1S1DO1S1EO1S1FO1S1GO1S1HO1S1IO1S1JO1S1KO1S1LO1S1MO1S1NO1S1OO1S1PO1S1QO1S1RO1S1SO1S1TQ13!v+$5!v23UQ!w+$M^S1V!sK'!s%+5!sQ-!sU%Wf0O2S1Xi201vpB0120S1Yg014PS1Zf1Q1UO2S1[g007dS1\Q10Q1VQ1Wg014mS1]!sI&O2Q!vb&O3S1^O5S1_n010!s#$20001!wN,06LS1`!s6'f0Q!s}-f!sp2aO3i211l!ti$1Q19!s]'Q!xH,Q1<Q1[Q1=O2Q1^Q1@Q1SQ1UQ1YQ1Z!s@$!u:$b!t6/Q1]!s@'!s\$O3S1cO5S1d!u+9Q!u#,!tH1f2!tG$S1e!u,'f0!si00Q1aO3!u6Db!u6&c!u6$R!u6-b!u6&f!u64b!u6+cO3S1gO5S1h!tK-1!u6E!u++!t^3Zf2!tF&i!uW&j!tN2!sG&!wv1k!ut3!v&Wf!v&&g!v&$Q!v&-f!tb&l!v&4f!t[+gO3S1mO5S1n!v&gjQ1k!v;4Q1i!tX&o!v<&p!t`4i!t`+kO3S1q!v801!v821!z53!vFGl!vF&m!vF$P!vF-l!tl&r!td4l!td+mO3S1sO5S1t!vFxpQ1q!vW6o!ti&u!vW&v!tq4o!tq+qO3S1w!vW>1!vW3!veWr!ve&s!ve$O!ve-r!tz&x!tr4r!tr+sO3S1yO5S1z!ve~!ve-vQ1w!vv6u!tz&{!vv&|!u&4u!u&+wO3S1}!vvL!w+hx!w+&y!w+$N!w+-x!u0&~!u$4x!u$+yO3S20O5S21!w+~!w+?|Q1}!w=6{!u3%2!#8U%23!u;4{!u;+}O3S24!w=Z!wKh~!wK%20!wK$M!wK-~!u>&5!u64~!u6'20O3S26O5S27!wK~!wKO23Q24!w\52!#:Z%28!w\&9!uL32!#:['24O3S2:!w\h!wjg25!wj&6!wj$L!wj,25!uL&;!uD45!uD+6O3S2<O5S2=!wj~!wj`29Q2:!w{68!uU&>!w{&?!u]48!u]+:O3S2@!w{v!x1h;!x1&<!x1$K!x1-;!uZ&A!uR4;!uR+<O3S2BO5S2C!x1~!x1q2?Q2@!xB6>!uf&D!xB&E!un4>!un+@O3S2F!xB~!xB%!xPhA!xP&B!xP$J!xP-A!uh&G!u`4A!u`+BO3S2HO5S2I!xP~!xP~!s7$EQ2F!xa6D!uw&J!xa&K!v#4D!v#+FO3S2L!xa~!xa7!xohG!xo&H!xo$I!xo-G!uv&M!un4G!un+HO3S2NO5S2O!xo~!xo~!xo82KQ2L!y$6J!v0&P!y$&Q!v84J!v8+LO3S2R!y$~!y$E!y6hM!y6&N!y6$H!y6-M!v+&S!u|4M!u|+NO3S2TO5S2U!y6~!y6~!y6I2QQ2R!yG6P!vA&V!yG&W!vI4P!vI+RO3S2X!yG~!yGS!yUhS!yU&T!yU$G!yU-S!v:&Y!v24S!v2+TO3S2ZO5S2[!yU~!yU~!yUZ2WQ2X!yf6V!vR&\!yf&]!vZ4V!vZ+XO3S2^!yf~!yfa!ythY!yt&Z!yt$F!yt-Y!vH&_!v@4Y!v@+ZO3S2`O5S2a!yt~!yt~!ytk2]Q2^!z,6\!vc&!#fR$S2c!vk4\!vk+^O3S2d!z,~!z,o!z;h_!z;&`!z;$E!z;-_!vV&e!vN4_!vN+`O3S2fO5S2g!z;~!z;~!z;|2cQ2d!zL6!#mV%2h!zL&i!v|4!#m^'2dO3S2j!zL~!zL}!zZhe!zZ&f!zZ$D!zZ-e!vd&k!v\4e!v\+fO3S2lO5S2m!zZ~!zZ~!zZ~!zZ22iQ2j!wD21ZQ2h!w,&n!zk&o!w54h!w5+jO3S2p!zk~!zk~!zk0!zyhk!zy&l!zy$C!zy-k!vr&q!vj4k!vj+lO3S2rO5S2s!tg1!t2,!zy~!zy~!zy~!zy'2oQ2p!uB0!{2%n!w>&t!{2&u!wF4n!wF+pO3S2v!{2~!{2~!{2>!{@hq!{@&r!{@$AQ1BO1!{E-q!w,&w!v}4q!v}+rO3S2xO5S2y!tl1!t7,!{E~!{E~!{E~!{E<2uQ2v!uS0!{V%t!wO&z!{V&{!wW4t!wW+vO3S2|!{V~!{V~!{VL!{dhw!{d&x!{d$B!{_-w!vl$!w'4w!w'+xO3O5!t^1!t%,!{V~!{V~!{V~!{VM2{Q2|!ud0!{g%z!wW&=!w\6z!w\+|O3!{^~!{^~!{^Z!{lMg015Mf1!v_$g015oS2}!zg$0!s;%3Q1>O2!zc$;Q!sA+3!sA&!{77f1!{68<Q1Zf!#|<&~!ww7!sD'30O!$:>-3!sn5Q2!$%q%3!xh:!$%v'3!sh$3!sh53!$$=%34!sh83!$$:'33O3S35!sh64!sh&6!sh94!sh+5O3S37!sh66!sh&8!sh96!sh+7O3S39!sh6!#}V%3:!sh9!#}S'39O3S3;!sh6:!sh&<!sh9:!sh+;O3S3=!sh6<!sh&>!sh9<!sh+=O3S3?!sh6!#zP%3@!sh9!#zM'3?O3S3A!sh6@!sh&B!sh9@!sh+AO3S3C!sh6B!sh&D!sh9B!sh+CO3S3E!sh6!#w'%3F!sh9!#w$'3EO3S3G!sh6F!sh&H!sh9F!sh+GO3S3I!sh6H!sh&J!sh9H!sh+IO3S3K!sh6!#s?%3L!sh9!#s<'3KO3S3M!sh6L!sh&N!sh9L!sh+MO3S3O!sh6N!sh&P!sh9N!sh+OO3S3Q!sh6!#o4%3R!sh9!#o1'3QO3S3S!sh6R!sh&T!sh9R!sh+SO3S3U!#>h23T!sG$!s^4T!s^+U!#>h4!s4~!s4~!s4f!#:@5!vV,f5O!#8^/VO3f!#B'$0f4Q1=O3S3Wp-0p-0!sZ$?g00VnS3XO1Q1:Q3XO1g00\JQ10f1O2S3Yg00]FS3Z!sy$g00]dS3[g00^HS3\!s;'_3S3]g00_RS3^Q3^g00`2S3_g00b>S3`Q!sQ&Q3]Q!sG$Q!sB%bS3a!$U#$cM!t^$4O2S3bg00d0g00fgS3c!s>$=O2S3dO4g00gJS3eO7g00gjS3fQ3^O1Q3[!t1:a6S3g!sB7Q!td9Q!t_$Q!tE&3!$VO$2g00meS3hQ3bO4Q3eO7S3ig00aZS3j!sm7f3O6O7Q!tm+!sK94O6O8O8g00hL!sG,_O2S3kg00hnf0f2g00IAS3lQ1;g00j@S3mO2!xA$!s6$`f0f!|2$mO3dg00kL!vO%f1O3O4S3ni224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__p!s4%6i274__p2!s4$7!y]-!yv$!wm$3Q11Q12!vY'f1O2f2O2f4pB1000!s++125!s+$6!s+$7f0!#AW/!#AJ&!{?-6!{?1oO3Q12f6Q17O2f6f1f5O5i287__arith!uC$8i291e!t|$9f!$^>$6RQ3WO!#L?$0Q1=!u5'!tH'!#52-!uH%!#4F2f!#?Q'!t]-!#YV4f0!#5k%q!sk80!#52'pO3S3r!#6T5!#V7%3s!#6T8!#V<'3rO3S3t!sh6s!sh&u!sh9s!sh+tO3S3!#S:53!$N4%3w!sh9!$N1'3vO3S3x!sh6!#OU$S3y!sh9!#Ot'3xO3S3z!sh6y!sh&{!sh9y!sh+zO3S3!#Lg53!$L3%3}!sh9!$L0'3|O3S3~!sh6}!sh%4!y$8!sE'O2Q3~O3S4!#HT54!x}&4!#HT84!x~+41O3S4!#HT54!#HT%4!#HT84!#HT'43O3S4!#HT54!#HT%4!#HT84!#HT'45O3S4!#HT54!#HT%4!#HT84!|%+47O3S4!#HT54!#HT%4!#HT84!#HT'49O3S4!#HT54!#HT%4!#HT84!#HT'4;O3S4!#HT54!#HT%4!#HT84!#HT'4=O3S4!#HT54!#HT%4!#HT84!#HT'4?O3S4!#HT54!#HT%4!#HT84!#HT'4AO3S4!#HT54!#HT%4!#HT84!#HT'4CO3S4E!#BT24!#H3$!s^4!#HJ'4E!#BT~!#BT~!#BTg!#BF43oO3i2:1zpB012:!#9:$f5!v]$!#99,!vn%X!#8m+!s_$!sZ&3l!sO+3VO2Q30g016kf5!w_$0Q1?Q!#Bk-Q3YQ!#BZ%!#@r9Q!#@m:i!#@pAbQ3h!#@v&7O2!#@f%!#@C-!#AnVdQ!#A\-!tQCg017N!tS'U!tS-O8Q3kQ3n!#@C$!#@7$!#@-$!#?~$!sW$8!#?R&=f!#C&$1c!$qe'!#?O-f0f6f5O!sm%8S4FO3O6!#>4;Q1=!|_%!#YC61=!}'&G!}'8!sE&O!#YC%4H!}m6!$Gf%4I!}m9!$Gk'4HO3S4J!sh6I!sh&K!sh9I!sh+JO3S4!$F054K!sh&M!sh9K!sh+LO3S4N!sh6!$Cl%4O!sh9!$Cq'4NO3S4P!sh6O!sh&Q!sh9O!sh+PO3S4!$A}54Q!sh&S!sh9Q!sh+RO3S4T!sh6!$?S%4U!sh9!$?X'4TO3S4V!sh6U!sh&W!sh9U!sh+VO3S4!$=S54W!sh&Y!sh9W!sh+XO3S4Z!sh6!$:s%4[!sh9!$:x'4ZO3S4\!sh6!$y:%4]!sh9!$y?'4\O3S4!$8b54]!sh&_!sh9]!sh+^O3S4`!sh6!$5t%4a!sh9!$5y'4`O3S4b!sh6a!sh&c!sh9a!sh+bO3S4!$3R54c!sh&e!sh9c!sh+dO3S4f!sh6!$0V%4g!sh9!$0['4fO3S4h!sh6g!sh&i!sh9g!sh+hO3S4j!#=m3!$w>$!s^4!$wU'4j!#=m~!#=m~!#=mzVO3eQ2~g0185!#<w$!#8q$i2;1npB012;f0O1i2<1bi2=1rn10212<12=0102111291112;pB212<!s+$=Q2yg018XS4k!wf,2wQ2xO5O6Q2sQ4k!#~l12qQ2r!sD%m!sD$!$/L&2kQ2l!s?%g!s?$!$7`&2eQ2f!s?%a!s?$!$?U&2_Q2`!s?%[!s?$!$G'&2YQ2Z!s?%U!s?$!$N:&2SQ2T!s?%O!s?$!$U&&2MQ2N!s?%I!s?$!$[S&2GQ2H!s?%C!s?$!$a]&2AQ2B!s?%=!s?$!$gH&2;Q2<!s?%7!s?$!$ll&25Q26!s?%1!s?$!$qq'~Q20!s?$1z!s?$!$vW'xQ1y!s?%t!s?$!$zv'rQ1s!s?%n!s?$!$~v'lQ1m!s?%h!s?$!%&W'fQ1g!s?%d!s?$!%,t'bQ1c!s?%_!s?$!%0E'[Q1^!s?%!$'x$T!x2'!#r/+O5!sY$T!s>5!#?b/g01:>f1O!#X;01O!#V\,O3ei2>2Hx!zI$>i2?1!s1%?o").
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

Lemma rw_CB_length : forall m A n (bs : list byte), rw_cells bsegs m A [CB n bs] -> length bs = n.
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
Lemma cb8_c8_in : forall m A pre post bs, rw_cells bsegs m A (pre ++ CB 8 bs :: post) -> rw_cells bsegs m A (pre ++ C8 (le_bytes_to_word bs) :: post).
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
                     (dd, d_w d, d_p d, fl, d_t d) :: fp_calls fuel s3 args'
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
  bytes_at bsegs m A l -> (k <= length l)%nat ->
  bytes_at bsegs m (A + Z.of_nat k) (firstn n (skipn k l)).
Proof.
  intros m A l k n H Hk.
  rewrite <- (firstn_skipn k l) in H. apply bytes_at_app in H. destruct H as [_ H]. rewrite length_firstn, Nat.min_l in H by lia.
  rewrite <- (firstn_skipn n (skipn k l)) in H. apply bytes_at_app in H. destruct H as [H _]. exact H.
Qed.

Definition dir_tyok (d : dir) : Prop :=
  (conv_type (d_t d) = Some (d_ty d) /\ d_t d <> 122%Z) \/ (d_t d = 117%Z /\ d_ty d = T_SIZET).

Lemma conv_state_tyok : forall s2 ty ps n, conv_state s2 = Some (ty, ps, n) ->
  let t := nth (n - 1)%nat s2 0%Z in (conv_type t = Some ty /\ t <> 122%Z) \/ (t = 117%Z /\ ty = T_SIZET).
Proof.
  intros s2 ty ps n CS. destruct (conv_state_cases _ _ _ _ CS) as [(t & s' & -> & NE & CT & _ & ->) | (t2 & s' & -> & CZ & _ & ->)]; cbn.
  - left. split; [exact CT | exact NE].
  - right. exact (conv_type_z_inv _ _ CZ).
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
  (dir_ps d = 0%Z /\ conv_type (d_t d) = Some (d_ty d)) \/ (dir_ps d = ZTPRE /\ d_t d = 117%Z /\ d_ty d = T_SIZET).
Proof.
  intros d [[CT NE] | [Ht Hty]]; unfold dir_ps, PrintfModel.T_SIZET, F_pop_arg.T_SIZET.
  - left. pose proof (conv_type_ty _ _ CT) as TY. destruct (Z.eqb_spec (d_ty d) 20); [lia|]. split; [reflexivity | exact CT].
  - right. rewrite Hty. cbn. auto.
Qed.

Lemma c8_read4 : forall m A pre (w : word) post a,
  rw_cells bsegs m A (pre ++ C8 w :: post) -> a = wa (A + Z.of_nat (cells_size pre)) ->
  ov_read_bytes bsegs m a 4 = Some (le4 w).
Proof.
  intros m A pre w post a H ->.
  apply (proj1 (rw_cells_app bsegs m A pre (C8 w :: post))) in H. destruct H as [_ H].
  pose proof (rw_cells_bytes_at' _ _ _ _ H) as Hb. cbn [cells_bytes cbytes] in Hb.
  pose proof (bytes_at_ov_read bsegs m _ _ 0 4 Hb) as R. rewrite Z.add_0_r in R.
  rewrite R. 2:{ cbn [skipn]. rewrite length_app, length_le8. lia. }
  change (skipn 0 (le8 w ++ cells_bytes post)) with (le8 w ++ cells_bytes post).
  rewrite firstn_app, length_le8. change (4 - 8)%nat with 0%nat. rewrite firstn_O, app_nil_r, firstn4_le8. reflexivity.
Qed.

Lemma bytes_at_nil : forall m a, (0 <= a)%Z -> (a <= 2^64)%Z -> bytes_at bsegs m a [].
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

  Hypothesis HA : (A + zlength fmt <= 819200)%Z.

  Hypothesis SEP_F : ((839160 <= Fp /\ Fp + 232 <= 847232) \/ (AP + 8 <= Fp /\ Fp + 232 <= VA))%Z.
  Hypothesis SEP_B : ((6442336 <= B /\ B + BS <= lo /\ B + BS <= 6451200) \/ (AP + 8 <= B /\ B + BS <= VA))%Z.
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
               Ft (ret_pc ra) fc' None m' (seg_rom bsegs)
      /\ munch W m0 m' /\ wmono bsegs m0 m' /\ mem_inv bsegs m'
      /\ frm0 fc' /\ Fok Ft
      /\ stk bsegs m' lo q
      /\ SINK m' st'
      /\ ssp_cells m' canary
      /\ rw_cells bsegs m' AP [C8 apv]
      /\ (0 <= r <= INT_MAX)%Z.

  Definition hi_cells : list cell :=
    [C8 canary; C8 s11e; C8 s10e; C8 s9e; C8 s8e; C8 s7e; C8 s6e; C8 s5e; C8 s4e; C8 s3e; C8 s2e; C8 s1e; C8 s0e; C8 ra].

  Definition lo_cells (pfx s2s za pl plp l10n alo ahi : word) (j128 : list byte) : list cell :=
    [C8 pfx; C8 s2s; C8 za; C8 pl; C8 plp; C8 (Z_to_bv 64 18446744072850558157); C8 (Z_to_bv 64 18446744073709486079);
     C8 nla; C8 nlt; C8 (Z_to_bv 64 AP); C8 (Z_to_bv 64 75913); C8 l10n; C8 (Z_to_bv 64 ssp_guard); C8 (Z_to_bv 64 214748364);
     C8 alo; C8 ahi; CB 24 j128].

  Definition finv (m : word -> option byte) : Prop :=
    mem_inv bsegs m /\ munch W m0 m /\ wmono bsegs m0 m
    /\ rw_cells bsegs m (q + -112) hi_cells
    /\ stk bsegs m lo (q + -544)
    /\ bytes_at bsegs m A (zb fmt)
    /\ va_area m VA slots
    /\ ro_cells bsegs m got_ssp [C8 (Z_to_bv 64 ssp_guard)] /\ ro_cells bsegs m ssp_guard [C8 canary].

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

  Lemma states0_bytes : forall m, mem_inv bsegs m -> bytes_at bsegs m 0x265b0 (zb STATES0).
  Proof.
    clear. intros m MI. apply ro_bytes_at. { exact MI. } { lia. } { cbn. lia. }
    apply ro_bytes_b_sound. vm_compute. reflexivity.
  Qed.

  Lemma states0_read : forall m t ty, mem_inv bsegs m -> conv_type t = Some ty ->
    ov_read_bytes bsegs m (wa (t + 157104 + -65)) 1 = Some [Z_to_bv 8 ty].
  Proof.
    clear. intros m t ty MI CT. pose proof (conv_type_range t ty CT) as R.
    rewrite <- (states0_conv t ty CT).
    eapply (zbytes_read m 0x265b0 STATES0 (t - 65)); [apply states0_bytes; exact MI | change (zlength STATES0) with 58%Z; lia | f_equal; lia].
  Qed.

  Lemma states0_read_z : forall m t, mem_inv bsegs m -> t = 122%Z ->
    ov_read_bytes bsegs m (wa (t + 157104 + -65)) 1 = Some [Z_to_bv 8 ZTPRE].
  Proof.
    clear. intros m t MI ->.
    eapply (zbytes_read m 0x265b0 STATES0 (122 - 65)); [apply states0_bytes; exact MI | change (zlength STATES0) with 58%Z; lia | f_equal; lia].
  Qed.

  Lemma states6_bytes : forall m, mem_inv bsegs m -> bytes_at bsegs m 0x2670c (zb STATES6).
  Proof.
    clear. intros m MI. apply ro_bytes_at. { exact MI. } { lia. } { cbn. lia. }
    apply ro_bytes_b_sound. vm_compute. reflexivity.
  Qed.
  Lemma states6_read : forall m t ty a, mem_inv bsegs m -> conv_type_z t = Some ty ->
    a = wa (t + 157452 + -65) ->
    ov_read_bytes bsegs m a 1 = Some [Z_to_bv 8 ty].
  Proof.
    clear. intros m t ty a MI CT ->. destruct (conv_type_z_inv t ty CT) as [-> ->].
    eapply (zbytes_read m 0x2670c STATES6 (117 - 65)); [apply states6_bytes; exact MI | change (zlength STATES6) with 58%Z; lia | f_equal; lia].
  Qed.

  Definition NULLSLACK : list Z := [37; 42; 108; 108; 100; 0; 0]%Z.
  Lemma nullstr_bytes : forall m, mem_inv bsegs m -> bytes_at bsegs m A_NULLSTR (zb NULLSTR ++ Z_to_bv 8 0 :: zb NULLSLACK).
  Proof.
    clear. intros m MI. apply ro_bytes_at. { exact MI. } { unfold A_NULLSTR. lia. } { unfold A_NULLSTR. cbn. lia. }
    apply ro_bytes_b_sound. vm_compute. reflexivity.
  Qed.
  Lemma nullstr_arg_ok : forall m (w : word), mem_inv bsegs m -> bv_unsigned w = 0%Z ->
    exists slack : list byte,
        bytes_at bsegs m A_NULLSTR (zb NULLSTR ++ Z_to_bv 8 0 :: slack)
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
  Lemma pfx_bytes : forall m, mem_inv bsegs m -> bytes_at bsegs m 68460 (zb PFXSTR).
  Proof.
    clear. intros m MI. apply ro_bytes_at. { exact MI. } { lia. } { cbn. lia. }
    apply ro_bytes_b_sound. vm_compute. reflexivity.
  Qed.
  Lemma pfx_sub : forall m k n, mem_inv bsegs m -> (k + n <= 9)%nat ->
    bytes_at bsegs m (68460 + Z.of_nat k) (zb (firstn n (skipn k PFXSTR))).
  Proof.
    clear. intros m k n MI Hk. rewrite zb_firstn, zb_skipn. apply bytes_at_sub; [apply pfx_bytes; exact MI|]. cbn. lia.
  Qed.
  Lemma xdigits_bytes : forall m, mem_inv bsegs m -> bytes_at bsegs m 157568 (zb XDIGITS).
  Proof.
    clear. intros m MI. apply ro_bytes_at. { exact MI. } { lia. } { cbn. lia. }
    apply ro_bytes_b_sound. vm_compute. reflexivity.
  Qed.
  Lemma xdigits_read : forall m v, mem_inv bsegs m -> (0 <= v < 16)%Z ->
    ov_read_bytes bsegs m (wa (157568 + v)) 1 = Some [Z_to_bv 8 (znth XDIGITS v)].
  Proof.
    clear. intros m v MI Hv. eapply (zbytes_read m 157568 XDIGITS v); [apply xdigits_bytes; exact MI | change (zlength XDIGITS) with 16%Z; lia | reflexivity].
  Qed.

  Definition JT1 : list Z := [168; 133; 9; 0; 40; 134; 9; 0; 72; 135; 9; 0; 40; 134; 9; 0; 168; 133; 9; 0; 168; 133; 9; 0; 168; 133; 9; 0; 40; 134; 9; 0; 40; 134; 9; 0; 40; 134; 9; 0; 40; 134; 9; 0; 40; 134; 9; 0; 40; 134; 9; 0; 40; 134; 9; 0; 40; 134; 9; 0; 40; 134; 9; 0; 40; 134; 9; 0; 40; 134; 9; 0; 12; 136; 9; 0; 40; 134; 9; 0; 40; 134; 9; 0; 40; 134; 9; 0; 40; 134; 9; 0; 168; 135; 9; 0; 40; 134; 9; 0; 40; 134; 9; 0; 40; 134; 9; 0; 40; 134; 9; 0; 40; 134; 9; 0; 40; 134; 9; 0; 40; 134; 9; 0; 40; 134; 9; 0; 168; 133; 9; 0; 40; 134; 9; 0; 104; 135; 9; 0; 248; 133; 9; 0; 168; 133; 9; 0; 168; 133; 9; 0; 168; 133; 9; 0; 40; 134; 9; 0; 248; 133; 9; 0; 40; 134; 9; 0; 40; 134; 9; 0; 40; 134; 9; 0; 84; 134; 9; 0; 244; 134; 9; 0; 160; 134; 9; 0; 148; 135; 9; 0; 40; 134; 9; 0; 40; 134; 9; 0; 64; 134; 9; 0; 40; 134; 9; 0; 48; 135; 9; 0; 40; 134; 9; 0; 40; 134; 9; 0; 168; 135; 9; 0]%Z.
  Lemma jt1_bytes : forall m, mem_inv bsegs m -> bytes_at bsegs m 156776 (zb JT1).
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_printf_core_common ()) [] "##EWp%1p'2g01;\S10g01<?S11g00fBS12Q!s%1g005gS13O1O1S14O1S15O1!s4%6O1S17O1g00;^Q10Q11Q!sD%S18O1pB100!t-$]g01=oS19f0O2g01?BQ19f1g005IS1:!t;/e]S1;!s4$;Q!s/&2!s5'2!s>-4!tS%!s$=S1<g01@XS1=g01AfS1>O1f0g00GIS1?g00VnS1@!u4$6fS1AQ!s3&\hS1Bg0000S1C!s8$]FS1DQ!s3&b>S1Eg00^HS1F!s;'_3S1Gg00_RS1HQ1Hg00`2S1Ig00bbS1JQ1Cg00fgS1K!s1%1ES1LO2g00meS1MQ!s>$Q1<O2S1NO4g00gJS1OO7g00hLQ!t8&Q1IO2S1Pg00hnf0f2g00IAS1Qg00i`S1Rg00j@S1SO2S1Tg006LS1UQ!s>%`f0f2O2Q1SO3dg00kL!tA$Lf1O3O4S1Vi204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g000iS1WQ1L!u/$f0i237__arith!sI$3g00L9Q1Wg00M^S1XQ1<g00N;S1Yg009WS1ZQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%Bg00Gi!#3oB!s$~!s$~!s$~!s$~!s$WS1[O1S1\O2S1]g01CNQ!#9i%!#:s%^!s6$6O1S1_O2S1`O2Q1WQ1XQ1<Q!#:<,!#9w03!t65aO2S1bQ1`O2S1cg00N[Q1C!s%$WQ1Cf0i241xpB0124!s9%Q1Cg01CkQ1Wf1f0O2O1i251y!sJ$5!sP']Q1bg00P@!st'!s%/X!t$$!sQ'!s19X!sS'Q!t?%DI!tJ+DlQ1X!tJ&4O2i261m!s]$6i271n!s1$7!v#$<!se%Q1<O2Q1\Q1ag00Qmg0043S1d!ta-Y!s%$!tY9d!sl'Yf0O1O2!s>'[Q1a!sA'aO2O<OBQ1`!s%$!s;%`O2O<g01EPQ1^Q1_O2g001cS1eQ1LQ1^!w{&L!sA$Q!s<&`O2!#?l$!s+%!sH'^O2S1fg01F8S1gg01FT!s{%f1O3pB0000i282Ha!tl$8Q1fQ1g!sc'!sz/!sC$?Q1@O1Q!#?$%Q1B!#=B%!#>q$Q1E!#=U+GQ1H!s%$IQ!#>S&e:!uU$N!#>A&aO2O3Q1Mg01G8!s8$!s>%!uW$7O3O4Q1OO7Q1PQ1V!#=A$!#=5$!#=+$Q1cf!s7%3i296__sat!s6%9i2:!s6%!sQ%:O4!{M-Yg00?QQ18Q1=Q1>O1O2O1O2!ue$eg01G[Q19!sB'!sX$TQ!#?A%1I8!sB$<!sa+3!#?K$O4O8i2;2MI!vf$;!yn%o").
Qed.
  Lemma jt1_read_lit : forall m (t : Z) bs, mem_inv bsegs m -> (65 <= t <= 120)%Z ->
    firstn 4 (skipn (Z.to_nat (4 * (t - 65))) (zb JT1)) = bs ->
    ov_read_bytes bsegs m (wa (156776 + 4 * (t - 65))) 4 = Some bs.
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_printf_core_common ()) [] "##Ykp%1p%2p'2g01;\S10g01<?S11g00fBS12Q!s%1g005gS13O1O1S14O1S15!s2%6O1O1O1g00;^S17Q10Q11Q!sD'8O1pB1000g0000S19g006fS1:Q18O1S1;g01<]g01=oS1<f2O2g000NS1=g000iS1>g005IS1?g00e]S1@Q!t@%S1Af2O2Q1>f2Q1?!tz-@!s%'!t{&B!to%!s3%CO2S1D!t4$6LS1EQ!tP$JOS1FQ18g009WS1GQ!s%'g00GiS1H!sc%I!s,%Jg007FS1K!sX%4iS1Lg01JnS1M!tY$!v=$Ng00MAS1Of3Q1AO2O2O1g01@XS1Pg01AfS1QO1O3O3f2O3g00HHS1RQ1;Q!tY$Q1JQ!t0$Q1LQ1MQ1NQ1Of4!sq+S1SQ1PQ!sj'!s^$EQ17Q1;O1S1Tg01KKS1UQ1<f6g01LPS1Vg00M^S1W!vO4!vU+!s;2!s>+4!vc,!s$9S1X!tu,5!tu&S1YO2O1Q1JO4g00<^S1ZQ1;f0O2O3i202bspB0120g01M]Q1<f5Q1X!uN'Q1SQ1Jg01O8f5f2O2O7g00liS1[g004RS1\!sI%!x=$?QS1]!vN$!v4&2S1^O2!v4$TQ!v#&Q1VQ1WQ1Xg00N;S1_!v|$YO1S1`O1S1a!t}+Q!tx$!wR4`!w;/O2O3!{D%Q1RQ19Q1a!s+$[Q1\!w}06!v-+bO1S1c!u&$S1dQ!tp48!tp+f1!tZC!t/-7!t/+eO1S1f!tt9i211z!w7$1f0Q1Yg01PfQ1Yp-0Q!}P$7dS1gg00VnS1hg01QDS1ig00ZWS1j!uQ$HO2S1kg00WZg00XFS1l!s>$kQ!sG&IO2S1m!{7$[@O2S1n!wd$GIS1oQ1hO1O3Q1:!s0$g00\JS1pQ19f1!sL$]FS1qQ19!sB$]dS1rg00^HS1s!s;'_3S1tg00_RS1uQ1ug00`2S1vg00a6S1wQ!sQ&Q1tQ!sG$Q!sB$b>S1x!sB;bS1y!uv%fgS1z!u=$AO2S1{g00meS1|g00cMS1}!sA$3O2S1~!{7$gJS20!zT$aZS21!t/7f3O6!sH$gjS22Q1uO1Q!tY9Q!tT$Q!tO$g001ES23O2S24Q1|g01R0S25!sG+Q1NO2S26g00dWS27!s9$~Q1{!x`$4Q20O7O8g00hL!t:,vO2S2!s;$nf0f2g00IAS29g00i`S2:g00j@S2;!zQ%!s6%`f0f2O2Q2;O3dg00kLQ19Q23f1O3O4S2<i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!zD$5i264__p!s4%6!zE%Q1=Q1>Q1Af0O2f1O2Q1>Q23!{R,1!{R'2=O2!{?%pB1125!s+$6f0Q1>f6Q1CO2f6f3O3i277__arith!tS$7O2O6!}\'`!}B$!}?57!}?+Q1b!}@Cc!|~9f0g003Ug0043S2>Q1]!uV$QO2S2?Q2>!tR'f!tR$f0O2i281n!v+$8g00L!#3R$dQ!#:0,!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%0J!#>QB!s$~!s$~!s$~!s$~!s$OS2@!#6T$1Wg00LdS2AQ23Q1bO2S2B!#9P%C!#DR0!s%%B!sm1!#Gn$N[Q2>!#A-&_Q1>g00mCQ1dQ2Cg00P@Q2>!s%&19!s%%g00Sc!sS$!s%%Wg00TCQ1cQ2Bg00QmQ19!sV-LQ19f0i291xpB0129!s[$9Q!u-$f0O2!s<%g00S6Q1bQ1bQ2!s`%bO2O<Q1JQ1N!s9'NO2OBQ2@Q2D!s9&2DO2O<g00V2!u~'g00VTS2EQ1=g001cS2F!sA'Q1E!s[$BQ1bO3O2!#:N&bQ23!sD/2!#8Y$2!tt%Q1eO2Q19p-0!s%%!uR'gQ1hQ1iQ!#A~%mQ1kO3Q1nO2Q!#Ag6[!sM%pQ19f2O2f1g00\hQ19O1O4Q!#As%Q1r!#@z9`R!#?`8!#An7Q!#@`94O6!#@QA~g00d0S2GQ!#@A$26Q!#@1%!#Ay$2!#N[$2S2H!#@A17!tZR5!tZEQ2GQ24!t/+O7Q!#Bf'r!v+f6!tPC2HQ1|!#C<&CO2!ua,!#D>Fg00e:!u?'6O3!sr,!zu$!#Cp&O8Q28Q2<!#Be$!#BY$!#BP$!#BH&:4__x!|8%:!#BN$i2;4__p!s:%;i2<4__p3!s4$<!zf3!{q$f!{E&f0Q2=!{b&f3!s:,!{X'1=f5Q1D!#3k&f2!}+$!u#$!#C6'!#C<0:!#CB$!s+$;!s+$<f0!#D5%9!sn&!#D-&9!#D-'I!}%%!}R%2IO2f9f1f2f6O7!#Co$i2=2z0!s2$=i2>2H!s2%>O4!#B7%2?O2eQ1^g01RS!#CH$6O1i2?1R!sP$?!s+%f3f0O6i2@1H!v=$@i2A2Ht!s2$Ai2B2MI!s2$B!#R+$i2C1!sC%Ci2D1m!s1$Do").
Qed.
  Lemma jt1_read_s : forall m t, mem_inv bsegs m -> t = 115%Z -> ov_read_bytes bsegs m (wa (156776 + 4 * (t - 65))) 4 = Some [Z_to_bv 8 64; Z_to_bv 8 134; Z_to_bv 8 9; Z_to_bv 8 0].
  Proof. clear. intros m t MI ->. apply jt1_read_lit; [exact MI | lia | vm_compute; reflexivity]. Qed.
  Lemma jt1_read_d : forall m t, mem_inv bsegs m -> (t = 100 \/ t = 105)%Z -> ov_read_bytes bsegs m (wa (156776 + 4 * (t - 65))) 4 = Some [Z_to_bv 8 248; Z_to_bv 8 133; Z_to_bv 8 9; Z_to_bv 8 0].
  Proof. clear. intros m t MI [-> | ->]; (apply jt1_read_lit; [exact MI | lia | vm_compute; reflexivity]). Qed.
  Lemma jt1_read_u : forall m t, mem_inv bsegs m -> t = 117%Z -> ov_read_bytes bsegs m (wa (156776 + 4 * (t - 65))) 4 = Some [Z_to_bv 8 48; Z_to_bv 8 135; Z_to_bv 8 9; Z_to_bv 8 0].
  Proof. clear. intros m t MI ->. apply jt1_read_lit; [exact MI | lia | vm_compute; reflexivity]. Qed.
  Lemma jt1_read_x : forall m t, mem_inv bsegs m -> (t = 120 \/ t = 88)%Z -> ov_read_bytes bsegs m (wa (156776 + 4 * (t - 65))) 4 = Some [Z_to_bv 8 168; Z_to_bv 8 135; Z_to_bv 8 9; Z_to_bv 8 0].
  Proof. clear. intros m t MI [-> | ->]; (apply jt1_read_lit; [exact MI | lia | vm_compute; reflexivity]). Qed.
  Lemma conv_type_dbl : forall t, conv_type t = Some T_DBL -> False.
  Proof.
    clear. intros t CT. unfold conv_type, T_PTR, T_INT, T_UINT, T_DBL in CT.
    repeat match type of CT with (if ?c then _ else _) = _ => destruct c; [discriminate CT|] end. discriminate CT.
  Qed.

  Lemma dir_tyok_cases : forall d, dir_tyok d ->
    (d_ty d = T_PTR /\ d_t d = 115%Z) \/ (d_ty d = T_INT /\ (d_t d = 100 \/ d_t d = 105)%Z) \/ (d_ty d = T_UINT /\ (d_t d = 117 \/ d_t d = 120 \/ d_t d = 88)%Z) \/ (d_ty d = T_SIZET /\ d_t d = 117%Z).
  Proof.
    clear. intros d [[CT _] | [Ht Hty]]; [|right; right; right; auto].
    unfold conv_type in CT.
    repeat match type of CT with (if ?c then _ else _) = _ => destruct c eqn:?; [injection CT as <-|] end; try discriminate CT;
    repeat match goal with E : (_ || _) = true |- _ => apply orb_true_iff in E; destruct E as [E|E] | E : (_ =? _) = true |- _ => apply Z.eqb_eq in E end;
      auto 10.
  Qed.

  Lemma fl_shl50 : forall fl, (0 <= fl < 131072)%Z ->
    (Z.land (Z.shiftl fl 50) 18446744073709551615 < 9223372036854775808 <-> Z.land fl 8192 = 0)%Z.
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_printf_core_common ()) [] "#$>vp%1p%2p%3p'2g0000S10g000NS11g000iS12g001ES13f0O!s2$cS14f0g005IS15g00fBS16Q!s%Rg005gS17O1O1S18O1!s$%S19!s1'!s7':!s1,;O1O2!tT$3US1<Q10g01JnS1=f1g01CNS1>Q15!t0$!t$&?!s6%g00e]S1@!tN'@!sG+A!t''BO1S1CO2S1DO2S1E!t+%T6S1FQ14g01TOS1Gf0!sw$@!s%~!s%~!s%%!up&H!w01!s$~!s$2S1IO1S1JO1S1KO2!wx'!s%~!s%O;!u7E!s$CS1L!sC?MO1S1N!{-$6LS1OQ10Q1Gf!v#%:O1S1PO2Q13O3O2i201zpB0120Q!{X$Q1=Q1>Q!{?&@Q1AO1S1QO1S1RO2S1Sg014mS1Tg014PS1Uf1Q1SO2Q1?O2O2S1V!sk$FQ14Q1GQ1=f2Q!{X%WQ!wT%NO2Q!tc$f0!tS&!tN1TQ1E!tQ-9O1S1XO2S1YO2S1Z!t,+f0!sr-!u,$S!sc$Uf2!t`/!t2$S1[!t5'g01Tm!tl$Z!sf$S1\Q1[pB1000!sr'V!s[&]!sN$TQ1WQ1Y!u2&!sP'\g01UHS1^!t=&g016RS1_!sj'S!sj&`O1S1a!uh&3g00M^S1b!t~'Uf3!sd$O2Q1T!s2+O3!t4%g01UiS1c!s?&!t\$!s1%S1dQ11Q12!s7$Tf4!s<&e!sL&e!sp&!sn+VPS1f!sM&!sH$!tn$2S1g!sn$!s7%Tf5!sn&hO2!t'$h!sL$!sn-W7S1i!sM&Q1`!ud'Uf6!s9&3!u3-W]S1j!s@+!sS+Tf7!s9$f7!sR'Q1U!s:&!sG&8!s3,^f1!x9$S1kQ!v},?!v}&lO1!vz&2Q!vu&?!xr&!xm&T!s2+!t<'S1mQ1c!s=&S1n!vv'!s4$o!vv0!s<'p!vT&p!sq&!so'qQ1f!sK+r!sI$!th$2!vt'?!wd&!sG$s!vt&s!vt0S1tQ1i!sK+uQ1l!vu,5!s<$!vu-S1vQ1j!s>&S1w!sT-Tf6!s<$f6!sS,x!wb&!sS$y!wE,!s6$z!w#%Q1=f@!}\$!{M&!w++Y!w+&{O1S1|!|y+fA!~2&}!w:'YQ1UQ1}!sf$!w;$!s3,!xR,c!s;'!w7'!~0$~!w7/Q1=fB!t'%20!sG%21!sW%21!sw&!su'fQ!sI&!su$!ty$2S2!w@+Y!su&C!su&!t>&24!wK%24!wK0Q1iQ!sI&Q1{!wF+Q1=fD!sg&5!sD&!wQ+Q1jQ!s<+!sZ+!tC$E!sZ&6!sD%26!{P-Q!s<'!sT+F!wC/0g01EPS27!yS$RO2S28Q1o!vA'!s7$9Q1d!sv%!xV&2:!sF'?O2S2;g01F8S2<g01FTS2!{|%Rf1O3pB0000i212HapB0121S2>Q2;Q2<!si'S!v3'pB1!sF$?Q!t\&CO2S2@!t\-!s7$A!x>'D!s_-!td$B!t#&!tO&C!tO,!tI'C!tI1D!tI3D!tI'XO2S2E!tI-!s7$FQ1~!tA1G!tA1X!tA5H!tA1Y!tA3Ip-0!wb$!s%3g007dS2Jg00VnS2Kg01QDS2Lg00ZWS2M!sI%GiS2NO2S2OQ!sA$XFS2P!xE%XCS2Q!s1&lS2R!s}$!sR$SQ2OO3Q!sO$Q!sJ$Q!sE&KO2S2TQ!t+'9WS2UQ!s%?NO1O1S2VO1S2WO1S2XO1S2YO1S2ZO1S2[O1S2\O1S2]O1S2^O2S2_!tJ'g00XoS2`!s1%YXS2a!s1%Z9S2bQ1JO1O2!t[%Q2]O2S2c!u,,`!s+$a!s+$bQ1M!sR/ZO2S2d!uY95Q1LO1O2S2e!sU'!}`$fO3!sO46!s%~!s%]J!#Bn<!s$p!vm+WO2S2gO3!s$,Q2LQ!z1$!w$'!sO%UQ2^O1S2hO2S2i!wp:!wD&jQ!w9%!s`%!|n$k!t%+!s_%O!sD'\O2S2lO3S2m!sE1!s/%iQ2_!td2!s^%[O2S2ng00WZS2o!x|:I!ua%!{x4T!uL-NO1O2!sG,f!uQ:I!vT/!|/%h!vi%!ys,eQ2i!vg,g00[@S2pO2!s$3Q2JQ2K!uI'oQ2mQ!sM%g00GIS2qQ2KO1!sj&6fS2r!s7$g00[lS2s!t:$s!|]%\JS2tQ10f4O2f2Q!s2%6O2O4f1!sK%!s:&5O2f3!s2&7O2O4O4S2ug00]FS2vQ10!t-$]dS2wg00^HS2x!s;'_3S2yg00_RS2zQ2zg00`2S2{Q2wQ!sL&Q2yQ!sB$Q2{g00b>S2|!sB;bS2}!u3%fgS2~!wr$3O2S30g017NS31g01G8S32!u4$!sG%?O2S33g01<?S34Q19O1O3S35O4g00gJS36O7S37g00gjS38Q2z!u1$a6S39!tW7Q!tn9Q!ti$Q30g00meS3:g00cMS3;!tS$!#QJ%2S3<O4Q36O7g00aZ!so7f9O6S3=O7O8Q!t]&!vM:!vd<1YUS3>!u3V5g00d0S3?Q30!tv&O6S3@!tW,!se>g01R0S3A!sp$!um%6!um+BQ!w[%33Q34Q1B!zc%S3CQ3?g00e:S3D!sF$!se%5!sh'HO2S3EO3Q3<O3!ta'!v7Z!x$CQ31Q3!t3'!t1+!xtYQ3:!u9'7O2S3F!s}'!s^AF!tR0!ua^!xmX3Q!xh3G!xhH!u`'8O2S3H!sk$!x;/3!sF'AO2S3IO3Q3F!x;~!x;-!z1/Q!~V%J!tF&S3K!xQm@!{Q+!{S$L!x[IL!tr$J!x[~!x[?J!x[4M!x[JB!xP4JQ3HO3Q3L!xEO!t2@<Q31!#7h&NO2S3N!}N3!sfA!tf+FO!{<28!s$/g00hL!sn,{O2S3Og00hnf0f2g00IAg00i`S3Pg00j@S3QO2Q1OQ!s6%`f0f2O2Q3QO3dg00kL!u#$3f1O3O4S3Ri224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x!#[|$6i274__x3!s4$7i284__x4!s4$8i294__x5!s4$9i2:4__x6!s4$:i2;4__x7!s4$;i2<4__p!t0%<!#K,:Q!#Rq,f3O2S3Sf8!#Q^+{g01Z9S3T!#L`%3U!#TF+!#MX$S3V!#TF'f!~u$Wf4!#T7-oQ11Q3SQ14!#Wb%!t+,lQ!t#,X!#YP%7!#YP'f9O2!sq1!#\u+f9O2Q14f9!#\i/Q1`!sx-Y!sx3S!sx$:!sx/4f8!#`g3f7O2S3Z!#W4$3[!#OX-!s+D125!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<f!tO$7Q1YO2f8f?fEfFf7fNf>f<f=fCfDfJfKfLO?i2=7__arith!yU$=i2>7__sat15!s7$>i2?!s7&6!s7$?i2@!s7&7!s7$@i2A!s7&8!s7$Ai2B!s7&9!s7$Bi2C!s7%20!s7$Ci2D2r1!s2$Di2E2q!s2%Ei2F3H14!s3$Fi2G3H13!s3$Gi2H3H12!s3$Hi2I3H1!sZ%Ii2J3H1!t#%Ji2K2r!s2%Ki2L2q!s2%Li2M2H!t\%Mi2N2H!ty%Ni2O2H!u>%Oi2P2H!u[%Pi2Q2H!ux%Qi2R1r!s1$Ri2S1q!s1$Si2T2H!tx%Ti2U2H!tw%Ui2V2H!tv%Vi2W2H!tu%Wi2X2H!t\%Xi2Y1H!|M$YQ1]Q1^!#er+!#]5&!{c-Q1U!s5$!#]''!s3+!#]'-!s;&Q!#\x44!|]&\!#\%$3]!#\Z$3]!#\x3!sI&Q!#\m45!sj&^!sj&_!#\m$3_!#\m3!sI&!#\m26!sg&`!#\m6!s<+!#\m07!sZ&a!sD%3a!#\m-!s<'!sT+8!#\m/Q1^!}z&Q!#i-':Q!#i%-:!~@&Q1T!s2+!vo-!s:&Q!#hq1;!#h%$3b!vc&b!#3-1f!sH&Q!#ha1<!s^&c!vW&c!vW3!sH&!#h\/=!#h\2Q1j!s;+!#hW,>!#hW$>!v>-!s:&!sG&?!s3,kQ1mQ1nQ1qQ1rQ1tQ1uQ1vQ1wQ1xQ!#e2%zQ10Q28Q2:Q2>Q2?Q2@Q2BQ2CQ2DQ2EQ2GQ2HQ!#\Q<!#Pq,!#R,-jQ2k!#RJ+g!#R-&VO2!#TN4n!s70!#S`-PO2S3d!#S^/!#S41:!#Ay$eQ!#Zu$!sD27!#SR$g!#Vo0!#Ts:!#Y4LM!#X@<S3f!#XG&!#^^95Q!sI$2Q2i!sG3SQ!#]4-!s:+l!uu23eQ!#]04SQ!#\m,3d!wF$!s$/Q!#Uw-Q!#UQ'Q!#UJ%Q2uQ!#TM%!#D}R!#IlJL!#Ia6!#Nkj!#HnhI!#HYHI!#HYk!#Gk_LO3Q3I!vZf!#QuC3=!#Q@G5!v0f!#V<HQ3C!v045!#Ju%F!#Juk!w0+<!#J51!trJ!v4%N!#Jj5Q3OQ3RpB212!#?#$!#?9$!#Ho$!#Hg$!#H_$!#HW$8!#Hy$!#Hq$!#Hi$!#HaA!#G2'5!#G2+7O2f3!#G297O2!#Dw%!#;&-!#F~'4Q1bQ3Zf8!se/~Q11f;Q14f4!#?F0!#IX'3`!s^$Wf5!s^-3[Q14f6!$$',!s+D!#G9S!uJ$EO2f8f>f?!#G9%E!#G7/>!w8$=!s+$!s2%?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$!xp%S!s+$T!s+$U!s+$V!s+$W!s+$X!#Dl$O!$,u$Eg01ZVQ1XO1O2g01[4Q1EQ1X!#7x&Q!#fB+\hS3g!zZ&!#8$&!#5ZD!#SL%XO2!{R+!zi9Q2Ff!#Fc$=O3O6Q1G!$0$%g01[Wf1Q1R!tc3Q!t^]R!t^F9!t^/g01\of1Q1C!t`$]O!s2$!t`nC!t`FA!t`/i2Z3Hfl!x=$Zi2[2!s2&[o").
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
  Lemma implM_eq_ms : forall {X} (c : M St X) s Q ms ms', ms = ms' -> implM bsegs c s Q ms' -> implM bsegs c s Q ms.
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
    SINK m st -> munch Wc m m' -> wmono bsegs m m' ->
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
  Lemma ictx_W : forall m m', ictx m -> munch W m m' -> wmono bsegs m m' -> ictx m'.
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
    intros m m' w a H MU. destruct a as [s| |i|u|u|d]; cbn in H |- *; try exact H.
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
    rw_cells bsegs m (q + -544) (lo_cells pfx s2s za pl plp l10n alo ahi j128) ->
    rw_cells bsegs m (q + -544) (lo_cells14 pfx s2s za pl plp l10n) /\
    rw_cells bsegs m (q + -544 + 112) [C8 alo; C8 ahi] /\ rw_cells bsegs m (q + -544 + 128) [CB 24 j128].
  Proof.
    clear. intros. unfold lo_cells in H.
    apply (proj1 (rw_cells_app bsegs m _ [_;_;_;_;_;_;_;_;_;_;_;_;_;_] _)) in H. destruct H as [H1 H2]. cbn [cells_size csize Nat.add app] in H2.
    change (Z.of_nat 112) with 112%Z in H2.
    apply (proj1 (rw_cells_app bsegs m _ [_;_] _)) in H2. destruct H2 as [H2 H3]. cbn [cells_size csize Nat.add app] in H3.
    change (Z.of_nat 16) with 16%Z in H3.
    split; [exact H1|]. split; [exact H2|]. replace (q + -544 + 128)%Z with (q + -544 + 112 + 16)%Z by lia. exact H3.
  Qed.
  Lemma lo_join : forall m pfx s2s za pl plp l10n alo ahi j128,
    rw_cells bsegs m (q + -544) (lo_cells14 pfx s2s za pl plp l10n) ->
    rw_cells bsegs m (q + -544 + 112) [C8 alo; C8 ahi] -> rw_cells bsegs m (q + -544 + 128) [CB 24 j128] ->
    rw_cells bsegs m (q + -544) (lo_cells pfx s2s za pl plp l10n alo ahi j128).
  Proof.
    clear. intros. unfold lo_cells.
    apply (proj2 (rw_cells_app bsegs m _ [_;_;_;_;_;_;_;_;_;_;_;_;_;_] _)). split; [exact H|]. cbn [cells_size csize Nat.add app].
    change (Z.of_nat 112) with 112%Z.
    apply (proj2 (rw_cells_app bsegs m _ [_;_] _)). cbn [cells_size csize Nat.add app]. change (Z.of_nat 16) with 16%Z. split; [exact H0|].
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
    rw_cells bsegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] ->
    va_area m VA slots -> nth_error slots (Z.to_nat k) = Some slot -> (0 <= k)%Z ->
    rw_cells bsegs m (q + -544 + 112) [C8 x; C8 y] ->
    stk bsegs m lo (q + -544) ->
    mem_inv bsegs m ->
    (ty = T_PTR \/ ty = T_INT \/ ty = T_UINT \/ ty = F_pop_arg.T_SIZET)%Z ->
    evt bsegs (fun ms' => exists t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' Ft' m',
                 ms' = MS (mkR ra' SPv gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                          Ft' (ret_pc ra') fc None m' (seg_rom bsegs)
                 /\ munch [(q + -544 - 16, q + -544); (AP, AP + 8); (q + -544 + 112, q + -544 + 112 + 16)]%Z m m'
                 /\ wmono bsegs m m' /\ mem_inv bsegs m'
                 /\ stk bsegs m' lo (q + -544)
                 /\ rw_cells bsegs m' AP [C8 (Z_to_bv 64 (VA + 8 * (k + 1)))]
                 /\ rw_cells bsegs m' (q + -544 + 112) [C8 (F_pop_arg.pop_arg_lo ty slot); C8 (F_pop_arg.pop_arg_hi ty slot y)]
                 /\ Fokd Ft Ft')
      (MS (mkR ra' SPv gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 a0v) (Z_to_bv 64 ty) (Z_to_bv 64 AP) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          Ft (Z_to_bv 64 0xbf2f8) fc None m (seg_rom bsegs)).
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
    stk bsegs m lo (q + -544) ->
    bytes_at bsegs m P buf ->
    memchr_ok P 0 n buf ->
    mem_inv bsegs m ->
    (P + Z.of_nat (length buf) <= lo \/ q <= P)%Z -> (0 < P < 2^64)%Z -> (0 <= n < 2^40)%Z ->
    munch W m0 m -> wmono bsegs m0 m -> chkr m0 P L -> (0 < L)%Z -> (strnlen_chk n buf <= L)%Z ->
    evt bsegs (fun ms' => exists t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m',
                 ms' = MS (mkR ra' SPv gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (strnlen_res n buf)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                          Ft (ret_pc ra') fc None m' (seg_rom bsegs)
                 /\ munch [(q + -544 - 4384, q + -544)]%Z m m'
                 /\ wmono bsegs m m' /\ mem_inv bsegs m'
                 /\ stk bsegs m' lo (q + -544)
                 /\ bytes_at bsegs m' P buf)
      (MS (mkR ra' SPv gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 P) (Z_to_bv 64 n) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          Ft (Z_to_bv 64 0x47388) fc None m (seg_rom bsegs)).
  Proof using HA0 RIP SEP_F SEP_B HAP LO GLO QHI.
    clear SFR SFL TOK HOUT HF.
    intros until L. intros ST BUF OK MI SEP P0 Hn MU WM CK L0 LC.
    pose proof hsh as HSH. pose proof HA0 as (_ & IC0 & _).
    pose proof (ictx_W m0 m IC0 MU WM) as (_ & _ & ICS & M2S).
    pose proof (chkr_W m0 m P L CK MU) as CKm.
    assert (CH0 : (0 <= strnlen_chk n buf)%Z) by (unfold strnlen_chk, memchr_chk; destruct (find_byte 0 (firstn (Z.to_nat n) buf)); lia).
    pose proof (chkr_chk_ok m P _ (chkr_sub m P L P (strnlen_chk n buf) CKm (Z.le_refl P) ltac:(lia) CH0)) as CHK.
    pose proof CKm as (_ & _ & (RIM & _)).
    unfold PC_DEPTH, GLOBALS_TOP, region_in_mem, kLowMemEnd, kHighShadowEnd, kHighMemEnd in *.
    pose proof (bytes_at_bound _ _ _ _ BUF) as BB.
    assert (Eq : bv_unsigned SPv = (q + -544)%Z) by (apply unsigned_lit; lia).
    zstep.
    eapply evt_mono.
    { eapply (istrnlen_spec RIP ra' SPv gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 P) (Z_to_bv 64 n) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 Ft fc m P n buf lo);
        rewrite ?Eq.
      all: first [reflexivity | exact ST | exact BUF | exact OK | exact MI | exact ICS | exact M2S | exact CHK | exact hsh | lia]. }
    cbv beta. intros ms' PS. unfold istrnlen_post in PS. rewrite !Eq in PS.
    destruct PS as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MU' & WM' & MI' & ST').
    repeat (lazymatch goal with |- ex _ => eexists end).
    split; [reflexivity|]. split; [exact MU'|]. split; [exact WM'|]. split; [exact MI'|]. split; [exact ST'|].
    eapply bytes_at_transport; [exact BUF | exact MU' | cbn [disjoint_from]; lia].
  Qed.

  Definition memset_postq (ra' : word) (Ft : bvmap 5 word) (fc : fcsr0) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (D C N : Z) (m : word -> option byte) : machine_state -> Prop :=
    fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
      ms' = MS (mkR ra' SPv gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               Ft (ret_pc ra') fc None m' (seg_rom bsegs)
      /\ munch [(D, D + N); (q + -544 - 2224, q + -544)]%Z m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' D [CB (Z.to_nat N) (repeat (Z_to_bv 8 (C mod 256)) (Z.to_nat N))]
      /\ stk bsegs m' lo (q + -544).
  Lemma memset_callq : forall ra' t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (D C N : Z) (junk : list byte),
    rw_cells bsegs m D [CB (Z.to_nat N) junk] ->
    mem_inv bsegs m ->
    (0 <= D)%Z -> (0 <= N < 2^64)%Z -> (D + N <= 2^64)%Z -> (0 <= C < 2^64)%Z ->
    stk bsegs m lo (q + -544) -> munch W m0 m -> wmono bsegs m0 m -> (q + -544 <= D)%Z -> (D + N <= q)%Z -> (0 < N)%Z ->
    evt bsegs (memset_postq ra' Ft fc s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 D C N m)
      (MS (mkR ra' SPv gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 C) (Z_to_bv 64 N) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          Ft (Z_to_bv 64 0x56ee0) fc None m (seg_rom bsegs)).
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
               Ft (ret_pc ra') fc None m' (seg_rom bsegs)
      /\ munch [(lo, q + -544); (Fp, Fp + 232); (B, B + BS)]%Z m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ stk bsegs m' lo (q + -544)
      /\ SINK m' st'
      /\ ssp_cells m' canary
      /\ bytes_at bsegs m' S (zb bs).
  Lemma out_callq : forall ra' t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (st : St) (S L : Z) (bs : list Z),
    SINK m st -> bytes_at bsegs m S (zb bs) -> Forall (fun c => 0 <= c < 256)%Z bs -> L = zlength bs ->
    stk bsegs m lo (q + -544) -> ssp_cells m canary -> mem_inv bsegs m ->
    (0 <= S)%Z -> (S < 2^64)%Z ->
    (S + zlength bs <= lo \/ q + -544 <= S)%Z -> (S + zlength bs <= Fp \/ Fp + 232 <= S)%Z -> (S + zlength bs <= B \/ B + BS <= S)%Z ->
    (zlength bs < 2^31)%Z ->
    munch W m0 m -> wmono bsegs m0 m -> chkr m0 S (zlength bs) ->
    implM bsegs (OUT bs) st (out_postq ra' Ft fc s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 S bs m)
      (MS (mkR ra' SPv gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 S) (Z_to_bv 64 L) FPv a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          Ft (Z_to_bv 64 0xbdf08) fc None m (seg_rom bsegs)).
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
               Ft' (ret_pc ra') fc' None m' (seg_rom bsegs)
      /\ munch [(lo, q + -544); (Fp, Fp + 232); (B, B + BS)]%Z m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ frm0 fc' /\ Fokd Ft Ft'
      /\ stk bsegs m' lo (q + -544)
      /\ SINK m' st'
      /\ ssp_cells m' canary.
  Lemma fp_callq : forall ra' t0 t1 t2 s0 s1 (a1 a2 a7 : word) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (st : St) (y w p fl t : Z),
    fpcall_stmt Fp B BS SINK TOPOK OUTFP (y, w, p, fl, t) ->
    SINK m st -> y = (bv_unsigned a1 + 2^64 * bv_unsigned a2)%Z -> bv_unsigned a7 <> 5%Z ->
    (-2^31 <= w <= 1)%Z -> (-2^31 <= p < 2^20)%Z -> (0 <= fl < 2^32)%Z -> (0 <= t < 256)%Z -> Z.lor t 32 <> 97%Z ->
    stk bsegs m lo (q + -544) -> ssp_cells m canary -> mem_inv bsegs m -> frm0 fc ->
    implM bsegs (OUTFP y w p fl t) st (fp_postq ra' Ft s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m)
      (MS (mkR ra' SPv gp tp t0 t1 t2 s0 s1 FPv a1 a2 (Z_to_bv 64 w) (Z_to_bv 64 p) (Z_to_bv 64 fl) (Z_to_bv 64 t) a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          Ft (Z_to_bv 64 0xbf500) fc None m (seg_rom bsegs)).
  Proof.
    clear SFR SFL HOUT HF.
    intros until t. intros FPC HS Hy H7 Hw Hp Hfl Ht Hta ST SSP MI FRM. unfold PC_DEPTH, GLOBALS_TOP in *.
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
        [ match goal with H : ro_cells _ _ 825088 _ |- _ => exact H end
        | match goal with H : ro_cells _ _ 6442328 _ |- _ => exact H end ]
      | match goal with H : mem_inv _ _ |- _ => exact H end
      | | | | | |
      | match goal with H : munch _ m0 _ |- _ => exact H end
      | match goal with H : wmono _ m0 _ |- _ => exact H end
      | chk0_tac ]
    | cbv beta ].

  Ltac out_ret m :=
    let st' := fresh "st" in intros [] st'; post_call bsegs m;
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
      rw_cells bsegs m (q + -544) (lo_cells pfx s2s za pl plp l10n alo ahi j128) ->
      rw_cells bsegs m (q + -392) [CB 24 digs] ->
      rw_cells bsegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells bsegs m AP [C8 apv] ->
      frm0 fc -> Fok Ft -> (0 <= r <= INT_MAX)%Z ->
      evt bsegs (POST r st)
        (MS (mkR x1 SPv gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 r) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbf2a4) fc None m (seg_rom bsegs)).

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
         evt bsegs Q
           (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) (Z_to_bv 64 (A + i + n)) a1 a2 x13 x14 x15 x16 x17
                    (Z_to_bv 64 (2147483647 - cnt')) (Z_to_bv 64 cnt') x20 (Z_to_bv 64 (A + i + n)) (Z_to_bv 64 n) (Z_to_bv 64 (A + i)) x24 x25 (Z_to_bv 64 n) x27 x28 x29 x30 x31)
               Ft (Z_to_bv 64 0xbe5f0) fc None m (seg_rom bsegs))) ->
      evt bsegs Q
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) (Z_to_bv 64 (znth fmt i)) x11 x12 x13 x14 x15 x16 x17
                 x18 (Z_to_bv 64 cnt') x20 x21 x22 (Z_to_bv 64 (A + i)) x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbe594) fc None m (seg_rom bsegs)).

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
         evt bsegs Q
           (MS (mkR x1 SPv gp tp (Z_to_bv 64 75913) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 (Z_to_bv 64 c') (Z_to_bv 64 (A + k')) a3 a4 a5 (Z_to_bv 64 1) (Z_to_bv 64 32)
                    x18 x19 x20 x21 x22 x23 (Z_to_bv 64 FL) x25 x26 x27 x28 x29 x30 x31)
               Ft (Z_to_bv 64 0xbe6a8) fc None m (seg_rom bsegs))) ->
      evt bsegs Q
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 75913) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 x11 x12 w3 (Z_to_bv 64 (A + p + k)) x15 (Z_to_bv 64 1) (Z_to_bv 64 32)
                 x18 x19 x20 x21 x22 x23 (Z_to_bv 64 fl) x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbe684) fc None m (seg_rom bsegs)).

  Definition S_WLOOP : Prop :=
    forall (x1 x5 x6 x7 x10 x12 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (Q : machine_state -> Prop)
           (pos acc w : Z) (s2 : list Z) (pfx s2s za pl plp alo ahi : word) (j128 : list byte),
      let _ := ctx_all in
      finv m -> rw_cells bsegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      (0 <= pos < zlength fmt)%Z -> (0 <= acc)%Z ->
      is_digit (znth fmt pos) = true -> getint (sfx pos) acc = Some (w, s2) -> s2 <> [] ->
      (forall (k2 : Z) (t0 t1 a1 a3 a4 a5 a6 a7 : word),
         (pos < k2 < zlength fmt)%Z -> s2 = sfx k2 -> is_digit (znth fmt k2) = false -> (0 <= w <= INT_MAX)%Z ->
         evt bsegs Q
           (MS (mkR x1 SPv gp tp t0 t1 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 a1 (Z_to_bv 64 (A + k2)) a3 a4 a5 a6 a7
                    x18 x19 x20 x21 (Z_to_bv 64 w) x23 x24 x25 x26 x27 x28 x29 x30 x31)
               Ft (Z_to_bv 64 0xbe7d8) fc None m (seg_rom bsegs))) ->
      evt bsegs Q
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 (Z_to_bv 64 (znth fmt pos + -48)) x12 (Z_to_bv 64 (A + pos)) x14 x15 x16 x17
                 x18 x19 x20 x21 (Z_to_bv 64 acc) x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbe73c) fc None m (seg_rom bsegs)).

  Definition S_WIDTH : Prop :=
    forall (x1 x5 x6 x7 x10 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (Q : machine_state -> Prop)
           (k1 w : Z) (s2 : list Z) (pfx s2s za pl plp alo ahi : word) (j128 : list byte),
      let _ := ctx_all in
      finv m -> rw_cells bsegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      (0 <= k1 < zlength fmt)%Z ->
      getint (sfx k1) 0 = Some (w, s2) -> s2 <> [] ->
      (forall (k2 : Z) (t0 t1 a1 a3 a4 a5 a6 a7 : word),
         (k1 <= k2 < zlength fmt)%Z -> s2 = sfx k2 -> is_digit (znth fmt k2) = false -> (0 <= w <= INT_MAX)%Z ->
         evt bsegs Q
           (MS (mkR x1 SPv gp tp t0 t1 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 a1 (Z_to_bv 64 (A + k2)) a3 a4 a5 a6 a7
                    x18 x19 x20 x21 (Z_to_bv 64 w) x23 x24 x25 x26 x27 x28 x29 x30 x31)
               Ft (Z_to_bv 64 0xbe7d8) fc None m (seg_rom bsegs))) ->
      evt bsegs Q
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 (Z_to_bv 64 (znth fmt k1)) (Z_to_bv 64 (A + k1)) x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbe6f0) fc None m (seg_rom bsegs)).

  Definition S_PLOOP : Prop :=
    forall (x1 x6 x7 x10 x13 x14 x15 x18 x19 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (Q : machine_state -> Prop)
           (pos acc p : Z) (s3 : list Z) (pfx s2s za pl plp alo ahi : word) (j128 : list byte),
      let _ := ctx_all in
      finv m -> rw_cells bsegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      (0 <= pos < zlength fmt)%Z -> (0 <= acc)%Z ->
      is_digit (znth fmt pos) = true -> getint (sfx pos) acc = Some (p, s3) -> s3 <> [] ->
      (forall (k3 : Z) (a1 a3 a4 : word),
         (pos < k3 < zlength fmt)%Z -> s3 = sfx k3 -> is_digit (znth fmt k3) = false -> (0 <= p <= INT_MAX)%Z ->
         evt bsegs Q
           (MS (mkR x1 SPv gp tp (Z_to_bv 64 1) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 a1 (Z_to_bv 64 (A + k3)) a3 a4 (Z_to_bv 64 (-58)) (Z_to_bv 64 58) (Z_to_bv 64 8)
                    x18 x19 x20 x21 x22 x23 x24 (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
               Ft (Z_to_bv 64 0xbe910) fc None m (seg_rom bsegs))) ->
      evt bsegs Q
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 1) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 (Z_to_bv 64 (znth fmt pos + -48)) (Z_to_bv 64 (A + pos)) x13 x14 x15 (Z_to_bv 64 10) (Z_to_bv 64 8)
                 x18 x19 x20 x21 x22 x23 x24 (Z_to_bv 64 acc) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbe89c) fc None m (seg_rom bsegs)).

  Definition S_PREC : Prop :=
    forall (x1 x5 x6 x7 x10 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (Q : machine_state -> Prop)
           (k2 k3 p : Z) (xp : bool) (pfx s2s za pl plp alo ahi : word) (j128 : list byte),
      let _ := ctx_all in
      finv m -> rw_cells bsegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      (0 <= k2 < zlength fmt)%Z ->
      ( (znth fmt k2 <> 46 /\ p = -1 /\ xp = false /\ k3 = k2)
        \/ (znth fmt k2 = 46 /\ xp = true /\ k2 + 1 < zlength fmt /\ znth fmt (k2 + 1) <> 42
            /\ getint (sfx (k2 + 1)) 0 = Some (p, sfx k3) /\ k2 + 1 <= k3 < zlength fmt) )%Z ->
      (forall (a1 a3 a4 : word),
         (-1 <= p <= INT_MAX)%Z ->
         evt bsegs Q
           (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 a1 (Z_to_bv 64 (A + k3)) a3 a4 (Z_to_bv 64 (-58)) (Z_to_bv 64 58) (Z_to_bv 64 8)
                    x18 x19 x20 x21 x22 x23 x24 (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
               Ft (Z_to_bv 64 0xbe910) fc None m (seg_rom bsegs))) ->
      evt bsegs Q
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 x11 (Z_to_bv 64 (A + k2)) x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbe7d8) fc None m (seg_rom bsegs)).

  Definition S_STATE : Prop :=
    forall (x1 x5 x6 x7 x11 x13 x14 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (Q : machine_state -> Prop)
           (k3 ty ps : Z) (n : nat),
      let _ := ctx_all in
      finv m -> (0 <= k3 < zlength fmt)%Z -> conv_state (sfx k3) = Some (ty, ps, n) ->
      (forall (a2 a3 : word),
         evt bsegs Q
           (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) (Z_to_bv 64 (-1)) (Z_to_bv 64 ty) a2 a3 x14 (Z_to_bv 64 (-58)) (Z_to_bv 64 58) (Z_to_bv 64 8)
                    x18 x19 x20 (Z_to_bv 64 (A + k3 + Z.of_nat n)) x22 x23 x24 x25 x26 (Z_to_bv 64 ps) x28 x29 x30 x31)
               Ft (Z_to_bv 64 0xbe990) fc None m (seg_rom bsegs))) ->
      evt bsegs Q
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) (Z_to_bv 64 (-1)) x11 (Z_to_bv 64 (A + k3)) x13 x14 (Z_to_bv 64 (-58)) (Z_to_bv 64 58) (Z_to_bv 64 8)
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbe910) fc None m (seg_rom bsegs)).

  Definition S_DIR : Prop :=
    forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (Q : machine_state -> Prop)
           (i : Z) (d : dir) (rest : list Z) (pfx s2s za pl plp alo ahi : word) (j128 : list byte),
      let _ := ctx_all in
      finv m -> rw_cells bsegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      (0 <= i)%Z -> (i + 1 <= zlength fmt)%Z ->
      parse_dir (sfx (i + 1)) = Some (d, rest) ->
      (forall (k4 : Z) (a2 a3 a4 t1 : word),
         (i + 1 < k4 <= zlength fmt)%Z -> rest = sfx k4 -> znth fmt (k4 - 1) = d_t d ->
         (0 <= d_fl d < 131072)%Z -> (0 <= d_w d <= INT_MAX)%Z -> (-1 <= d_p d <= INT_MAX)%Z ->
         evt bsegs Q
           (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z (d_xp d))) t1 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                    (Z_to_bv 64 (-1)) (Z_to_bv 64 (d_ty d)) a2 a3 a4 (Z_to_bv 64 (-58)) (Z_to_bv 64 58) (Z_to_bv 64 8)
                    x18 x19 x20 (Z_to_bv 64 (A + k4)) (Z_to_bv 64 (d_w d)) x23 (Z_to_bv 64 (d_fl d)) (Z_to_bv 64 (d_p d)) x26 (Z_to_bv 64 (dir_ps d)) x28 x29 x30 x31)
               Ft (Z_to_bv 64 0xbe990) fc None m (seg_rom bsegs))) ->
      evt bsegs Q
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 x11 x12 x13 x14 x15 x16 x17
                 x18 x19 x20 (Z_to_bv 64 (A + i)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbe614) fc None m (seg_rom bsegs)).

  Definition S_END : Prop :=
    forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (st : St) (r : Z)
           (pfx s2s za pl plp l10n alo ahi : word) (j128 digs pad : list byte) (apv : word),
      let _ := ctx_all in
      finv m ->
      rw_cells bsegs m (q + -544) (lo_cells pfx s2s za pl plp l10n alo ahi j128) ->
      rw_cells bsegs m (q + -392) [CB 24 digs] ->
      rw_cells bsegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells bsegs m AP [C8 apv] ->
      frm0 fc -> Fok Ft -> (0 <= r <= INT_MAX)%Z ->
      evt bsegs (POST r st)
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 r) FPv x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbf14c) fc None m (seg_rom bsegs)).

  Definition S_HEAD (fuel : nat) : Prop :=
    forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (st : St) (i cnt l k : Z) (args : list parg)
           (pfx s2s za pl plp alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells bsegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      rw_cells bsegs m (q + -392) [CB 24 digs] ->
      rw_cells bsegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells bsegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS SINK TOPOK OUTFP) (fp_calls fuel (sfx i) args) ->
      frm0 fc -> Fok Ft ->
      (0 <= i)%Z -> (0 <= cnt)%Z -> (0 <= l)%Z -> (cnt + l <= INT_MAX)%Z ->
      implM bsegs (printf_loop OUT OUTFP fuel (sfx i) args (cnt + l)) st POST
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 x11 x12 x13 x14 x15 x16 x17
                 x18 (Z_to_bv 64 cnt) FPv (Z_to_bv 64 (A + i)) x22 x23 x24 x25 (Z_to_bv 64 l) x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbe578) fc None m (seg_rom bsegs)).

  Definition S_CONV : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x6 x7 x12 x13 x14 x23 x26 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (st : St) (i4 k c : Z) (d : dir) (a : parg) (args : list parg)
           (pfx s2s za pl plp alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells bsegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      rw_cells bsegs m (q + -392) [CB 24 digs] ->
      rw_cells bsegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells bsegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS m0 lo q AP (skipn (Z.to_nat k) slots) (a :: args) ->
      match a with PA_g dd =>
        fpcall_stmt Fp B BS SINK TOPOK OUTFP
          (dd, d_w d, d_p d, (if Z.land (d_fl d) LEFT_ADJ =? 0 then d_fl d else Z.land (d_fl d) (Z.lnot ZERO_PAD))%Z, d_t d)
      | _ => True end ->
      Forall (fpcall_stmt Fp B BS SINK TOPOK OUTFP) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (1 <= i4 <= zlength fmt)%Z -> znth fmt (i4 - 1) = d_t d -> dir_tyok d ->
      (0 <= d_fl d < 131072)%Z -> (0 <= d_w d <= INT_MAX)%Z -> (-1 <= d_p d <= INT_MAX)%Z ->
      ((d_xp d = false /\ d_p d = -1) \/ (d_xp d = true /\ 0 <= d_p d <= INT_MAX))%Z ->
      (0 <= c <= INT_MAX)%Z ->
      implM bsegs (cnt' <- conv OUT OUTFP c d a ;; printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z (d_xp d))) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 (Z_to_bv 64 (-1)) (Z_to_bv 64 (d_ty d)) x12 x13 x14 (Z_to_bv 64 (-58)) (Z_to_bv 64 58) (Z_to_bv 64 8)
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 (d_w d)) x23 (Z_to_bv 64 (d_fl d)) (Z_to_bv 64 (d_p d)) x26 (Z_to_bv 64 (dir_ps d)) x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbe990) fc None m (seg_rom bsegs)).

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
      rw_cells bsegs m (q + -544) (lo_cells (Z_to_bv 64 PFXA) s2s za (Z_to_bv 64 (zlength prefix)) plp (Z_to_bv 64 0) alo ahi j128) ->
      rw_cells bsegs m (q + -392) [CB 24 digs] ->
      rw_cells bsegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells bsegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS SINK TOPOK OUTFP) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      bytes_at bsegs m BA (zb body) -> Forall (fun c => 0 <= c < 256)%Z body -> body_loc BA (zlength body) -> (BA + zlength body < 2^64)%Z -> (zlength body <= INT_MAX)%Z ->
      (forall m', mem_inv bsegs m' -> bytes_at bsegs m' PFXA (zb prefix)) -> Forall (fun c => 0 <= c < 256)%Z prefix ->
      (68460 <= PFXA)%Z -> (PFXA + zlength prefix <= 68470)%Z -> (zlength prefix <= 2)%Z ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (-1 <= p <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      chkr m0 BA (zlength body) ->
      implM bsegs (cnt' <- conv_tail OUT c fl w p prefix body ;; printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 (Z_to_bv 64 (BA + zlength body)) x12 x13 x14 x15 x16 x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) (Z_to_bv 64 BA) (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbee14) fc None m (seg_rom bsegs)).

  Definition tregs (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s8 s9 t3 t4 t5 t6 : word) (i4 c w BA wq pq : Z) : bvmap 5 word :=
    mkR xra SPv gp tp t0 t1 t2 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) a0 a1 a2 a3 a4 a5 a6 a7
        s2 (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) (Z_to_bv 64 BA) s8 s9 (Z_to_bv 64 wq) (Z_to_bv 64 pq) t3 t4 t5 t6.
  Ltac mseq ::= cbv delta [mkR tregs]; repeat first [ reflexivity | zl | progress f_equal ].
  Definition tinv (m : word -> option byte) (st : St) (k i4 : Z) (args : list parg) (fuel : nat)
      (PFXA fl n pl pq BA : Z) (prefix body : list Z) (alo ahi : word) (j128 digs pad : list byte) : Prop :=
    finv m
    /\ rw_cells bsegs m (q + -544) (lo_cells (Z_to_bv 64 PFXA) (Z_to_bv 64 (Z.land fl 73728)) (Z_to_bv 64 n) (Z_to_bv 64 pl) (Z_to_bv 64 (pl + pq)) (Z_to_bv 64 0) alo ahi j128)
    /\ rw_cells bsegs m (q + -392) [CB 24 digs]
    /\ rw_cells bsegs m (q + -368) [CB 256 pad]
    /\ SINK m st /\ rw_cells bsegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] /\ (0 <= k)%Z
    /\ args_ok Fp B BS m0 lo q AP (skipn (Z.to_nat k) slots) args
    /\ Forall (fpcall_stmt Fp B BS SINK TOPOK OUTFP) (fp_calls fuel (sfx i4) args)
    /\ bytes_at bsegs m BA (zb body) /\ Forall (fun c => 0 <= c < 256)%Z body /\ body_loc BA n /\ (BA + n < 2^64)%Z /\ n = zlength body
    /\ (forall m', mem_inv bsegs m' -> bytes_at bsegs m' PFXA (zb prefix)) /\ Forall (fun c => 0 <= c < 256)%Z prefix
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
      implM bsegs (mpad OUT 32 wq (pl + pq) (Z.lxor fl LEFT_ADJ) ;;; printf_loop OUT OUTFP fuel (sfx i4) args (c + wq)) st POST
        (MS (tregs xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (Z.land fl 73728)) s8 s9 t3 t4 t5 t6 i4 c w BA wq pq)
            Ft (Z_to_bv 64 0xbf030) fc None m (seg_rom bsegs)).

  Definition S_T5 : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 s9 t3 t4 t5 t6 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (st : St) (k i4 c w wq pq : Z) (args : list parg)
           (PFXA fl n pl BA : Z) (prefix body : list Z) (alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      tinv m st k i4 args fuel PFXA fl n pl pq BA prefix body alo ahi j128 digs pad ->
      frm0 fc -> Fok Ft -> (0 <= c)%Z -> (0 <= w <= wq)%Z -> wq = Z.max w (pl + pq) -> (c + wq <= INT_MAX)%Z ->
      implM bsegs (OUT body ;;; mpad OUT 32 wq (pl + pq) (Z.lxor fl LEFT_ADJ) ;;; printf_loop OUT OUTFP fuel (sfx i4) args (c + wq)) st POST
        (MS (tregs xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (Z.land fl 73728)) s8 s9 t3 t4 t5 t6 i4 c w BA wq pq)
            Ft (Z_to_bv 64 0xbf014) fc None m (seg_rom bsegs)).

  Definition S_T4 : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 t3 t4 t5 t6 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (st : St) (k i4 c w wq pq : Z) (args : list parg)
           (PFXA fl n pl BA : Z) (prefix body : list Z) (alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      tinv m st k i4 args fuel PFXA fl n pl pq BA prefix body alo ahi j128 digs pad ->
      frm0 fc -> Fok Ft -> (0 <= c)%Z -> (0 <= w <= wq)%Z -> wq = Z.max w (pl + pq) -> (c + wq <= INT_MAX)%Z ->
      implM bsegs (mpad OUT 48 pq n 0 ;;; OUT body ;;; mpad OUT 32 wq (pl + pq) (Z.lxor fl LEFT_ADJ) ;;; printf_loop OUT OUTFP fuel (sfx i4) args (c + wq)) st POST
        (MS (tregs xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (Z.land fl 73728)) s8 (Z_to_bv 64 pq) t3 t4 t5 t6 i4 c w BA wq pq)
            Ft (Z_to_bv 64 0xbef90) fc None m (seg_rom bsegs)).

  Definition S_T3 : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 t3 t4 t5 t6 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (st : St) (k i4 c w wq pq : Z) (args : list parg)
           (PFXA fl n pl BA : Z) (prefix body : list Z) (alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      tinv m st k i4 args fuel PFXA fl n pl pq BA prefix body alo ahi j128 digs pad ->
      frm0 fc -> Fok Ft -> (0 <= c)%Z -> (0 <= w <= wq)%Z -> wq = Z.max w (pl + pq) -> (c + wq <= INT_MAX)%Z ->
      implM bsegs (mpad OUT 48 wq (pl + pq) (Z.lxor fl ZERO_PAD) ;;; mpad OUT 48 pq n 0 ;;; OUT body ;;; mpad OUT 32 wq (pl + pq) (Z.lxor fl LEFT_ADJ) ;;; printf_loop OUT OUTFP fuel (sfx i4) args (c + wq)) st POST
        (MS (tregs xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (Z.land fl 73728)) s8 (Z_to_bv 64 pq) t3 t4 t5 t6 i4 c w BA wq pq)
            Ft (Z_to_bv 64 0xbef08) fc None m (seg_rom bsegs)).

  Definition S_T2 : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 t3 t4 t5 t6 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (st : St) (k i4 c w wq pq : Z) (args : list parg)
           (PFXA fl n pl BA : Z) (prefix body : list Z) (alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      tinv m st k i4 args fuel PFXA fl n pl pq BA prefix body alo ahi j128 digs pad ->
      frm0 fc -> Fok Ft -> (0 <= c)%Z -> (0 <= w <= wq)%Z -> wq = Z.max w (pl + pq) -> (c + wq <= INT_MAX)%Z ->
      implM bsegs (OUT prefix ;;; mpad OUT 48 wq (pl + pq) (Z.lxor fl ZERO_PAD) ;;; mpad OUT 48 pq n 0 ;;; OUT body ;;; mpad OUT 32 wq (pl + pq) (Z.lxor fl LEFT_ADJ) ;;; printf_loop OUT OUTFP fuel (sfx i4) args (c + wq)) st POST
        (MS (tregs xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (Z.land fl 73728)) s8 (Z_to_bv 64 pq) t3 t4 t5 t6 i4 c w BA wq pq)
            Ft (Z_to_bv 64 0xbeeec) fc None m (seg_rom bsegs)).

  Definition S_T1 : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 t3 t4 t5 t6 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (st : St) (k i4 c w wq pq : Z) (args : list parg)
           (PFXA fl n pl BA : Z) (prefix body : list Z) (alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      tinv m st k i4 args fuel PFXA fl n pl pq BA prefix body alo ahi j128 digs pad ->
      frm0 fc -> Fok Ft -> (0 <= c)%Z -> (0 <= w <= wq)%Z -> wq = Z.max w (pl + pq) -> (c + wq <= INT_MAX)%Z ->
      Z.land fl 73728 = 0%Z ->
      implM bsegs (mpad OUT 32 wq (pl + pq) fl ;;; OUT prefix ;;; mpad OUT 48 wq (pl + pq) (Z.lxor fl ZERO_PAD) ;;; mpad OUT 48 pq n 0 ;;; OUT body ;;; mpad OUT 32 wq (pl + pq) (Z.lxor fl LEFT_ADJ) ;;; printf_loop OUT OUTFP fuel (sfx i4) args (c + wq)) st POST
        (MS (tregs xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 0) s8 (Z_to_bv 64 pq) t3 t4 t5 t6 i4 c w BA wq pq)
            Ft (Z_to_bv 64 0xbee6c) fc None m (seg_rom bsegs)).

  Definition S_INTC2 : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p argi : Z) (prefix body : list Z) (BA PFXA : Z)
           (s2s za plp ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells bsegs m (q + -544) (lo_cells (Z_to_bv 64 PFXA) s2s za (Z_to_bv 64 (zlength prefix)) plp (Z_to_bv 64 0) (Z_to_bv 64 argi) ahi j128) ->
      rw_cells bsegs m (q + -392) [CB 24 digs] ->
      rw_cells bsegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells bsegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS SINK TOPOK OUTFP) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      bytes_at bsegs m BA (zb body) -> Forall (fun c => 0 <= c < 256)%Z body -> (BA + zlength body = q + -368)%Z -> (zlength body <= 24)%Z ->
      (forall m', mem_inv bsegs m' -> bytes_at bsegs m' PFXA (zb prefix)) -> Forall (fun c => 0 <= c < 256)%Z prefix ->
      (68460 <= PFXA)%Z -> (PFXA + zlength prefix <= 68470)%Z -> (zlength prefix <= 2)%Z ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (-1 <= p <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      (0 <= argi < 2^64)%Z ->
      implM bsegs (cnt' <- (if ((argi =? 0) && (p =? 0))%Z then conv_tail OUT c fl w p prefix []
                            else conv_tail OUT c fl w (Z.max p (zlength body + (if (argi =? 0)%Z then 1 else 0))) prefix body) ;;
                   printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 x11 x12 x13 x14 x15 x16 x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) (Z_to_bv 64 BA) (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbeddc) fc None m (seg_rom bsegs)).

  Definition S_INTC : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p : Z) (xp : bool) (argi : Z) (prefix body : list Z) (BA PFXA : Z)
           (s2s za plp ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells bsegs m (q + -544) (lo_cells (Z_to_bv 64 PFXA) s2s za (Z_to_bv 64 (zlength prefix)) plp (Z_to_bv 64 0) (Z_to_bv 64 argi) ahi j128) ->
      rw_cells bsegs m (q + -392) [CB 24 digs] ->
      rw_cells bsegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells bsegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS SINK TOPOK OUTFP) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      bytes_at bsegs m BA (zb body) -> Forall (fun c => 0 <= c < 256)%Z body -> (BA + zlength body = q + -368)%Z -> (zlength body <= 24)%Z ->
      (forall m', mem_inv bsegs m' -> bytes_at bsegs m' PFXA (zb prefix)) -> Forall (fun c => 0 <= c < 256)%Z prefix ->
      (68460 <= PFXA)%Z -> (PFXA + zlength prefix <= 68470)%Z -> (zlength prefix <= 2)%Z ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      (0 <= argi < 2^64)%Z ->
      implM bsegs (cnt' <- conv_int OUT c fl w p xp argi prefix body ;; printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 x11 x12 x13 x14 x15 x16 x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) (Z_to_bv 64 BA) (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbedc4) fc None m (seg_rom bsegs)).

  Definition dloop_post (x1 x5 x6 x7 x8 x9 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (Ft : bvmap 5 word) (fc : fcsr0) (x j : Z) (ds : list byte) (m : word -> option byte) : machine_state -> Prop :=
    fun ms' => exists (a2 a3 : word) (xq : Z) (W : list Z) (m' : word -> option byte),
      ms' = MS (mkR x1 SPv gp tp x5 x6 x7 x8 x9 (Z_to_bv 64 xq) (Z_to_bv 64 (q + -392 + (j - zlength W))) a2 a3
                    (Z_to_bv 64 10) (Z_to_bv 64 18446744072850558157) (Z_to_bv 64 99) x17
                    x18 x19 x20 x21 x22 (Z_to_bv 64 (q + -392 + (j - zlength W))) x24 x25 x26 x27 x28 x29 x30 x31)
               Ft (Z_to_bv 64 0xbedac) fc None m' (seg_rom bsegs)
      /\ munch [(q + -392, q + -368)]%Z m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' (q + -392) [CB 24 (firstn (Z.to_nat (j - zlength W)) ds ++ zb W ++ skipn (Z.to_nat j) ds)]
      /\ (1 <= xq <= 9)%Z /\ dec_digits x = (48 + xq)%Z :: W /\ (zlength W + 1 <= j)%Z.
  Definition S_DLOOP : Prop :=
    forall (x1 x5 x6 x7 x8 x9 x11 x12 x13 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (x j : Z) (ds : list byte),
      let _ := ctx_all in
      mem_inv bsegs m -> rw_cells bsegs m (q + -392) [CB 24 ds] ->
      (10 <= x < 2^64)%Z -> (zlength (dec_digits x) <= j <= 24)%Z -> x11 = Z_to_bv 64 (q + -392 + j) ->
      evt bsegs (dloop_post x1 x5 x6 x7 x8 x9 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 Ft fc x j ds m)
        (MS (mkR x1 SPv gp tp x5 x6 x7 x8 x9 (Z_to_bv 64 x) x11 x12 x13
                 (Z_to_bv 64 10) (Z_to_bv 64 18446744072850558157) (Z_to_bv 64 99) x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbed74) fc None m (seg_rom bsegs)).

  Definition S_FMTU2 : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x6 x7 x11 x12 x13 x14 x15 x16 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p : Z) (xp : bool) (x d jj : Z) (W prefix : list Z) (PFXA : Z)
           (pfx s2s za plp ahi : word) (j128 pre pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells bsegs m (q + -544) (lo_cells pfx s2s za (Z_to_bv 64 (zlength prefix)) plp (Z_to_bv 64 0) (Z_to_bv 64 x) ahi j128) ->
      rw_cells bsegs m (q + -392) [CB 24 (pre ++ zb W)] -> zlength pre = jj -> (1 <= jj)%Z ->
      ((d = 0 /\ W = [] /\ dec_digits x = []) \/ (1 <= d <= 9 /\ dec_digits x = (48 + d) :: W))%Z ->
      rw_cells bsegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells bsegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS SINK TOPOK OUTFP) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (forall m', mem_inv bsegs m' -> bytes_at bsegs m' PFXA (zb prefix)) -> Forall (fun c => 0 <= c < 256)%Z prefix ->
      (68460 <= PFXA)%Z -> (PFXA + zlength prefix <= 68470)%Z -> (zlength prefix <= 2)%Z ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      (0 <= x < 2^64)%Z ->
      implM bsegs (cnt' <- conv_int OUT c fl w p xp x prefix (dec_digits x) ;; printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 (Z_to_bv 64 d) x11 x12 x13 x14 x15 x16 (Z_to_bv 64 PFXA)
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) (Z_to_bv 64 (q + -392 + jj)) (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbedac) fc None m (seg_rom bsegs)).

  Definition S_FMTU : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x6 x7 x11 x12 x13 x15 x16 x23 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p : Z) (xp : bool) (x : Z) (prefix : list Z) (PFXA : Z)
           (pfx s2s za plp ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells bsegs m (q + -544) (lo_cells pfx s2s za (Z_to_bv 64 (zlength prefix)) plp (Z_to_bv 64 0) (Z_to_bv 64 x) ahi j128) ->
      rw_cells bsegs m (q + -392) [CB 24 digs] ->
      rw_cells bsegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells bsegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS SINK TOPOK OUTFP) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (forall m', mem_inv bsegs m' -> bytes_at bsegs m' PFXA (zb prefix)) -> Forall (fun c => 0 <= c < 256)%Z prefix ->
      (68460 <= PFXA)%Z -> (PFXA + zlength prefix <= 68470)%Z -> (zlength prefix <= 2)%Z ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      (0 <= x < 2^64)%Z ->
      implM bsegs (cnt' <- conv_int OUT c fl w p xp x prefix (dec_digits x) ;; printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 (Z_to_bv 64 x) x11 x12 x13 (Z_to_bv 64 10) x15 x16 (Z_to_bv 64 PFXA)
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) x23 (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbed64) fc None m (seg_rom bsegs)).

  Definition S_CV_D : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x23 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p : Z) (xp : bool) (i : Z)
           (pfx s2s za pl plp ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells bsegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) (Z_to_bv 64 (i mod 2^64)) ahi j128) ->
      rw_cells bsegs m (q + -392) [CB 24 digs] ->
      rw_cells bsegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells bsegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS SINK TOPOK OUTFP) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      (-2^31 <= i < 2^31)%Z ->
      implM bsegs (cnt' <- (let '(argi, prefix) :=
                               (if INTMAX_MAX <? i mod 2^64 then ((- (i mod 2^64)) mod 2^64, [45])
                                else if negb (Z.land fl MARK_POS =? 0) then (i mod 2^64, [43])
                                else if negb (Z.land fl PAD_POS =? 0) then (i mod 2^64, [32])
                                else (i mod 2^64, []))%Z in
                            conv_int OUT c fl w p xp argi prefix (dec_digits argi)) ;;
                   printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 x11 x12 x13 x14 x15 x16 x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) x23 (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbea60) fc None m (seg_rom bsegs)).

  Definition S_CV_U : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x23 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p : Z) (xp : bool) (u : Z)
           (pfx s2s za pl plp ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells bsegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) (Z_to_bv 64 u) ahi j128) ->
      rw_cells bsegs m (q + -392) [CB 24 digs] ->
      rw_cells bsegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells bsegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS SINK TOPOK OUTFP) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      (0 <= u < 2^64)%Z ->
      implM bsegs (cnt' <- conv_int OUT c fl w p xp u [] (dec_digits u) ;; printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 x11 x12 x13 x14 x15 x16 x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) x23 (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbeb98) fc None m (seg_rom bsegs)).

  Definition xloop_post (x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (Ft : bvmap 5 word) (fc : fcsr0) (l x j : Z) (ds : list byte) (m : word -> option byte) : machine_state -> Prop :=
    fun ms' => exists (a2 a3 : word) (m' : word -> option byte),
      let H := hex_digits l x in
      ms' = MS (mkR x1 SPv gp tp x5 x6 x7 x8 x9 (Z_to_bv 64 0) (Z_to_bv 64 l) a2 a3 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 (Z_to_bv 64 (q + -392 + (j - zlength H))) x24 x25 x26 x27 x28 x29 x30 x31)
               Ft (Z_to_bv 64 0xbec50) fc None m' (seg_rom bsegs)
      /\ munch [(q + -392, q + -368)]%Z m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' (q + -392) [CB 24 (firstn (Z.to_nat (j - zlength H)) ds ++ zb H ++ skipn (Z.to_nat j) ds)]
      /\ (zlength H <= j)%Z.
  Definition S_XLOOP : Prop :=
    forall (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (l x j : Z) (ds : list byte),
      let _ := ctx_all in
      mem_inv bsegs m -> rw_cells bsegs m (q + -392) [CB 24 ds] ->
      (0 < x < 2^64)%Z -> (l = 0 \/ l = 32)%Z -> (zlength (hex_digits l x) <= j <= 24)%Z -> x23 = Z_to_bv 64 (q + -392 + j) ->
      evt bsegs (xloop_post x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 Ft fc l x j ds m)
        (MS (mkR x1 SPv gp tp x5 x6 x7 x8 x9 (Z_to_bv 64 x) (Z_to_bv 64 l) x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbec28) fc None m (seg_rom bsegs)).

  Definition S_CV_X : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x6 x7 x10 x11 x12 x13 x14 x15 x17 x23 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p : Z) (xp : bool) (u t : Z)
           (pfx s2s za pl plp ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells bsegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) (Z_to_bv 64 u) ahi j128) ->
      rw_cells bsegs m (q + -392) [CB 24 digs] ->
      rw_cells bsegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells bsegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS SINK TOPOK OUTFP) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      (0 <= u < 2^32)%Z -> (t = 120 \/ t = 88)%Z ->
      implM bsegs (cnt' <- conv_int OUT c fl w p xp u
                              (if negb (u =? 0) && negb (Z.land fl ALT_FORM =? 0) then (if t =? 120 then [48; 120] else [48; 88]) else [])%Z
                              (hex_digits (Z.land t 32) u) ;;
                   printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 x11 x12 x13 x14 x15 (Z_to_bv 64 t) x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) x23 (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbec10) fc None m (seg_rom bsegs)).

  Definition S_CV_S2 : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p fl10 : Z) (xp : bool) (P : Z) (s : list Z) (slack : list byte)
           (pfx s2s za pl plp alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells bsegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      rw_cells bsegs m (q + -392) [CB 24 digs] ->
      rw_cells bsegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells bsegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS SINK TOPOK OUTFP) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      bytes_at bsegs m P (zb s ++ Z_to_bv 8 0 :: slack) -> Forall (fun c => 0 < c < 256)%Z s ->
      ((- (P + zlength s + 1)) mod 8 <= zlength slack)%Z -> (0 < P)%Z ->
      (P + zlength s + 1 + zlength slack <= lo \/ q <= P)%Z ->
      (P + zlength s + 1 + zlength slack <= Fp \/ Fp + 232 <= P)%Z ->
      (P + zlength s + 1 + zlength slack <= B \/ B + BS <= P)%Z ->
      (fl10 = Z.land fl (Z.lnot 65536))%Z ->
      chkr m0 P (zlength s + 1) ->
      implM bsegs (cnt' <- (if (p <? 0) && (INT_MAX <=? zlength s) then munr
                            else conv_tail OUT c (Z.land fl (Z.lnot ZERO_PAD)) w (if p <? 0 then zlength s else Z.min (zlength s) p) []
                                           (firstn (Z.to_nat (if p <? 0 then zlength s else Z.min (zlength s) p)) s))%Z ;;
                   printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 x11 x12 x13 x14 x15 x16 x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) (Z_to_bv 64 P) (Z_to_bv 64 fl) (Z_to_bv 64 p) (Z_to_bv 64 fl10) x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbeacc) fc None m (seg_rom bsegs)).

  Definition S_CV_S : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x23 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p fl10 : Z) (xp : bool) (PV P : Z) (s : list Z) (slack : list byte)
           (pfx s2s za pl plp ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells bsegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) (Z_to_bv 64 PV) ahi j128) ->
      rw_cells bsegs m (q + -392) [CB 24 digs] ->
      rw_cells bsegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells bsegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS SINK TOPOK OUTFP) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      bytes_at bsegs m P (zb s ++ Z_to_bv 8 0 :: slack) -> Forall (fun c => 0 < c < 256)%Z s ->
      ((- (P + zlength s + 1)) mod 8 <= zlength slack)%Z -> ((PV = P /\ 0 < P) \/ (PV = 0 /\ P = A_NULLSTR))%Z ->
      (P + zlength s + 1 + zlength slack <= lo \/ q <= P)%Z ->
      (P + zlength s + 1 + zlength slack <= Fp \/ Fp + 232 <= P)%Z ->
      (P + zlength s + 1 + zlength slack <= B \/ B + BS <= P)%Z ->
      (fl10 = Z.land fl (Z.lnot 65536))%Z ->
      chkr m0 P (zlength s + 1) ->
      implM bsegs (cnt' <- (if (p <? 0) && (INT_MAX <=? zlength s) then munr
                            else conv_tail OUT c (Z.land fl (Z.lnot ZERO_PAD)) w (if p <? 0 then zlength s else Z.min (zlength s) p) []
                                           (firstn (Z.to_nat (if p <? 0 then zlength s else Z.min (zlength s) p)) s))%Z ;;
                   printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 x11 x12 x13 x14 x15 x16 x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) x23 (Z_to_bv 64 fl) (Z_to_bv 64 p) (Z_to_bv 64 fl10) x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbeaa8) fc None m (seg_rom bsegs)).

  Definition S_CV_FP : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x6 x7 x10 x11 x12 x13 x14 x15 x17 x23 x26 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p : Z) (xp : bool) (y t : Z)
           (pfx s2s za pl plp ylo yhi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells bsegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) ylo yhi j128) ->
      rw_cells bsegs m (q + -392) [CB 24 digs] ->
      rw_cells bsegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells bsegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      fpcall_stmt Fp B BS SINK TOPOK OUTFP (y, w, p, fl, t) ->
      Forall (fpcall_stmt Fp B BS SINK TOPOK OUTFP) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      conv_type t = Some T_DBL ->
      implM bsegs (cnt' <- (if xp && (p <? 0) then munr
                            else if (1 <? w) || (2^20 <=? p) then munr
                            else r <- OUTFP y w p fl t ;; if (r <? 0) || (INT_MAX - c <? r) then munr else mret (c + r))%Z ;;
                   printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 x11 x12 x13 x14 x15 (Z_to_bv 64 t) x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) x23 (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 (Z_to_bv 64 0) x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xbea10) fc None m (seg_rom bsegs)).

  Definition POST1 : Z -> machine_state -> Prop :=
    fun r ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : word -> option byte),
      ms' = MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0e s1e (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e t3 t4 t5 t6)
               F (ret_pc ra) fc0 None m' (seg_rom bsegs)
      /\ munch [(lo, q)] m0 m' /\ wmono bsegs m0 m' /\ mem_inv bsegs m'
      /\ stk bsegs m' lo q
      /\ ssp_cells m' canary.

  Definition S_EXIT1 : Prop :=
    forall (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (m : word -> option byte) (r : Z)
           (pfx s2s za pl plp l10n alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m -> munch [(lo, q)] m0 m ->
      rw_cells bsegs m (q + -544) (lo_cells pfx s2s za pl plp l10n alo ahi j128) ->
      rw_cells bsegs m (q + -392) [CB 24 digs] ->
      rw_cells bsegs m (q + -368) [CB 256 pad] ->
      (0 <= r < 2^64)%Z ->
      evt bsegs (POST1 r)
        (MS (mkR x1 SPv gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 r) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 0xbf2a4) fc0 None m (seg_rom bsegs)).

  Definition S_P1 : Prop :=
    forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word)
           (m : word -> option byte) (pfx s2s za pl plp alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m -> munch [(lo, q)] m0 m ->
      rw_cells bsegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      rw_cells bsegs m (q + -392) [CB 24 digs] ->
      rw_cells bsegs m (q + -368) [CB 256 pad] ->
      pass1_ok fmt = true ->
      evt bsegs (POST1 0)
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 x11 x12 x13 x14 x15 x16 x17
                 x18 (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 A) x22 x23 x24 x25 (Z_to_bv 64 0) x27 x28 x29 x30 x31)
            F (Z_to_bv 64 0xbe578) fc0 None m (seg_rom bsegs)).

  Definition S_PRO : Prop :=
    forall (x5 x6 x7 x15 x16 x17 x28 x29 x30 x31 : word) (f : Z) (Q : machine_state -> Prop),
      let _ := ctx_all in
      stk bsegs m0 lo q -> mem_inv bsegs m0 -> bytes_at bsegs m0 A (zb fmt) -> va_area m0 VA slots -> ssp_cells m0 canary ->
      (0 <= f < 2^64)%Z ->
      (forall (m : word -> option byte) (pfx s2s za pl plp alo ahi : word) (j128 digs pad : list byte) (a0 a1 a2 a3 : word),
         finv m -> munch [(q + -544, q)]%Z m0 m ->
         rw_cells bsegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
         rw_cells bsegs m (q + -392) [CB 24 digs] ->
         rw_cells bsegs m (q + -368) [CB 256 pad] ->
         evt bsegs Q
           (MS (mkR ra SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) a0 a1 a2 a3 nlt x15 x16 x17
                    s2e (Z_to_bv 64 0) (Z_to_bv 64 f) (Z_to_bv 64 A) s6e s7e s8e s9e (Z_to_bv 64 0) s11e x28 x29 x30 x31)
               F (Z_to_bv 64 0xbe578) fc0 None m (seg_rom bsegs))) ->
      evt bsegs Q
        (MS (mkR ra (Z_to_bv 64 q) gp tp x5 x6 x7 s0e s1e (Z_to_bv 64 f) (Z_to_bv 64 A) (Z_to_bv 64 AP) nla nlt x15 x16 x17
                 s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e x28 x29 x30 x31)
            F (Z_to_bv 64 0xbe4c8) fc0 None m0 (seg_rom bsegs)).

End PrintfCore.
