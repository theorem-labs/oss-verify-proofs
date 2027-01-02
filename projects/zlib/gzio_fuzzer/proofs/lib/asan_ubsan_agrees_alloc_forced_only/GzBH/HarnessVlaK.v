(* SPDX-License-Identifier: MIT *)
(** * GzBH.HarnessVlaK — what HWALK's VLA cases share on gzio_fuzzer's PATCHED ASan harness (cases 1, 2, 3, 8, 11 and 19)

    A VLA case puts a cell of [S] bytes below the harness's sp: [vla_R S] (S rounded up to 32) between two 32-byte
    redzones, so its base is [sp - vla_R S - 64] and its data 32 above; __asan_alloca_poison(data, S) marks it, the
    call reads or writes it, __asan_allocas_unpoison(base, sp) clears it.
    - [vla_sz_eq]: the machine's size computation is [vla_R S + 64].
    - [apois_len] / [apois_ceil]: the shadow the poison puts on the stack shadow ([I_alloca.apois_vsh]) covers the
      VLA and its redzones exactly, so the ceiling drops to the VLA's base.
    - [apois_acc]: the VLA's [S] data bytes are addressable after the poison (their shadow is [ushadow S]).
    - [aunpois_restore]: the unpoison takes the poison's shadow off again, whole, when the shadow under it starts
      with a poisoned byte ([vsh_head], from hworldA's [vsh_okP]).
    - [aclient_sp_le]: client memory at an sp is client memory at any lower sp. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS
  ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface R_glue_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import I_alloca R_alloca.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBH Require Import HarnessDefsP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_HarnessVlaK () := KReplay.lz_vm "##k+I99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8RT_iface6rt_sig00!t-z9art_facts00C!t1y3rtsI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!sD/!sf24list!vd}ART!tI25Logic2eq!tC|6rt_vshC!ui;3app!tIo3GzB8I!s>%a9apois!tN$!uTy7rt_ceilC56Stdlib6ZArith6BinInt1Z3sub!zU>Z02!sa<6modulo!sd@1!sd<2le!tc=add!w:|7!w:%R!w8z<af_vsh_bytes!u;pLib3Mem8!t$$_at!t's6ImageA5bseg!u0p1A6Shadow4shadC!~@76eq_in!sB98!sB%_r!sD,5Lists7ListDef6repeatC!#7#?7Z_to_bv!#6?F1K!~l<nat!#7'-!sE71!ypq;R_glue_defs4zrun!|E=div!|E~!|E$P!t/tR!t/&6p!|Au!u76nC4!v]&!y[%4List9app_assoc!#9v73and00!#5_<of_nat!#99;6length!~kw<!~k'_!#:Eq!}j+3accI!{V@0!vp7=!}J%_!uq&!vY;7div_mo!~W93not!{S=mu!#:t<=mod_pos_bound!#9z=t!siAneg!si25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!#@q:1!w-<:comparison!zF>7!sL%e!wV+9micr!tY$;ZifyClasses;rew_iff_rev!yIySHB!tRB5mkrel!#8=8!ti%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#8F;!#G>$2I!sk5:ZM!sv,!wu$!w+$00K!sRM3!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol!#;H-!#C\5!t_L2!u\N2!s{K5!sOK7!tLN1!xJB1!sr66VarMap1t!v/8!sD,!sbA!yL7!sD,!y>75Tauto8GFormula08I!v/C7!sQ'0C!su;5eKind!#O`<uni!t\?4kind!u`8!t|37!sJF4K!uHL1!{1>5PExpr!sI8!st13Op2!xq?!us$!sF=!#S]&2!tZE!sIF3!sIE5!vbF5!ulI3!sMI5!tcE4!yr<8B!tc&!sH6!}G-CZ!sT$Checker_sou!zO?bool!#YI-!sF81!t@A=!t@0!sR6!}?&4f!|&5!#:L$5False!#WDq!#<7&2z8!#EK<to_n!#Okp!tF+;acc_us!s2$!v369SatDivModCZ_div_nonneg!s,&!sWCmod!sW2!uY;8eqb_spe!#EV<7reflect!#AK=3eqb!#Ii;nil_r!#Bn73and!#Bo35Peano2le!t>?max!sC34Znat5Nat2Z6inj_le!#?y>@!#Jm$_!xO%_eq!v?=max!v?7!#E%%or!#95G6!sJF3!#AVA7!#E&%!#CX77iff_sym!v5>7inj!sf$!sI=9is!yG:!sK-8inj_succ!~vB2!tw85proj!#^/<7eqb_neq!}&x7!|~&".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** A VLA of [S] bytes on the stack: [S] rounded up to 32. *)
Definition vla_R (S : Z) : Z := 32 * ((S + 31) / 32).

(** The VLA's size on the stack, as the machine computes it (g14a: `li a0,32; and a2,a1,31; sub a0,a0,a2;
    add a2,a0,-32; seqz; add -1; and a0,a2,a0; add a0,a0,a1; add a0,a0,79; and a0,a0,2032`, with the cell's
    byte count in a1): [vla_R S] and two 32-byte redzones.  The g14a build masks with 2032 (0x7f0), not -16; the
    stepper writes a register's 64-bit wrap as [mod 2 ^ 64] (the literal 18446744073709551616). *)
Definition vla_sz_expr (S : Z) : Z :=
  Z.land
    ((Z.land ((Z.b2z ((32 + - Z.land S 31 + -32) mod 18446744073709551616 <? 1) + -1) mod 18446744073709551616)
             ((32 + - Z.land S 31) mod 18446744073709551616) + S + 79) mod 18446744073709551616)
    2032.

Lemma land_w64 : forall x, Z.land x 18446744073709551615 = x mod 2 ^ 64.
Proof. intros x. change 18446744073709551615 with (Z.ones 64). apply Z.land_ones. lia. Qed.

Lemma land_m16 : forall x, 0 <= x < 2 ^ 64 -> Z.land x 18446744073709551600 = 16 * (x / 16).
Proof.
  intros x Hx. change 18446744073709551600 with (Z.ldiff (Z.ones 64) (Z.ones 4)).
  rewrite Z.ldiff_land, Z.land_assoc, Z.land_ones by lia. rewrite Z.mod_small by lia.
  rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia. rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia.
  change (2 ^ 4) with 16. lia.
Qed.

Lemma land_m7f0 : forall x, 0 <= x < 2 ^ 11 -> Z.land x 2032 = 16 * (x / 16).
Proof.
  intros x Hx. change 2032 with (Z.ldiff (Z.ones 11) (Z.ones 4)).
  rewrite Z.ldiff_land, Z.land_assoc, Z.land_ones by lia. rewrite Z.mod_small by lia.
  rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia. rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia.
  change (2 ^ 4) with 16. lia.
Qed.

Lemma vla_sz_eq : forall S, 0 <= S <= 1024 -> vla_sz_expr S = vla_R S + 64.
Proof.
  intros S HS. unfold vla_sz_expr, vla_R. change 18446744073709551616 with (2 ^ 64).
  assert (E31 : Z.land S 31 = S mod 32) by (change 31 with (Z.ones 5); rewrite Z.land_ones by lia; reflexivity).
  rewrite E31.
  pose proof (Z.mod_pos_bound S 32 ltac:(lia)) as RB.
  pose proof (Z.div_mod S 32 ltac:(lia)) as DM.
  set (r := S mod 32) in *. set (q := S / 32) in *.
  destruct (Z.eq_dec r 0) as [E0|E0].
  - assert (X0 : (32 + - r + -32) mod 2 ^ 64 = 0) by (rewrite E0; reflexivity).
    rewrite X0. change (Z.b2z (0 <? 1) + -1) with 0. rewrite Z.mod_0_l, Z.land_0_l by lia.
    rewrite (Z.mod_small (0 + S + 79)) by lia. rewrite land_m7f0 by lia.
    rewrite E0 in DM. Z.div_mod_to_equations. lia.
  - assert (X1 : (32 + - r + -32) mod 2 ^ 64 = 2 ^ 64 - r).
    { replace (32 + - r + -32) with ((2 ^ 64 - r) + (-1) * 2 ^ 64) by lia.
      rewrite Z.mod_add by lia. apply Z.mod_small. lia. }
    rewrite X1. rewrite (proj2 (Z.ltb_ge (2 ^ 64 - r) 1)) by lia. change (Z.b2z false + -1) with (-1).
    assert (X2 : (-1) mod 2 ^ 64 = Z.ones 64) by reflexivity. rewrite X2.
    rewrite (Z.mod_small (32 + - r)) by lia. rewrite (Z.land_comm (Z.ones 64)), Z.land_ones by lia.
    rewrite (Z.mod_small (32 + - r)) by lia.
    rewrite (Z.mod_small (32 + - r + S + 79)) by lia. rewrite land_m7f0 by lia.
    Z.div_mod_to_equations. lia.
Qed.

(** Case 19's form (its cell is up to 65026 bytes): the same size, masked with 0x7fff0 (g14a: `lui a2,0x80;
    addw a2,a2,-16`) instead of 2032. *)
Definition vla_sz19_expr (S : Z) : Z :=
  Z.land
    ((Z.land ((Z.b2z ((32 + - Z.land S 31 + -32) mod 18446744073709551616 <? 1) + -1) mod 18446744073709551616)
             ((32 + - Z.land S 31) mod 18446744073709551616) + S + 79) mod 18446744073709551616)
    524272.

Lemma land_m7fff0 : forall x, 0 <= x < 2 ^ 19 -> Z.land x 524272 = 16 * (x / 16).
Proof.
  intros x Hx. change 524272 with (Z.ldiff (Z.ones 19) (Z.ones 4)).
  rewrite Z.ldiff_land, Z.land_assoc, Z.land_ones by lia. rewrite Z.mod_small by lia.
  rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia. rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia.
  change (2 ^ 4) with 16. lia.
Qed.

Lemma vla_sz19_eq : forall S, 0 <= S <= 65026 -> vla_sz19_expr S = vla_R S + 64.
Proof.
  intros S HS. unfold vla_sz19_expr, vla_R. change 18446744073709551616 with (2 ^ 64).
  assert (E31 : Z.land S 31 = S mod 32) by (change 31 with (Z.ones 5); rewrite Z.land_ones by lia; reflexivity).
  rewrite E31.
  pose proof (Z.mod_pos_bound S 32 ltac:(lia)) as RB.
  pose proof (Z.div_mod S 32 ltac:(lia)) as DM.
  set (r := S mod 32) in *. set (q := S / 32) in *.
  destruct (Z.eq_dec r 0) as [E0|E0].
  - assert (X0 : (32 + - r + -32) mod 2 ^ 64 = 0) by (rewrite E0; reflexivity).
    rewrite X0. change (Z.b2z (0 <? 1) + -1) with 0. rewrite Z.mod_0_l, Z.land_0_l by lia.
    rewrite (Z.mod_small (0 + S + 79)) by lia. rewrite land_m7fff0 by lia.
    rewrite E0 in DM. Z.div_mod_to_equations. lia.
  - assert (X1 : (32 + - r + -32) mod 2 ^ 64 = 2 ^ 64 - r).
    { replace (32 + - r + -32) with ((2 ^ 64 - r) + (-1) * 2 ^ 64) by lia.
      rewrite Z.mod_add by lia. apply Z.mod_small. lia. }
    rewrite X1. rewrite (proj2 (Z.ltb_ge (2 ^ 64 - r) 1)) by lia. change (Z.b2z false + -1) with (-1).
    assert (X2 : (-1) mod 2 ^ 64 = Z.ones 64) by reflexivity. rewrite X2.
    rewrite (Z.mod_small (32 + - r)) by lia. rewrite (Z.land_comm (Z.ones 64)), Z.land_ones by lia.
    rewrite (Z.mod_small (32 + - r)) by lia.
    rewrite (Z.mod_small (32 + - r + S + 79)) by lia. rewrite land_m7fff0 by lia.
    Z.div_mod_to_equations. lia.
Qed.

Lemma vla_R_facts : forall S, 1 <= S -> S <= vla_R S < S + 32 /\ vla_R S mod 32 = 0.
Proof. intros S HS. unfold vla_R. Z.div_mod_to_equations. lia. Qed.

(** Client memory at an sp is client memory at any lower sp. *)
Lemma aclient_sp_le : forall live frames sp sp' a, aclient live frames sp a -> sp' <= sp -> aclient live frames sp' a.
Proof. intros live frames sp sp' a H L. unfold aclient in *. destruct H as [H|H]; [left; lia | right; exact H]. Qed.


(** The poison's shadow covers the VLA and its two redzones, up to the old ceiling [c]. *)
Lemma apois_len : forall A S c, A mod 32 = 0 -> 1 <= S -> apois_R A S + 32 <= c -> c mod 8 = 0 ->
  Z.of_nat (length (apois_vsh A S c)) = (c - A + 32) / 8.
Proof.
  intros A S c HA HS HC H8. unfold apois_vsh, apois_n, zrun.
  rewrite !length_app, !repeat_length, pbytes_len.
  assert (P0 : 0 <= (apois_P A S - A) / 8) by (unfold apois_P; Z.div_mod_to_equations; lia).
  assert (P1 : 0 <= (apois_R A S - apois_P A S) / 8) by (unfold apois_R, apois_P; Z.div_mod_to_equations; lia).
  assert (P2 : 0 <= (c - (apois_R A S + 32)) / 8) by (Z.div_mod_to_equations; lia).
  rewrite !Nat2Z.inj_add, !Z2Nat.id by assumption.
  unfold apois_R, apois_P in *. Z.div_mod_to_equations. lia.
Qed.

(** The ceiling under more stack shadow. *)
Lemma rt_ceil_app : forall (RT : rt_sig) (Σ Σ' : rts RT) (w : list byte),
  rt_vsh RT Σ' = w ++ rt_vsh RT Σ -> rt_ceil RT Σ' = rt_ceil RT Σ - 8 * Z.of_nat (length w).
Proof. intros RT Σ Σ' w E. unfold rt_ceil. rewrite E, length_app, Nat2Z.inj_add. lia. Qed.

(** The ceiling after the poison of a VLA whose top redzone ends at the old ceiling: the VLA's base. *)
Lemma apois_ceil : forall (RT : rt_sig) (Σ Σ' : rts RT) A S,
  rt_vsh RT Σ' = apois_vsh A S (rt_ceil RT Σ) ++ rt_vsh RT Σ -> A mod 32 = 0 -> 1 <= S ->
  apois_R A S + 32 <= rt_ceil RT Σ -> rt_ceil RT Σ mod 8 = 0 -> rt_ceil RT Σ' = A - 32.
Proof.
  intros RT Σ Σ' A S E HA HS HC H8.
  pose proof (apois_len A S (rt_ceil RT Σ) HA HS HC H8) as L.
  rewrite (rt_ceil_app RT Σ Σ' _ E), L.
  unfold apois_R in HC. Z.div_mod_to_equations. lia.
Qed.

(** The VLA's [S] data bytes at [A] are addressable after the poison: their shadow is [ushadow S]. *)
Lemma apois_acc : forall (RT : rt_sig) (AF : art_facts RT) (Σ' : rts RT) (m : mem) A S c v,
  ART RT Σ' m -> rt_vsh RT Σ' = apois_vsh A S c ++ v -> rt_ceil RT Σ' = A - 32 ->
  A mod 32 = 0 -> 1 <= S -> 32 <= A -> apois_R A S + 32 <= c -> acc bsegs m A S.
Proof.
  ltac2:(KReplay.run1z (kr_t_HarnessVlaK ()) [] "#'OPp%1p%2p%3p%4p%5p%6p%7p'2p'3g0000g001Pf0O1g0033f1!s/$4NS10g0051S11g005OS12Q!s%1g0064S13O1O1S14O1S15O1S16O1S17O1O!sq%6YQ10Q11Q!sD%8O1S19O1pB1000S1:g007;S1;Q!s%$g007YS1<Q19O1S1=g0089f7f5f4O3g009TS1>Q!s>$9nS1?f8f6O2g00;LS1@Q19g00;iS1Af4f3f2O3f1O3O3Q1>!t'%=LS1Bf9f7!s[$>kS1Cf5g00?HS1DQ17O1S1EO2!sX-?fS1Ff6Q1E!sY$@FS1G!tY$@dS1HQ1DQ13O1f6O2Q1HQ1Ef8!s0$g00A@S1Ig00A]S1Jf9!s?%EO2!tK&C>f>f=f<f;f6O5g00DbS1Kg00F?S1Lf;g00G\S1MQ1Bf>f<O2O1Q1?!s1&4g00I6S1NQ1=Q1?f?f=O2!s2$KQ1Lf=Q!s^%@f>O2S1OO1f0O4i201lpB0120f0Q!vM$Q1Af;f:f9O3f8O3S1Pf6O6!sl&<!sl&!t'$O1Q1PO4Q1N!wp$O!s+$!sM$>Q1Mf0O1!sx,!uL$O3f:O3O4i211z!tD$1f0Q1Cf<!u|$S1Q!t9-!u#%Q!sk/<f;f:O3f9O3!ue%RS1R!uY$!sH%!x\&J0S1S!s1&OS1TQ18!w[$2g00K5S1U!zl$U!zu'UQ!zp'VO1S1W!zf%S1X!s/$2S1Yg00KZS1ZQ!s%'g00L9S1[!sO%\O1S1]O1S1^O3S1_!tW+LXS1`g00N7S1aQ1Cg00NTS1bf=f<O2!wf%D!{l&c!vn%!s`&P5S1dQ1FQ1I!sS%Q1c!y9$QUS1e!s9%O2!un'S!s+$!u^+UQ!u2%S1fO2S1gQ!tf%hQ1`Q!tV$f;Q1IQ1J!t%'E!ss%!tQ$O3O3O3S1i!ws%!yW,?!wV$Cf>!sV%1S1jf0O4!yS3!ut&Q1i!xZ$3S1kg00S6S1l!sF'if:O4!xV+>!s~&=!s~&Q1kO4Q!xF4!u3+Q1bf>f=O2f>!u'+S1m!sL'!vT'!sI$!sE$Q1e!s4%!vO,!v%-<!v%&!sV&!v%3S1nO3f;!v#/@!u#&?!v#+o!us+f0O3!v25!tk+nf;!s{%pQ!v,&m!s;%!v,,?Q1j!vj-pO3!v+9!u^'?!u}+Q1e!s4%O2S1q!ua6=!ua&!sY&!ua1S1rO3f<!u_/A!u_&@!u_+s!xT4!w[-@f?O2f@!w[-t!v,$!v/6!tl+rf<!v/%u!v/'q!s;%!v/,@Q!v~-!tE6!uD$f?!tE+Q1u!tC%!vT7!v+->!v+&!u,$!v+1S1vO3f=!v&/B!v&&A!zd+!t`=Af@O2fA!t`-!wy1A!vC+Q1e!s4%O2!vI&!vK6h!s/'vf=!vK%w!vK'h!s;%!vK,AQ!wj6t!tO3@!vM+Q1e!s4%O2Q1w!tP'Q1:Q1;!us$=g00STS1x!t/&3f!|S&f1!{R%Q!sA+!#<M$4!s4'Q1If3g00SoS1yg00TOS1zQ19f2!z/$2f1O4O2S1{!#>6&|Q!t4/f1!sq+3Q1If2Q1yQ!sg%1!sg&0O4O2!tK,!tf&2f1O3O4S1}!t#'~Q1}!t&,5f4f3!t&+5Q1If4!t&,3!t&&2O4O2!sg%g00To!td+f0O5S20f1n20010!s#$12!s-%0i223bs2!x0$2i233bs1!s3$3i241a!s1$4i251m!s1$5S21!w2/Q1|pB1122!s+$3!s+$4!s+$5S22f0fC!zD&B!}H'23!zA9BfAO2fB!zA<B!z]+Q1e!s4%O2!z/4!|9'@!|9&!s\&!|9/f?!yK&3S24f1O5!w/,CQ!tl$!w1+CQ1I!s9$!w2&Q1_O2S25O1S26O2Q24!x>%!sf'D!uc&C!uc+7!su/D!su$7Q!sb$!ux5CfBO2fC!ux<C!v<+Q1e!s4%!ux>A!ux&!s\&!ux0@!ux'O4g00VPS28Q1LfEfDfCO4f0!t~&F!uE&E!#3H'!uB,G!t,$!sE$F!sE'!uN:FfEO2fF!uN<!sF$!uN+!s4$!uN>D!uN&!s\&!uN0C!uN,Q1Ng00WiS29Q25Q29!u-&I!u-,H!wl+:Q1yf0O1!u58HfGO2fH!u5<!sF$!u5+!s4$!u5>F!u5&!s\&!u50E!u5,i261n!}$$6f0Q1^g00XH!so$YQ1^O3!#6='H!uF,G!wm+yQ1^O1S2;!uG8GfFO2!u'+!uG5G!wr+Q1e!s4%!uG>E!uG&!s\&!uG0D!y~0XjS2<fH!sC$g00YKS2=!#Kh$Q1cQ1GO3S2>O1S2?!s<%!wr$g00YdS2@!sI$afI!sd$S2!~4$F!s5&O2O3!#5O'ZAS2B!s?&g00ZhS2CQ1G!s^&D!}c$H!s7$FfJ!s<&EO2Q2CQ2E!su&!ss+[DS2!sM'Q2C!tv&2S2GQ1x!s7'FfK!sn&!y;$HQ2H!sL$!sn/kS2I!sM&Q2>!ul'afL!s`&J!uv$!sV+\QS2K!sC&!sV-FfM!s9$fM!sR'Q1a!s:&S2L!sJ&N!x&&;Q2<Q1CfO!w\$!sr&!vz&Q1CfP!s>$S2MQ1IQ!w$'Q2!su%!v~$!s3,!t>+2B!s;'Q!vk1Q1CfQ!sx&!tP%S2O!vv&O!vv0Q2FQ!sI&Q!vg1Q1CfR!sj&P!sj&Q!vr&Q!vr0Q2IQ!sI&!vn/Q1CfS!sg&R!u}&!vv+Q2KQ!s<'!vr-Q1CfT!sZ&S!sD&S!v~-Q!s<'!sT+U!vo-!w+'Q1bfVfUO2fV!w26Q1bfWfVO2fWO2S2T!w81T!w8/T!w87T!w8:Q1bfXfWO2fXO2S2U!vR&V!w>&V!w>5U!w>:Q1bfYfXO2fYO2S2W!sp&X!wD&X!wD5W!wD7Q1bfZfYO2fZO2S2Y!sm&Z!wM3Y!wM7Q1bf[fZO2f[O2S2[!sc&\Q2[!wV0[!wV1Q1bf\f[O2f\O2S2]!s]&^!{h,[!#4R%]f\!#4R'S2_!wm4f\!sO&^f]!sO-`!wu1`!wu/`!wu7`!wu:f]!t-&_f^!t--a!u$&b!w}&b!w}5a!w}:f^!sx&`f_!sx-c!sx&d!x,&d!x,5c!x,7f_!su&af`!su-e!su&f!x53e!x57f`!sk&bfa!sk-g!sR&g!x:0!s<%S2h!se,a!se&cfb!se-i!xc+2<Q1Ifdf!s^$j!x33IfefdO2S2k!w|1k!w|/!s3%S2l!x#2k!x#9IfffeO2S2m!s^&n!wp&n!wp5m!wp9IfgffO2S2o!si&p!wa&p!wa5o!wa6IfhfgO2S2q!u~&!wO1q!wO6IfifhO2S2r!sC&r!w@0!s<%S2s!sV,jfiO2S2t!s@&u!w4%fk!#5F$!#=D+E!#=D%vO1S2w!#=D%l!w6'EQ1afl!#>I'F!s2+!w1-!s:&Q!#=2%EO2S2x!#=2/m!s<&y!w1&y!sk&!w1+!sH&!si$E!#=,%z!w;'EQ1Ffn!si&{!w1&{!w13!sH&Q2v!#=$+o!s9%!v~0!s;'!sN,Ffp!t'&|fp!#<{-!s=%!sJ&q!s3'f5g00]7S2}g00]QS2~g00^7S30!uu'O2Q2xeS31O1S32!v$+f0!uX$f0!sK&S33f=Q2}Q2~Q!sc&!{<%2DeS34O1S35!sc,8!sc%8!sK&S36fEQ!sL%7!sL,@!sL%@!sL+8fM!sL&9!sL,H!sL%H!sL+:fU!sL&;!sL,P!sL%P!sL+<f]!sL&=!sL,XO2S3>Q2CfX!sO+?g00^XS3@!~#,Zg00_CS3AO2S3B!~t$IfSQ!s6%CQ2;O2S3D!#i]&Q!sI%3CQ1DQ1!tA$EO2S3FO3g00`\S3G!s~$;!sU%O1Q1;f0i271xpB0127!s>-!#jT$aA!{A&!#V7$1i281y!sR$8!sX&3BQ3BQ2}!tM%O2Q3DQ3Fg00a_!t:'!s%/I!tA$!t<'!s19I!sS&!s{$g00bE!t^+bhQ1I!t[$!#UB%0125!#JC$Q3CQ3C!tX'CO2Q2;Q3Eg00cLS3HQ29!tU-y!s%$!tM829!sj&!#M#&!sI'^Q3E!t,'EO2O<OBO<!uZ7!tz&d1S3Ig00dQS3Jg00e=S3Kg00eiS3L!sI%fRS3M!s1%g!s\&g\!#iP$2S3Ng00h:S3!#kj$!#i?+!#LI$3PO1S3QO1S3RO1S3SO2S3TO3S3UQ!t-$Q!s_&]O2S3V!s:1\O2S3WQ!tK$Q3NQ!t2,[!tJ%XO3S3YO3O3S3Z!yU$hcS3[Q!u0'iOS3\!s1%j8!sb$cO2S3]!sp'[O2S3^O3S3_!tH1ZQ3SO1S3`O2S3a!sB'T!s/'!t_13QO2S3bO3S3c!sH'WQ!tG$Q3]Q!tt%dO3S3e!#M~&g00jaS3f!~q$3IQ3JQ3K!sb'!v8+b!tc03PO2S3gQ!ug%O3Q!u_'Q!u4,!ty+g!ty4VO3S3hQ!tR,Q!tM%g00kMS3iQ3J!#hf$Q1<!s2$g00kmS3j!sg$j!vd%lKS3k!}3$f2!s;,iS3lQ1;f6O2S3mf5Q!sJ&O4S3nO4f1!sQ%Q!sL%4O2S3of3Q!t%-!sA&8O2S3pf7!sg,f8!s2,O4O4g00mGS3q!s9$g00meS3rg00nIS3s!s;'o4S3tg00oSS3uQ3ug0103S3vQ3rQ!sL&Q3tQ!sB$Q3vg010SS3w!sB:17S3x!sB;[S3y!u|$12FS3zQ1;!#9e$3{g012iS3|Q!s<&GO2S3}O4g013PS3~O7O6S40g0140S41Q3uO1Q!t79Q!t2'4RS4!#:R$!#si$!#sc$43O2S44Q3|g0155S45!sT%5XS46!v{${Q!s],U!#6r$47O1O2O3!s@'VO2S48O3O4Q!tj$8Q!tb+!vS;6;S49!t~9!u=>Q3}g016_S4:!td,4!#3S$4;!tM&!shA4;g017FS4<!v{'cO2S4=!u2'7S4>!u5B!s=<w!uGU4=Q3|Q3}!tM'6S4?Q!x@J7mS4@!sk$4Q3{O3Q3|Q!x-$Q!x%%4=!x%-!vC&AO3Q4;!wqMQ!wlYQ!wg,2!wg$S4BO2S4C!wjICQ4<Q!wZ0D!wZZ!vlJ!va$!v\;!|1$EO3Q4CO3S4F!vZL!t@A8!xh0!tuJ!to%E!v{,!xG'G!xn0!s+%AQ!s=%!{N$3EO2!xf-!s$,g018P!tB,vO2S4Hg0192f0f2Q2}g019dS4Ig01:DS4JO2Q1>Q!s6%df0f2O2Q4JO3dg01;P!tf$G!#oT%4Ki294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x!#n]$<i2=4__x!#@/$=i2>4__x3!s4$>i2?4__x!#tF$?i2@4__x!#A`$@i2A4__x6!s4$Ai2B4__x7!s4$Bi2C4__x!#Cd$C!t|$!s%72vg01;oS4L!#In$S4M!#DW%4!#Lr'f8O2S4Nf5!#Le,!#F~'7!#GL$7!#F{&4OQ2>Q!su,P!#G&&C!$1&%!#R%'f5O2S4Qf9!s}-36Q!sX'f8Q1IQ4Qf:!tE/!s@$9!#Nr$4R!#H-+6!tW$!#G}$8!s2$!xw%!s^%!s+D12<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$Cf0f8fSfZf7fyfTQ3Af[f=f2fYf1f`frO>i2D7__arith!x]$DO4i2E2H0!s4$Ei2F2H5!s2$Fi2G3H1!s?%Gi2H3H1!s@%Hi2I3H2!s@%Ii2J3H2!s@%Ji2K2r4!s2$Ki2L2q!s2%Li2M3H28!s3$Mi2N3H27!s3$Ni2O3H26!s3$O!sk'P3H2!s`%Pi2Q2r3!s2$Qi2R2q!s2%Ri2S3H2!s3%Si2T3H22!s3$Ti2U3H21!s3$U!tr'V3H19!s3$Vi2W2r!sR%Wi2X2q!s2%Xi2Y3H1!tr%Yi2Z3H1!tr%Zi2[3H1!tr%[!s+$Hi2\3H1!tr%\i2]2r!t?%]i2^2q!s2%^i2_3H1!tr%_i2`3H1!t:%`i2a3H1!sM%a!s+$Gi2b2H!tq%bi2c2r!v~%ci2d2q!s2%di2e2H!tp%ei2f2H!to%fi2g2H!tn%g!s+$Fi2h2H!tm%hi2i1r!s1$ii2j1q!s1$ji2k2H!tj%ki2l2H!ti%li2m2H!th%m!s+$Ei2n1H!s1$n!{<'MfHO1!|=$:Q2;O2O3S4SeQ4SQ1R!{]%!#p<%I!#SX$1!sL$!s@$KQ1LfK!$$T+!#pA,JfIO2fJO!#fX$S4T!#pD4!sI$S4!#e6%1e!s7%O!#pG<!#qp$J!sN%!#UZ&!~o$1fG!#pG+pB0121f1Q1MfIO1f0!#rY'J!s9&!t~6IfHO2!s~%c!#rA6I!#t~'Q1e!s4%!tx>!#x:$J!s\'!tx0F!tx,!#j#%!#_Y'!v&&!vW-!#j1/!sN+1IfKfJO2S4!#h~&fKO2S4W!#`O/4!#h>$O2Q1F!s3,!#`L-!s;&!#jD5!t9/L!t'%!#Vw&fLO2S4!#hv%4Z!#\>$4Z!sD&!#\['Q!sI&!#jW5!t'/M!su%[!t''MO2S4\!t'&]O2Q1HQ4]!#a$3!sI&!#jj2!t$/N!sr%^!t$'NO2S4!#i8%!#aB0!s<'!#jz1!ss/OfN!x0'2fOO2S4!#i$%4`!#aY-!s<'!sj8PfO!sj,PO!#ou-!#[E%!x\+fQ!x8/fQ!s\&Q1F!s2&S4a!#aT0!s=%!x82f!#qr$S4!#jF%4!#jF3!sH&!wk2f!#qv$S4c!wG&c!#a>3S!vQ3afT!vz6!s;'!#w8-!#q&%4dfU!#a>-!s='e!sM&!{A%S4fQ!#i8'XfWO2S4g!vK1Q1I!#q?$S4h!{g1h!ue&S4i!{j$!s6'!{j0h!vX7Q1I!#qL$S4!#jN$S4k!vb&k!vb3Q!sI&!#i85[fZO2S4l!si&m!vm&m!{65l!vn4Q1I!#q[$S4!#jS$S4o!zw3n!v|4Q1I!#qk$S4p!s\&qQ4!#eG-Q!s?+r!sY,^f]O2S4s!sv%!#wI-_f^O2f_O2S4t!w>3!sG$`f_O2f`O2S4u!wE1u!vH&!wB$u!wB7u!wB9!s~$af`O2faO2S4v!u#&w!wI&w!wI5v!wI9!sp$bfaO2fbO2S4x!sp&y!wP&y!wP5x!wP6!sm$cfbO2f!se$z!vF&!wT1z!wT6!s`$dfcO2fdO2S4{!sJ%4{!wX0!s<%S4|!s]0efdO2feO!#|#1fd!#9T%f!sB%!#9T+!#w@/e!sL&gff!sL+S4}!wi1}!tG&~!wl&}!wl7}!wl:ff!t1&hfg!t1,50!sz%51!wt%51!wt4!sI&!#wC5g!sx&ifh!sx-!#?'%53!w|%53!w|4!sI&!#wC2h!su&jfi!su-4!x+7!s<'!#w@1i!sh&kfj!sh-5!sR%55!x4/!s<&S56!se,j!se&lfk!se-!#L5$S58!xB%!#qN'!#rw&nQ!#rw-n!#oU'{!#8B0!#qB&!#re0!#q0$S59!wE&9!se&!wE+!#qR'!#rZ,2|!vy%2|!#883!#qV%!#rP-!#q\&!#88/q!sN3Ffr!s9$f!#vD-!s:&!sG&s!s3+32Q33Q35Q36Q37Q38Q39Q3:Q3;Q3<Q3=Q3?!sZ$!s%=!#f;2!#i},3`O1S5:O1S5;O2S5<!sJ'V!#gL,XO3S5=!#fN:!#ip35;O1S5>O2S5?O3!tC05:O2S5@!#g13!#i+'c!s|4WO3S5AQ3d!#DK'!#g@-!uR'!te'!t&,!#hp4g!uv1^O2S5B!s^'AQ3_!t-4Q!#hA5!#g90!s+%!#h=%3!#gI%9O2O4!#hK&!#gc/!uu$C!#gc/!#hX,!#hU-!s+%mf4!sQ-:!s='pf:!#hA0Q!#h<%!#]LR0!#[UI!zT%4O2S5D!#]W2!#f8+2Q!#f0&S5EQ44!#a5~!#a52WO2S5F!#a,G5F!#a,1!#a&~!#^d'5DQ48O3S5G!#a8;47!vZ%HQ5F!vZO>!u7~!u7$8!u%7G!#faS!#e3~!td$@!w/$HQ5D!#c+%!#drj4!#drVE!tQ$G!tQ+S5I!#d>-O8Q4HQ4KpB212!#Xa$:!s+$;!#bs$!#bk$!#bc$!#b[$!#bS$!#bK$!#bC$!#b;$i2o4__x9!s4$oi2p5__x1!#|u$pQ!#8j@!#bM'3!#<H'f:O2f4!#bJ6!#<#$f9!#@E%!#aa'Q1If5!#a7&!#b:$8O2S5Jf;!sm7:!sm%:!sm3f9!sf,6O2S5Kf<!sf7;!sf%;!tU5!#Pe%f<O2!t{$!su+7!$gW$!sr,!t>$:Q1G!$'y&f8f9!sE'!s+P!#cAO!s+$o!s+$pf0f8fLfSfZfMfzf7f{fTf[f=f3fR!#cT'tOB!y'$D!#]<$!#^6$!s+$G!s+$!#]I$I!s+$J!s+$!yg%L!s+$M!s+$N!s+$O!sJ-P!s+$Q!s+$R!s+$S!s+$T!s+$U!sz-V!s+$W!s+$X!s+$Y!s+$Z!s+$!#a^%!s+$\!s+$]!s+$^!s+$_!s+$`!s+$!#a6%!s+$b!s+$c!s+$d!s+$e!s+$!#l'$!#`j%!s+$!#f=$i!s+$j!s+$k!s+$l!s+$!#`H%!s+$!#`C&4TQ2AO3S5LeQ5L!$pk&!#Ko&KfJ!#[X$!#Ff%!#`8&MQ1MfL!#^=,!$q5-dQ1FQ!#['%Q1e!#[<$O!#]y<J!#FX%!sN$!#Ex&!zi$1fIO!#_s5a!$Oc&5M!#_y,LQ1MfK!#_y-5M!tc3V!tc+!uP$!tc>!$Vj$J!sN%!tc2H!tc,Q21Q22f0fNQ1Mf!t>$!$rj$1<LS5Ng01=dS5OQ2JO1O3S5P!t^1!$G4&e!#]T$!t^6SQ19Q5NQ5O!tg&K!tg&!sW$!tg1O3fJ!tg%S5Q!$^\0!tm+5P!$[M'N!sp$!u+&!$^d&5P!sp$2Q5Q!$^^0OQ1MfN!uW'!ta&2L!uM%R!s{+O!s{&N!s{0R!s{&!us0^!us+NfM!usIL!us&!sW$!us4K!w\,8Q1LfPfOfN!$^R,QQ1MfP!u921afO!si+!u=+R!u=&Q!u=/!s]2P!s],!uT51IfQ!#`%,e!s4%!uZG!v`%J!se'!uZ2N!uZ'g01>DQ1LfSfRfQQ2<!#_g'!#a0&SQ!#a0-!#_o%5SO2Q4c!#Oe0!#_i&!#a%0!#_W$S5T!#Oe%!$R<&!s^'!sH'!#T'/4!$K}%4!$K}3!#_}%!#`w/!#`$%5U!#Oh1V!sQ3Ff!#h/$fW!#Oh-!#hC%!sG%!#3w&;Q2<!$R@+!#Wm&2Y!v+,2ZO!$Ji$!#g~$!#WJ0!$R='!v'-2\!uy%2\!uy3!$R/'!uz/2^!uz%2^!#V\3!$R@%!#[Z5]f\O2f]O2S5!#4T&!#VT0!v25!s`&^f]O2f^O2S5!ul&5!vD/Q5!vE/Q!#_b&!#V-$!$SN1f!$S5/f!#hR$S5X!vN$!s5+Y!yT1!$S87f!$Rw%5ZO2S5[!yW$!#lH3f!$Ry7f!#h&$S5\!ve%5\!ya4b!vd4f!$S=%5]!ya2!$S23Ffd!sQ&^fd!yd/!s='!$D,$Ff!$S@%5`!yj&!#]T'!yj'50!vL/!#\z&O2Q51!yj1!#]<'!vA-53!yj%53!v43!#\q+!#]k0!#\F%S5a!v6&a!#]S4!#\i256!y]35!sH38Q57!yE0!#\B$!yy+fk!#4?%mfl!#4?0Q!#jm'nfmO!#ao3IfofnO2S5b!vE1!#mQ&!uJ$!s3'!vM0b!vM5!#6Q$pfoO2S5!xZ'd!va&d!va5c!va81IfqfpO2S5!xK'f!vj&f!vj5!$Xo3aQ1IfrfqO2S5!#mP%!v{2g!sY3!tA$sfrO2S5!#m5%5h!w40h!w40Iftfs!v}0fu!#^L%!#`a&vQ!#`a-v!wW+F!s2+!}S/!s:%!#`h2w!s<$S5i!v_&i!s`&!}P,!sH%Q!$TD1x!s^&j!vT&j!}P4!sH%!#`r/!$UT$!}M2y!sN3Ffz!s9$fz!}J/!s:%!sG&{!s3+!#`rU!#`c2!#^o'gO3Q3ZO3!sB-!#^A'hQ!#`V3XQ3^O3S5k!#_8%!#^4-!#^28lQ1;f3O2f5!s>65O2S5l!#]M/!#]x3!sO$2O2!#]N~!#]N$A!#W_+5EQ5D!#]$~!#]$+E!t3&S5m!#UyC!$?#15n!#Xr~!v12!#Zj+CO3S5oQ4E!v?N!#_J@D!#Y$/S5p!#Y'N!$E>+!#Xx_Q1!#X:9!#Uo'Ef5O2f3!#Vc61O2S5qQ2Cf!#q\&!#WN+4Q1IQ5K!s_1!s@$5!#VP-4!#3&,!s+8!#V9=f0f8f[f7p+01DfZf=f1f`f|O!uu%!#Ud~!#Ud~!#Ud~!#Ud/g01?eS5r!$+C&5s!xE&!$wi%!$c3%S5t!#@M&S!#8D&!s+%S5uQ5r!#Eh%SfRO2fSO2S5!#|_%5w!s^'vO2Q!sl+!#F|'UfTO2fU!#;@%!t%3xg01@VS5y!$x;&5z!tm&T!tm,!s>${!#;&+V!#:r/!sq'|Q1;!#7W&!#7U+lQ1;!{$%}!#6aC!#5#?{!#5#/!}z+5m!}JC!}%$HQ1Ef0O2Q5q!{Z/f0fVfMO!$<9$Di2q7__sat3!$<V$qi2r!s7&!$=1$ri2s!s7&!$Aw$sQ5sQ5uQ5wQ5xQ5zQ!u|9!urc!$S}$D!$L%&5~!#8'060!v,V!%QS%!v28UfN!v2'!v#%!ut%!ui%g01AGQ4!#GI$g01AiS61!#?R%!s<%3g01BLS62!sL'O2Q62Q4b!s3$Q4IQ!sW,!%-a$!#Ur%WQ1MfV!#\I+!#Tp,4eO1O3S63Q4IQ1=f1Q3i!%U`$64Q3I!sU$TQ18!#S,$64O3n!%=+&20000O3O4f!tD'5T!tD$S65!%DJ%6!%Ch,XQ1MfW!%Ru$!vQ$0f5!t_&63!t$$g01Bi!s6%O2O6i2t2E!$M4$tf0O1Q2=Q65O!%=h1xQ1|Q1~Q1{!t6&5f4!s}%!%W4$O4!#CI&0f0!%?:6!t/$!$O?$!$O7$!tl%5!t51~!x3$2!s+$3!s+$!%>w%f0!uP+!vw05U!vw%6!vd1f!vd&S67g01CG!v;2Q66!#Zp'X!#Zp%W!#Zp-66!#ZY%67O4f6!$A<,E!#Ie$Q1I!%+'$S6!%Qd'!s%+!$_Q$6!xM$:!s2%;O!#M8'!#L_'6!$qz&!#M94!t:14gQ!sg8!$9]%O2O2S6<!#Mc/6<!#<[&1F!s3,!#Mc-!s;&!$B89!tI+h!tI04iO2S6=!#7b$6>!#JD$6>!#7C/Q2FQ!sI&!$B89!t'+j!uN:j!uN-?!t;&@!#7x$6@!#NO3!sI&!#Y22!t80l!t8:l!t8-A!sm%!#Ny0!s<'!#YU1!t'0n!t'64o!s{%B!se%6B!#OC-!s<'!su9p!su7rO!#Sd3Q4s!sP,!#On'!z[&_f^O2S6C!sH$S6D!#P'-Q6D!t+'1F!s3,!y40!s;%!#P-1!t&&`f_O2S6E!t&&!%Cr$S6G!x}&G!#<O/!x}$!sI%!#PD1!st&af`O2S6H!st&!$O&$S6J!x^&J!x^5!sI%!#PZ-!sq&bfaO2S6K!sq&L!sN%!x?2L!sd3!tW'cfbO2S6M!sd&N!sN%6N!x$0!s<&!s^+2!{&-!w`&!%,H'!#bB'm!}R0!%+}%O2Q2n!#bB1m!}J52p!vu%2p!|t4!%,''!|t1!%+g%S6O!va&O!va4!%,232s!vE2!%,7'!sH+uQ2t!v%/2t!{'0I!$9w&!za-CQ1b!$9O$!#[i$!#5;21b!#\'$fmO2S6P!#4p0!%#V&!zb$!s3'!zb0P!vL5!#d''nfmO2fnO2S6!#F9%6R!z^&R!vg4!sI&!$Bz8ofnO2foO2S6!#jJ%6!#E4%6T!zZ5!$K<4!sm&pfoO2fpO2S6!$VN&!zV1!#i}3!tO'qfpO2fqO2S6!#fj%6V!zR0!#jL%6W!s]0rfqO2frO2S6!#iy$S6Y!w_%fr!wQ1fs!w@/fs!w?,!s2+!w>-!s:&!#fV2!%3#%6!$Su%6!#fS4t!w'7f!$H/$S6[!vr&[!vr3!sH&!#fS/v!v`6!s;'!#fP-!$HU$fw!vM-!s:&!sG&x!s3+!$F7$x!~j$JfzfyO!$AD'6\!vN1Q1Cfy!sO&{fz!sO-]!{%1]!vh,!s3,!{%0]!vj7Q1Cfz!t-&|f{!t--!#uq$S6_!w'&_!w'3Q!sI&!$F75{!sx&}f|!sx-!#l&%6!#gb%6!#gb4!sI&!{92f|!su&~f}!su-b!w_6Q6!#k]3!t_$}!sh%p+01@f~!sk-!#ez%6c!{L0c!w~-Q1Cf~!se,A!sj$O!#hS5p+01!%\U$!#;g'p+01CQ!#;U,!s7&!#;W&!s5/!wr-!s=,!#;[1p+01!#;t$S6!#hG%6d!sf&!w^+!sK,!#;K1p+01!%YB$S6e!wJ&e!wJ3!sK,!#;;-p+01!#<G%!w60!s>-!#;',p+0!#Rl%!s0$!vy-!s@,!sP,H!s6+!#e%?f]Q31O1Q1xQ!%7b'!uo$feQ34!s?%!#T?$`O2S6fQ2Cf!%GQ'3@g01CbS6g!%0v&Q5Ofb!#{y$!#OJ'g01D<S6hQ1G!#=6$iO2Q3G!%4l%6gQ1yQ1Hg01DYS6j!sp+!sd&!%4h&!#Q4'6k!t3&Q6iQ3H!y<$!%5^&5OQ!%5X-y!t/$h!%<`%!s<%g01E;fbfb!t#%fbO2O<O<g01E!tp'g01FJS6l!xT'!s;$!wM&6ifbO3O!%=b%f!#Pa%!sB'!x5$!v9$!tD%!{+%p-0!s%+!tw&!s%D!#iK15?!$He3!%3oCRO2S6mO3S6nQ3XO!$H_,!#j,'gQ5B!#iz/d!s/'!$K['!%4G'!%7Y05>O1S6oO1S6p!%,2%!tT86pO2S6q!sE55<!s:,!u8'6m!u\'BQ3h!u$,!u-'!#k]'!$Kq06q!tJ:o!tf%^O!$KMR!#l5,<O2f=!#l2,3Q3pO4f=!$Jw+=Q5C!$K95!#lj$!sp-=O2f9!#lp/2!sF07O2S6rf=!s5&;O2!$KYGg01Fd!#l#o<!%,\,V!}&%sO!$J-F!#i&$!sS+O7!tQX6sQ4:!#ip+g01GHS6t!sX7f?O6!$K>^0!#mAZ!%5{-4B!{g&!#pdP!%/G~!%/G25HQ4C!$PS~!$PS26O2S6u!yK'!x':@O6!$PA~!$PA,4AQ44O3S6v!#rR55FO3S6wQ6u!v@e!u`:AO6!tuB!vU$6:O2S6xQ4<Q3{!|S-!{C~!v@'6v!#fe%6;!#63$!{V5;O3S6yQ6x!vE|B!vEI12Q69!#4F$z!$W#~!$W#5@!vA$yQ6wO!%<l66sO3Q6z!#y2N!%?%VC!#xi06!t3C!#yj,60!$S@0!$SJt!s+$o!s+$pi2u5__x1!%8+$ui2v!s5$!#Bi$vi2w!s5$!#gu$wi2x4__p!sR%xi2y4__p!sQ%yi2z4__p!sP%zi2{4__p!#hO${!#B=V!#Cc-8!#CG&f0f8!#Cb,8Q1G!$RK%2!$U47>O2S6{!$U7/4O!#{b+7Q1IQ5J!%7|/!#Gt'?!&%M%!$UO-7f9O2S6|!#Q9'f=!&16$!se-fE!%Zt%E!te0Q!#^?$9f;O2!#]e%IQ6{fB!sc1HQ2CfA!#I5&!$UD2E!%[{$!tH$!&&g%!tW'!&$R%!sr,!uX$?Q1GO3!%;%'!s<&=!s<%!#rC,<O!#wR/!s+b!$U}[!s+$u!s+$v!s+$w!s+$x!s+$y!s+$z!s+${f0!wm&!$F2%1Gf]O2Q2C!$EV&!u`%1!u`$f;fVf]fdfefWf^fHfIp+01Rf:p+01Sf1f2f@f7fNf5f\f4fcf3fjflp+01LOM!#xH&|3z!#x3%|i2}3H!s3&}O!s-%!$$oAi2~3H3!%7\$~i302r5pB2130i312q!s2%1i323H!#yQ$32i333H32!s3$3i343H31!s3$4!sk'53H!~g%!#yb%!$X\~!$X\~!$X\b!#R;,1e!#s9$O2S6}eQ6}Q1e!%+_$!%_I%29f0!y4%29Q1e!%vz%0O3!s6$!s<'!%ud$0!#ym'!%sF$Mf\!$Pa=!%4'%!$Pa8!%'&%f!s>-!$PT<Z!#[=%\f[O!#Yf/O1O3f!%[u%O4!un-f!sH$!ty$!%sP$Mf^!ty>]!ty3!#x#-1F!sF'!#x-$O4i362N1pB1136i372B2!s2$7i382EN!s2$8!#|$$!v\%ZfYO2Q1[!v]+!%x,$Mf[!tb>Z!v]<4mQ1[!vVGY!vV&!x+$!vV4X!vV6!%ai$6~g01GlS70Q6~!#5l,Q1GO2S71!#XY4Q!#XT56kQ1[Q1G!#X]&!sb$2O<f0O4Q71Q70!v@,!%07$73!vC&!#81$yQ73O1S7!$6I$S75!tF,!s_$!v[&>!#>|$29Q29g01HS!sf+f1!sI$f0!$@^$>Q2!&Ar%g01I0!%i7%!#=7$!%jg%S76Q73Q74!u'&74!x#$Q1GQ!u1$3O4Q75g01ISS77Q1e!#uJ%78O1!#`'&yQ78!$\d$y!$QI&!#76$_!$34$5[!#8l-Q5r!$Q'&6f!$3S-!$PH&79!#:%0Q5r!%0\'!sR%4x!$45-4|!sV3yfc!#_@%H!#[$&!$3b-e!#an/!s+&-0!$3_4!#U]$!$0f_!$0V$!$p[4!#H+92O6!#ClAxp-0Q71f1!#<Z,x!$^c'!%0X$Mfe!|v;5_!~S:5^!~L+S7:f7O!$1S;i39!$4O%6pB2139i3:4cst!sE$3:i3;3EN0!s3$;i3<2!s2&<pB0136!s+$7!s+$8!#6p/!#5B%Z!z{'!uF$!&&C$Mf]!#3>=\!#3><qQ1Zf1O!#6rD!&,i%O1O3fZ!#3,7Zf!t'%2<Q6C!zK%!#nh'6EQ!#nP/!&:+&Q1F!s3'S7;!#nS1!s>%!#nS26!%x5$S7<!#i[$7!$,+&!s`'!sI+!#n;26!&:j%7=!{_%7=!#m{4!&:f4Q6!&8b%!#mc1M!sP3FQ!&'x'j!#mH-!s<'1;Q2l!s+$<!$Yr%!#uP+f!v=/ff!tv&>!v?$!s5+?!#uV0f!v=7f!&-3%7!%|$$Q7@!v<3!sH&!#uV2!$TV$S7A!v:&A!v:3!sH&!#uV/i!v86!s;'!#uV-!ux%f!v5/f!v4,1Ffk!vA,<!#|?+!yT+!%Hs/!#{m&O2Q6R!yI2!%Hk56!$f^%6!$f^3!#{l+!y>2!%GG%7B!v&&B!y>5!#{l26W!y63!$cV26YQ6X!y-/6!$fP+!#{s'sfrO2!$Xp1Q1Cfr!#=M%!$Y4%!#se,!#x[-s!sL&uft!sL+S7C!v[07C!v['1F!s3,!vc/!s;&!#x[5t!t-&vfu!t--D!vL&E!z0&E!w-4!sI&!#x[5u!sx&wfv!sx-F!sx&G!wF&G!wF4!sI&!#x[2v!su&xfw!su-!~l&!wf1!s<'!#x[1w!sh&yfx!sh-!&HA$Q7I!x-/!s<'!sb%!#}3&!~>%!$Zi%!$]k'!#Rl'EQ1af|!x0+F!s2+!~8/!s:%!$]k2}!s<$S7J!w-&J!#=;/Q2!sH'!$]k2~!s^&K!vl&K!~84!sH%!#wz2!#TM$Q!#wz3@!sT3Fp+01!&_q$!s0$!vC-!s@,!sP,B!s6+!$]}@70!#9U1[!#w91!wq$yf!#E7,!wt%L!#EcL!s{$!ti$If0!sl,!#D$&M!t-&O1Q!&-#$!&-&+Z!t#$yQ7Mg01J8S7Nf[!t\'!&,}'!u$$O<O<fXO4Q7L!#F_-p+01Ip+01HO2S7OQ1Zf\!#Ek&!sd$Q7OO1S7P!u]&\!u]03S7Q!#Fz?76Q7OQ7P!#F4&PO2!t1&Q!uM%\!uMBQ7Nf\!tG'!uH+\!uH+[O4Q7QQ77!#?a$!#Fg%f]!wk$77!uX&!yH$JO2S7R!#G5/R!x:%!#]o9!$cS;a!#vm+!%Ca'!%E1'Y!#u{%O!%E08!#yk+!#wP3!$d@+!#x#'BO3Q3W!#w`5!tk4a!sk4hQ5k!tU<!t1,@!uC+6n!sC'!%E'&!%Dx'3VQ5A!tU8!#xSNp!&,'-f3!s2-2Q!&--0of8!s1&6r!&,`2!$eu~!$a['!#kw16uO3!%D&~!%D&/G!#xoHG!#kv~!#kv5!%Af,5oQ4G!v'N!$gg~!w{%!%EV7;O3!$gdQ!#mXVG!#mX:!%AP0!#m&jQ!#4]:!#ju04N!%@|82O2Q2Cf!$a9&!#k%4!s\8!$|5$f3!s\3Q!#k$-;O2!%}d0!s~$6!#iO1!%|N&f7f8!sQ'!s+J!%|>R;fWfPp+01L!#gg$MfOfVf@f6fUf5f\ffp+01FO?!#SH$i3=5cst!%wc$3=!#S+$!#R}$!#Rw&!#gdC!%?c~!%?c~!%?c>1F!#SP'1Ff!%pn%3!%?k%7!z<%KQ1LfbQ!#U[$a!#W{;X!#UT+S7S!$\T0I!ye$2f0Q!$7m$ff0!$`E12!#Uj/1gf5O3!#V->2fO1O3f!#<|%S7TO!%@/+!uB$!#VK$S7U!%@/,!$R\$Mf`!#Wp=!#W'+!#Z?5!u?'Q7U!u@'Q7U!uAC4!uAA1a!&\>&!uI$]!#<w'4Q1NQ4IQ62Q5Y!#cQ%V!tR$!uD$c!uD&b!uD>a!uDDf0Q1fQ5Z!u;C6!wVBh!u3$!%]$+4i3>1bpB013>f0g01J\S7Wg01K<Q1>Q4IQ7VQ7WO3!&Xh+5!&co$!'=p&!s?-Y!s?&!s`&62!sR&2!sh$!sU%g01KW!vG'!'01/bQ!zN25YO2Q!yI%!%Dm'!%kO$Mfc!vl;79!{G/X!sw1\!$du&7Y!vW37!xlEi!xl,`!{7'Z!%Dm0dQ7XQ7Y!$ec'!t}$7X!ty,7Y!xP&7Z!%De0!%mR$Mfd!}p<]!uO/[!#nE2!zY&!uV'\!tQ+!t#$7[!tQ-\!#a30!ux'8!uxD1C!#3g%J!%pn$!#Qt'!v5'a!{y+7:!#e?'!%mw$Mff!{g>e!{g?5`!#eF'!sy&!%m{$!s|$g!xw<>!#cn-!sH'!s~/7?!s~'!v-8;!v-A4~!ui$!%ge&4f1i3?2_H!|Z$?i3@2B3!s2$@!#mc$n211!}r$1012!}{&pB213!&3L$n!s2,37i3A2EM!s2$A!#g24i3B2n'!s2$Bf0O1n0112601020111126f0f8f2O!#{b$!&4_$!#hN$6O4O5!t='!$p/&i3C1en10213>12i01021113C!sq$!s]$>!sY$i!wC&SQ1MfRO1g01L8fQO1O4eO8!to%i3D2B1!s2$D!um'0!um%0!um,i3E1B!t$$E!ur-Ei3F2K!#}M$F!sD5!s{$!s+%?!vp20!vp2!s^2!s+Ei3G2HC!t&$Gi3H3HA0!s3$Hi3I2HS!s2$Ii3J4HA32!s4$Ji3K2C!t]%Ki3L1!s1%Li3M2H!wz%Mi3N1v!s1$Ni3O1c!s1$Oi3P1!sx%Pi3Q1!sR%Q!wU$5i3R3Σ!xI%Ri3S2AF!s2$Si3T2RT!s2$To").
Qed.

(** The unpoison from the old ceiling [c] down to the VLA's base takes the poison's shadow off whole when the
    shadow under it starts with a poisoned byte. *)
Lemma aunpois_restore : forall A S c c' (b : byte) v, A mod 32 = 0 -> 1 <= S -> apois_R A S + 32 <= c ->
  c mod 8 = 0 -> c' = A - 32 -> bv_unsigned b <> 0 -> aunpois_vsh c c' (apois_vsh A S c ++ b :: v) = b :: v.
Proof.
  intros A S c c' b v HA HS HC H8 E NZ. unfold aunpois_vsh.
  pose proof (apois_len A S c HA HS HC H8) as L.
  replace (Z.to_nat ((c - c') / 8)) with (length (apois_vsh A S c))
    by (subst c'; replace (c - (A - 32)) with (c - A + 32) by lia; rewrite <- L; lia).
  rewrite skipn_app, skipn_all, Nat.sub_diag. cbn [skipn app dropz].
  rewrite (proj2 (Z.eqb_neq _ _) NZ). reflexivity.
Qed.

(** hworldA's runtime stack shadow starts with the mode cell's poisoned left redzone. *)
Lemma vsh_head : forall (vsh w : list byte), vsh_okP vsh -> exists b v, vsh ++ w = b :: v /\ bv_unsigned b <> 0.
Proof.
  intros vsh w (L & N). destruct vsh as [|b v]; [discriminate L|].
  exists b, (v ++ w). split; [reflexivity | exact N].
Qed.
