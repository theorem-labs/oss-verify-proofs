(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/simdjson/fuzz_dump/proofs/lib/Spec/FmtFpDig.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
From Stdlib Require Import ZArith Bool Lia List.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.Spec Require Import Prelim SoftFloat FmtFp SoftFloatProps SoftFloatProps2 SoftFloatProps3.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_FmtFpDig () := KReplay.lz_vm "##v\I47Corelib4Init9Datatypes3nat00C!sE;7nat_ind!sf<4list00!sF,7Numbers7BinNums1Z!sD/!sd$5Peano2le00K!tf@2!sEA1!s~3Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!t{?1!sD@2!sD=8positive!si?!sK,!spH3!u=<3pow!uZ>t!s_=add!sC=mul!vs82eq!vr>6modulo!s}=sub!sc=of_natC:9OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only4GzFP4Spec6Prelim7zlength!uL:x!z[4!yz,6option!sH>4prod00!u1s5FmtFp:fmt_fp_digK!tOA1!tOs8!tO$Dig5nreprK!v@C!tO}7ZERO128!#4O;6!xM%!yTz4znth!{==divC!#417notC4!s\&9micromega;ZifyClasses7rew_iff!sMB5mkrel!t388iff_refl!siB6mkapp!#6I2!~5,1!sfB3inj!sI68ZifyInst7Inj_Z_Z!u@Eapp!vj34Znat5Nat2Z6inj_le!w4<>pow_pos_nonneg!~/84True!#4W=:pow!sf&!|b=list01I!uE5:ZM!uP,!t#$!z$$00K!sR56VarMap1!sp9!sD,!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eK!#=^?uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203K!uOA1!#4rC2!uQF3!v|<8B!sJ&C!yM@CZ!sT$Checker_sou!wY?bool!#AY=!sF%1!t@A=!t@0C!zI<4find!#3n8eq_ind_r!#6br9SoftFloat;f128_to_u32!t4}8!t4$mul!u?~!u?$of_i!u?~!u?&sub!u?~!u?'u32!#<j;4neg!#C^<3eq!to~7!to$le!#BZx9F128_ZERO!#??{upd!#Al{?sub_trunc_nrepr!#<d=8inj_succ!sJ>9i!#<c&!#5zE5!#;S?2!#8@D!sIF3!t2@3!#9%H5!wEs>!z[+Props9!z`$pack!|1<4log2!#M/<divid!#AG<:mod_!sJ%!w^F7!vuE7!#RY=N!w^8!vu6!#TC85Fals!#UF4!#NE+1!#9r76!#9r$!#:6;transC5!u++!t|&6IntDef!#R-$!sE?pow!tF<sym!sB87f_equal!w^<9mul_assoc!~?|2T9!vh83and!#IGC;!#KA%_rev!sQB9and_morph!#K'Beq_iff!#6+y;zupd_!#OP~m<znth_!t6$eq!xI<7div_pos!#J[A!|97!#J[:!|eE5Psatz06!sOK!tLO1!ua<Bdiv_lt_upper_bound!#3HD5!wdz=!wd,neq!v#K4!u#>3Pol!#`zA3!}u|<!#@K%_zero!t4}mul_1e9!t4~Dig7K1E9_eq!u=}!#J6$!#@X%!t4{A!#_T+_unfol!#dS<6eq_dec!#;-16Specif7sum!#Nv$!ty|=!xF'!v0$!#c_8or!#VXG6!u[<=mod_pos!~X<!}$85!sOK7!#AJ<succ!#3pD4!#5;M!#Te+!t;&:Znumtheory<Z!#A|%_mo!#H_|9pow2_pos'!un<?!#CP$_factor_l!tZ|8!tZ$!#Reu!#<8'!#=?$_zup!#C@87iff_sym!#K9=7inj_iff!#CC>add!sE?div!}9}!#7g&!}9$".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac dlia := Z.div_mod_to_equations; lia.
Local Ltac dnia := Z.div_mod_to_equations; nia.

Lemma K2_eq : f128_of_i32 2 = f128_pack 0 16384 0.
Proof. vm_compute. reflexivity. Qed.
Lemma K28_eq : f128_of_d D_0x1p28 = f128_pack 0 16411 0.
Proof. vm_compute. reflexivity. Qed.
Definition T9 : Z := 1000000000 * 2^83 - 2^112.
Lemma K1E9_eq : f128_of_i32 1000000000 = f128_pack 0 16412 T9.
Proof. vm_compute. reflexivity. Qed.

Definition nrepr (L N s : Z) : Z := f128_pack 0 (16383 + L - s) (N * 2^(112 - L) - 2^112).

Section Pow.
  Lemma pow2_pos' : forall a, 0 <= a -> 0 < 2^a. Proof. intros. apply Z.pow_pos_nonneg; lia. Qed.
  Lemma pow2_mul : forall a b, 0 <= a -> 0 <= b -> 2^a * 2^b = 2^(a+b). Proof. intros. symmetry. apply Z.pow_add_r; lia. Qed.
End Pow.

Lemma nrepr_T : forall L N, 0 <= L <= 112 -> 2^L <= N < 2^(L+1) ->
  0 <= N * 2^(112 - L) - 2^112 < 2^112 /\ 2^112 <= N * 2^(112-L) < 2^113.
Proof.
  intros L N HL HN.
  pose proof (pow2_pos' (112 - L) ltac:(lia)).
  assert (E1 : 2^L * 2^(112 - L) = 2^112) by (rewrite pow2_mul by lia; f_equal; lia).
  assert (E2 : 2^(L+1) * 2^(112 - L) = 2^113) by (rewrite pow2_mul by lia; f_equal; lia).
  nia.
Qed.

Lemma nrepr_packed : forall L N s, 0 <= L <= 112 -> 2^L <= N < 2^(L+1) -> L - 16382 <= s <= L + 16383 ->
  packed 0 (16383 + L - s) (N * 2^(112 - L) - 2^112).
Proof. intros. pose proof (nrepr_T L N H H0). constructor; lia. Qed.

Lemma f128_le_nrepr : forall L N s, 0 <= L <= 112 -> 2^L <= N < 2^(L+1) -> L - 16382 <= s <= L + 16382 ->
  f128_le (nrepr L N s) 0 = 1.
Proof.
  intros. unfold nrepr. pose proof (nrepr_T L N H H0). apply f128_le_pos_zero; [constructor; lia| lia| lia].
Qed.

Lemma f128_le_zero : f128_le (f128_pack 0 0 0) 0 = 0.
Proof. reflexivity. Qed.

Lemma to_u32_nrepr : forall L N s, 0 <= s <= 60 -> 0 <= L <= 31 + s -> 2^L <= N < 2^(L+1) ->
  f128_to_u32 (nrepr L N s) = N / 2^s.
Proof.
  intros L N s Hs HL HN. unfold nrepr.
  pose proof (nrepr_T L N ltac:(lia) HN) as [HT HM].
  destruct (Z.lt_ge_cases L s).
  - rewrite f128_to_u32_small; [| constructor; lia | lia].
    symmetry. apply Z.div_small. split; [lia|]. eapply Z.lt_le_trans; [apply (proj2 HN)|]. apply Z.pow_le_mono_r; lia.
  - rewrite f128_to_u32_val; [| constructor; lia | lia].
    replace (2 ^ 112 + (N * 2 ^ (112 - L) - 2 ^ 112)) with (N * 2^(112 - L)) by lia.
    replace (16495 - (16383 + L - s)) with ((112 - L) + s) by lia.
    rewrite <- pow2_mul by lia. rewrite <- Z.div_div by (try apply pow2_pos'; lia).
    rewrite Z.div_mul by (pose proof (pow2_pos' (112 - L)); lia). reflexivity.
Qed.

Lemma sub_trunc_nrepr : forall L N s, 0 <= s <= 60 -> 0 <= L <= 31 + s -> 2^L <= N < 2^(L+1) ->
  let R := N mod 2^s in
  (R = 0 -> f128_sub (nrepr L N s) (f128_of_u32 (N / 2^s)) = f128_pack 0 0 0) /\
  (R <> 0 -> f128_sub (nrepr L N s) (f128_of_u32 (N / 2^s)) = nrepr (Z.log2 R) R s /\ 2^(Z.log2 R) <= R < 2^(Z.log2 R + 1) /\ 0 <= Z.log2 R < s).
Proof.
  intros L N s Hs HL HN. cbv zeta.
  pose proof (pow2_pos' s ltac:(lia)) as Ps.
  pose proof (Z.div_mod N (2^s) ltac:(lia)) as DM. pose proof (Z.mod_pos_bound N (2^s) ltac:(lia)) as MB.
  pose proof (nrepr_T L N ltac:(lia) HN) as [HT HM].
  pose proof (pow2_pos' (112 - L) ltac:(lia)) as P1.
  destruct (Z.lt_ge_cases L s) as [SM|BG].
  -
    assert (N < 2^s). { eapply Z.lt_le_trans; [apply (proj2 HN)|]. apply Z.pow_le_mono_r; lia. }
    rewrite (Z.div_small N (2^s)) by lia. rewrite f128_of_u32_zero.
    rewrite (Z.mod_small N (2^s)) by lia.
    split; [intros; lia|]. intros _.
    assert (HLg : Z.log2 N = L) by (apply Z.log2_unique; lia).
    rewrite HLg. split; [|split; [exact HN| lia]].
    unfold nrepr. apply f128_sub_zero_r; [constructor; lia| lia].
  - set (q := N / 2^s) in *. set (R := N mod 2^s) in *.
    assert (Hq : 2^(L - s) <= q < 2^(L - s + 1)).
    { assert (E1 : 2^L = 2^(L-s) * 2^s) by (rewrite pow2_mul by lia; f_equal; lia).
      assert (E2 : 2^(L+1) = 2^(L-s+1) * 2^s) by (rewrite pow2_mul by lia; f_equal; lia).
      pose proof (pow2_pos' (L - s) ltac:(lia)). nia. }
    rewrite (f128_of_u32_val q (L - s)) by lia.
    unfold nrepr.
    replace (16383 + (L - s)) with (16383 + L - s) by lia.
    assert (EQT : q * 2 ^ (112 - (L - s)) = (N - R) * 2^(112 - L)).
    { replace (112 - (L - s)) with (s + (112 - L)) by lia. rewrite <- pow2_mul by lia. nia. }
    rewrite EQT.
    split.
    + intros HR0. rewrite HR0, Z.sub_0_r. apply f128_sub_same; [constructor; lia| lia].
    + intros HR.
      destruct (Z.log2_spec R ltac:(lia)) as [LR1 LR2]. rewrite <- Z.add_1_r in LR2.
      set (LR := Z.log2 R) in *.
      assert (HLR : 0 <= LR < s).
      { split; [apply Z.log2_nonneg|]. apply Z.log2_lt_pow2; lia. }
      split; [| split; [lia| lia]].
      rewrite (f128_sub_exact (16383 + L - s) (N * 2^(112-L) - 2^112) ((N - R) * 2^(112-L) - 2^112) (LR + (112 - L))).
      * f_equal; [lia|].
        replace (N * 2 ^ (112 - L) - 2 ^ 112 - ((N - R) * 2 ^ (112 - L) - 2 ^ 112)) with (R * 2^(112 - L)) by lia.
        replace (112 - (LR + (112 - L))) with (L - LR) by lia.
        replace (112 - LR) with ((112 - L) + (L - LR)) by lia. rewrite <- (pow2_mul (112 - L) (L - LR)) by lia. lia.
      * constructor; lia.
      * assert (E1 : 2^(L - s) * 2^s = 2^L) by (rewrite pow2_mul by lia; f_equal; lia).
        assert (E2 : 2^L * 2^(112 - L) = 2^112) by (rewrite pow2_mul by lia; f_equal; lia).
        assert (G : 2^L <= N - R) by nia.
        nia.
      * lia.
      * lia.
      * replace (N * 2 ^ (112 - L) - 2 ^ 112 - ((N - R) * 2 ^ (112 - L) - 2 ^ 112)) with (R * 2^(112 - L)) by lia.
        rewrite <- !pow2_mul by lia. replace (LR + (112 - L) + 1) with ((LR + 1) + (112 - L)) by lia.
        change (2^1) with 2. rewrite Z.pow_add_r in LR2 by lia. change (2^1) with 2 in LR2. nia.
Qed.

Lemma T9_range : 0 <= T9 < 2^112. Proof. unfold T9. split; [vm_compute; discriminate| reflexivity]. Qed.

Lemma mul_1e9_nrepr : forall LR R s, 0 <= LR -> 2^LR <= R < 2^(LR+1) -> LR <= s <= 60 ->
  let P := 1000000000 * R in let LP := Z.log2 P in
  f128_mul (f128_pack 0 16412 T9) (nrepr LR R s) = nrepr LP P s /\ 2^LP <= P < 2^(LP+1) /\ (LP = LR + 29 \/ LP = LR + 30).
Proof.
  intros LR R s HLR HR Hs. cbv zeta.
  set (P := 1000000000 * R).
  assert (HP : 2^(LR+29) <= P < 2^(LR+31)).
  { subst P. rewrite <- !pow2_mul by lia. change (2^29) with 536870912. change (2^31) with 2147483648.
    pose proof HR as HR'. rewrite Z.pow_add_r in HR' by lia. change (2^1) with 2 in HR'. nia. }
  destruct (Z.log2_spec P ltac:(lia)) as [LP1 LP2]. rewrite <- Z.add_1_r in LP2. set (LP := Z.log2 P) in *.
  assert (HLP : LP = LR + 29 \/ LP = LR + 30).
  { assert (LR + 29 <= LP). { subst LP. apply Z.log2_le_pow2; lia. }
    assert (LP < LR + 31). { subst LP. apply Z.log2_lt_pow2; lia. } lia. }
  split; [| split; [lia| exact HLP]].
  unfold nrepr.
  pose proof (nrepr_T LR R ltac:(lia) HR) as [HT HM].
  pose proof (nrepr_T LP P ltac:(lia) ltac:(lia)) as [HTP HMP].
  rewrite (f128_mul_exact 0 16412 T9 0 (16383 + LR - s) (R * 2^(112 - LR) - 2^112) (P * 2^(112 - LP)) (LP - LR - 29)).
  - f_equal; lia.
  - pose proof T9_range. constructor; lia.
  - constructor; lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - unfold T9. replace (2 ^ 112 + (1000000000 * 2 ^ 83 - 2 ^ 112)) with (1000000000 * 2^83) by lia.
    replace (2 ^ 112 + (R * 2 ^ (112 - LR) - 2 ^ 112)) with (R * 2^(112 - LR)) by lia.
    subst P.
    transitivity (1000000000 * R * (2^83 * 2^(112 - LR))); [lia|].
    rewrite <- !Z.mul_assoc. f_equal. rewrite !pow2_mul by lia. f_equal. f_equal. lia.
  - lia.
Qed.

Lemma mul_1e9_zero : f128_mul (f128_pack 0 16412 T9) (f128_pack 0 0 0) = f128_pack 0 0 0.
Proof. vm_compute. reflexivity. Qed.


Lemma fmt_fp_dig_unfold : forall k big z y,
  fmt_fp_dig (S k) (big, z, y) =
   (let zv := f128_to_u32 y in
    let y' := f128_mul (f128_of_i32 1000000000) (f128_sub y (f128_of_u32 zv)) in
    if negb (f128_le y' F128_ZERO =? 0) then fmt_fp_dig k (zupd big z zv, z + 1, y') else Some (zupd big z zv, z + 1, y')).
Proof. reflexivity. Qed.

Definition ZERO128 : Z := f128_pack 0 0 0.
Lemma zero128_eq : ZERO128 = 0. Proof. reflexivity. Qed.

Lemma dig_iter : forall (m : nat) fuel big z L N,
  (m <= 3)%nat -> (S m <= fuel)%nat -> 0 <= L <= 55 -> 2^L <= N < 2^(L+1) -> N < 1000000000 * 2^24 ->
  N mod 2^(27 - 9 * Z.of_nat m) = 0 -> 0 <= z -> z + Z.of_nat m + 1 <= zlength big ->
  exists big' n,
    fmt_fp_dig fuel (big, z, nrepr L N 24) = Some (big', z + n, ZERO128) /\
    1 <= n <= Z.of_nat m + 1 /\ length big' = length big /\
    znth big' z = N / 2^24 /\
    (forall i, z <= i < z + n -> 0 <= znth big' i < 1000000000) /\
    (forall i, ~ (z <= i < z + n) -> znth big' i = znth big i).
Proof.
  ltac2:(KReplay.run1z (kr_t_FmtFpDig ()) [] "#7^yp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp'2p'3g0000S10g000OQ10Q!s1$10S11g001PS12O1Q12!s%%g001nS13f5g002HS14Q!s%$g002gS15O1O1S16O1S17O2Q13Q14f6O1f5O2g003FS18g003aS19g004=S1:f3O2S1;Q19f3g004[S1<g0059S1=Q!s%$g005^S1>!s1%6CS1?!t7%@O1S1AO1S1B!s7%CO2O2S1DQ18Q!t0$6hS1EQ1<Q1>Q!s\'Ff4O2S1Gf3!tc$7ES1Hf3Q1EQ1Fg007aS1If4!s[$?O1O2!s$%S1JQ1Hf4g008>S1K!s{'!s%;=!s+-!s/%=!s>1!sA2!s>/!tw&LO1S1MO1S1NO1!s$AS1O!s=9P!uN%!t|-!vS$QO1S1RO1S1SO2S1TO2S1UO2S1Vg008[S1W!x\%95S1Xf5!v;+9US1Y!ss$BO1S1ZQ!v#&!uC+!u1&[O1S1\O1S1]g00:2S1^f:!vk,Q1:O3Q19Q1:f8O2S1_!s3$IQ1If9Q1^f<O1O2!wI,g00:RS1`Q12f:O2S1a!s:$<1S1bQ11Q!zc%!s-'b!zn'8Q1Wg00<Kg00<mS1cQ1c!sM,!xC$d!s-&eO1S1fg00=MS1gf>g00>nS1hQ!sH$Q1h!s^-f=f<O4g00?NS1if;f:Q1SO3O4!tc$@mS1jQ1eQ!sc:1Q1If<f0O2!sj$AOS1kO4O2O3!u#$8!v$$!uo%f0O2S1lQ19f0!v<$^f?O1!v5,S1m!vl%8Q1W!}p%C0S1n!t5$O2S1oQ!s3%=O2S1p!t0&!xI&CPS1qf1f<!u+$DlS1rf:Q!xy%s!sQ&!t%%9f=f0O2Q1H!tU$f=f!x7&S1t!u#':Q1qf3!tD%u!sR$Q1uQ1P!sM%vpB1000i201ipB1120!tR%EIS1wQ1tO1!te%!sZ$qf?!sn%xO3!s^%!sY%!yS'O2i211npB0121O2i224big'!s6$2O2!sY+!s+Ji231N!t0$3i241L!s1$4i251z!s1$5i263big!s3$6i274fuel!s4$7S1yi281m!tJ$8Q10!xW-!s%'3Q15Q17O2S1z!#5h$Q15!#5i$Q1DQ1JQ1V!ut'!|y+Q1YQ!|l&]Q1^!sX$O2S1{O2S1|O2S1}!|T+!|J2!sR&!y<,Q1aO2!tj$!tK,!x=$!|ICQ1fQ1gf3!{0;?f>O4Q1if=f<!{h$S1~O4O2Q!{fE>!{f%Q!{a'S20!{d'!{U/!t{$!{V-2!z7$S2!{Y,Q!{J+?O2S23!{J-Q!{E$>O2Q1rf<!{@%24!{@2?!{@0?!{@+25Q!zt'!zo+Q1wQ25!zj2A!sY$!zg6S26O!zM$!ze%!z]'i292Hf!sO$9f<!wZ-Q15O2S27g00EbS28!xD,;!xp-29!v,/:Q!#5j$<O2S2;O2!sZ0:!xs02;O2S2<g00FIS2=!xV'9Q12f0i2:1x!tp$:!s9%!}U%FnS2>Q19f!yG$O1i2;1y!sM$;!sS%S2?Q2:!tA,2f0!sl':O1S2@O2S2A!#7n/GLS2B!|,-!s%+I!se0!s19I!ti+H2S2C!s1&LS2D!s?,oS2EQ1I!u&&4!w@&8!wN%S2FQ29Q2AQ!tS_2Ff;f;Q!tO$f!vv$G!zk+2@g00ISS2H!z\$!t$+^!s%$!sx90!sq%Q1^f0O!yB':S2IQ15Q1:!sD':O2S2JO<S2KOB!vs'!s-+!sK&!y3,LOBQ2;!s%$!sA$!xp%MO<f1O4Q2<Q2!|7+Xf:Q1}O2S2N!#3[%!s>-!#4>4:!{F%OO2S2P!#46%S2QQ!ym,W!~M+!u[+W!#5o-2>!s7%!wl$3S2RO1!yn1SQ2N!tN;!ym%!~,$UO2S2VO2!x=:X!x=FX!ta'!vC%!y`&Q2EQ1X!y[;Wf:f!w]&f!w\$XQ1}Q2V!tU:E!tUFE!tU=E!tU;Y!v8$F!xi'FO2S2ZQ1|Q2U!tX:Y!tXFY!tX=Y!tX;[!wd$Z!tX'ZO2S2\Q1{Q2T!tX:K!tXFK!tX=K!tX;]!z`$]!tX']O2S2^!}T-Q2KOBOBOBS2_OBQ1:!|o$JO<f4O4Q2QQ28Q27!#Bc,!}-&`!{D$!~0%3!sv$9g00J8S2a!#7h+!}A'L!}o'JO<f2O4Q2`!||$z!#Ab&<!#I^,2bO2S2c!t-5Q2a!sn+Q17Q2b!v$'!sX$dO<S2ef;O4Q2cg00JZS2f!x}$!}O$gQ1H!t:$!y,$h!tH&2O!#B{%:Q2P!#Ac0S2i!tm'!sY$jg00KBS2kg00K^S2l!t&%f1O3pB0000i2<2Ha!w?$<S2mQ2jQ2k!t6'!t'/!sF$nQ!tl%1SO2S2oQ!ta+!s7%p!t}'!~6$q!tg1r!t&&!tR%1S!tR,!tL's!tL01T!tL3t!tL'IfB!#5{-uO2!tX-IfC!sC/v!vJ+!#43%IfD!sF/wO!#EF1!tu1IfE!sT/x!u+3!u%1!t0$2xO2S2y!u41!u1%fDO2S2z!t|+fEO2S2{!to/f!w~$|!xE3}!te/fG!v[5~!tX5fGO2S30!ve231p-0g00LBS32g00LbS33!#Dn$33O1g00MNS34Q12!s3%lS35!s3'NJS36g00NnS37!s;'OYS38g00P8S39Q39g00PXS3:g00Q8S3;Q!sQ&Q38Q!sG$Q!sB%\S3<!#>-$RGS3!#9m$!w0+3>g00RjS3?Q!sA&:O2S3@O4g00SQS3AO7g00T1S3BQ39!tW$TSS3C!t<7f2O6O8g00U7!sE,!sv$Dg00UYf0f2Q2Cg00VKS3Eg00VkS3FO2Q1WQ!s6$WKf0f2O2Q3FO3dg00X7!tc%f1O3O4S3Gi2=4__ffpB212=i2>8__varmap!s8$>i2?5__wit!s5$?i2@4__p!#;x$@p-0Q2`f1!wo-@f0!#ITJQ15!#Hw:KfJ!#IU$IfH!#R?'!#IREJ!#IR1Q18Q!#I$7K!#RS'!#H}+J!#H}$H!~f%3H!#H}1K!#H}/K!#H}'3I!#H}83I!#H}1M!#H}:!#Hz6f:O2i2A7__arith!wD$Ai2B6__sat0!s6$Bi2C!s6%1!s6$Ci2D!s6%2!s6$Di2E!s6%3!s6$Ei2F!s6%4!s6$Fi2G!s6%5!s6$Gi2H!s6%6!s6$Hi2I!s6%7!s6$Ii2J3Hm!tK%Ji2K3Hf!s3%Ki2L3HD!s3%Li2M5Hlen!s5%M!uI$9!#Ol0Q14!#EF$g00XVS3JQ1fg00Y4S3KQ1if<f;!#O=$3LO1S3M!}#%ZZS3Ng00\=Q1PO1S3Og00]cS3PQ1~g00_FS3Q!s~%O!z+$3E!s~%`lS3Rg00aJS3Sg00agS3Tf0g00cIS3U!#Dv$2O1S3V!#Q,>g00diS3Wf@f?f1O3Q1If?!~\/XO4f0O4S3Y!zm+3YO2n010!s#$2!#:Z$N2y'!v:$Ni2O2zv!s2$OS3Z!|#$!|LFf!{sG@!{s0S3[O3S3\!{y<A!{y6@!{y%>!{y&]!{y2A!{y0A!{y,^!{y:^!{y2Cf!vU$_!#Q{73`O2S3a!|&5i2P1o!s3$PQ3J!st$rf;!tr&!vI%!#40F!y3$Q3RQ3SQ3TQ3NQ3OQ3PQ1if?f>!z=&cQ3Qf2!yh%S3dQ!yC-Q1gf4!wH:Q3WfAf@f!vq$If@!y;/eO4Q3dO4S3f!y<,f!y<0101Q!wv%gQ!ux7!s-$5g00fES3h!|<&Q!#Tg-=!#Tg,3i!tM/j!#Tg%>O2S3k!#Tg-=!#Tg23kO2S3lQ!#Tb2!tM$:Q19Q2?Q3j!se+2@O2S3m!sh-!#RI`Q3iQ3m!#S6b=f=!#MF%=O2S3n!#H`2!#R,4LOBQ3kQ3k!#Fs%!u~%oO<f3O4S3pQ3l!#Qx/<!#Qx$3q!#Qx1<Q!#QZ+3r!#QZG2SQ3q!sb&!#Pkb2Wf<f<!ur&<O2S3s!#P:&!#KF16O4S3tQ3r!uM$!#7L/3!x6$!#KZ-IQ1^f3O!#^[-3uO2S3v!#Jf9!#Ki5!s~$!x5%f0!so/w!u5%S3x!t4&O1S3yQ!#Wy%!#W|'4!#W|%3xg00gnS3zf3!te'!#Ww'!u1$O<S3{!#Ly$S3|Q3v!#L|%2cQ2ef=O4S3}!#L3$hRS3~f!tx$!#Ec$^f!|N%40Q2gQ2iQ2mQ2nQ2oQ2rQ2sQ!#IP'2xO2S41!#ID/F!uL-42!#ID4G!sF/3!#ID2S44!#IG2H!sW/5!#Gp346!#IJ545O2S47!#Gq148!#IM%GO2S49!#IM+H!tu1fI!te5:!#IG/J!tU5;!#IG5JO2S4<!tT3=Q32Q!#I:-Q!#I5%Q!#I0+i7S4>!#GB6Q!#Ho8Q3<!}g$@Q!#HP+SO2S4?O4Q3AO7S4@!saA4?!sa-<!#v#,LO1S4AO1S4!#x@$4CO2!s{+DO7Q3DQ3GpB212=!s+$>!s+$?Q18Q2p!v-$SQ4CO2S4EO2!#Ao%AS4F!s/$B!s+$C!s+$D!s+$E!s+$!sD%!s}%H!s+$Ii2Q4cstr!s4$Q!s+$J!s+$K!s+$L!s+$MS4GQ!#4X$!~7%!{b%!{R$Q!{M&!{>>41Q44Q46Q48Q49Q4:Q4;Q4!v3$!w{2g00i[S4HQ!#rW%4I!x,'Q36!w-8!x?\g00j9S4!#>0$?O2S4K!wG+L!xDBK!xD-!x#,O7S4MQ!#NI%!tg;!t&Hg00j\S4N!t{$!yS+=Q!yH%OO1S4PO2Q4?O3!tJ+O8!yJ;i2R4__x!#M}$RS4Q!sw$!#uE%f0O2S4R!#nj%CO!#w,&!sB$!#7S$f1Q1IQ4P!{c$!}{0!su$Sf0fJfFO!#JE$A!s+$!z?N!s+$!z7>T!z7y!s%%!z=5k?S4U!wO$!zC$2O2S4Vf1!s5&3O2S4WO4!zTw!yl%!zO&>!#7C'X!zT+Y!sfBXg00k]S4Z!sk'=!sk+[!za-\!za,\!yK=!yC%i2S4__x!#DQ$Si2T4__x3!s4$TS4]!vg,!#I9$0!}k%^Q1Hf1f!#HG$4_!sC&!s7$S4`Q1Hf!vh$!y_1!s+$S!s+$TS4af0!#:|+J!#:K-bO2fIQ4<fEO!#Q/$!z0tcO6!#L$,X!#J'%!#BW$4d!s>&3PQ1~Q3QQ24!tf%eg00lDS4f!#AA%!sU%g!#KS&Q1wQ4dO1!t$,4eQ1ig00mmS4h!#D#%TO2S4iO1S4jQ4i!#WS$!$&,-!#<v$jO2Q4i!#<M$4i!vF+Q4j!vG,!s$%!~%+!s[%1H!sJ$!}}&!wF'O2S4k!tf-i!u2&l!ua-if>f=!#L4$4mQ3QQ1rf=!t~&n!uw%oQ!ud,S4p!ug$l!ug0oQ1iQ!ub%!sb'qO1S4rQ4q!ub;rO2Q4q!u2&q!ub-r!ub>r!sV&r!ub4S4s!#O6c@f?!t|$!u}&?!uA&t!u}%uO2S4v!#OA25!#OA=BfAQ4t!#OB$!#yZ,S4wO4Q4vO4S4xO!#OB&4x!#OB3!#TkDA!$$424yQ!#Th:B!#Th5AO2!tp&!#T^,B!#T^/B!#T^'4z!#T^84zO!#T^0D!$#X;4{O!#]\60!}J,>!}J,!yt'u!z>0|Q1w!sU,?!sU,!zP/!x>%Af@!x>/@!sR$O1O2!zm,!s:%S4}O1S4~Q4}!zm;~O2Q4}!z=&}!zm-~!zm>~!sV&~!zm55!#Kk'!uD&f0!}T%51O1S52!wo-Xf2!#=G$:O3g00nKS53!#6g$S54!su'5Q53!#70$!s],3f!$:$&S56!sO'7Q56Q53f3f4!t['g00nkf!#{1&58f1n20!zI'12!s-%0!#pa&U1b!x#$Ui2V1!#pk$VS5!$&r%Q52Q55!xh-U!s+$VS5:f0fA!vV'ZO2S5;!#W1/C!#W1,5<!|<-5=!#W1%DO2S5>O2!sZ0!#W105>O2S5?!#W1@5=!se+2@O2S5!#Yn,!#W1b5<Q5@!#W1bCfC!#T=%CO2!#W-H5>Q5>!#R2%5>O2O<f9O4S5AQ5?!#T\48O!#T\78!s|,!}d$5B!#TYN8O1Q!#T>$8O1O1!#T;=Q3zf8!t?'!#T6'!tc$O<O<f7O4S5CQ5B!#T3/BO4S5D!#DN%:O!#T-,:!y>%E!#v@&!yt$F!#Sn,ZO!#Qh&5;!#Qa15G!#SH0Z!#Qb35H!#Qb/!sh0!sF$I!#UB54bO2S5J!#UB/K!{;/KO!#UB3L!sF/LO!#S[25M!#UB2M!sW/N!u/5O!#UB55NO2S5!#{B25Q!#UB%LO2S5R!#UB+M!tu1f!sd$S!th3T!#UE/O!tX5U!#UE5OO2S5V!tW3W!#UEEoOS5X!#HVSg0103S5YQ!#N:+FO2S5Zg010VS5[Q1BO1O3g0114S5\Q3@!#H'&6!#Td<W!}$$;!#7C%11[S5]!uH%!#Tj&!#F>Li2W!#pW$8!s6$W!s+$!#FN4Mf;O4Q53Q5;fAO!#3e&!#9%$55Q57Q54!#8S+4f3!#8S%!te%Q58f0!#8-<!#8%$!#7|&^!t',57!#7|6_f0fCQ1T!#7q/E!#7q-`!zc/a!#7q%!w?$b!#7q-E!#7q3!|P$c!#7qAa!se+!#7q$d!#7qm`Q5d!#7qbEfE!#7q%EO2S5e!#7tIbQ5!$/q&!u~%fO<f;O4S5gQ5c!#7w4:!#7w8:!#7w2h!#7wN:!#7w':!#7wE!#70&!#7w+:!#7w'9O4S5iQ5h!#7w/DO4S5j!#7w%<!#7w-<!yD%k!#6W/5FQ5GQ5HQ5I!#6c%5LO2S5l!#6c+5N!#6T4N!z>/mO2S5n!#4m2o!#6W2O!sZ/p!#4}4q!#6W6pO2S5r!#4~2s!#6W%NO2S5t!#6W+O!#6W1PO2S5u!th3v!#6W/Q!tX5w!#6W5QO2S5x!tW3y!#6WBQ!#6RUQ!#6M$5ZQ5[Q1RO1O3S5zQ!#6;O1T!#Id$!#66\!#6+@!#Oj,WQ12fDQ1Kf0Q5;O2S5{!vo$125Q53Q1TfDO2f1!sR,FQ5{O3g0128S5|!sm0H!sm%1T!#LY$!sj$1Kf1!x}&2!}m$}O2S5~!#yu&Kf1!tE$!sk,0Q1KQ1Kf2Q5}O2!ss/!tC$RS60!s`+1KQ5}!#Ku$61!sk-!sf&;O2f0!tX+!};%!sN%!#:A&61O3S6!$?S%!#JH+f2!#yv$!s2$3f3O3Q62g012nS63!#;~$3LS64f5g013kS65!#BC'66O2S67fKQ64f5Q64Q!sC%2bO2!s1&1SO2S68O2S69O2S6:g014JS6;Q12fKQ67f4O4Q!t7$!s5$Q6:f!s6&!s4$7Q!sY%fS6!z/$12!{7$;!wR'!s5&f0Q66O1i2X1f!uy$X!ta$O1!s,'!#4D%!sd'!s<%O2O6Q!s~'!sW+6Q69f0O6!s$%i2Y2H!|~%Yi2Z1H!s1$Zf0O!$/u$!s0-!wi$~!wi$g015Cf1!wx&3O6fG!sy$4i2[2Hq!sj$[i2\1!s1%\!$Cs$!#=,/112:000!#^K%Zi2]2H!{o%]!t='!xH$4}!#OI$6=!y~&4g!uG$!#X[Zf2O2S6>!#X7-S6?Q1gf:!#X:=GfFQ1rfD!z_&@O3S6AQ42O4S6BQ6>O4S6CO!#X;&6C!#X;UFf0O2S6D!$-'+6E!$6{=GO2S6F!#XA3FO2Q6@!#XA1G!#XA/G!#XA'6G!#XA86GO1S6H!s~'uQ1qfIf1O2S6I!#XG76JO2S6KO!$'&9!x$'!#bB$<!$jW6!s%5[O1S6LO1S6M!$j/,6!$ji/g015fO3S6O!y&]f2Q4gO2S6P!y&1Q!y&26BQ6PO4S6R!xV,R!$4E11Q!wz$!v$E!{&[f2!ts1S!ts4f!zR$T!tr,T!$692!trJ1:!trWf!tj,U!v_54gO4S6V!tk,VO2S6W!tnR5|!tbF!}#?Q3WfFfEQ1rfC!~0&XO3S6YQ2xO4S6Z!tw&[O2S6\!}rFE!$8t06]!}o>FO2S6^!}o4EO2Q6X!}o2!~r&_!}r+F!}r,`!}r:`O!#c50H!}o%a!}o7O2S6b!w-3Q3WfDfCQ1rfA!v<&cO3S6dQ!#>b+!w+KEfDQ1rfB!sn&eO3S6fQ2wO4!w%$O!$<q@Q6fQ1IfD!$EgBn!sR%O2!w%&E!#g22Q6ffDO2Q6e!w#2E!#5p/E!v|,g!sG%!{l$qQ6A!vc%h!sS$Q6h!$p$%!wF7g!wF+6hQ1q!#6m$S6iO!$F3?!#Ha&g017BS6j!v~G6dQ2vO4S6k!vk:6k!zP+l!#fs/!#NT0O2S6m!s>/2!s9$nO2S6o!w,4d!w,+DO2O3S6p!w01dfCO2Q!yI%q!w30D!w3,!$T%$S6r!w,1Y!vJ%s!w,&s!w,6S6t!w0'rO1S6u!w3'sQ1q!|-%S6v!w31S6wO2S6xO2S6yO2S6zO!#DV$fQ6lO2Q6jQ6oQ6zg017]S6{Q!um%!v311I!#:\&!vQ&|O2S6}O2S6~g018HS70Q6mQ6n!s+$}g0191S71!s4$mQ2Cp-0Q6m!vR$72!#UO@!#S=4Q21Q6|!#UKb!#TM&1:Q2K!#TK7O<O6Q!#e-$!#c&$!#br/5E!#Qj;5JQ5MQ5OQ5QQ5RQ5TQ5UQ!#^-D!$//X>Q3?Q3>!$#I&73!sVG!$,n%@Q3>!$,V,!#N};6~!#NirO4!z$$pQ6yg019WS74fDfC!|:$!s@$qQ6xg01;:S75!s@&!wRp!yH+!w[3!$+i%!s+/Wf3!wr'O4S76f2!s5,f1!sA/7!$,+B!$+,@N!s+-KQ3@O3!wg$!wx$!$+s&!$+%'!t0XJQ12Q6LO2S78!#Tk/S79!t$C4L!$50e4Z!uA,O7S7:O8O8!$-BB!s+$S!s+$TS7!#Ox+Q!#b3'0!#b31f!#Rn'f3!#MK$7<!#Z-%2O2S7=Q18Q1;Q1H!#uu$S7>O!#Z0/!#62,!$-V07?f0Q1XfN!#=^$7@!#co%QO2fPf<f=fGO6!|;xtQ6w!x,$rQ!#aS$!#_O$!#_?/!#_0=5lQ5oQ5qQ5sQ5tQ5vQ5wQ5y!{p=!{4E!xu;!$4UC!xu$!{N+>O3S7A!y'-B!zIC!zk/!z/B5\!z/,S7C!z'Q!z$-8Q!$5'%Q3!#=G$7DQ7<!yz&2f3!#<U,!yO:E!yO%P!yO&Ff>fRf=f?O5!yEq!tb&Ef1O3Q60Q12fF!u9&!#?E'3WfHfGQ1rfE!t]&GO3S7Hf0O2S7I!#?[$7I!#?['0120!#L{%6@!v-'R!#D\%!sJ,5S7JQ6j!t6&6@!#@K%@!sJ$g01<^S7KfD!#m]2F!#m],7!#us-7M!|l&GO2S7NO2!sZ0!#m]07NO2S7O!#?4@7M!se+2@O2S7P!sh-!#?8a7LQ7P!#m]bFf!${J%fFO2S7Q!#m]H7NQ7N!#^8%7NO2O<f<O4S7RQ7O!#mZ4;!#mZ8;!#G,/7SO2S7T!#m]N;O!#m]&;O1O1S7U!#m`A;!tE'!#m`'!ti$O<S7VO<f:O4S7WQ7T!#mc/EO4S7X!#5J%=O!#mc,=!u/%Y!#mcB!y?$Z!#mc,mO!#~t'r!#8U0S7[!#mI2!yH-S7\!#ko37]!#mI57\!#I21<S7^!#mF%OO2S7_!#mF+P!t[,x!t[3`!#m</R!tK5a!#m<5RO2S7b!tM3cp-0p-0!ze/g01=?S7dQ33g01=_S7eg01>KS7f!sD%?4S7g!x6'7O1S7hO2S7iQ!sG$Q!sB&6O2S7j!s4'5O2S7kO3S7lO3g01?]S7mO!#9d'O3!#BX2Vf!s1'!#B7%f3!$HI%4O2S7nO4!$HKD!#ARV3@Q4ZQ5Z!#8z'o!#BI_!$V1$!#9q,p!#:QH!tU%!$H}+8O8S7q!#C|e1LO2S7r!#C|1s!#C|C!$L6V[!ur$!$ST'7tQ!$z096O6S7u!#FTD!tT:7p!t#;7O6S7v!t#-4L!#E@$!#>=Ni2^4__x4!s4$^!s+$@i2_4__p!#;6$_!|S5Q2hQ7=!}x%!$<#+!}w'!$=Y&4!#Ek%x!#Uf%4f2O2f6O!#=<+!{T%yf8O2Q7y!#Eq7!#?N7!s+$^!s+$@!s+$_f0Q19fRQ1C!#Vq$Q!#{y+R!#4z-zO2S7{O2Q1XfQ!#>T%|Q7bfRfQf2f@fMfNO:!#@:q!#:A$!#84$!#7|/!#7m=7ZQ7[Q7]Q7^Q7_Q7`Q7aQ7c!#SfC!~]Gz!#M}'!#Rj92q!#Rj&S7}!u}kS7~O4g01@IS80!#AV$1PQ7~!v=p!#RK6I!#Qg`KQ4Zg01A5S8!#cm$!#BZ$PO2S82Q5zO3S83!#Qo3!#P1D!st%5zQ82!#WF+!}oBS84!tK$Hf0Q1U!{Q%1Q1K!vk%!#<n1RS85f0fQfLO!$]K-!#Nkf5O4!#dV%FO2S86Q75fGfFQ6@!x<p7;Q7?f0Q7|!#GI%TO2fSf<f@fJ!#Q7tO6f2f0!s~&Zi2`2Hi!w=$`!s+$0Q12Q6ug01AXS87fFfEf1Q6X!#Q_n!#6f27dQ33Q7e!#?c07O2S88g01C=S89!#@E$C!#@M%DG!#5B&8:Q7kO3S8;O3Q!#?u@!s+-7nf4!#[4,8<!#[O14WO4S8=!|aC!$0L97BO6S8>!#RYN!$j-q!#?\+S8?Q!#=,/!u&;CO6S8@!#<FR!#<>-!xE4D!$2>'Q!#;e$7y!#;_$!$-5%4!$2`,!#;WR!#;Q$Q!#;Q$7FfQ!#T2&fMO!$B%$!~fn!|-/O4!s$/!#{5T1:!#yB&8AQ1gf9Q6[O2S8BQ6\!#y%2]O3Q!#ty4O2eQ3TQ4g!so$S8Cg01DeS8DO6!#~lW4g!#|m/8EQ!t[SNQ6O!$#V$8Fg01FKS8GO6Q3Og01H1S8HO6!$Z=%BfA!$Z='6cO1O2f2f0O1O6i2a2R!#<~$ai2b2_!$1'$bi2c2Z!#M+$c!$0@&11!ti$1012!tr&!s^$VQ3Mg01IRS8I!%-x&4GQ4TQ4cO6!v<LKQ4mO!#;K$!$a_&!%1c$!%8M2Q!%7z$!$aEAf1O3Q4w!%7f%8JO!#u$&8J!$$S2!u<$N!s+$O!#}7E?!$a@28KQ!#}7:@!$a@5?O2Q4n!#y31@!#y3/@!#y3'8L!#}188LO!#}10Bf1O2S8M!$/z78NO!$aC5eQ1gQ14f1O1!ug;>f=O4Q3LO4O2S8Og01K8f1f>f=!s;$S8PO6!su$9i2d1k!s1$df0O1n0112101020111121f6O1i2e4Hle!%k5$ei2f2Hz!s2$!$9?$]i2g3HNB!s3$gi2h2HN!s2$hi2i2HL!s2$i!t='j2H!%jJ$j!s+$!$<}$!#K0$!#3@$!tg%7!wV$y!s+$!y:,!s%&!%yJ&Q!%yY+Q14f7O1!%jsS!#[\$!$by,!%jn84f=!sM%!#^u,!%jr14f?!tN$!%jvE!%i`:4f!%%I$8Q!t5,!td$!%gn8!yB$!%gh,4f>O!y'$5O2Q!%gd4!to&S8RO2S8S!#Lq,8TQ!%ga3mO!%ga38U!#bC@8T!se,!sB,!#^X$!tI&VO1S8WO2S8X!#b_l8SQ8X!%fLgGQ8RQ8WQ!%f8M2I!vx&Q8V!#a,A?!v#&!#a,+!xP%<O<!#cg:!%f;%!%f0&8UQ!%f01!{;:@!w5%YO2S8ZO2S8[O2S8\O2S8]Q1!%f]DIQ1^f@O!$R{/!|0-S8^!%<4J8]!t3<!y:3!u'&_O1S8`O2S8aO2S8bO2S8c!%<qd:f:Q2XQ8\Q8c!%e{_!%eJ+ZQ8[Q8b!%e?_!%df+\Q8ZQ8a!%d[_!%d&+^Q8YQ8`!{1U@O1Q8_!{1B@!y6'!{1+@!{1,!s$%!#CB$!%e-+8^!#kX,4fA!x[%d!#4\$!#4$&Q1^fA!z5/S8e!#6q-:O2S8f!#kc88d!tk$x!sj&O1S8g!$Z3B!tX&Q8g!ugBA!th'!ug+A!ug%S8hO<!%fj28f!ub+fB!#:F'!uZ%^!s8%!uW,i!$Ri$8j!#n2:!sW$!uN%!#8n%k!t|BB!t5'!t|+B!t|'l!%gm&d!$^o$Q8jQ3~fCO!#mg,C!#7<$f!~u9D!u51m!#:B&!$l7'!sX4E!#3O4!$\s0!sX4F!#4%6!#L^-!#n\0!sf4G!sf3S8n!%eRE8nO!#nn1!%E<6v!ud/2w!uC+!%f3/!tr342!tNF42!tN5fQ1FfEO2S8!%jO+fF!tC+!%ew/000S8p!#p;/H!#p;38!$`'5fH!tG3S8r!#QY%!$2H>!#ni&1Q4I!$230!#_G_!#TE%!#l-$@O2S8sO!$1}f!$3/,8s!$3&%!$3/%!#m2'!t0,!#k$83O6S8t!#UOI!#U=&4R!#B;+!|L0u!#541f!$&,:!%fOhLfK!%fO$JfI!%fONK!$Gf5!#F>6O!#EW$!#F;/!#Mu4L!#Mu5KO2Q1rfI!$`q%!#M|/L!#M|/L!#M|+v!#M|9vO!#M|0N!%0>:O!#G}5Q1^fMO1f9f;!%;nx!t7$!%e_-!#C6%Q!%ec&Q3JQ1fQ!%bfG!%b$$!wR7D!wR63`O2S8w!#Jj6!%`U,!%`KG3gQ!so<5Q!%^L>!#>;'xO2S8y!{u/zQ!%^I28eO!%^I38{!#KOAz!t>,!sB,8gO1S8|O2S8}!sx-!#KCbyQ8}!%^Yf3nQ8xQ8|!#C8T!#@O%8h!#Jf<!%_+$!%^y'8~Q8{!#Ji/<!#<y58QO2S90O2S91O2S92O2S93!#J]1!s_8iO!#JL/94!#JLJ93!sz;!x7/kO1S95O2S96O2S97O2S98!%`3h3sQ92Q98!#J@k91Q97!#J@k90Q96!#J@lQQ95!z-UBO1Q8kQ8l!#Ic86O4S99Q94!#If/C!~Q$9:Q!%cR/!#Ij&C!#4X-!~M/uO2S9;!#G@89:!#Ig+!t,&<!#IgFCO1Q9<!#GiAC!te'!#Gi'CO!#LP%!u9&Q3yQ!%cY'9=Q9;!#Ik+DO!#Ik+8m!#IW$9>!#IW;D!#IW'!#7[$!tiAD!#HT&!ti+D!ti%!#IQ-=O4S9?Q9>!%UC,3~!#H#$!#I^&FO!~6$@!#FW%8nO2S9A!#I@>H!wn/S9BO!#ICFI!s[1CO!#IF5S9D!#IIAJ!#:k2S9E!#FZ39F!#G|59EO2S9G!#F^19H!%9L6!s~$I!uy,43!uU+!%f>/!u%$J!$;&2I!u^/K!tl5L!tl7KO!#HI29M!#Im%HO2S9N!#Im+I!t[,<!t[3O!#Im/!tK6P!#Im5KO2S9Q!tM3RQ!%d<%!#rnMi2k5cstr!#k]$k!#A8@S9SQ!#9z$!#3/$!|L%!zm:9@Q9AQ9DQ9FQ!w{29IQ9JQ9LQ9MQ9NQ9OQ9PQ9RQ4QQ4Sf0fKf!xd$!#u6[!u=DT!u=~RQ4]Q!%Zm,5!ws$UfJQ9QfF!#Eq/!uNtVO6Q!%X$$4pQ!%UOD!%Rs$!#E[6E!#E[5!%QZ;4|Q50g01LcS9W!$}M%2g01MCS9XQ6=Q1wQ6=O1O2Q9X!#?i+!$my$!#?Q%YQ1wQ9Y!to&!#MDC!%WS=EfD!#v|+@!~2%ZO2S9[!%WI2!$tP09[O4S9\!#Mn'9\!$}a3!$},&!vP7J!#:h$]!#5C2^Q6J!vV:!v$+B!v$/_!$xxZ!%$Z$<!#wO=IfHQ1rfF!$;4$9`O3S9aQ45O4S9b!%$Z$9c!uw,c!%$ZUH!$uf09d!vP=L!vP%e!#Q-CIO2S9f!#Q13HO2Q9`!#Q&1I!#Q&/I!#Q&'9g!#Q&89!$qk+!#Q&$Kf!yH$h!$v399i!#MR<!$V-$!%#wR!%#U$!w}-9b!%#U$9j!wQ,j!%#U3!vx$!t\D!y[US!t\4!#A_$k!t[,k!%#>3!t[I1:!t[SU!v954gO4S9l!t\,l!t\T!%#+d7HQ43!$zh%S9mO2S9n!|'FG!|'2o!|'=K!|'%p!|'DH!#Z35GO2Q7G!|$2H!|$0H!|$,q!|$:q!|$2J!|$%r!|$;s!w73Q6Y!$~w56W!$zzAAQ!%4y,!u;%9^!up-!$z'$AO2Q!%4t086!%4n-6G!un%!z4$qQ9a!u4%t!#Bi$9t!$}^9!%4j'9tQ!%4a8O!#7s'!#TZ'!$}K'!%+a46Z!x\+u!x\+!$yU4!xb$I!xb%v!#Ed-wO2S9xO2S9y!uy4YO2Q6^O3S9z!xo/Q6Y!%,&'S9{!xs,!%+|&!#h}$S9|!v@07!%+]$9!%fJ%9}!$|q69~!y4'|O1S:!#:b&9}Q!%,=2S:1O2S:2O2S:3O2S:4!$|h'9u!$|h$9yQ:4Q6{Q!uR%!v449!&TA-:5O2S:6O2Q!$|[$9xQ6mQ:6Q!$|@U9wQ:5!#\0b9vQ9C!#T4TIO1!s^-!#P99!#N>'!#P9'I!#P9$S:7O<!uI6!$}U%!%Vk09vO2S:8!vc/9Q!%V\29CO!%V\3::!vqA:!%WC,!sB,!#Rh$!{'%:;O1S:<O2S:=!t+-!w9b:8Q:=!#`CbEfEQ5eQ9vQ:<!x,Y:;Q:7!#`C<!%WK$!%W@':>Q::!#`C/D!#Sy59]O2S:?O2S:@O2S:AO2S:B!#`C1DQ9G!#DV&:C!#`'J:B!tC;!x'4!#FC$:DO1S:EO2S:FO2S:GO2S:H!#`7dDfD!$l[%DO2Q:AQ:H!#`>k:@Q:G!#`>k:?Q:F!#`>k9]Q:E!z%UJO1Q:D!#30AJ!#YZ&!#30'J!#30$!#`s8>O4S:IQ:C!#`s/!#?S$:JQ!$p</!#`s&KO!#[N-:!%kt,Q7SO2S:L!#^_8:J!#`v+!t0&M!#`vFKO1Q:M!unBK!th'!un+K!#5x&N!#`y$;O1Q7UQ!$pi':OQ:L!#`y+LO!$'f2L!u^1P!#a5$:Q!#a5;L!#a5'!#L9$:R!u'BL!t5'!u'+L!u''S!#a;-EO4S:TQ:Q!$Y#,3~fNO!#a;,N!tt%U!$'v;O!uE1V!#C,%:W!#a_>PO!#UL1O!#a\BQ!sX3S:XO!#a\2:Y!#a\AR!sl5!%sw4:[!#_n5:Z!#@31<S:\!v3'I!&$\%K!#z=$1S:!#TN/S:^!%t7-!sS&L!#R}$:_O1S:!%kl,!v%3!sV'M!t'+a!w7/b!u|5c!#bW1Q4hQ7@O1S:!%ke,S:e!up5f!up7e!up5g!up&:aO2S:h!uT,:d!u52!u2%O!ub&iO1S:j!u$5k!$/30hQ7FO1S:l!tp5m!tp7l!tp5!&O#67zO2S:!&rw-If!$F#-:p!wB4fT!sF/q!u05!&s?1IfU!sW/s!u75t!u77s!u75u!#fc%!vV$v!#fc+U!tr1fVO2S:w!te3x!#fm/W!tU5y!#fm5W!tT5z!#3h%!$1\8!$1V,!s602Q4VO4O4S:{!%4[CL!$`%Cs!%;#B!%B<N7A!%50$:|!%50'!$_LJ!v%&4R!#A+$f!#AX&}!#N&8If!&s9-:!&3n1!wu/!w3$!$_D%f0Q1XfV!|>%;0Q1^f\O1f=fC!#fQZi2l!%zt$9!s6$li2m7!&me$!#kS$mi2n!s7&!%dv$ni2o!s7&!#j<$o!s+$!#g<A!%;U$9zQ:3Q74fFfE!%V+$6jQ9{Q:2Q75!s;&Q!#F%$!#>^$!#;u$!#9|9:UQ:WQ:YQ:[Q:\Q:^Q:cQ:fQ:gQ:hQ:kQ:mQ!~H2:oQ:rQ:tQ:uQ:vQ:xQ:yQ:z!$yH$!$yN5!s%%!$il84Q14Q7hO1S;1O1S;2O2S;3!sJ0;1O2S;4!$in$;5!$in%S;6!sy&;6!$iz+O3S;7Q!$;->!s636!%'%%6O2S;8O4!$j-$!s_6!sO'5O2S;9O4S;:f3Q!%'\$S;;!$;tlMO2S;<!$iF&;=!$;wk4K!s/&;<!}W%;>!%H6V!%&XD!$mUQsO6S;?!#40B!$=c98O6S;@!s[R9O6S;A!$n-^!wq%AO2S;B!wq+C!t>;:O6S;DO7!#5a$S;E!$opCL!$p:Y8?!tR;;O6S;FO7S;G!t&+!%KK&O8S;H!$opVi2p4__x!$a-$pi2q4__x!$a6$!%rT$@!s+$_i2r4__p!$ab$ri2s4__p!$aj$s!#3>A!#=%$!}+$I!#IX&I!#e[$6!#8K,;J!#XK-!%xI,5!#99$;K!s6&6Q!%|y/S;LQ18f:Q18f;Q18Q1_f<!#96-S;MQ7y!#_F'f7O2S;N!'Jq$!s:'6O2S;OQ1Hf6f7!#9q5!s+;!$rO<p!s+$q!s+$!%/4%!s+$r!s+$sS;P!$rp$W!%/C&Q4hQ;0O1S;QQ1S!tk,EQ1FQ;QO2Q;!#g[$Q;!&V\+Q;Q!#JB4W!{M$PQ1ifWfV!&J<-!#;y&RO1O2Q1iQ;Q!st$!&J,%^f\O1!s:%fW!$}r%YO2fXf=fBfCfFfOfSO@!yh$!#{|Xl!s+$m!s+$n!s+$!#;~N~Q:1Q12Q9|!#_D/GQ9pO2S;!#E}-;T!u6&HO2S;U!#SM,fGQ:K!z%/Q;UO2S;V!#_N@;!$e0&G!sB/:MO1S;WO2S;!$d|m;SQ;!$d|cGfG!#[$%GO2S;YQ9pQ;!$e-U!#UY%:N!#_L<;UQ;U!#SO%;UO2!$5R%;ZQ;V!#_T/F!#_T6eO2S;[O2S;\O2S;]O2S;^!#_T1!s_7:P!{Y,:O3S;_!#_lJ;^!sz;!xI/RO1S;`O2S;aO2S;bO2S;!$d3eFfFQ7QQ;]Q;!$d3l;\Q;!$d3l;[Q;!$d3l9eQ;!$d3ULO1Q:RQ:SO<S;d!#_#6@O4S;eQ;_!#_#/MO1O1S;fQ!$s8%!#_#0M!#Z$/;g!}k-!sG%=!#XL0S;!&?59;f!#_8+!tA&i!#_8FMO1Q;i!#]3AM!ty'!#]3'M!t]$<S;j!#_8$=O!#^-&=!$@=E=!uP'!sv+!v8$O<!%St%;kQ;h!#_v+N!#_v3N!vU1l!#_v$;m!#_v;N!tn+N!v;%n!tqBN!t5'!tq+N!ui'o!#_v-GO4S;pQ;mQ3~!'jf$!#_l&!tj&qQ3~!#^z$!s?'P!s?%r!#Z-&XO2S;s!#Z-,ZO!#_@BS!#^R3;t!#>e2S;u!#_@AT!sl5v!#Vt3;!&@}5Q;vO2S;!&@~2;y!uI'!wT$!'Jt+Q:e!uI3IQ:!&k#,S;{!u55|!#^Q2:l!sX/}!ty5!'K95Q;}O2S<!'K:2<1!ty'jO2S<!$f<,:lO!#^L37|O1S<!'+94<4!#^B21XfR!#a&&<!'+94<!'+96<5O2S<!'+92<8!#^L5:qO2S<!'+F+Q:s!vw4fV!vD-<:O2S<!&Yw2<<!#^@2W!sZ/=!u-5>!u-7=O2S<?!u-3!$JZ%fVO2S<!$JY+fW!tx1f!#g14<B!#^@/Y!tU5C!#^@5YO2S<D!tT3E!#8&+!$h|9!%Xl7W!%XbF!%jtE!#R1+!%jGS!%iT&X!#GC$<FfDfZfCfE!%iT_!#FhY!#LR%Gf!%ix+H!vu$!$+L,3W!$gb$rfG!u%&GO3S<!%ix$<!$Kg%<!%ix79`Q!%i]-9`!sS%9`!sS$Q7KfF!%iX2H!#C$$<!&zf-<K!#H+%IO2S<L!#H+-HQ:P!#H+/<LO2S<M!#H+@<K!se+;`O2S<N!#Gtl<JQ<N!#GtbHfH!#Gt%HO2!#@a%;d!#G7:<LQ<L!#:h%<LO2!#x<%<OQ<M!#G7/G!#9h6^!#@U+<PO2S<QO2S<RO2S<SO2S<T!#GC1!sk7;g!#GC0<U!#GCJ<T!tg<!sV,;iO1S<VO2S<WO2S<XO2S<Y!#GCdGfGQ;YQ<SQ<Y!#GCk<RQ<X!#GCk<QQ<W!#GCk<PQ<V!#GCT!#Dt%;j!$#A8AO4S<ZQ<U!#G@/!#Bh$<[Q!%9]%!}l';l!#G+3>!#G+1<\!#Cp8<[Q3xQ;n!#FxFNO1Q;nQ;o!#F@$>!#DP'>!#F@E>!td'!#DM'!u8$O<!#Pz%<]Q<\!#F@+O!#F@,:V!#F+$<^!#F+;O!tZ+O!tZFO!sO&!tZ,O!tZ%!#E~-HO4S<_Q<^Q3~!%7,$!#Ee&!$Q~$<`Q3~!#}H$!s?'Q!s?%a!#?b&ZO2S<b!#?b+;t!#=h';!%pn2<c!#ERAU!#I8/<d!xE%!#z}4<!#z}6<!#z}4<!#z}'eO2S<!#z},;{!tu+<!%%P2<i!#E:2<3!te/j!t^5k!t^7j!t^5l!t^'lO2S<m!t^,<!$av+<!$av2<n!#E#5S!#E#'o!t]5p!t]7o!t]5q!#D|6sO2S<r!ti-:!ti,?!ti3s!#Db2!#\P,S<t!ti5u!ti7t!ti5v!#D_%WO2S<w!#D_+X!t[,D!t[3!#{r0!$+>4<!#{r6!{#$z!tM3{!#gV-!#sqG;3Q7l!#s=&<|!sE&<|!#s=-!#s:7;:!#s534Q;8O4S<}!%^6'!#ETC!%tq`;>!'GV+!#46$~!#n-&=0!t$`8s!%uh0=1!#r6p=1O6S=2!#r6B!#qs<!#qXfQO2S=!%jg&S=4Q!#q=+!#ppY7tQ;F!%w^u<O6S=5O7S=6!vQ,!%wa'!%bE[p!s+$!#qC/!s+$r!s+$si2t4__p!#qw$t!|iFwQ19Q;J!&i6$;KQ;M!#J{$f6f4O2f=O2Q18Q;Of?O2Q;O!~e/!s+>!#oo[!s+$t!#or$ZQ1CO2S=7Q1HfY!#Sg+Z!#5O,=8O2S=9O!#pA&1XfY!#Lt$=:O1S=;!&kT$=<!#pN/=;O2Q=!#6l%=!#Xc,=;!#Z00O2S==!#pQ/ZfY!#pQ-!t;'!#Aw%iQ=;!sw$SO3O3S=?Q1^f_O1!s=&<zfZfYf2f?fFfIfUfVO!#P]$!#Pc~!#Pc4!#K?$!#D@$!#A`$!#@%/!#?r+<aQ<bQ<cQ<fQ<gQ<hQ<iQ<kQ<lQ<mQ<nQ<pQ!#:y1<rQ<sQ<uQ<vQ<wQ<xQ<yQ<{Q!%yYY!uYZS=@O4Q80!#Qv$1PQ=@!ul~!ul=84Q85f0fYfTO!$uM^!#v#Z!%wi%9afHO2Q75fIfHQ9`!v&~!v&<!#47A!$1]4!#[g+;:f3Q<}!&5FG!#9@J4AO2S=A!%E[r!$0b'=!$;;$!$0_?!$'&X!#8UFQ;Pf0Q=7Q=<Q==Q!#461fZ!#ZN%\O2S=Bf[f=fBfFfIfRfV!#}g~!#}g<!%},0!u;$!%}#,:0Q87fHfGf1Q7GQ!#y@$!#rJ$!#nj$!#lq/!#lb+;rQ;sQ;uQ;wQ;yQ;zQ;|Q;~Q<1Q<2Q<4Q<6Q!#fg1<9Q<<Q<>Q<@Q<AQ<BQ<CQ<E!#ExP7iQ!%}#'S=C!sE&=C!#Ex7!$8zD!#DGD!%|\E!$7LC!$44D!$30,!%{q&!{#{!w6B19Q1If5!#aL-bO2S=DQ18Q!'_=%Q8uO2O2!%|s+!#@l';O!#@f$!$2n$f6!%|vB!#@hg!#@b$Y!$1V-<FO1S=E!$1V4=EO2Q<!%Ui%<F!#@-,E!#@-2!#@'/YfX!#@'-!#i9$!#@$'E!sq$!$1S'^O1!s:%fYfDfZf?fCfEfHfUO?!x-$!#:H~!#:H5!~R/!&#K\!&#;$;Q9!}0$FQ9n!$y82oO3Q!$u#4O2eQ8CQ!&#'R8EQ!t3SFQ!%~[%Q!%~V,DfC!%-X+X!#FX$Gf!%PK$!$<,$af0O1Q1wQ9_O1f3!s4%!#ga&=G!'Z=+!&z[%=HO1S=IQ=H!'Z=9=IO2Q=!'z7%=H!yz-I!yz5!#n,&=!#me%=I!'Z=,!tV,9Z!tV,!'/=%=JO1S=KQ=J!tV;KO2Q=J!s~&J!tV-K!tV>!'Or%=K!tV+!%2|cHfG!wJ+<G!tD%S=L!%2y2=!$z|:<HQ9KO4Q=LO4S=MO!%$U&=M!%0;UI!%Z=C<P!v=1!uZ'!%##,JO2S=N!%#&3IO2Q<!%#&2J!%#&/J!%#&'=O!%#&8=OO!%#&0Lf!zt$PO!%Z3I!%5<'!wD%GfF!wD+9`!#4b&!ya%!%4D%=QO1Q=Q!y^:!sQ%!#uY%=RO1S=SO2Q=R!y@&R!yp-S!yp>S!sV&S!yp-!t87!+Ed%=TO1S=UO2Q=T!s`&T!t8-U!t8>!$\E%=U!t8&!{$dLfK!#8M-!$dI$S=V!{2'W!{23A!{2;3WfNfMQ=VO3Q5NO4Q=WO4S=X!{;,X!{;VM!%bRIQO!%bRFNO2S=Y!{D4MO2!u-%!{D/N!{D0N!{D,Z!{D:Z!{D2P!{D%[!{DO!yI4J!wW&\O1S=]O2Q=\!xq&\!yI-]!yI=:]!sV%:]!yI'!%6=%iQ:`Q:_!xl%1!%>ZUE!xx>Rf!ye$!$gw%=^O3Q1If!$JH,S=_O4!%>c$=`!y9,`!y9VQ!y9JU!y9HRO2S=a!y94QO2Q=^!y92R!y90R!y9,b!y9:b!y92T!%haN!s-$5!wy$2Q4h!#=e$2!%>gZ!'?`01if3f4!xz$S=cO2S=!+GD3G!x]>TfSQ1r!&XG&=eO3Q:pO4Q=dO4S=!+G@+=f!xNVS!xNJWO1O1S=g!xQD!tr$h!xQ4SO2Q=!'7?2T!xQ0T!xQ,i!xQ:i!xQ2V!xQUg01Mcf0f1Q1S!#xp%4hf!&90%WQ12f0!s7'3S=jeS=kQ=j!sP&:i!sL+!s3$3S=leS=mQ=l!$0c/R!vT&V!vT%nO2S=o!}V/p!#UG%SO2S=qO2!sa0IQ1^fV!|]1!#Mp,=qO2S=r!$1$@=p!sv,!sB,!#|3$!td&sO1S=tO2S=!%uy-!$1Da=oQ=u!$1DbRfR!$1D%RO2Q=nQ=t!$&bTVO1Q=s!#~jAV!w1'!#~j'!#=3$!&8?==qQ=q!sV&=qO2!$#3%=vQ=r!$2[/!&cT'!#~',=gO2S=wO2S=xO2S=yO2S=z!$2O1!s_7!y'%W!y'/S={!{Q'!$2c$=|!$2cJ=z!t6<!yC3!~W&}O1S=~O2S>0O2S>1O2S>2!$2odQfQ!xX&QO2Q=yQ>2!$2vk=xQ>1!$2vk=wQ>0!$2vk=gQ=~!{:UWO1Q=}!{:BW!y@'!{:+W!{:%S>3!$3V8KO4S>4Q=|!$3V/X!xh$>5Q14fHO!$Sp2X!zI0>!$fi,Q9BO2S>7!$1E8>5Q!$S_'!t0&8!$3eFXO1Q>8!uqBX!th'!uq+X!uq'9!$4E$HO!$2i&H!$2iEH!sO&!sv,H!~}'fGO4S>:Q>7!$4E+YO!$S_2Y!vD1;!#^U$><!$4Y;Y!tn+Y!v;%=!tqBY!t5'!tq+Y!ui'>!$4_-RO4S>?Q><Q3~!%lX$!$4F&J!tj%@Q3~f[!s?/[!s?%A!%4f;\!#:B0O2O2S>B!%4c>]!sX5Q!$TI@^!sX5O!$-{0>C!$5rA_!si3S>D!$/H3>E!$0m5>DO!$0m2>F!%4`'f!'JH->GO2S>H!%0#/!#z[,S>I!ua3If!+2A->J!uO5K!$3%2!%Ho,S>L!u:5M!u:7L!u:5N!$3%%<O2S>O!$3%+=O2S>P!tu/f>!te5Q!$33/?!tU5R!$335?!tT5S!$6B51If_!u[/TO2S>U!vt0!'||->V!vt5!%8%->WO2S>X!u83!%;&1Ifb!sZ/!$5U4>!%:m6>!%:m4>!%:m%faO2S>]!vw,b!tu1fcO2S>^!te3_!vw0d!tU5`!vw6dO2S>a!tW3b!#kt2!$Td2!%3]E!'G1<!$0084O6S>cO7S>d!#nxC?!$4zY!%#n[5O6S>e!$2U;uQ>d!$3}1!$2;&!#p]K!#pE0!#p<28Q4Rf2O2S>fQ:}!$z~+>gQ7<!s5-hQ18f6Q18f7Q18Q1;f5!#5K-Q1;!yK/!xd-!#on-!#oV/!#XJ0fEO2S>i!&Ew%fFQ2y!#5j$!%^X$!#a6&dfc!#]R-c!#Q4$>kO!#a@$fE!#aV%O3S>lQ1Hf!#pE$fFfEfGfPfS!&nu_!#ntYi2u5heq_R!s5$ui2v6heq_L!s6%vf3Q!#O4$!#Np$!#I%$!#A/$!#=`$!#;g/!#;X+>AQ>BQ>CQ>EQ>FQ>HQ>KQ>MQ>NQ>OQ>QQ>RQ!#4|1>UQ>YQ>[Q>\Q>]Q>_Q>`Q!}L~>c!'$LF!+f['O7S>m!}[~!}[C!}@Am!}@3!$?LU!+\`%!ug'Q4D!%@4$!~-mf!#Wa&!#a0$>gQ!}r2f5Q!,bS$!+Lg1!#XL%!s?%Q4E!#8U0!~0J>jQ>lQ2{!}#~!}#F!s+$u!s+$v!+\H-!&vA$1i!#Y_%O3S>nO!#mX'KQ1!#f>$>oO1S>pQ>o!#m[9>pO2Q>o!#<+$>o!#={'Q>!%p}1O2g01OJS>q!tP&>pQ!+v0'NO1S>rO!++Q'!sC/4BO1S>sO2O3!sn%!u;61f2!tn%!u812O2S>tO1S>uQ>t!u8;uO2Q>!$U1%>t!u8-u!#G03!u3,uQ1If1Q!u'1!s;'!t{+!#n_Z!uL%4f5!wa&vO2S>w!#br2H!#br=UfTQ1r!$qR%S>xO3Q:qO4Q>wO4S>yO!#br&>y!#brUT!#brIX!#hBGUO2S>z!#bo3TO2Q!u-$!#bo-U!#bo/U!#bo'>{!#bo8>{O!#bo0W!#boN!#vp+!wY$=c!yv24O2S>|O1Q>|Q!#vb<!sQ$5O2S>}O1S>~O2Q>!%rw%>!+ZC,>~!z,>~Q1If4!z,2!s;'!z,-!tL:6O2S?0O1S?1O2Q?!%9~%?!%9~,?1!tL=?!xc$5!tL$S?!tO,!s>+sO2S?3!}5%!{W_8f9!{W%?4O2S?5!{W3L!{W>YfXQ;RO3Q<tO4Q?5O4S?6!{M+?6!{MVX!{MJ\!{MHYO2S?7!{M4XO2!u-%!{M/Y!{M0Y!{M+?8!{M9?8!{M2[!{MS!yL78O2S?9O1S?:O2Q?!$OZ%?9!yL-:!yL=!sm+9O2O1S?;Q1If8!{%1!s;+!{%&!#wD+!sd+:O2S?<O1Q?<!#wSWSQ1gfP!yO>]f\Q1rfZ!#6$$?=O3Q1If\!#P~,?>O4f2O4S??!yg,?!&/Q3!ygE\!ygJ`!ygH]O!&-+4\O2Q!u9%!yd-]!yd0]!yd,@!yd:@!yd2_!#wOU?!#Ck$!#wO1!uJ&!x3SUQ1gfR!x3>_f^Q1rf\!x3&AO3S?BQ1If^!x6/CO4Q=cO4S?DO2S?E!x:'D!~{V^!x:Jb!x:H_!x:6^O2Q?A!x:2_!x:0_!x:,F!x::F!x:2a!x:Uf^fOQ3Wf\f[Q=>O3S?GQ1If[!uL,f0f1Q!#w--!}r%=O2S?HO!#w8+?HO3S?IeS?JQ?I!#x++!$Zk%!sL$=!s7'3S?KeS?LQ?K!s|'X!xP+M!sV+?Q?MO3S?NeS?OQ?NQ6{Q13fc!#fg+^fcO1!$_V$!#fT6fc!sI+!#ex&c!yF%P!#ev,!#y5/_!xK&cO1O1S?QO2S?!'Ww-?S!#y5%`O2S?TO2!sa0I!t>'!sW-UO!#y8-?!uZ$!%L@A?S!sy,!#rs2!tg&WO1S?XO2S?Y!t+-!#y8a?RQ?Y!#y8b_f_!#s^%_O2Q?QQ?X!#p|TcO1Q?W!#kFA!xL+?PO<S?Z!#y/<?TQ?T!xs&?TO2O<fUO4S?[Q?!%Lu0^!#;H&!%+d3d!w>%\O2S?]O2S?^O2S?_O2S?`!#y;1!sk8!y1$d!y11a!}T'!#y;$?b!#y;J?`!t6<!yF3!u-&cO1S?dO2S?eO2S?fO2S?g!#y;d^f^!x[&^O2Q?_Q?g!#y;k?^Q?f!#y;k?]Q?e!#y;k?\Q?d!{=UdO1Q?c!{=Bd!y@'!#4c'dO1!#uP$S?h!#y;6XO4S?iQ?b!#y;/e!xh%jQ!$82%!#y;0e!zI1k!#3L,<!y>$l!#v#8?j!#y;+!t0&m!#y;FeO1Q?m!uqBe!th'!uq+e!uq'!u<&!tH&U!#y8EU!sO&!ss,U!ss'fTO4S?nQ?l!#y8+fO!#y82f!vA1o!#y8$?p!#y8;f!tn+f!v8%q!tqBf!t5'!tq+f!tq%S?r!#y8-_O4S?sQ?pQ3~!$,`$!#xw&W!tj%tQ3~fh!s?/h!s?%u!#y8;i!uT1v!#?U&w!#y;>j!s[1x!#4m&!#y>?k!s[1!#ij$?zO!#u42?{!#yDAl!so1|!so%!%Ll4?!%Ll6?}O!#s:2@0!v<&>JO2S@!,R:,>L!uL3If>!tJ-@2!u44@3!u403X!te4@4!te63XO2S@5!th36!#t|%>O2S@7!#t|+?O2S@8!#u#/@!tY59!#t|/A!tX5:!#t|5AO2S@!,#E2@!'5{%!&e7$@=!vA,5!vA,5!,{02@>!v&05m!tP5?!tP0!+o|/!sF$!%MR&MO2S@!%MR,!+pr+!+}T/!tD$!%MK0P!tC5!%MK0!+oW/!sF$D!#{]8!#cw,S@EO2S@!,'e-Ifq!sF/G!yP5!,>R,S@H!wu5I!#{Z2s!sW/!,V~4@K!y_6@!{&$L!uI3!&p<&rO2S@!&p<,!%S41f!%Y'4@!&pC0u!tU5!&pC6uO2S@!&pC2@R!#5V%!#q'T!#n$?7AQ3?Q!%1m'!#pdN!#o#D!s}+O!&00P19Q3w!#K[$>gQ19f!$jp$!vz/!v5$!&/Y'!$8E$zO1fCfa!&ny_!#ma5i2w!&/4%!,uv$wi2x!s7&!t8%xi2y!s7&!%S\$yi2z!s7&!$sJ$z!s+$!$s~C!s-$!#nO%i2{5heq_P!s5${i2|!#x\$!s6%|!#P`%!#P:$!#On$!#OH,!#Iw%fS!#<{$?UQ!%`v$!#OL9!#JN'UQ?ZfS!sS&!#<A+!s`$O<Q!#Id$!#A^$!#>:$!#<A/!#<2+?uQ?wQ?{Q?~Q@0Q@1Q@3Q@4Q@6Q@7Q@9Q@:Q@<Q@=Q@>Q@?Q@@Q@AQ@BQ@CQ!#3I1@FQ@IQ@KQ@MQ@NQ@OQ@PQ!{t+1!+F^V!zx@:|!&8:+4X!&,a$@S!|,J!&+s:9O6S@T!|II!}H%!+3h+@UO!+F[Z9Q1IQ3w!#Eo,8uO2Q>hQ19Q:~f3O2S@V!|e;!s+$T!|k'jO1!|r'Dfa!%\,ww!s+$x!s+$y!s+$!|FV!s+${!s+$!|3=!{/~!{/S!$yR;!%DV5!$}e&7kO3!$}g&@W!sP389!s+$:Q;3O3S@X!%E6,@Y!sS3@XQ!&9l+@Z!sE&!s{+!sW+!s8,!sA>Z!sA6!%#K,!s$7S@[Q!%09;!%F\27nO4f4!%e/%S@\!~GBg01OdS@]!$&^W5\!&9F&B!%F_%>rO2S@^O3S@_!~n+!slUsO2S@`O3S@a!$-N+@b!#3aB!%E]:C!%HpAB!$/a2@c!$/a~!$/aA7u!s@<v!uY>;@!&9U'@d!vHZ7pQ;AO7S@e!ts,M!%+fa!%+ZN!#r[&!#hl$3!#rK/!s:+!#rJ%S@fQ18Q7yQ1H!$dk$2O2S@gQ7x!$;s+@hQ;K!s5-iQ18f8Q18f9Q18Q;Nf:O2S@!%VM,S@k!s@$If;O2S@l!s3%Q19f5!,m8%!#8Z1!s+5!%,H<!%,<;u!%Fx$@mQ1H!&6q$2S@n!#kz$Q:w!%r&%fWQ<;!u]%o!#a?%!$<z$uft!$<z-t!#i[$@pO!$<z%VfW!$<z&@qfVfWfufKfMfXfafdfqO=S@!,uZ$!#:K~!#:KK!s+$!#:Iz!$=2-!#N9$?zO2S@!%~N,?}!#VkCmO!$Q'B@t!#VeAn!#Ve/@u!xF%!%~N4@!%~N6@v!#Ve4x!#Dft1!%wsE8<!+m:-!%C7D!,q9,!#DPP!#9>@!#xm$\O2!,B73!#4w&\!#4qV!v&04_Q@h!#vG%2f3O2Q!+jZ5!~\8f0fWQ9UfLQ9QfNfa!+@5_!|}~!|}/S@yg01PHfYQ1T!#DU~!#DUj!%Q%r!vnr!#|x%!}|$!%W1-TO2!'&,%2Q4hQ?HO1S@zO!#z>&1Q@zO3S@{eQ@{!#Hp~!#Hpj!%GWFg01PoS@|!s1%QXS@}!sN$PO2S@~Q88O3Q7k!#HB&A0!se&!s/+!#Hj+|!s+$~!&\=+;2O1SA1O2SA2O3!sM3;3!t$&!t&+3!t&'3!t33A0!#Hh6Q!+GL<!&[p,WO4f!sC1;9f6!+GZ,!s2-!&\`3!s+%7n!sW2!sn&8!sb26!#6|N!%R6F!#6I$!/-#-?O1O1SA4O1SA!+nj$A6!#UM$A7!#][/SA!%elC!#J,F!tP%>Q1\O1SA9O2SA:!#V]I!#GG:!-9bAA:!+XR/!t6E!#MIW!vx'6L!vc%;!#Lk+=3Q@^O3SA<!#MNG!sa3`O3SA=!u4L!vD:=4!#Iv$A>!#=:wK!#=21SA!#M\ZA!#M\C;D!s@<FQA>!%mXH!%l8,!uP@!+ZS$82Q4KO3Q4ZQ!+[A'!#MS+O!%SA|B!%liH=D!#9I&f5O3!#Lx%Hf6!#9y&!#N<'6Q!$H4+f6Q!$H%&8Q;Of;O2Q@iQ!&^s$?Q18f@!#:u'f!}`$@!$m%$!#AO&!sD$_!,kK$!$CD$U!#MZE!#MlN!%mxJ@mQ@oQ@qQ@n!#Gs&X!#MB&A!tn$^fzO1QAAfKfVfufWfCfGfJ!#M?,!#?A$!#C=~!#C=\|!s+$Z!&>4$!$2n%_!$><$2!$2U+Z!#LB4f0O2O2SABO!$2C&!yh$5fSg01RASACQ!$u{$O1SADQ3z!s2$6!sz,Y!#M>5ADO!$3=-!$<Z+!%WE%!#@j%!s7&3SAEeQAE!$=U/>O2SAF!sS+3QAFO3SAGeQAG!sv,?!sv->!s7'3SAHeQAH!$=O+]!xV&I!sS+@QAIO3SAJeQAJ!$<M/`Q?\O2SA!,z'-AL!$<A%aO2SAMO2!sU0aO!$<,-AMO2SAN!$<,@AL!se,dO2SA!,jo,!$;ibAKQAO!$;ib`f`!$64%`O2!$3R%?h!$:[:AMQAM!w5&AMO2O<fVO4QAN!#T@O@sQ@tQ@wQ!#R+p!+lk>!#AGD!+lI%]O2SAPg01R_SAQ!s?-ZO2SAR!#8S%APQ7A!#DX%5\Q!sO%!sD/4K!sD$!#={&!#8]>!t+$W!w|']!|n0!,6I$O2QABO3!#5u$f0!#4p%!,eB%!#4U~!#4UD!#Ze<!uI;!#3n$`O!+T;'!$@o1!sA$2O2!&LH&!si<a!si'SASO2!vd-Xf4!$##%0O2SAT!#5E/QASQ!/,='4hf4!#3_,3!s7'3SAUeQAU!#4W/@O2SAV!sS+5QAVO3SAWeQAW!sv,A!sv-@!s7'3SAXeQAX!#4W+_!#4W%Y!sS+BQAYO3SAZeQA!/0''!uk4f!uk,[!sa+4QA[O3SA\eSA]QA\!#5=/c!#8s%g!#8$$^O2SA!%&:-A`!#5I%dO2SAa!#5I-c!#][%g!#][/Ab!#5]0aO2SA!-$+AA`!sy,!sB,!$:>$!tg&dO1SAeO2SAf!#5ym_QAf!#5ybcfc!#5y%cO2QA^QAe!$BMTgO1QAd!$<rAg!w4'!$#W'g!x\$<SAg!$Jp<AaQAa!#7;&aO2O<fYO4SAhQA!-%W-4fh!w0%iQ!$jT%!$Bd0h!xT1!&a>,Q>6O2SAk!$%i8Ai!$Bd+!t0&l!$BdFhO1QAl!v0Bh!th'!v0+h!v0'm!$Bg$!%=h%>9O<fWO4SAnQAk!$B%+iO!$B%+?v!$Am$Ao!$+';iO!$Am&i!uA%p!toBi!sR&!to,i!to'q!$Am-bO4SArQAoQ3~fZO!$AT,Z!w6%sQ3~!$@,$!s?'k!s?%!$8K&>LO2SAu!#i8+@!$@}+!$=K/000SA!-%f/Q3!&I94A!#h@63!}7$!&gh2A!&gh%f?O2SA!/3],@!tO,!&cS2A!$Aw/fB!tN5|!$7X5BO2SA}!tM3~!,NZ;!$;i/zQ2}Q2~Q3!&gl&@JO2SB0!$;f/t!{J-B1O!$;f3!$w5,SB2O2SB3!uP2B!-m@3!'f>-B!&h,4B!&h,6B5O2SB!&h,2B!-m@&uO2SB!-m@,!/9U1fwO2SB:!th3;!w:0!/9;3SB!+QB5fxO2SB=!tW3>!#PxD!s%+7d!,AH$SBSB?!'=O5A1O1SB@O1SBAO2SBB!#a+%!&&6'k!sU014QBAO1SBCO1SBD!vu%E!#`Y%O2SBF!#`I%!t;+!$'o'BBO3SBG!t-;BDO2SBH!sq-I!sq3BE!#bR8B@O2SBJ!#bJ'A2Q;4!#D0%!t70!sl%GQ7i!#b]'O2SBK!t7'!s/b!u#+F!#dS2!u0,XQ7j!#d&+BL!sY'L!sY@!t~,SBM!sY'M!sb3!s/?!s\@!#e;'SBNO3!s$O!#eb=!#eh0!,G-&9O2SBOO4f9!sM'!s=$7O2SBPf9!#e-/!#f=18!sE/f9!'C?%!#f87;9!sR2!s2/!tg1!tV18O2SBQ!tV1O!,I'\!,HVh!#ec&!#fx%BR!#fj&BS!#^\H!,>^$A;!#^Q,!tfmRO2SBT!#gCI!#OSEBT!#iO$BU!$I'O!#d#E!#Oq4BU!{,$!t0f!,ha$!#l$+=QA4!#J-%!t+fA:Q5\!#ck+78!u'L!#jDVBR!$7y,<Q@^!t<-!s^O`!,qV/!#j-W!#kIB3?Q!#nW+!&Uk];=Q=5O7SBV!voDT!#jPY!s_-!uc;!%LF8=O6SBW!s[R>O6SBXQBV!&Y``!&Xz;?O6SBY!w6-!sh:!/#sO<QA9O1SBZ!|D+SB[!#l14!#l9fi2}4__x7!s4$}i2~4__x!/\l$~i304__x9pB013!#B~$!#lc]!s%+2hQ;N!#DX$f6!#DM0QA@Q19Q>G!#Ls$B\!#XD'!#Ve->I!#Ys%!#m-%f;!s2+!/_L$Pf7O2O3SB]!#ma+<Q1If9!$<w0!s:'!$<w&B!+1H$9f;f<O2f@O2SB_!#mk+;O2fBO2SB`!sf&!-[O$!$=++Ba!t#,!s?1bQ18fFQ18f!+1x+f>O!-1R$!$=I+Bc!sD,<O2SBd!/6>$8QBdQ19f<QB!%Z%0!s+e!#o4H}!s+$~pB1!xx$!&^@Dx!&D\%!uD$<Df!'9P$!#lc+If!$|w,O2SBe!#_N$WQ!$>J'xfw!$>J-w!#\}$Bf!#Ul$ifYfZ!%>k'H!&]r$!t2$OQ5nO2Q1^f}O1Q1X!s`+gfNfOQ5SfYfZfxfKf>fAfCfFfGfIfPfQf[fdfgftO!#at$!#c<~!#c<Ei315heq_epB213!#dw$!#cK7!,q|$9f0!y3$SBhO2!#bu&K!w5']O2SB!/#J%f1O2SBjO!}F%!#bn&6!%/v$!#bc+!si&Xf]Q!sS'5!/3C$5f3Q1XQAI!s?$g01SnQBjQ1Tf]g01TVSBkf!#Vk&!%9u&QAIO2O1SBlO!#aI+BlO3SBmeSBnQBm!sX-Xf^!wz&oO1SBp!sZ+@QBpO3SBqeSBrQBq!#bc;e!#bc'Bs!sd+3QBsO3SBteSBuQBt!#bc/b!#bc%!$t:$BvO2SB!$YD,SBx!#bc%cO2SByO!#bc,bQ?oO!#bO-ByO2SBz!#bO@Bx!tH,!sB,?qO1SB{O2SB|!#bClBwQB!-6,bfbf!-c,%fbO2QBvQB{!#bCTfO1Q?qQ?r!#ac<ByQBy!xH&ByO2!$}I%B}QBz!#ac/!#em$B~Q!&1,%!wY'A!%i[,Q={O2SC0!#_58B~Q3xQAd!#aCF!#dM%Ag!#`c$!%z@%>3!#sg$SC1QC0!#`c+h!#`c,Aj!#:n$C!$eh<!#bH%Am!#_w-aO4SC3QC2Q3~!%v_$!#_^&Y!zQ$C4Q3~!$`;$!s?'j!s?%5!$;b_!#Z~$CO2SC6!#Z~+DO!#Z~&>i!#Zt1C7!#Zt/F!#Zt3C8!#Zt/!/lC/!sF$9!#^N&HO2SC:!#ax,JO!#^?0B!uW$!#`Z2C!'E/0B!,-`3SC=!tQ0!#^r/!sF$>!un&tO2SC?!un,u!tO1fvO2SC@!tN3A!ux0w!tM5B!tM1:!tM3C!%dZ<!#VS5V!,]N/!-:':CD!#T_B!%o#D!#H~-L!#EEO@SCE!uK,>fQ>gQ7=!#?f?@SCF!#?#$JQBZO2Q1XfvQ1TO2fJfIfc!$hY~!$hYKMp!#=$+!$-p%O2QBkQ1SQ!#:h$!#::$!#9Z$!#4e$!~|%!~'0!}t,!}ebC6QC7QC8QC9QC:QC<QC=QC>QC?QCAQCBQCC!yi4!y:&!y5+4@!xE;Q2pf!-D$^!w<~O2!w6~!w6a!$'rc4K!#ZF%4?Q4KO3SCG!$'O$!%lW+!$'9Kf0Q1YQ1!&F@$!%f_$!}0%f0fJ!$'&~!$'&P!xK1!u4,1!u4&1!u4+!$&U'f!#D&$Sf2O2SCHO2SCIQ12Q5!0Qw%f3O2SCJQATO!%SV&!#GA0!s_%!#GN&!sh%L!#Fl%3QCJf0O!&G5+V9QCKQ!sF%!sV%IO2g01VbSCMf2QCH!#Ft2BoO2O1SCN!#EZ'5QCNO3SCOeSCPQCO!sX,AYO1SCQ!sP+AQCQO3SCReSCSQCRQ!$%o$!#{z$!#y9$!#wT/!#wE+AtQAuQAvQAwQAyQAzQA{QA|Q!#tTUB0QB4QB6QB8QB9QB;QB<QB>QCEQ!#7P&K!#7P$BgfKfJfd!#7I~!#7I^Q!w5%!vi~!viY!#>5<!#=TD!#\[9>cQB[!#dBE!%$3I!#i]$CG!#jU/!%yPK!%y>0Bh!%1^&Q1:!|~$!#>N@!yy$Q1:fKO2SCT!y|~!y|iO4O6!#6h$!&~O%!,n=$!#Sl&@!#SR%:O3Q59Q5:f0fBQCJQBk!/n|$;!#EA&!,+Q'!#3Y1fC!#3X$U!#3-'7QCUO3SCVeQCV!$7L+DO!$7L+C!s7'3SCWeQCW!$7L+b!#So$CX!sS+EQCXO3SCYeQCY!#Sg;i!#Sg'CZ!tY/ZO3SC[eQC[!#Sd/f!#Sd%jO1O1SC\O2SC!&ae,SC^!#Sd%gO2SC_O!#Sd,fQ?xO!#Sd-C_O2SC`!#Sd@C^!tH,!sB,!$/^$!tS&aO1SCbO2SCc!#SplC]QCc!#Spbfff!#Sp%fO2QC\QCb!#SpTjO1QCa!$2:Aj!v-&!$2:+j!xE$<SCd!#TP<C_QC!%\e%!wT$O<f\O4QC`!#TM/k!w,%eQ14!&GH$!xB&?!,GM,!v3$^!&Gt$!#aE,C!,^V9Ce!$7/+!t,&!,^VGkO1QC!,^VBk!s|&!v&,k!v&%!#UG$[O!$66&[O!%RmD[!uM'!ss+[!ss'fZO4QC!,_=,l!$7g-|!#V&%!/<l;!sU$!tW%l!tWFl!sO&!tW,l!tW%!#Vh-eO4QChQ3~!&K>$!#VL&]!wi$3~!$x2$!s<'n!|6%f!$6L&!#T[+4!,\/+!#AW$2u!#h}2!#TU/2!$xt3!$3M52!$xq3!#TW%B!tI-!/R[$!#TT,D!tG?fE!tF@!#X-/!t>+Q5p!ub/7\!ub2=_!ub@7z!tB@7{!uZ8Q!uZ/R!uZ2SO2SCi!u]>T!v}EfT!v|5!#@O,!/p>-!u|%B5O!0JB0!#dS-CjO!$9e3x!sF/kO2SCl!vE>1If!,SL-Cm!y8FCm!y8:x!v\/y!v\2z!y8@{!vYF{!tE3!#uP/!#ZdG3Q76O4!%#_-!,bWO!s=9!$/6P!-Nb'O8SCn!#{hYBSQ>e!#EIOA?!#z\W!-8{0!-M|'1!#Ae'18Q1;f4!%F9$>h!xO/!wq-!#uK4!-8g%NQBZO2fNf]Q5SfJfMfgO!0EA$!#EB~!#EBP!$d[4Yf1!/U<$CJfBO2!%~?,WQ!/FD+!zt%5O2SCoO!/E_,!#Et%!#E7%DO2Q1KQBiQ!sL$!#F+$f0!st,F!st/7O!#|z$5^Q5_f!/Ey$PfHO2SCp!sm&!sO%9O2SCqO2QBkf!xn$@!}D0:O2SCr!#Fs:IO2SCsO1SCt!#EC'=QCtO3SCueQCu!#Fv+JO!#Fv+I!s7'3SCveQCv!#Fv+h!#Fv%w!sS+KQCwO3SCxeQCx!#Fv;o!#Fv+y!tY/yO3SCzeQCz!#Fv/l!#Fv%p!#@;${O2SC!#r6,SC}!#Fv%mO2SC~O2!sa0IQ1^fp!#AR-SD0O!#G2/~O2SD1!#G2A}!sy,!#G22!tg%D2O1SD3O2SD4!#G2m|QD4!#G2blfl!#G2%lO2QC{QD3!#G2TpO1QD2!#A`Ap!w4'!#A`'p!#A`$SD5!#G2=~QC~!#G2&~O2!$Rg$QD1!#G2/q!w,%6Q14faO!#G2+!xQ%q!xQ17!#GF3a!sG18O2SD9!#DO8D6!#GI+!tD&:!#GIFqO1QD:!vABq!t|'!vA+q!vA';!#GL$a!#Es'a!#EsEa!uS'!sv+!v;$O<O<f`O4QD9!#GL+rO!%s82r!v4/!#G]$D!&mG<r!th+r!thFr!t/'!th+rO!#G]3kO4QD<Q3~!&,\$!#GG&cO!#G]%t!s</t!s<$!,R~-!%ih%]!#B//]O2SD!#:u%QB!#Cd=Q1]!#@2?B!#FD7fJ!t<%CT!#6}/L!#AC?M!#ACEM!#Bb8Q<=!uU/<!'}Q+Be!uR>=8!tA@=9!uR8Y!#Cv-!+Ec1f[!uY@\!uYF\!#GQ?!-Z8-!xH&If!&Jj,SD>!#G`0p+01!/yD,!#G`3p+01!0+8-D?!#K#?!sW%B!sW/@!#GcED@!x#9!tL$!u#-!t'$!tr1p+0!%Op4!tb/p+01D!tRE!sM$!#Gr5!$>P>!$U=1!$Wq%!%<'$<Q6NO1SDAO2!%;-+!$UM$DB!s`&!s//!%:{/!#H~>Wf5!$Rx+5!$Sk7!$Rn&5!$S^+!#IEb!$R\,Cn!$EZ[BSQ!-os/!$IOS;@O7SDC!$IO~!$IOA!'|5<;DQDC!$Hqb!$Lf/!%7~V!-i%%!/i\-\O1O3!%5d$!%8A0!$HOi!$GwZ2hQ;I!#MR%!}w3!%[<$!-t7%;If8!%5@-<Q18f!/;A$_f;O!%561;O!+l}$!#Jp$KQBi!sn%:!'bGN!~a'!$E/@!$Do@p+01D!$Dr->af!+Ty$fe!#WA+!,3h-DDO2SDEO!$Du1!so$p+01!']=+1r!s6&TO2SDF!#C,$ifdfe!$D~,d!$D~%9fV!#P`$Vfdfe!te%:wf6fUfffof!sq$@!'n8w!#Pp5i32!%ya%7pB2132i33!s7&8!s7$!%zS$!#Q:XZQ!/o[0QCs!#P7%!#P[$rO2SDG!#Q--!%3]$OO1SDH!0xa$!$[>$Kf2QCqO!sq-!#Ol$0O!s0%KQDHf3O2Q!su%i341!|4$34!#PF+CpO1SD!%5;+<QDIO3SDJeQDJ!#P<+IO!#P<+H!s7'3SDKeQD!&L\,g!x[&L!sS+JQDLO3SDMeQDM!#P<;n!#P<'DN!tY/NO3SDOeQDO!#P</k!#P<%o!#I-$PO2SD!'P|-DR!#P<%lO2SD!%}G%!sa+IQ!#QV$!#?90!#GF'DSO2SDT!#P9@DR!sv,!#P92!td&UO1SDVO2SD!+Yr,!#P9bDQQDW!#P9bkf!0j<%fkO2QDPQD!+J0UoO1QD!/9lBo!w1'!#J<'o!#J<$!#P6<DSQD!'Lv&DSO2!$B~$QDT!#P6/!#T=%XQ!&\l%!xP'D0!#Oz3`!#pB1DY!#Ow9XQ3xQD2!#OkF!#S-%D5!#O3$`O!#MI&`!#MIE`!td'!v3+`!v3'f_O4QDY!#O3+q!#O3,D7!#Nz%Z!#Nz;!#QS%D;!#N<-jO4QDZQ3~fb!#M~-bO!#N<%s!s</s!s<$!0Zi:!'{B9!#IV/!/UQ-!#IV'{!}T/[!#j81!#[/-D!#mE21If!-<i,!#IP?D>!#I>F>!#I>8f}!#M'-~O!#I83@!#I8BA!#I8HA!tN4!y<%!%jW=!$E@+D]!$:{H!$l&'!s/%4KQ4XO!%?I%!sB&!&bi$=!|v$HO!%QA%!s<0AO2!s]&!$;QG!s+$!&8}'!#:-+Q1K!0]B$!#:5-!#:B%D!1#`&3!#@Y-f0QCi!/,Fa!#gw~B212|fHf1O6O4!0#2&!uu$[!s+$!0#`210!0#`'i353HRd!s{$5!s_'213!-n''I!#WV$2O2QCM!s2$!#<t+5!#<t,4!s7'3SD^eSD_QD!&W[%!#>D%AO2SD`!sV+6QD`O3SDaeSDbQDa!s|,B!s|-A!s7'3SDceSDdQDc!#=u+`!#=u%e!sV+CQDeO3SDfeSDgQDf!#=x;g!#=x+h!sd+5QDhO3SDieSDjQDi!#={/d!#={%!%8W$DkO2SD!+r~-Dm!#={%eO2SDn!#={-dQAj!#=j0nO2SDo!#=jAm!tH,!sB,AlO1SDpO2SDq!#=^mlQDq!#=^bdfd!#=^%dO2QDkQDp!#=^T!$X`'!#=%=nQDn!#=%&nO2!$&y$SDrQDo!#=+/!%;/$DsQ!'PF$!wY+?!%5,,Q>;O2SDt!#<s9sQ3xQAp!#<sFiO1QApQAq!#<s$YO1Q>=Q>>!$]^%DuQDt!#<8+j!#<8,?x!#<8%!1%,;!$24&Cd!#<8-cO4SDwQDvQ!'<v+3~!$,n$!#</&l!z[%x!$Y_&!{Y$y!#;6+3!+XD+A!+_;2Dz!#:n/4!$X,4D{!#:q54w!#9I2SD|!#:t%@O2SD}!#:w+A!tL,}!tL3~!#`x/C!tK4E0!#`{5C!tJ4E1!/<8;!#>f-8oQ8pQ8qQ8!,%_&B1O2SE!#>Z,B!#`{+B!+_02E!&W?0C!+`X4E!&W?6C!+`X4E5!vJ&vO2SE!$_p,!$0t+!%:s/!tL$!$_p0y!tK58!vJ6y!tJ59!$V1C!$DbEAP!#=7AQD=f!$V[~!$V[V!$ps6!#:d$!#:>$!#9r$!#9L$!#8l$!#3w$!~6%!}=:DxQDyQDzQD{QD|QD}QD~QE0Q!zRVE2QE3QE4QE5QE6QE7QE8QE9!$NQ-L!#WY$[fLfKfe!$GR~!$GRW!&#:64O6i362H!$uE$6i371!s1%7!%Y32!#sh$!+GZ/212]!&'_~!&'_k1!/N>V!,Ra-!}&E!/pT+8!$[hD!-l:%:Q8!&`'0Rf0fvfm!#Fg~!#FgK!&;SB!#\c$=!#@A$!#}'&?>!#Qv'!#=y+!$Zk+!yC~!yCp!s%+!yL3!/K%D!$bBF!$bH&@SO3SE:!+T_+[!%;]J!$VAI!t>/7AQ4XO3SE;!t>5O!&:8b!#H9'0!{9$SE!'g`,f2O2Q@h!y;,!&W|$!sG-!/`:1!#Oa-!s+$!&:c-!#IZ$wO2Q!&X8%vfF!&:n~!&:nl!u1%Q?GO2g01XD!'3V'O6O=!'8]H1gfQ!'8T=^f]Q1rf[!#NU$E=O3SE>Q1If!$UI-E?!-we$2!'U6$3SE@O4SEAO2SEB!'8GDQE?!'8H@D8!#U0$!'822QE>!'834QE?O2Q1rf3!&#'$!'8;/Q?C!'8<-Q?C!'8='EC!'8=8ECO!'8=/Q3Wf`f_Q1r!%wg&EDO3SEE!'8TN!wbI!'<='!v[?!uH%!';}A!#_~$!#]y-!vl6?!1+Y5Q?C!vl%4!vl7>!+4</Q>!+4=+E!'<'9EF!vl5af`Q1r!%2G%O3SEG!viM!{KLS!{K;EEQ>TO4Q>v!/#\I_!w6D?Q!w2Cf`!w15f_O2QED!w%1f`!'@+/`!w#,H!w#:H!w#1fb!'K~R!vd?T!vd<GQ>V!~d%5f6!#v|$!vmHQ>V!vnA!'7S$!zm6EG!zm6!'us$r!&2`&!zm2W!zm1W!vl,!1k,9EI!zm5cfbQ1r!#]@%O3!v}G!vk9U!#6v=bfaQ1r!%vx%O3SEJQ>W!v~%6f7!v~J2!u\&!v~Ak!v~2!z^$!s9$!w,%J!w,42Q>W!w,%7!w,8Z!w,1Z!w,,K!sI&1:Q1qf4f1O2SE!'%F%EL!0PK<EK!wN+EL!wN&dfcQ1rfa!#7'%MO3SE!//yE!#38KW!{R<NQ!%xk$!#;G+OO4Q?4O4O2SEP!#3JEc!#3JCA^!#3JCd!#3J5cO2QEM!#3J1d!#3J/d!wU,Q!{\:Q!#3J1f!#3JR!vh-!v-C4Q1IQEO!v/AAb!zc74!zc,N!v&44QEO!zc%9!zc7DD!zc0DD!zJ%R!v7%S!zf06!sB%!+Xj%ET!zf>S!zf,T!zf&ffeQ>k!#3/@!z70X!~v>efdQ1r!$rJ%O3SEUQDD!~v%9f!,':$SEV!~yE5QER!w56!2Mx+!#e1$f1QAj!wA75!wA,U!wA45QDDO2Q!2MD2Q1If!-j,,SE!#750EWf!v+&SEX!wF07!wF%Y!wF&Y!wF>X!wF,Y!wF&gffQ1rfd!vQ+Z!wP=!~{L[!wj>hfgQ1rfe!#4G%[O3SE\Q1If!+Op,SE]!w|%<!1M]%!#?cIg!#CsEQ!$qh&!#3HCh!#3H5gO2QE[!#3H1h!#3H/h!#3H+!1w29E!1w22j!#3HR!w/'Z!#7+;ZQ!$xb$!vq,_!vq%;f<!vqJ7!z6$_f3!vr8!{s,!so$9f4Q!'Az$!{s38!{s,\!vp48QE]!/k'5!vf$!u3/!#Co/QE`!+/%&SEa!{s0:!{s%!+5t%Eb!{s>a!{s,b!{s&jfiQ1r!$5\%!#4B>!u{5!/Wx$f5Q!'D-$!u{39!u{+3WfifhQ1rff!t5&!v349QE`O2Q!1~22Q1If!1yE-Ec!v31cf6!v3'd!v30;!v3%!,lQ%Ee!v3>d!v3,e!v3&kfjQ1r!$b#%!v3=!~{L_!~{>lfkQ1rfi!~{&fO3SEgQ!$7M$!un,h!{0%@!/v%%!~{Jk!~{DD!+q#Dl!~r6kO2QEf!~r2l!~r0l!~r,!+\x9E!+\x2n!~rS!zM0!#vg$f7Q!&sn$!zM3<!}J,g!uH4<QEh!0kR%!z=3!#~>-Ej!z=1jf9!uZ'k!z=0>!z=%!,qm%El!z=>k!z=,l!z=&nfmQ1rfk!z=D!uX+p!|x,mflQ1rfj!|x;=QEj!0r?5Q1If!2&%,SEm!ua1mf:!ua'n!ua-x!uX%1x!uX>n!xU,x!uX&ofnQ1rfl!#<q'o!u[9!|pLc!|p>pfoQ1rfm!|p&pO3Q1If!+b%-Eq!|m%D!+<o$!|mKo!#<jIs!#<jGp!|v6oO2QEp!|v2p!|v0p!|v,r!|v:r!|v2r!#<jU0Q23!|N'o!tx4@QEq!-|s5Q@!0y,/Q@Ef=!t{'s!y\,8!1P+%8M!y\>s!u;+8M!y\&rfqQ1rfo!|6@!tv0AQ@E!//m5Q@!11o/Q@G!&`n&SE!2l#,3_!tv%3_!tv>!2ki+3_!tv&sfrQ1rfp!tv>!{OLg!{O>tfsQ1!v3$!{O$uO3Q@!2Ep%H!/^GPs!{@Jw!{@Ht!{@6sO2QEu!{@2t!{@0t!{@,!/^@9E!/^@2v!{@V!t_$CQ@HO2Q!2Gm2QB1!y/0B1fA!tb'w!y/,6!&@/%6v!y/>w!tz+6v!y/&vfuQ1rfs!y/@!t\/2!t\1!1kS$!t\$x!t\-!1rX%6i!t\>x!t\,i!t\&wfvQ@p!tU7!z\Lk!z\>xfwQ1rfu!z\&yO3QCj!z\%LfM!z\Ow!z\J{!z\Hx!z\6wO2Q!tp$!z\/x!z\0x!z\,!1o69E!1o62z!z\S!xf'C!#?^0Cj!%:b$!uE&!xc%!+^Y%6I!xc=!ss&k!ss1kfEO2SE!+on$!u#'9r!y'&zfyQBf!y'8!/f=$!wu@IQE{!wo&SE|O2SE}Q1!2JSm{!xxI!$Lz$!x{G|!x{6{O2Q1rfy!}\&!y&0|!y&0|!y&,~!y&:~!y&2~!y&O!s-$P!/=#df!-+y&z!v/,fG!vh-!wAFz!};J~!w>H{!w>6z!w>%x!#37$F0!wA2{!wA0{!wA+F1!wA9F1!wA2}!wAMfI!1=%QfJ!|j$mfFO2SF2O4SF3!vzHJQ1Ify!vzJ}!vz?=N!vz&zO2SF4!v}2JfyO2!~8$!vs0z!vs0z!vs,5!sG%Q1:Q=!0nB%=P!#3q<F5!w3+=PQ1q!|%&!w3@Q2x!/>Y+E}!#3`B1IfxQ2x!vG+SF6!vJ/!1<S,xO2Q19Q2x!vX,|!vX5SF7!v[,9f!v[&yO2O3SF8!v[0IfxO2SF9Q1r!%t2%SF:O3SF;!vk0y!vk0y!/_]$F<!t;%=!vo,9!1@|%9!1@|6SF>!vr'=O1SF!1^,&9hQ1q!{]&!vu0SF@O2SFAO2SFBO2SFCO!&l`&1kO2SF!'%Y%Q1kQ1kO3SFE!$S_+OO!$S_+N!s7'3SFFeQFF!$TZ/[O2SFG!sS+PQFGO3SFHeQF!%ib+f\!sv-[!s7'3SFIeQFI!$TT+z!vc&J!sS+]QFJO3SFKeQFKQ2!{;+Y!#RH+~f}Q1rf{!#RH'SFLO!+1t'^Q=YO1SFMQ1^QFLO1SFNO3SFO!$MV,WQ10O1!y%$W!yp&0Q10g01Yh!sn+!0J`$!3#W$!t+%0!2$p$g01Z!2yh&!$o_$!2}'&FPQ=YQF!$mS&FMO2QFLQF!0|s&F!0|s$>O4QF!$m=0~!#:O+!/lZ$FQO2SF!+:W-F!+:W%!$`o%SF!+:Z/~!{J%!sg&!s]/!+:]0F!w6$!+:]AFS!s|,!sB,3x!t/,O1SFWO1SFXO2SF!+:`mFRQF!+:`c~f!%<m%f~O2SFZQFQQF!+:cT!vk'F!+:fA!$y2%!wC+!$jK&!vJ'!+2X$F[!$W[:FTQF!+:{&FT!y9$tO4QF!+:x0!+W6'!$Fz/!tu&D!wY%\O2SF]O2SF^O2SF_O2SF!+:{2!sn8!yR'!0:\0F!+:~1F!+:~KF`!t9<!yg6!u4&cO1SFdO2SFeO2SFfO2SF!+;%e}f}!x|&}O2SFhQF_QF!+;+lF^QF!+;+lF]QF!+;+lF\QFd!{^XDO1QFc!{^ED!yO-!{^/!/wZ%SFiO<SFj!+;;6wO4QF!+;8/p+01E!xz%kQ14!%AV%!#5:&!t$&!0Ae/SF!-B?4t!#=x0SF!-_19FkQ!%G=&!tG-!-BNF!tU'Fn!v?EE!u,-!v?/E!v?'!-C:%tO!$w?&tO!$w?Dt!u_'!sy'!vJ%O<O<fsO4QFm!vv+p+01FO!%GO1!s;+!vg,p!$bG$Fq!$bG:!sZ'!vP+F!vP%r!u{EF!tA-!u{/F!u{'s!$cB-~O4QFqQ3~fvO!$c5,v!xR$3~Q=!+;n-!s4$!s>$p+01I!s@-!s6&!sZ%!#>|&p+01G!ta&rp!{#%!#?,'!%Hk-QF!z<%!$xf%!#6'6!/Ih0F!'c,$F!0F~/!s^8!/Gh/!s[%!%jD2!s^8M!s^5xO2SF!0H#>!so8N!so5z!$z-EFzO2SF!%hd7!$GS$!um+?!%kB1Q>TO2SF|!tw>>V!tPF>VO2SF}!tP7f_!${[-`!tN1faO2SF~!tM=fb!%IcEbO2SG0!uu9j!uu/Em!x=3Ifn!yA-G!s'$2!v+>Eq!v+FEqO2SG3!v+8n!v+/o!v+2pO2SG4!v+>!tLFf!tK$!+A,1!&Ij4!%KJ%!#FG-G6!%Lc4!/#F-G7!v\4p+01!/FH-G8O2SG9!{^?!sZ$!/FK-G:!vqFG:O2SG;!vq7!tR$!%Ll1!/FK1p+01VO2SG<!th=p+01W!%&]HWO2SG!'$21!#6a%!$[C2!%&KJE;Q5\QE:!%%\[IQ3wf1O2QE<O3!ta$!+;L+dp+01XO!$aX-!$X2u3!t-$33i385cstr!s5%8i39!s5$1!s5$!/DZ$!$X\Ai3:6Hlen'0!sZ$!19{$!'Bt<F2QF<!'Nm%!#W7$!0NU$W!s5,fK!sF$p-!s7$2SG>Q1W!s4%Q12O3SG?!sE'!sY%!sf$!s6-!s>+3SG@QG@QG?!t//PfP!#IA+IQD?!2GG$!%Un%5!$@K$63Q1d!#Y,1Rg01ZhSGAQGAp!%Uj0fNO2SGBO4SGCQGC!s_3!sW+GA!2:j-O2SGDO4!2-|&d!zb%SGEQ1dQGEf0Q!t:+!/n],fOO2!3Q?%X!t73O3SGFQGFQ2CQGEQGF!20+-dQGFQGBQGD!20$$i3;2H2pB013;i3<2H!s{$3<!t%$Y!s+$!2017!20E8WQ1dQF3!#_y3F<O4O3QG>Q!w~,d!wy,dQ1dO3SGGQGG!wo'!w?3O!wn$>fK!#]F$!sB4f~!+NW$GH!t9$FE!x,$!#^=;Q!vu,!%[N,fMO2O4SGIQ1kO4!sb?!s_%GA!2Nz-!sb%J!#_3$GKQGK!w<'e!xD'LQ1eQGLf0Q1k!x-0!t5$GIO3SGM!s7-JO3SGNQ63QGLQGM!s%$N!s|$dQGL!s|'O!sD$Of0QGC!s|4O2SGPQGP!x}$OQGP!x}+d!s]$PQGIQGJf1!25}$!u%+QGN!#]x$QFDO6!-+_$3;!y4beQE|QF6!~;,e!xt,eQ1eO3SGQQGQ!sS&!wG:L!xz$[fH!#cB'!sP?f{Q45!#g5+!~6%!#hLAM!y5%!%?M/GRfI!#d[+GSO2SGTQ1gfp!sl:Q3Wf}f|g01[GfzQ68O2O3QGR!#wZ$QfR!#wZ'SGU!t^Ef|QGAf!-/n0!t['VO2SGWQ6;Q1fQGUQGTfE!2<}%!s6&QGWfE!s7'T!s7%!xZ$eQ1!3fc$VSGX!sD$Xf0!tV;N!v6&!%B=,fJ!vz,!z:+jQ1eO1SGYQGY!z7$XQGY!z7+e!t5$YQGSQGV!2=8+!ylCQ6jQF7QFC!#dM+NO!#dM+M!s7'3SGZeSG[QG!'R$'KQ1PfZO2SG\!sV+OQG\O3SG]eSG^QG]!s|,[!s|-Z!s7'3SG_eSG`QG!&<M&1X!#u&%SGa!sV+\QGaO3SGbeSGcQGbQ6{!#jm19KO2SGdQ19Q9!#sN$!#\k&!0]F$G!$NQ-GfO2SGgO2Q18Q!s[0!#KJ&!0tv0G!$FA-GiO2SGj!0$R$GdQGg!s+$jQ71!s/$d!1~&%G!$W_$!#cQ?9KQ9!%Td&9KO2QGfQGi!#c+bGeQGh!#YNWAO1!sa-!#S8<A!vE-!#S8-!0vV%!0$lB!$@O,MO2SGk!#j]+}f|Q1r!#kA%O3O2SGl!#j]-GkO1SGm!s1$lO1SGnO3SGo!#j]?FPQGkQG!&vo&GmO2QGlQG!%<9&G!%<9$=O4SGpQGo!#ir/}!y`,!0wg$GqO2SG!+_Z-Gs!$v[%~O2SGtO2!sd0!yi'!0y0/O!#il-GtO2SGu!yAAGs!sy,!sB,!#X<'!tj&vO1SGwO2SG!&9|,!yfdrQGx!#ilb}f}QFhQGqQGw!zZXBO1QGv!zZEB!w6-!zZ/!0|4%!%B<<GtQGt!y%'t!y%$sO4SGyQGu!#ib/|!#XU5FQO2SGzO2SG{O2SG|O2SG}!#iS1!s_8U!#i<0G~!#i<JG}!sz<XO2SH0O2SH1O2SH2!#hud|f|!v9%f|O2QG|QH!,w5lG{QH!,w5lGzQH!,w5l!#qR$F[!#gI6vO4SH3QG~!#gL2!#mH$H4!$GM&!~o'F!,hO,!~w%!%[:$!~t,SH5!#cg8H4Q3xQFc!#f~I!#j?%Fi!#f=$s!#f='s!#f=Es!tg'!#f='s!|J'frO4SH6QH5!#f@/EO!#f@+F!/IZ%H7!#f%>!#ho%F!/Hq/}O4SH8QH7Q3~fuO!#e4,uO!{/$9!#d['fSO2SH:O1SH;!sM+Q!s7%<O2SH=!#eJ%HO!#eJ0H!sp%>!#eM2F!td$QDFO3O2SH?O1SH@!t$-!#89$HA!#eI>!0cm/SH!$@U&HC!#\?+F!3mk2F!3m\3SH!0d}0F!'[;4H!,tA0F!3mH1SH!,t9&?>O2SHG!#a3,?!tN2?!&%G3SHH!#d&0!&Ml3SHI!tN1!'$m2HJ!#`w%^O2SHK!#`z+_!tL1f`!tK5L!#`z/a!tJ5!,ty0!#df/!sF$!+OE&EhO2SH!,tr+!#d5$!ur/EmO2SH!+yT2H!,tt/QG1!tQ5!,tu0!#dZ/!sF$S!uu&!t-$T!uu,n!uu2o!uu5U!uu0!2j}4HV!tJ14!tJ3W!#cm;!%'6/SHX!v8,G6!v82G!/iB3SH!,uq0G!&4_3SHZ!ti1!&4b1SH[!#c2+!}u$\!#c5/TO!#c53U!tT5]!#c52!#k`3SH^!tV1!3RT2H_!#8a+!#c12!27g[!%F$@!0%Z$K!'RmG!'LI$!+pe'!%?{O!tk]!%Gm'!sSA!+q7%NQ12Q@S!2G20O!+qAZ!$>C+!-fG%>h!#OE1:!&JH%:!$2h$If!/8K-H!07F/!yG1!#g'-!s+$Tf0fw!#7V%[O1fcf[!#DL$!%PC-!#g?}!s+$!&$K$!#g,G!sP$:!+q}=6jQF8QFBQ3J!#Mm'Q3WfyfxQF:O3SH!1WR&WQ10f0QF4!$8#%1Q74!sM+Q9ff9O6!su$;QFA!&$j&qQHafxO!wo%WQ12f0QBf!sh&5Q75!sh&Q!#Uq$!#UK$!#U#$!#TY$!#Mi$!#Gl$!#Ad$!#>~$!#>#/H9QH;Q!#=K/H>QH@QHAQHCQHDQHEQHFQHGQHHQHIQHJQHKQHLQHMQHNQHOQHQQHRQHSQHTQHUQHVQ!#5a1HXQHYQHZQH[QH\QH]QH^QH_!'T5D!'k$2J!'mF+!+P_-Hb!sP&!s/J!+PqE!+rL:7!s6&BP!&=+13!sU0;8f7!&_O,4!'hl0!%Mg_!%^-%6!%MNI!%N[NA7O!0,rU!+NU_1\!#3O$cQ5\Q!+toI!sS&!+tV,H!+q4Z;C!+N<$He!sgC!+t+}!+MN?He!&?SI!0-<]=5!xT-!0,v+!&>se!+MW$}!s+$!&?#5SHf!~cE;OQ1!#Zt&1Q1If7!#Zl8f2!+Mg-7Q1If6!'_+0!s:'!,hI&@j!s?,!&>v-!s<&8!s<38f>!+NA&!#E,%:!/<m$!#;B+!t|$8QA@!%m}$8Q1_Q1Hf8!$x$$!#;f1!s+G!&@'B!'^4-!0-36Hgf!&@4&V!&@4-C@!%lK%fwQB7!vh%WQ1!&?r,Vp!$%`$!&?r/U!#aU$1O2Q1ifv!'^7%O3Q1Hfv!&?o%!#=x'kfvfw!tH&!$K%&XO!s,$WfBfHfmfxp+01Bp+01Ep+01Np+01R!+OZ/!#>P~!#>PW!s2$!%h#7QF9f0fx!#=#~!#=#~_!}9&!%g^=!&Kr9!#F{V!#FN%!#Hh'8t!36S>!#3r,@SHh!#33&!{1$3wf0!2_'%!&Ip,!|G'@SHif0Q1H!z5$!#3N$!s1&!#FF+jfc!}V$!$0+$!tA$!z<~!z<x2!#Dq%>QF@Q12QF=Q9W!$c}%!11n&!s5$3SHkQ1wQH!->6$!sB+2f{O3SHl!sB$!3d7&!#Y|$qfMf3O2SH!$9w%Hm!$\H%f!#6&&3f|O3SHn!#F;$f}!wd+f~!$]L+GHO!$m{/=[!su%=[!$]?+!/9J,!se$}f!+~Y$f}!#kI$4b!#6m$!#GL+!#\4$@f~Q1rf|!#tp$HoO3SHpf~O2SHqQ7J!sU&Ho!/p[/H!$:`%Ho!tO$Q7K!sg$!#v9+TO!#v9+S!s7'3SHreSHsQHr!#w7/`O2SH!&s<+UQHtO3SHueSHvQH!&s?,a!s|-`!s7'3SHweSHxQHw!#w7'!uO$!uH&!&rb+bQHyO3SHzeSH{QHz!#r8+H:!#_@/!&P\&rp!#s@$!#r7&H|!#j:'H<Q1^QH|O1SH}O3SH~!#r/BH:QH!4/}%QH<O2QH|QH!$Rh%QH}O2O<fCO4SI0QH~!#r/-p!$O=%!#bf%HO1O1SI1O2SI!#=\,SI3!#8{+EO2SI!%@k$!sj0I!#b1+!s`/5O!#r;-I4O2SI6!#r;@I3!t#0!sE,!#r>'!tv&7O1SI8O2SI9!#r>lI2QI9!skb!xW+!0r<%!s1$O2QI1QI8!#rNWHO1QI7!#rNDH!wL-!#rN-!-_6'SI:!#rQ:I4QI!&SJ&I4!yK$yO4SI;QI6!#rQ-!{$&!#pw3!y]+!0{7$I<O2SI=O2SI>O2SI?O2SI@!#rc0!sq<!yd'!1MH0I!%&x%O!#r}%IB!#r}JI@!t<?!yy6!u:&CO1SIDO2SI!{^$FO2SIG!#sGc!tW$!t\%!y6+CO2SIHQI?QIG!#sSkI>QIF!#sSkI=QIE!#sSkI<QID!{sXIO1QIC!{sE!y[/!{s/!1+h&II!-kn8|O4SIJQIB!#ty2!0~K$IKQ14fyO!#ty+H!$BB,!#ty%y!#ty1I!0xa9IKQ!$]0-!t0&M!#u0IJO1QIM!v$EJ!#qJ,!v$/!0{`%SI!0xp%yO!#uq&y!#uqEy!u_'!#uq'y!#3m&fxO4SIOQIL!#uq/K!#uq-u!#uq$IP!#uq>KO!$\t,K!tcE!sM$!sU,!ud0!0{V%!#vc,p+01DO4SIQQIPQ3~f{!#vf-{!#3{$RQ3~Q?7O1SIS!sC+!s7$O2SIT!#J3%N!#vY1!0z+$IU!#vY2L!tp&rp!z`%!#>?&IVO1SIW!t/,IV!sh%X!#vc>!0z<3SIYO2SIZ!$]-A!0zB4I!#D#%!#o\'!s^8!0z44I\O2SI]!#nX1I^!#p-/!sr8!0CT4I_!#n}3I!-eb5QI!'GS0!sN$!/~-&>ZO2SI!/~-,E!3^>+D!-UZ1SI!/~-0E!0t+4Id!tN6E!0t,4Ie!#u<%dO2SIf!#u<+!0D11ffO2SIg!tV3h!#u?/g!tU5i!tU5fg!tT5j!u|&@GO2SIk!u|,@!4G1+!,n6/!tL$l!u|0B!#x24I!0zj0C!,t$2I!4nO%fsO2SI!2&},!''w+!,m~/!tD$!2&}0!,I%4I!2&}0!'{|/!sF$r!#x'5HjO2SIs!$\c2!/~3-It!{P3!sI$!$zx,SIuO2SIv!u$3w!{;1!s]$!/pd-I!$$'4I!/}h5QIx!x$5z!#x]+!}x${!#x]/!'-M1p+01[O2SI!4n^2I}!#x`2!2yW4I!,|`5!sP$O2SJ!0JP2J1!&yB1!+B>A!#m85E!,aM,J!sE'!+\>+H!+\>2BB!+\3'BJQ;!#l|&!+\34!+]l'!+\p%CO2SJ3O3!+\g%!+\I&J4!tB&!s/?!u,5H!t43A2O3SJ5Q88!#oM+J6!s^<J5!tV/SJ7!t9'6!s/4!sA-!#on5O!#oz=!s+4BPf:!#oL,:!s='O!'-09!sE&Q!s\0!#p&/f!,C&>:!+ZQ%:O2SJ8!t?$!sm,3!sS4!0xh$O!0+[f!s_:!+[2f!,A\5!s[B4ZQ!/oz'O!+Zwb!+Yx%R!+Yx$J9!+Yxl!0-i$!#rG+QO1O2!#tcg!sy$6MO2SJ!+Xt08s!+Xt~!+Z2%!,CtJ!sS%!,Cfc!t3@=AQ3?QJ!yY+!#r#/!t6Q=4QBWO7SJ;!sgC!02},!|>Q!03^DBX!s@<YQJ;!'65`!3'];@O6SJ<!vX\!+Y%<AO6SJ=!t#-!02z0!#vbu~pB0130i3=5__x10!s5$=!sA$!'6~;i3>4__p!$cX$>!#<pTwQ2h!'Xr'f8!#>c0Q!+X$'6f<O3QB]QB^QB_QB`QBaQ!+U]&f<f:O2!+UY+fJO2QBd!sp/!s+b!#vFN!+UT,3=!s8$!'7i;!sJ$>!#va'\!,m'$J>!#n-%[!#C|/\!#KI0!#j#&EQ1Ff|O2!#i`,!s[$D\!#Kq%J!%H3&!#wB'\!t'&!#wB/[!#wB/|f!4I'&SJ@Q1Hf|Q1SO2SJAQ1Hfr!t2&@G!tX%X!sg,!#MH%aO1fqfrQG5!sq$J0!tF,f2f<fEfJfLfsftf!#tV$p+01Kp+01Wp+01XO!#nt$!#pT~!#pTuQ!#lD$!#kv$!#kR$!#k%$!#iD$!#b}$!#ZM$!#Vo$!#T{/IRQISQ!#TT/IUQIWQIXQIZQI^QI`QIaQIbQIcQIdQIeQIfQIhQIiQIjQIkQIlQImQInQIoQIpQIqQ!#K@1IsQIwQIyQIzQI{QI}QI~QJ1!,dw&!w0~!w0qSJB!07d$|!07d%JB!wC~!wC~QJ1!08Q&!|'$p!%'3$!u\$!#y:~!#y:v5O4QHqQ75p!#vP%Ho!w[~!w[~QJ1QHfQHgf0QJ>QJ?QJ@QJA!#51/|f}p!#7;$!#su&^!#~@$]fBfHfs!#5-2T!#5-$!$,r~!$,r}O6Q1qfOf~O2f6f~!xE~!xE~!xE$hQ!$'W,]!#we+!&`@,fiO!$'T%]O!$'T~!$'T~!$xN$`f4f0f3O7pB0137!0,7&HnO1f6f!'Jd+!-FE%!#BI$R!s7'3SJCeQJC!$$5/_O2SJD!sS+TQJDO3SJEeQJ!%_`,`!sv-_!s7'3SJFeQJ!%_`'Xf!47}$SJ!%_`+aQJGO3SJHeQJH!%^h,a!#hh/Cp!$l_$!'Pd$!#hh+JI!%^q/aO1SJJQ1^QJIO1SJKO3SJL!$$1B=aQJ!'MP&JJO2QJIQJ!$wT&JKO2O<fBO4QJL!$$-2!4_T$4p+01GO1O1SJMO2SJ!4GS-JO!#37+DO2SJPO2!sj3!#hD&!2iG/SJQO!$$--JPO2SJR!$$-@JO!t#0!#y35!tv&SO1SJ!wQ$!%?C,!$$-bJNQJU!$$-e!#yv%IHQJMQJT!#w/WGO1QJS!#qGDG!wB-!#qG-!02L$<SJV!$sO<JPQJP!y>'P!y>$xO4QJR!$#y2B!#nv5I!xR$WO2SJXO2SJYO2SJZ!$#j4!sb8!&G3%O!$#S%J[!$#SJJZ!s}?8O2SJ\O2SJ]O2SJ^!$#4gB!t=%!$#4'BO2QJYQJ^!$#1kJXQJ]!$#1kJWQJ\!$#1l1QI8QI:!#}c6{O4QJ[!#}`2!$'e$J_Q14fxO!#}`+I!%;q,!#}`%x!#}`1J`!#zN8J_Q3xQIC!#}QI!$$S%II!#|h$xO!#|h&x!#|hE!sO'!#|h+!u;$O<!%^j%J`!#|e/J!#|e,HB!#|e$Ja!#|e>!$#?%IN!#{s1CO4QJaQ3~fz!#{p-z!vN$!$sU'!|z$!'S]-QJ!'S^&p!%WC&!s@&!s6&!%Yp4K!tU$!#:+%H!#:+,!'{s-QJ!'{t$!#{h=O!#y\3Jd!%Pc-I!&[%%!#qS+!'x9?QI!'x:@!#{P/!%UK+>W!tB/>!1@92EO!tB@D!'u]@!#zu/!%U-+c!%U--!1t[1fe!t??ff!uZAg!t>2!',Z:!$pJ:!1<Y-J!+I:/H!$s\2It!wTAu!txAv!v87p!$Qj$!#v_/!xt2p!#vr$!tH=p+01[!tJA!$wn1!#5;/!'0`T!-+YWXQ5\!+BA,6!#d}Y!4&-Q!s/&[!0_p%!$`b+Jf!#lrC!$q4C@U!tZM7AQ4[!tO0g!#fYX!x&02R!$\--!0XE'1If1QH`!#>q%@i!#b%%H`!&`Y$H!&n4$H`!/gN0!s+2!'2P:|fhfRp+01\fNfQp+01G!+DG/!#M\~!#M\qi3?2n!|?$3?f0O1i3@1sn200113@0102111371112!%Z>$!#jC$!0bt,F?!$P7-f{fzQF0!&>}$!s<$WQ12f0!&2p$2!&&W'5Q87f{fzf1QF!+Ch+!1Pd$!sZ&O!s7'3SJheSJiQJh!#Ne/\O2SJj!sV+QQJjO3SJkeSJlQJk!s|,]!s|-\!s7'3SJmeSJnQJm!#Nk+!&,q$SJo!sV+^QJoO3SJpeSJqQJp!%C'2OO2SJr!#;r%HpO2SJs!#N_-JrO1SJt!s1$sO1SJuO3SJv!#N_BJrQJ!%<_&JtO2QJsQJ!$R?&JuO2O<f?O4SJwQJv!#Nb2@QF!v:$!+St-Jy!#NS+AO2SJzO2!s[3!-'w0JzO2SJ!3#yAJy!sh0dO2SJ!,9bmJxQJ|!#Mue@!tn%!#H_'@O2!%|Q%Fj!#LY;zQJz!w8'z!w8$uO4SJ}QJ!3#J0~!#Jv5!#S''!%z;$J~O2SK0O2SK1O2SK2O2SK!3#Y2!sn7Fl!#Le0K!3#YKK3!tj<!sV,FnO1SK5O2SK6O2SK7O2SK!3#Ye~f~QFZQK2QK!3#YlK1QK!3#YlK0QK!3#YlJ~QK5!#TdW!%>+'!$L+8xO4SK9QK4!#MJ2!%}Z$K:Q14!%>A$!~+&Fp!#MJ3u!#MJ1K!3#_9K:Q3xQFr!#MJIFO1QFrQFs!#MJ$u!#MJ'u!#MJEu!tg'!#MJ'u!#MJ'tO4SK<QK;!#MM/G!#MM,JQ!#MM$K=!#MM>!#X_%JV!#MM1@O4SK>QK=Q3~fw!#MP-wO!}U$?Q3~Q>zO1SK!%@v,>z!sD%A!#MO%J!#MO1!07y$KB!#MR2H!tZ$!#MR%E!#MR+KCO1SKD!t/,KC!sh%!59F&FwO2SK!/4_,F!&kD&:Q!%}d/000SK!59F0J!0//4KH!$@K5JdO!$@K2K!4:x&?CO2SK!59B,>!%9~+F!'ep2K!0660>!$HK4K!2~e0!03#/!sF$!/5G&`O2SK!/5G,a!tD+G!1Fz2K!/5@0c!tC5!/5@0!02]/!sF$!59w%!%A#$K!59x+QG1!tE,!,{[2KS!uc0@!3'84KT!w36@E!w35!2Kg%foO2SKV!uk,!2CY+G!-$|2KW!uk0r!tK5X!tK5fr!tJ5Y!#Oz5G7O2SK!$Q$,G8!tX,!,GQ2K!4@]0J!-&V4K\!z37!1Li4K]!#Ot+UO2SK^!#Ow/!09h+G!'i]2K_!#Op2!/CF4K!$Q-5!sP$!tV5a!$1VS!%5]@8;!$Dd+Kb!$GV3!,|n3J3!$GV+B!,|c>!,~D+HO3!,|n1Kc!t7&!s/?!t[+!,zp4!,{36!,zf:!$FCC;8f;!$Dv,;!$FC+;!$FC=!$E=&;!$Ej%;O2!sc$!$FJBBP!t<8J8!%8]?BQ!s\0!%8]R!s=9!$F=gHc!$F=U!$@?'!$F=F!-b}a!4D2$!-b}+!%i_$!$E]e!-`]$!,wH+r!$ERK!%%{P!#YFQJ9!%IN-!#ZcZ!x3A>Q3?Q!-#{'QBW!ujE!%<P[!tX@J:Q3?!-$u+QBX!$CL[;CQBYO7SK!0E~~!0E~BJ<!s@<=QKd!$F~_!2DT<BO6!vU-!18D-!$Ez~!s+$=i3A5__x1!&06$A!sG$!+V$<!$ExX!+VC$1_!$Ex%!+%=1!$Ex+5f<!%>%'9Q?!&lO&9f4!'>Z$Hf5Q!0/e$J!#RS%!#`i-1!'7a+=!,vQ$!%?3+=Q1If:!%?30!s:'!%?3&!$G-&=O!5]v%8QBdfEO2QBb!sY,!%?72IQ18fJQ18Q@8!3g5$!uT'Q18Q>P!&8Y'2!t%$!+X&S!s+G!$H%_3A!s>$!$H/JX!%?j-B=!,/Q%fyQClO!%?j5Xp!%7P$!$GN/W!$GN/xfy!%?j,x!%?j%HfnQH!$+H$fe!#s#+!0]B1Q!t/+!$G^+]O1fefmfn!#FW%mO2fxfy!#D$$Op+01Y!$Gd'Nf]fofpf!&WY$p!&Oj&TO!'ox$!$>}~!$>}wQ9hf2f1Q!#d<$!#cn$!#cJ$!#b|$!#aF$!#]:$!#V5$!#SO$!#RM/K?QK@Q!#Q~/KBQKDQKEQKFQKGQKHQKIQKJQKKQKLQKMQKNQKOQKPQKQQKRQKSQKTQKUQKVQKWQKXQ!#Jk1KZQK[QK\QK]QK^QK_QK`QKa!#3:/!#q,kJf!#<vD!#o2,!sl;g!+ea$!'yk`!4r7+1If0Q:~!#4x2!/5D$@VQ!0Km$IQ:~f4!sK2!~^Gf0fyfe!{W'N!{G$!'yi/!$<z~!$<zy!s+$!1F73gfl!&:P:HaQCk!&:>$MfN!&:>'fAO6i3B6HotherpB013Bi3C3Hws!s3$C!4CK'!+L',00!#P@'Zi3D3Hw!#<1$D!+LX'1!sS;E5Hlen'!sU$E!sUEF2Hn!sR$F!sREG1E!sQ$G!4EN>0!+NZ&1!sw7!+NT$!sL-2!sL?!+5~$!0CyR!#ja'!0C_$!'}L'EAO2SKe!071S]!'%H/SK!'$F&!'%K5!,,3$!$,+/!tr'!',G,^O!',G4]O2QE!0<H2^!&}[/^!'%H'K!3LP9K!3LP2`!'%0<SKhO!'1[3eQ3TQ>nQ!3U+%[f!1/O&!/\4~!/\4~Q12Q!/YU,!/X~CQ!/W+D!/V;f!/TpD!/TQ-!#P:9!-ArP!5S:+!5S0'SKi!#R}'!-A~-!#IrW!/U^N@fQ@gQ@hQ@kQ!/T10!t`$2!#E\]!#E25Q!/R[~!/R[k@y!/f%~!/f%~!/f%,!/dZ>!/e/=Y!sSF!s\-!%$YJ!~L~!~L~!~L9!#]5@Q!~O'!~L/=!s%94!7I{8KjO2SKk!%r-%?!${>G!6Tp$!#\}'Kk!&#M1!#3U~!#3U?19Q1Yf5QKjO!6W=$!s8$SQ1I!s;&!#3l~!#3l~!#3la!4a+M!0_&0E@!0^k/EBQ!#B#3KfO3Q!#?;7i3H2!/}K$3Hi3I1!s1%I!0`#%EVO2f5O6i3J3HLPpB013Ji3K2H!s2%K!#EDBi3L2EM!sR$L!4d@D!1e}$i3M2!0xd$3!#J0$4!-Mu%MfL!#V@,!3>_%O1!tq'N3HL!,'[$Ni3O2H!s2%O!tqEP2E!{K$3P!tqCi3Q3RNZ!sS$Qf0O1!$:a>i3R2!sR&!|X%!4g:FQ!4g5+9SQ9TQ9V!y/G!4d|$!#Fu6C!#Fu5!4c`:8OQ!4bz+!s+$!4bu<!sE$e!s+$!4bg%!s+$g!s+$h!s+$i!so-!4bNAi3S2IHpB013!#3v$8f0O!sN%8o").
Qed.


Lemma f128_of_d_mod : forall d, f128_of_d d = f128_of_d (d mod 2^64).
Proof.
  intros d. unfold f128_of_d, lo64. rewrite !wrap64_mod. rewrite Z.mod_mod by lia. reflexivity.
Qed.

Definition d_sign (d : Z) : Z := (d mod 2^64) / 2^63.
Definition d_exp (d : Z) : Z := ((d mod 2^64) / 2^52) mod 2^11.
Definition d_frac (d : Z) : Z := (d mod 2^64) mod 2^52.
Definition dfin (d : Z) : Prop := d_exp d <> 2047.

Lemma d_fields : forall d,
  0 <= d_sign d <= 1 /\ 0 <= d_exp d <= 2047 /\ 0 <= d_frac d < 2^52 /\
  d mod 2^64 = d_sign d * 2^63 + d_exp d * 2^52 + d_frac d.
Proof.
  intros d. unfold d_sign, d_exp, d_frac.
  pose proof (Z.mod_pos_bound d (2^64) ltac:(lia)). set (dm := d mod 2^64) in *. clearbody dm. dlia.
Qed.

Lemma f128_of_d_shape : forall d,
  (d_exp d = 2047 -> f128_of_d d = f128_pack (d_sign d) 32767 (d_frac d * 2^60)) /\
  (d_exp d = 0 -> d_frac d = 0 -> f128_of_d d = f128_pack (d_sign d) 0 0) /\
  (d_exp d <> 2047 -> ~ (d_exp d = 0 /\ d_frac d = 0) ->
     exists E0 K0, f128_of_d d = f128_pack (d_sign d) E0 (K0 * 2^60) /\ 15309 <= E0 <= 17406 /\ 0 <= K0 < 2^52).
Proof.
  intros d. pose proof (d_fields d) as (Hs & He & Hf & Hd).
  rewrite f128_of_d_mod. rewrite Hd.
  set (sd := d_sign d) in *. set (Ed := d_exp d) in *. set (Td := d_frac d) in *. clearbody sd Ed Td.
  split; [|split].
  - intros ->. apply f128_of_d_infnan; lia.
  - intros -> ->. replace (sd * 2 ^ 63 + 0 * 2 ^ 52 + 0) with (sd * 2^63) by lia. apply f128_of_d_zero; lia.
  - intros HE HNZ. destruct (Z.eq_dec Ed 0) as [E0|E0].
    + subst Ed. assert (Tpos : 0 < Td) by lia.
      destruct (Z.log2_spec Td Tpos) as [L1 L2]. rewrite <- Z.add_1_r in L2. set (L := Z.log2 Td) in *.
      assert (HL : 0 <= L <= 51). { split; [apply Z.log2_nonneg|]. enough (L < 52) by lia. apply Z.log2_lt_pow2; lia. }
      exists (15309 + L), (Td * 2^(52 - L) - 2^52).
      replace (sd * 2 ^ 63 + 0 * 2 ^ 52 + Td) with (sd * 2^63 + Td) by lia.
      rewrite (f128_of_d_subnormal sd Td L) by lia.
      assert (E1 : 2^(112 - L) = 2^(52 - L) * 2^60) by (rewrite pow2_mul by lia; f_equal; lia).
      assert (E2 : 2^L * 2^(52 - L) = 2^52) by (rewrite pow2_mul by lia; f_equal; lia).
      assert (E3 : 2^(L+1) * 2^(52 - L) = 2^53) by (rewrite pow2_mul by lia; f_equal; lia).
      pose proof (pow2_pos' (52 - L) ltac:(lia)).
      split; [f_equal; rewrite E1; lia|]. split; [lia|]. nia.
    + exists (Ed + 15360), Td. rewrite f128_of_d_normal by lia. split; [reflexivity|]. lia.
Qed.


Lemma signbitl_pack : forall s E T, packed s E T -> signbitl (f128_pack s E T) = s.
Proof.
  intros s E T PK. destruct PK as [Hs HE HT]. pose proof (T_split T HT) as (A & B & C).
  unfold signbitl. rewrite f128_pack_hi by (constructor; lia). apply hiword_sign; lia.
Qed.

Lemma strip_sign_pack : forall s E T, packed s E T ->
  (if negb (signbitl (f128_pack s E T) =? 0) then Z.lxor (f128_pack s E T) F128_SIGNBIT else f128_pack s E T) = f128_pack 0 E T.
Proof.
  intros s E T PK. rewrite signbitl_pack by exact PK. destruct PK as [Hs HE HT].
  assert (D : s = 0 \/ s = 1) by lia. destruct D as [-> | ->]; cbn [Z.eqb negb].
  - reflexivity.
  - unfold F128_SIGNBIT. change 0x80000000000000000000000000000000 with (2^127).
    unfold f128_pack. rewrite lxor_bit_set; [lia|lia|lia|].
    replace ((1 * 2 ^ 127 + E * 2 ^ 112 + T) / 2 ^ 127) with 1; [reflexivity|].
    apply Z.div_unique with (r := E * 2^112 + T); lia.
Qed.

Lemma fpclassifyl_pack : forall E T, packed 0 E T -> E <= 32766 ->
  fpclassifyl (f128_pack 0 E T) = (if (E =? 0) then (if (T =? 0) then 2 else 3) else 4).
Proof.
  intros E T PK HE. destruct PK as [_ HE' HT]. pose proof (T_split T HT) as (A & B & C).
  unfold fpclassifyl. rewrite f128_pack_hi, f128_pack_lo by (constructor; lia).
  rewrite hiword_expfield by lia. change 0x0000ffffffffffff with MASK48. rewrite hiword_frac by lia.
  destruct (Z.eqb_spec E 0) as [->|NE].
  - rewrite lor_eqb0 by lia.
    destruct (Z.eqb_spec T 0) as [->|NT].
    + change (0 mod 2^64 =? 0) with true. change (0 / 2^64 =? 0) with true. reflexivity.
    + replace ((T mod 2 ^ 64 =? 0) && (T / 2 ^ 64 =? 0)) with false; [reflexivity|].
      symmetry. apply Bool.andb_false_iff. destruct (Z.eq_dec (T mod 2^64) 0); [right|left]; apply Z.eqb_neq; lia.
  - replace (E =? 32767) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
Qed.

Lemma frexpl_pack_zero : frexpl FREXPL_FUEL (f128_pack 0 0 0) 0 = Some (f128_pack 0 0 0, 0).
Proof. reflexivity. Qed.

Lemma frexpl_pack : forall E T, packed 0 E T -> 1 <= E <= 32766 ->
  frexpl FREXPL_FUEL (f128_pack 0 E T) 0 = Some (f128_pack 0 16382 T, E - 16382).
Proof.
  intros E T PK HE. destruct PK as [_ HE' HT]. pose proof (T_split T HT) as (A & B & C).
  change FREXPL_FUEL with 2%nat. cbn [frexpl].
  rewrite f128_pack_hi, f128_pack_lo by (constructor; lia).
  rewrite hiword_expfield by lia.
  replace (E =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  replace (E =? 32767) with false by (symmetry; apply Z.eqb_neq; lia).
  f_equal. f_equal.
  change 9223372036854775808 with (2^63). change 281474976710655 with MASK48. change 4611123068473966592 with (16382 * 2^48). change 0x0000ffffffffffff with MASK48. change 0x3ffe000000000000 with (16382 * 2^48).
  rewrite hiword_frac by lia.
  replace (Z.land (0 * 2 ^ 63 + E * 2 ^ 48 + T / 2 ^ 64) (2 ^ 63)) with 0.
  2:{ symmetry. rewrite Z.land_comm. apply (land_high_low 1 _ 63); lia. }
  rewrite Z.lor_0_l. rewrite lor_low_high by lia. rewrite mk128_val by lia. unfold f128_pack. lia.
Qed.

Record prologue_vals := { pv_ynz : bool; pv_e0 : Z; pv_fr : Z; pv_y2 : Z; pv_y3 : Z; pv_e2 : Z }.

Lemma prologue_nonzero : forall E0 K0, 15309 <= E0 <= 17406 -> 0 <= K0 < 2^52 ->
  let y1 := f128_pack 0 E0 (K0 * 2^60) in
  fpclassifyl y1 = 4 /\
  frexpl FREXPL_FUEL y1 0 = Some (f128_pack 0 16382 (K0 * 2^60), E0 - 16382) /\
  f128_mul (f128_pack 0 16382 (K0 * 2^60)) (f128_of_i32 2) = f128_pack 0 16383 (K0 * 2^60) /\
  f128_le (f128_pack 0 16383 (K0 * 2^60)) F128_ZERO = 1 /\
  f128_mul (f128_pack 0 16383 (K0 * 2^60)) (f128_of_d D_0x1p28) = nrepr 52 (2^52 + K0) 24.
Proof.
  intros E0 K0 HE HK. cbv zeta.
  assert (PK : forall E, 0 <= E <= 32767 -> packed 0 E (K0 * 2^60)) by (intros; constructor; lia).
  split. { rewrite fpclassifyl_pack; [|apply PK; lia|lia]. replace (E0 =? 0) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity. }
  split. { apply frexpl_pack; [apply PK; lia| lia]. }
  split. { rewrite K2_eq. rewrite (f128_mul_exact 0 16382 (K0 * 2^60) 0 16384 0 (2^112 + K0 * 2^60) 0); try lia.
           all: try (apply PK; lia). all: try (constructor; lia).
           change (Z.lxor 0 0) with 0. f_equal; lia. }
  split. { unfold F128_ZERO. apply f128_le_pos_zero; [apply PK; lia| lia| lia]. }
  rewrite K28_eq. rewrite (f128_mul_exact 0 16383 (K0 * 2^60) 0 16411 0 (2^112 + K0 * 2^60) 0); try lia.
  all: try (apply PK; lia). all: try (constructor; lia).
  unfold nrepr. change (Z.lxor 0 0) with 0. change (2^(112-52)) with (2^60). f_equal; lia.
Qed.

Lemma prologue_zero :
  fpclassifyl (f128_pack 0 0 0) = 2 /\
  frexpl FREXPL_FUEL (f128_pack 0 0 0) 0 = Some (f128_pack 0 0 0, 0) /\
  f128_mul (f128_pack 0 0 0) (f128_of_i32 2) = f128_pack 0 0 0 /\
  f128_le (f128_pack 0 0 0) F128_ZERO = 0.
Proof. repeat split; reflexivity. Qed.

Lemma dig_zero : forall fuel big z, (1 <= fuel)%nat -> 0 <= z < zlength big ->
  fmt_fp_dig fuel (big, z, f128_pack 0 0 0) = Some (zupd big z 0, z + 1, f128_pack 0 0 0).
Proof.
  intros fuel big z Hf Hz. destruct fuel as [|k]; [lia|]. rewrite fmt_fp_dig_unfold. cbv zeta.
  rewrite f128_to_u32_small by (try constructor; lia).
  rewrite f128_of_u32_zero. rewrite f128_sub_zero_r by (try constructor; lia).
  rewrite K1E9_eq, mul_1e9_zero. reflexivity.
Qed.


Definition strip_sign (y0 : Z) : Z :=
  if negb (signbitl y0 =? 0) then Z.lxor y0 F128_SIGNBIT else y0.

Definition prologue_ok (d : Z) : Prop :=
  let y1 := strip_sign (f128_of_d d) in
  exists (nz : bool) (fr : Z) (e0 : Z) (N0 : Z),
    1 < fpclassifyl y1 /\
    frexpl FREXPL_FUEL y1 0 = Some (fr, e0) /\
    let y2 := f128_mul fr (f128_of_i32 2) in
    negb (f128_le y2 F128_ZERO =? 0) = nz /\
    (nz = false -> e0 = 0 /\ y2 = f128_pack 0 0 0) /\
    (nz = true -> -1073 <= e0 <= 1024 /\ 2^52 <= N0 < 2^53 /\
                  f128_mul y2 (f128_of_d D_0x1p28) = nrepr 52 N0 24) /\
    (forall (fuel : nat) (r0 : Z) (big0 : list Z), (4 <= fuel)%nat -> 0 <= r0 -> r0 + 4 <= zlength big0 ->
       exists big z,
         fmt_fp_dig fuel (big0, r0, if nz then nrepr 52 N0 24 else f128_pack 0 0 0) = Some (big, z, f128_pack 0 0 0) /\
         length big = length big0 /\
         r0 + 1 <= z <= r0 + 4 /\
         (nz = false -> z = r0 + 1 /\ znth big r0 = 0) /\
         (nz = true -> znth big r0 = N0 / 2^24 /\ 2^28 <= znth big r0 < 2^29) /\
         (forall i, r0 <= i < z -> 0 <= znth big i < 1000000000) /\
         (forall i, ~ (r0 <= i < z) -> znth big i = znth big0 i)).

Theorem prologue_ok_finite : forall d, dfin d -> prologue_ok d.
Proof.
  intros d Hfin. unfold prologue_ok, strip_sign.
  pose proof (d_fields d) as (Hs & He & Hf & Hd).
  destruct (f128_of_d_shape d) as (_ & SHZ & SHN).
  destruct (Z.eq_dec (d_exp d) 0) as [E0|E0]; [destruct (Z.eq_dec (d_frac d) 0) as [F0|F0]|].
  -
    rewrite (SHZ E0 F0). rewrite strip_sign_pack by (constructor; lia).
    destruct prologue_zero as (C1 & C2 & C3 & C4).
    exists false, (f128_pack 0 0 0), 0, 0.
    split; [rewrite C1; lia|]. split; [exact C2|]. cbv zeta. rewrite C3, C4.
    split; [reflexivity|]. split; [intros _; split; reflexivity|]. split; [intros X; discriminate X|].
    intros fuel r0 big0 Hfu Hr0 Hlen. rewrite dig_zero by lia.
    eexists _, _. split; [reflexivity|]. split; [apply zupd_length|]. split; [lia|].
    split; [intros _; split; [reflexivity| apply znth_zupd_eq; lia]|]. split; [intros X; discriminate X|].
    split.
    + intros i Hi. replace i with r0 by lia. rewrite znth_zupd_eq by lia. lia.
    + intros i Hi. apply znth_zupd_neq. lia.
  - destruct (SHN Hfin ltac:(lia)) as [E1 [K0 (EQ & HE1 & HK0)]].
    rewrite EQ. rewrite strip_sign_pack by (constructor; lia).
    destruct (prologue_nonzero E1 K0 HE1 HK0) as (C1 & C2 & C3 & C4 & C5).
    exists true, (f128_pack 0 16382 (K0 * 2^60)), (E1 - 16382), (2^52 + K0).
    split; [rewrite C1; lia|]. split; [exact C2|]. cbv zeta. rewrite C3, C4.
    split; [reflexivity|]. split; [intros X; discriminate X|]. split; [intros _; split; [lia|]; split; [lia| exact C5]|].
    intros fuel r0 big0 Hfu Hr0 Hlen.
    destruct (dig_iter 3 fuel big0 r0 52 (2^52 + K0)) as [big [n (E & Hn & HL & Hw0 & Hws & Hoth)]]; try lia.
    all: try (change (2^(52+1)) with (2^53); lia).
    1: { change (27 - 9 * Z.of_nat 3) with 0. apply Z.mod_1_r. }
    unfold ZERO128 in E. rewrite E. exists big, (r0 + n). split; [reflexivity|]. split; [exact HL|]. split; [lia|].
    split; [intros X; discriminate X|]. split.
    + intros _. split; [exact Hw0|]. rewrite Hw0. dlia.
    + split; [intros i Hi; apply Hws; lia| intros i Hi; apply Hoth; lia].
  - destruct (SHN Hfin ltac:(lia)) as [E1 [K0 (EQ & HE1 & HK0)]].
    rewrite EQ. rewrite strip_sign_pack by (constructor; lia).
    destruct (prologue_nonzero E1 K0 HE1 HK0) as (C1 & C2 & C3 & C4 & C5).
    exists true, (f128_pack 0 16382 (K0 * 2^60)), (E1 - 16382), (2^52 + K0).
    split; [rewrite C1; lia|]. split; [exact C2|]. cbv zeta. rewrite C3, C4.
    split; [reflexivity|]. split; [intros X; discriminate X|]. split; [intros _; split; [lia|]; split; [lia| exact C5]|].
    intros fuel r0 big0 Hfu Hr0 Hlen.
    destruct (dig_iter 3 fuel big0 r0 52 (2^52 + K0)) as [big [n (E & Hn & HL & Hw0 & Hws & Hoth)]]; try lia.
    all: try (change (2^(52+1)) with (2^53); lia).
    1: { change (27 - 9 * Z.of_nat 3) with 0. apply Z.mod_1_r. }
    unfold ZERO128 in E. rewrite E. exists big, (r0 + n). split; [reflexivity|]. split; [exact HL|]. split; [lia|].
    split; [intros X; discriminate X|]. split.
    + intros _. split; [exact Hw0|]. rewrite Hw0. dlia.
    + split; [intros i Hi; apply Hws; lia| intros i Hi; apply Hoth; lia].
Qed.

Lemma fpclassifyl_infnan : forall d, d_exp d = 2047 -> fpclassifyl (strip_sign (f128_of_d d)) <= 1.
Proof.
  intros d HE. pose proof (d_fields d) as (Hs & He & Hf & Hd).
  destruct (f128_of_d_shape d) as (SHI & _ & _). rewrite (SHI HE).
  unfold strip_sign. rewrite strip_sign_pack by (constructor; dlia).
  unfold fpclassifyl.
  assert (PK : packed 0 32767 (d_frac d * 2^60)) by (constructor; dlia).
  pose proof (T_split (d_frac d * 2^60) ltac:(dlia)) as (A & B & C).
  rewrite f128_pack_hi, f128_pack_lo by exact PK.
  rewrite hiword_expfield by lia. change (32767 =? 0) with false. change (32767 =? 32767) with true. cbv iota.
  destruct (negb _); lia.
Qed.

Lemma yn_widened : forall d, dfin d ->
  let y := f128_of_d d in
  (Z.land (Z.shiftr (hi64 y) 48) 0x7fff <> 0 \/ f128_le y F128_ZERO = 0) /\
  (Z.land (Z.shiftr (hi64 (Z.lxor y F128_SIGNBIT)) 48) 0x7fff <> 0 \/ f128_le (Z.lxor y F128_SIGNBIT) F128_ZERO = 0).
Proof.
  intros d Hfin. cbv zeta. pose proof (d_fields d) as (Hs & He & Hf & Hd).
  destruct (f128_of_d_shape d) as (_ & SHZ & SHN).
  assert (XS : forall s E T, packed s E T -> Z.lxor (f128_pack s E T) F128_SIGNBIT = f128_pack (1 - s) E T).
  { intros s E T [A B C]. unfold F128_SIGNBIT, f128_pack. change 0x80000000000000000000000000000000 with (2^127).
    assert (D : s = 0 \/ s = 1) by lia. destruct D as [-> | ->].
    - rewrite lxor_bit_clear; [lia|lia|lia|]. rewrite Z.div_small; [reflexivity| lia].
    - rewrite lxor_bit_set; [lia|lia|lia|]. replace ((1 * 2 ^ 127 + E * 2 ^ 112 + T) / 2 ^ 127) with 1; [reflexivity|].
      apply Z.div_unique with (r := E * 2^112 + T); lia. }
  destruct (Z.eq_dec (d_exp d) 0) as [E0|E0]; [destruct (Z.eq_dec (d_frac d) 0) as [F0|F0]|].
  - rewrite (SHZ E0 F0). rewrite XS by (constructor; lia). split; right; unfold F128_ZERO; apply f128_le_zero_zero; lia.
  - destruct (SHN Hfin ltac:(lia)) as [E1 [K0 (EQ & HE1 & HK0)]]. rewrite EQ. rewrite XS by (constructor; lia).
    pose proof (T_split (K0 * 2^60) ltac:(lia)) as (A & B & C).
    split; left; rewrite f128_pack_hi by (constructor; lia); rewrite hiword_expfield by lia; lia.
  - destruct (SHN Hfin ltac:(lia)) as [E1 [K0 (EQ & HE1 & HK0)]]. rewrite EQ. rewrite XS by (constructor; lia).
    pose proof (T_split (K0 * 2^60) ltac:(lia)) as (A & B & C).
    split; left; rewrite f128_pack_hi by (constructor; lia); rewrite hiword_expfield by lia; lia.
Qed.
