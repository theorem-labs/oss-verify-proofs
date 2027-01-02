(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/jsoncons/fuzz_json_cursor/proofs/lib/CJ/Spec/SoftFloatProps3.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
From Stdlib Require Import ZArith Bool Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFP.Spec Require Import SoftFloat.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFP.Spec Require Import SoftFloatProps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_SoftFloatProps3 () := KReplay.lz_vm "##]8I47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>t!sB<3pow!s}@2!sD=8positive!sKI3!ul82eq!uk>3add!sC=mul!tGG!v8=7div_mo!t1=>pow_pos_nonneg!u884True!u:>:pow!sf&K!sf19Datatypes4list01I4!sj&9micromega:ZM!s1';!t#%Proof!yZ4!sr30K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula07!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr07!sIE1!|c>N02!t]D3Op2!sk/!v881!vw<8B!uE&C!yh@CZ!sT$Checker_soundK!}\;1!wn=bool00K!sFA1!tZA=!tZ0C!z^<4f!yI5!ts%5Fals!}@?3div!sC<6modulo!sF<=mod!~i$b!vD%!x/G5C!tv73not!t5Aneg!t5%!sM+5!s{$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#4'A!zR7!#4':!z~E5Psatz06!sOK2!tl<3nat!sEC1!t5K4!}p>3Pol!}n@Z03!t6K5!sOK7!w<N!u\7!#7[+3!sD@2!#5{E8!w'<6option!slH5!|%I3!#6BD2!sIE!slF5!w$N3!}f88eq_ind_rC:9OSSVerify6!sX$s4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit4GzFP4Spec9SoftFloat5mk128!t&zadd64!#5g<lo!uK{shl!tG>4lan!#BT<6shift!thz6MASK4!w6z3b2z!w4>tb!uJ~LOC!#80;negb!tf=eq!tfp>!tf+Props9f128_pack!tP=sub!#3aE!}U96!}U%!#HN<mod_unique!t2F6!#3XD4!#L78or!#A9C2!w,~9mk128_val!t3~;add64_small!w7=ltb_irref!sJ=7add_0_r!sG<9mod!t6&!uE}=land_ones_mod!t7~<lor_high_low!wf~;!uG$mask48!wB=lor!wB$!tV~shl!y>+!vu~lor_low!vy$!|j~9!uE%!|j~ops:!#;<$_div!#8tx<round_mirror".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac dlia := Z.div_mod_to_equations; lia.
Local Ltac dnia := Z.div_mod_to_equations; nia.


Lemma clz128_mirror_val : forall hi lo L, 0 <= hi < 2^64 -> 0 <= lo < 2^64 -> 0 <= L <= 127 ->
  2^L <= hi * 2^64 + lo < 2^(L+1) -> clz128_mirror hi lo = 127 - L.
Proof.
  intros hi lo L Hhi Hlo HL HV. unfold clz128_mirror.
  destruct (Z.eqb_spec hi 0) as [->|NZ].
  - cbn [b2z]. change (Z.shiftl 1 6) with (1 * 2^6).
    assert (L <= 63). { destruct (Z.le_gt_cases L 63); [lia|]. assert (2^64 <= 2^L) by (apply Z.pow_le_mono_r; lia). lia. }
    rewrite (clz64_mirror_val lo L) by lia. rewrite lor_low_high; lia.
  - cbn [b2z]. change (Z.shiftl 0 6) with 0. rewrite Z.lor_0_r.
    assert (64 <= L). { destruct (Z.le_gt_cases 64 L); [lia|]. assert (2^(L+1) <= 2^64) by (apply Z.pow_le_mono_r; lia). lia. }
    rewrite (clz64_mirror_val hi (L - 64)); [lia|lia|].
    assert (P : 2^L = 2^(L-64) * 2^64) by (rewrite <- pow2_split by lia; f_equal; lia).
    assert (P1 : 2^(L+1) = 2^(L-64+1) * 2^64) by (rewrite <- pow2_split by lia; f_equal; lia).
    rewrite P, P1 in HV. nia.
Qed.

Lemma shl128_mirror_val : forall hi lo s, 0 <= hi < 2^64 -> 0 <= lo < 2^64 -> 1 <= s <= 127 ->
  (hi * 2^64 + lo) * 2^s < 2^128 ->
  let '(nhi, nlo) := shl128_mirror hi lo s in
  0 <= nhi < 2^64 /\ 0 <= nlo < 2^64 /\ nhi * 2^64 + nlo = (hi * 2^64 + lo) * 2^s.
Proof.
  intros hi lo s Hhi Hlo Hs HV. unfold shl128_mirror.
  rewrite zext32_val, (Z.mod_small s) by lia.
  assert (Ps : 0 < 2^s) by (apply Z.pow_pos_nonneg; lia).
  destruct (Z.lt_ge_cases s 64) as [SM|BG].
  - rewrite (sub64_neg s 64) by lia. rewrite is_neg64_val by lia.
    replace (2 ^ 63 <=? s - 64 + 2 ^ 64) with true by (symmetry; apply Z.leb_le; lia). cbv iota.
    rewrite smask64_val by lia.
    replace (2 ^ 63 <=? s - 64 + 2 ^ 64) with true by (symmetry; apply Z.leb_le; lia).
    rewrite land63, (Z.mod_small s 64) by lia.
    rewrite not64_val by lia. rewrite land63.
    replace ((2 ^ 64 - 1 - s) mod 64) with (63 - s) by (apply Z.mod_unique with (q := 2^58 - 1); lia).
    rewrite !shiftr_div by lia. rewrite Z.div_div by lia. change (2^1) with 2.
    assert (P64 : 2^64 = 2^s * 2^(64 - s)) by (rewrite <- pow2_split by lia; f_equal; lia).
    assert (P63 : 2 * 2^(63 - s) = 2^(64 - s)) by (change 2 with (2^1) at 1; rewrite <- pow2_split by lia; f_equal; lia).
    rewrite P63.
    assert (Pt : 0 < 2^(64 - s)) by (apply Z.pow_pos_nonneg; lia).
    pose proof (Z.div_mod lo (2^(64-s)) ltac:(lia)) as DM. pose proof (Z.mod_pos_bound lo (2^(64-s)) ltac:(lia)) as MB.
    set (q := lo / 2^(64-s)) in *. set (r := lo mod 2^(64-s)) in *.
    assert (Hq : 0 <= q < 2^s) by (subst q; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; [lia|]; rewrite Z.mul_comm, <- P64; lia]).
    clearbody q r.
    assert (Hhs : hi * 2^s + q < 2^64) by nia.
    rewrite (shl64_small hi s) by nia.
    rewrite lor_high_low by lia.
    rewrite ones64_eq, Z.land_comm, land_ones_mod by lia.
    rewrite shl64_val by lia. rewrite Z.mod_mod by lia.
    replace ((lo * 2^s) mod 2^64) with (r * 2^s).
    2:{ apply Z.mod_unique with (q := q); [nia|]. rewrite DM. rewrite P64. nia. }
    nia.
  - rewrite (sub64_small s 64) by lia. rewrite is_neg64_val by lia.
    replace (2 ^ 63 <=? s - 64) with false by (symmetry; apply Z.leb_gt; lia). cbv iota.
    rewrite smask64_val by lia.
    replace (2 ^ 63 <=? s - 64) with false by (symmetry; apply Z.leb_gt; lia). rewrite Z.land_0_l.
    rewrite land63. replace (s mod 64) with (s - 64) by (apply Z.mod_unique with (q := 1); lia).
    assert (P : 2^s = 2^(s-64) * 2^64) by (rewrite <- pow2_split by lia; f_equal; lia).
    assert (Pt : 0 < 2^(s - 64)) by (apply Z.pow_pos_nonneg; lia).
    assert (hi = 0) by nia. subst hi.
    assert (lo * 2^(s-64) < 2^64) by nia.
    rewrite (shl64_small lo (s - 64)) by lia. nia.
Qed.


Lemma addsub_sub_exact : forall AHi ALo BHi BLo E D L,
  0 <= AHi < 2^64 -> 0 <= ALo < 2^64 -> 0 <= BHi < 2^64 -> 0 <= BLo < 2^64 ->
  (AHi * 2^64 + ALo) - (BHi * 2^64 + BLo) = 8 * D ->
  0 <= L <= 111 -> 2^L <= D < 2^(L+1) -> 113 <= E < 2^63 ->
  exists SHi SLo, addsub_mirror 1 AHi ALo BHi BLo E = Some (SHi, SLo, E - (112 - L)) /\
    0 <= SHi < 2^64 /\ 0 <= SLo < 2^64 /\ SHi * 2^64 + SLo = 8 * D * 2^(112 - L).
Proof.
  intros AHi ALo BHi BLo E D L HAH HAL HBH HBL HD HL HDL HE.
  assert (D112 : D < 2^112). { eapply Z.lt_le_trans; [apply (proj2 HDL)|]. apply Z.pow_le_mono_r; lia. }
  assert (Dpos : 0 < D). { pose proof (pow2_ge1 L ltac:(lia)). lia. }
  unfold addsub_mirror. change (negb (1 =? 0)) with true. cbv iota.
  rewrite lor_eqb0 by (apply Z.lxor_nonneg; lia). rewrite !lxor_eqb0.
  replace ((ALo =? BLo) && (AHi =? BHi)) with false.
  2:{ symmetry. destruct (Z.eqb_spec ALo BLo); destruct (Z.eqb_spec AHi BHi); cbn; try reflexivity. exfalso. nia. }
  rewrite b2z_val.
  set (borrow := if ALo <? BLo then 1 else 0).
  assert (Hb : (ALo < BLo /\ borrow = 1) \/ (BLo <= ALo /\ borrow = 0)).
  { subst borrow. destruct (Z.ltb_spec ALo BLo); lia. }
  clearbody borrow.
  assert (SH : sub64 (sub64 AHi BHi) borrow = AHi - BHi - borrow /\ 0 <= AHi - BHi - borrow < 2^51).
  { assert (0 <= AHi - BHi - borrow < 2^51) by nia.
    rewrite (sub64_small AHi BHi) by lia. rewrite sub64_small by lia. lia. }
  destruct SH as [SH1 SH2]. rewrite SH1.
  set (SHi := AHi - BHi - borrow) in *.
  assert (SL : sub64 ALo BLo = ALo - BLo + 2^64 * borrow /\ 0 <= ALo - BLo + 2^64 * borrow < 2^64).
  { destruct Hb as [[H1 ->]|[H1 ->]]. - rewrite sub64_neg by lia. lia. - rewrite sub64_small by lia. lia. }
  destruct SL as [SL1 SL2]. rewrite SL1. set (SLo := ALo - BLo + 2^64 * borrow) in *.
  assert (SV : SHi * 2^64 + SLo = 8 * D) by (subst SHi SLo; lia).
  clearbody SHi SLo.
  rewrite shiftr_div by lia. rewrite (Z.div_small SHi (2^51)) by lia. change (0 =? 0) with true. cbv iota.
  assert (P8 : 8 * 2^L = 2^(L+3)) by (change 8 with (2^3); rewrite <- pow2_split by lia; f_equal; lia).
  assert (P8' : 8 * 2^(L+1) = 2^(L+3+1)) by (change 8 with (2^3); rewrite <- pow2_split by lia; f_equal; lia).
  rewrite (clz128_mirror_val SHi SLo (L + 3)); [|lia|lia|lia|nia].
  replace (127 - (L + 3)) with (124 - L) by lia.
  rewrite (sub64_small (124 - L) 12) by lia. replace (124 - L - 12) with (112 - L) by lia.
  assert (PS : 2^(112 - L) * 2^(L + 1) = 2^113) by (rewrite <- pow2_split by lia; f_equal; lia).
  assert (Pp : 0 < 2^(112 - L)) by (apply Z.pow_pos_nonneg; lia).
  pose proof (shl128_mirror_val SHi SLo (112 - L)) as SHL.
  destruct (shl128_mirror SHi SLo (112 - L)) as [nhi nlo].
  destruct SHL as (R1 & R2 & EQ); [lia|lia|lia|nia|].
  rewrite (sub64_small E (112 - L)) by lia.
  exists nhi, nlo. split; [reflexivity|]. split; [lia|]. split; [lia|]. rewrite EQ, SV. reflexivity.
Qed.

Lemma round_mirror_exact : forall SHi SLo e M,
  0 <= SHi < 2^64 -> 0 <= SLo < 2^64 -> SHi * 2^64 + SLo = 8 * M -> 2^112 <= M < 2^113 -> 1 <= e <= 32766 ->
  round_mirror SHi SLo e 0 = f128_pack 0 e (M - 2^112).
Proof.
  ltac2:(KReplay.run1z (kr_t_SoftFloatProps3 ()) [] "#'1kp%1p%2p%3p%4p%5p%6p%7p'2p'3g0000S10Q!s%'g000NS11g000iS12g001ES13f3O!s2$cS14f3g002?S15g002\S16g003:S17g003_S18O1O1S19Q16Q17!s%4!sE&:O1S1;O1!s4%<O1S1=O2S1>O2O2S1?Q1?g004DS1@!tg%4^S1Ag005;S1Bf5Q1>O2f4O2Q1B!t8$;O1S1Cf!sd$DO3Q11Q12Q15Q!tX4g005XS1EQ1E!t]+F!tX'GO1S1HO1S1IO2S1Jf3O2Q14f3!sq-EQ!sM%KO1S1LO2S1M!u+%N!tD'6!t#$f5O2Q12f5!tO'E!s%CFO1S1O!tZ'P!s/%!s$/S1QO2!wS$6=S1R!u~$g006^S1S!tm$!t]$TQ14Q13Q19O2S1U!ta$3!sB$!s?'MO2pB1000!s+%S1V!sK'!sY$Wg007FS1Xg007bS1Y!t&%f1O3pB0000i202HapB0120S1ZQ1WQ1X!si'!t'/!sF$[Q!tl&!xQ$\Q!ta,!s7$]!td'>O2S1^!tg1_!t&'!tR%=!tR,!tL'`!tL1>!tL3a!tL'!x@$b!tL-I!v/,J!v/3c!tF1I!tF5d!tF1J!tF3eg008FS1fg008fS1gO1g009RS1hQ!s3&:2S1iQ10!s3%PS1j!s3+nS1kg00;RS1l!s;'<=S1mg00<\S1nQ1ng00=<S1og00=\S1pQ!sQ&Q1mQ!sG$Q!sB$>@S1q!|T%>kS1r!s1%?NS1s!~V$!xa$tg00@1S1uQ1<O1O3S1vg00@OS1wQ!sN&3O2S1xO4g00A6S1yO7O6S1zg00AV!tI,oO2S1{g00B8f0f2g00Bjg00CDS1|g00CdS1}O2Q1@Q!s6$DDf0f2O2Q1}O3dg00E!#4;$3f1O3O4S1~i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3!t$$0Q1>Q13O3S20g00EOS21!xH&22f0i247__arith!s[$4i256__sat0!s6$5i26!s6%1!s6$6i27!s6%2!s6$7i28!s6%3!s6$8i29!s6%4!s6$9i2:!s6%5!s6$:O!te&f5Q1AQ1B!}m%ElS23!#4z%!~3$FIS24!s7+O3g00FiS25f6!uF$TQ1VQ1ZQ1[Q1\Q1_Q1`Q1aQ1bQ1cQ1dQ1eQ1f!yr$Q!yz&Q!yu&Q!yp&Q!y;9Q!y6$Q1xg00GPS26Q1vO4Q1yO7S27Q1{Q1~!wE%!w9%!w0'^f!vN%!ul%!ub%6!v@%!v6%!v+%!uz,!#5u$3Q24!uI$O2S28!};%28!ul&Q1Rf7!s2$g00H7S29Q20O1S2:!va&8!va+Q23f!s]%S2;O2Q24!s5&O2O3!x]%Q25!s:&Q1^!tN09!s_&<!tN&<!s`&!s^%g00HPS2=!sM&Q14!yh&2S2>!sn$!s7$24f:!sn&?O2Q12Q2?!sL$!sn-I7S2@!sM&Q20!z^&23f;!t%&3!t{'g00I]S2A!s@'!sS,4f!tm%f<!uO,3!s:&!sG&=!s3+!#5E%!#:H$!#;>'!#;3'2BO1S2CO1S2DO1S2EO1S2FO2S2G!#5r+2F!#5r+5Q19!s7$S2H!#5}12I!#5}/2F!#5}32J!#5}/!sh0!sF$K!t~-7Q!ta%LO1S2MO2S2N!ta-!s7$O!td1!s:$P!td3Q!td1M!td5R!td1P!td3S!||I!#Ao+JCS2TQ1gg00JcS2Ug00KOS2V!sD%L8S2W!s1&aS2XQ!s%-g00M@S2Y!wc%ZO1S2[O1S2\O1S2]O2S2^Q!sn'M_S2_!s1%NHS2`!s1&iS2a!xM%2S2bQ!t9$Q2[O2S2cO3S2d!sg%!s?'XQ!t<$2S2eg00OGS2f!so%P0S2g!uI$!#CB7!s%~!s%d<!#Ac4!s$eS2h!sC?i!s/'j!vl%k!w#'YO2S2lO3S2mO3S2nO3O3g00PYS2oO2Q!y?$Q2U!w\1\O2S2p!s:'c!sC1ZO2S2qQ2mO3O3O3Q!sn$!#8;%!s7$!#?;+QES2r!s[$!#>$%QcS2sQ10f2O2S2tf3Q!s5%3O2S2uO4f!#8u'O4Q!#?i+RAS2v!#8|7!s=;7g00ReS2wQ1n!si$SGS2x!#9g8!#9~CSkS2yg00TRS2z!uE$BO2S2{!#:6'|!skA2{Q!#:f-O7O8Q!th&Q!uNQ1z!s_+!t@A!tu$1:O2S2}Q1wg00U5S2~!wL%UXS3!#35$v!sP'8O2S31O3Q2{O3!tv'!ttE!vpW!y#$1tQ1uQ1HO1O3S32Q2yQ2}!tF&!uQB}!vk$!sl/K!sl%!u-+7!u-,!tob2L!t%%4Q2yQ31!toH31!to32E!|$$!tl'S35O8O8O8!#@\:i2;4__x1pB012;i2<4__x2!s4$<i2=4__x3!s4$=Q!#8E&Q1^Q1?!#9k%36Q2!#FU$0f3!#@1'!}&$37f4!#?y,!#P6'2P!#Pm+2H!#>s+!s+212;!s+$<!s+$=f0f;fIf<f@fAfEO6!#B`,!#BH%i2>!#ET$!sB%>i2?!s6%!#Bt$?i2@!s6%!#B~$@i2A!s6%!sf%Ai2B7!#F|$!#Ce$Bi2C!s7&!vQ%Ci2D!s7&!v\%Di2E!s7&!#G8$Ei2F1r!s1$Fi2G1q!s1$Gi2H2H!sH%Hi2I2H!se%Ii2J2H!t&%Ji2K2H!tG%Ki2L1H!s1$L!vR+Q23!#DO%S3!#Dk%38!v^&Q2;!zm$<!wd$Rf<Q1CO2Q29!#J4&C!#J4$39O1S3!#E$&=!wu'CQ23f=!sZ$S3!#E$%!s5%!#E$0!s:%!#?p&!sT$<!#E3/>!s<&=!tn&!sk'!si'=!sH&!si$!tb$2S3!#E-'CQ24f?!si&!#E-%3!#E-0Q2@!sH&Q39!#E%+@!s[&@!#E+,Q2A!s>&!sQ-4fA!sQ&AfA!#E&-!s='B!sM&B!s6&C!s6$GQ2IQ2JQ2KQ2NQ2QQ2RQ!#AbQ!s%0!#Ai&V;S3D!#;8&!#@<'f!s+$!#?w$!tS$EQ2qO3S3F!sH'eQ2lO3S3GO3O3Q!si,!#Ah%Q!#<>+_!s+$`!s+$aQ1;O1O2S3HQ2cO3!sD'b!t,&I!#<S&UQ3GQ2o!xm$!#<],!#Mt'!#<V,!s+'sQ10f7O2S3Jf4!#<F+S3Kf2!sD&5O2S3LO4f!sg'!sL&!#=/'6O2S3MO4!#<}+!#:PR!#<L@Q26!#U&&!vu$N!#<B&3O!#7k`x!#7X/S3P!#7[F!tM+!#=9^k!t|U3NQ1wQ1x!tL'6S3Q!#>#O!#Mh%2S3RQ1wQ2~!s|$0!t&&!sK&;O2S3SO3Q31!#=zM!#<{B!t=21vQ2{O3!tB'FO2S3T!t=+!t;a!t5-!t,&7!un+UQ1vO3Q3RO3Q1w!ur-}!tK5!xxC!wR08!#=B@!#=:$!#=2$!#=&$i2M4__x4!s4$Mi2N4__x5!s4$Ni2O4__x6!s4$Oi2P4__x7!s4$PQ!#4E7!#7t,f!u_$VQ14f1!#7k039Q!#\C'3W!#9A%4!#9A'f8O2S3Xf!#91,S3Y!#[M3f6O2f7O2!#[h&!s?%f4!#UE$5O!#iW$Cf6!sI,f4!#8+,!#>pF!s+$M!s+$N!s+$O!s+$Pf0f<fBfCfLfNfOf;f@fAfFfIO;!w,$!#?:/!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$Ei2Q2r!#=\$Qi2R2q!s2%R!s+$!#=i$I!s+$J!s+$K!s+$L!#X>/C!#Xk%Q1R!#<`&!#=I'>!#=I/!#<;$O2Q3=!#=?0!#<T%!#=4-!#<?$4Q3?!#=&3!#<?&!#<w0!#<B&Z!#<w%Z!#<w3!#<L23B!#<m1A!sG3CfB!#<c-!#<S&[!us&C!s6&\!y#$RfE!s6&]!uw,F!uw0F!sG&^!#@B$!s5'_!z:/`Q25!s@+aQ!#@@1G!s?&b!v<&b!v<0S3cQ2=!sK+d!vB3H!s?&e!vB&e!vB0S3fQ2@!sK+g!#@A/I!s<&h!vR-S3iQ2A!sA+j!#@G/J!s<&kfJ!sV,lQ23!s@+m!sP&K!s6&n!ve$!#^T1OO1O1S3oO1S3pO2S3q!#\Y+!s7%r!#\Y/!s:%s!#\Y13t!#\Y/3p!#\Y33u!#\Y/!sh0!sF$v!#B5t!s%%!#Ve$!#AK+!#B,$k!#[L,!s%+]O1S3wO1S3xO1S3yO1S3zO2S3{O3S3|!#A{0!#\O&3yO2S3}O3S3~!sH:xO2S40O3S41!sH03HQ2pO3S42!#X>,!tn$3E!#CY$43O!s$+!u:,43!s/&3{!s/'}!tC-!sy$4!s[-l!#Y\,!#D|-!#]u62j!#Zm%45!s/'6O1O2!t^$!sk9!sP$2S47!vr7XQ3zO1S48O1S49O1S4:!s~$2!st,!#Ek0!st%!sq&4:O2S4;!tH9=O2S4<Q3}!sE24<Q40!s:23E!wS'wO2S4=O3!s?-^O3S4>O!w2/!#Fm&!#]>'!wC+!xT+41Q2e!#H@1!uA1!#^P%4?!uD'8O2S4@!up3bQ3{!s:+!t,,>!sL'p!ty-eO3S4A!tw/!xH'4A!u{17!yX&B!vY1kQ!vm5!{s'49O2S4C!sE+4@!tc'{!vk3!w;/!{2'!vt%!zE+!vt$D!vt/!vx0!#`F6!#Jc/!#JJ$!#Jn,!tl$Ef6!#Jn+!#J\,!sO/!w,$Ff5!#K?,4Gf3!s^/!#JqY!#J9hU!#J9&4H!#D?AU!#J9j!#IKK}!#I;<7!#9'&!#pP$4I!{D%JO3S4KQ3U!#`LN!ttb!t_$4IO2S4L!u#631O3S4M!#Ki,:!tz%N!#KDj4!#MM0S4O!#c7w!yF%RO!#a3GR!#fi1S4P!#Lc`{!#Mx5!#O+$R!#Mmu}!#M]$4L!#M]2{!t;L!w&]4L!w&H4L!w&2!znJ!u^%1!uK'U!#ez/3oO!zn$Q!#5a$w!x_,!#Oh&!#OpT!#Oh$!#O`$!#OX$!#OP$i2S4__x8!s4$Si2T4__x9!s4$TQ1!#A|<!#Or-2!#f+$2!#GB/Q!#Oc'!#O<'Cf:O2f3!#KR,!sJ+7!sJ,3O2f:!#g>-!sG$:!#Lb%!tB'6!tB%!$%e$O2!sL,!#PO&;O2S4R!#PR5!$$I$f:!#PR';!sI%!t$'!s_$SQ14!$#V%S4T!t-'Q1Af8!sj%3sO2S4U!so$!#Q&>!#QBa!s+$S!s+$Tf0f>fDfMfVfXfYfLf=fEfBfCfJfKfOfPfSfTO!#Q0$4!#Q<BU!#he%!sO%Ui2V!s7&!$-+$Vi2W!s7&!#jK$Wi2X!s7&!#jL$Xi2Y!s7&!#jM$Yi2Z!s7&!#Rz$Zi2[!s7%2!#RC$[i2\2r!zf%\i2]2q!s2%]i2^2H!sl%^i2_2H!t1%_i2`2H!tN%`i2a2H!tk%ai2b2H!u0%b!s+$Q!s+$!#SKH1AQ3;Q1BQ3=!x3$O2f1!#SS$!#RF&!#PZ&@!#PZ+3@O2Q3Z!#SL0!#R>&!#SL-A!#P6%A!{r12=!#RK'!#P0,3C!#O~%C!#SB3!#RY$!#Ox/!#R\%4V!#SL1C!sQ34fD!sQ&WfD!#SV-!s='X!sM&!#SF%4Y!~/$]Q3`Q3aQ3cQ3dQ3fQ3gQ3iQ3jQ3lQ!#PK$!#PA$3qQ3tQ3uQ!#Nb~!#~I/4=!#Ev3^!#IF5p!s:,c!#Eb22q!#H44!#Gc$ZQ4B!#Eg3!$#s3!sZ'4=O3S4[!s=04?!t^/!#N{+!#kx&!#k_-!t:7!#FwM4Ef9!#Fm74Gf3Q!#j<_!#D@_4NO3Q3S!#Cx~!#Cx0!#h'-4MQ4J!#gmk!sy%N!uR&4JQ!#<v,T!#@sf3S!#DY1\!#EP`L!#Bt6UO3S4]Q!#ifv3R!#Bw$2}!#Bw14L!#iVW!#Lm'!#@hp!#@`$!#@XE!#hs/3X!#>q$!#@/2!#i8$D!#@$4Q1Af9Q1Bf:!#9E&7!#h`'9!#|E$4^!s6&!$BB+f5O2f9!#@&3!#}W$f8!#@&'!sI-f6f7!#?QK!#?EXDf>f=fMfWfYfZfNfE!#?C%LfQfTO!#iW$!#?AA!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$!#=zT23!#=c%f!$8p$VgS4!#7g$4f?!$Vq0!#Qq%`O2S4aO!$Co$@!$3a$WES4bg00XaS4cg00Z=S4dQ4dg00ZZS4ef?!$A_$4f!$$8$4gg00\6S4hg00\TS4ifAQ4`O2g00]4S4jO!$KU$^QS4kg00_kS4lQ4cQ4hQ4dQ4if@!sU$S4mQ4efA!#e2$4nO2S4og00`HS4!s8$qQ1|!tq%aeS4rg00bCS4sf!#`P$:O1S4tO2O1Q4kQ4rQ4l!s@%4IO1S4uO2O1O1!tC$o!$YJ&O2S4vn010!s#$20000O2S4wQ4q!sU$2Q4w!u2$b`S4xQ13f?g00dES4yf>Q1JO2O3S4zO3i2c1z!}&$cS4{Q!w<%13Q!s2+23f@Q!w00Q4b!u{$dQ4gQ4hf0Q!vH%!u4$!v>%!ug&!uC$s!su$!uV$S4|!uY+!s<$!uR&S4}Q!uE7~!uE-~O2Q4zO!#3V$c!tk,?!tk@!$+9$!sH$!ts4hQ4df0Q!wv$50Q!wq$51!u0'|Q4}Q4hQ50!w:,!tp452Q51!tp&52!tp84Q1Bf@Q3sO2!#Kd$53!t{<3B!tt$S54!tw4Q3@f!t@$5!tw&6!tw45!tw?7Q56!tw'7!tw11R!#rz&58!#Gs+A!#Gs,BO2Q3A!#q;,59Q25!$02&5:!#Gy0!$2-%3C!#Gy/S5;Q2=!#s%&5<!#H#0\!#H#%\!#q#05=Q2@!#Go&5>!#GZ+4X!#pu-5?Q2A!#GT&5@!sM-YfE!sL,AQ23!#Gj&5BQ10Q3!{U%RQ1BfG!wj,Q!$Sk&Q1BfH!#PI$5C!#8Z'Q23Q5C!#R#&24!s3,!#K4,!s;'!$Sv1Q1BfI!sx&D!y#&E!vO%5E!sl&!sj'=Q!sI&Q!$Sr0Q1BfJ!sj&F!sj&G!v_%5G!#K`2Q!sI&!$Sy-Q1BfK!sg&H!tt&!#Ki-Q!s<'!$T$,Q1BfL!sZ&I!sD%5I!#Ks,Q!s<'!sT+M!vo-!w+$fM!#Lh%!yz'N!#xK/N!w`&J!#xK$!s5'K!#O'0!s=%!#xE2O!sS&!$fZ%5L!z:0Q2=!sH&!#x?2P!s^&M!v]&M!#O?3!sH%!#O?/Q!s9%!#O<0Q!sN34fR!s9$fR!#O9-!s:%!sG&S!s3+!#Naip-0!s%%Q1!s%=!#ou140!#MI0!#ob'i!#q}$^O3Q2lO!#ni0!#nR&4C!#O;2!#p+33H!#r?42k!#n&%!sk%!#p7-!st1!$:5$qO!#nB8!uA41!t41!#u6&!uA6!#rl+{!tm&!#q=4l!sI'}Q41O!#ocQ!#Op%Lf4Q4EO4!#Ow'3J!#Ow9!sE&M!sE/f3!#P<&F!s\1!#PC~!#PC34KQ!#k>O!s=;!$M1C!#p\H!$R&~!$R&2!#MW'4QO3S5N!#Nx5!$TD%CO2O3!#pRh!#tQC3Pg00dbS5O!sE7f;O6!#U#~!#U#5!#so2EQ!#sb$!$>-p!zK%J!t<'1!w[&P!#R4%S!#S>I!#rH[!w5:<O6!#V>C!$ma/5Q!#oo~!$Wq'S5R!u%;=O6!#UIJ5P!#UI;!#UOvi2d4__p!$V}$di2e4__p!$V}$ei2f4__p!t$%f!#;2G!$?w67O2!$?,$!#=+%!$WX,Q1Bf5!#@s%SQ1AQ4R!$WY/!#pS-4O2S5Tf=!#pN4!#p&,<!$@K$!#W$4;Q5SO2f9!#V'';!#p>&fAQ!#o#$1Q4SfCO!ti'4U!#nxY!#V_[!s+$d!s+$e!s+$ff0Q14fa!#CZ%!u}$UO2Q1!$9Z&fEfLf>f=fUfafbfDfKfCfIfJfPfQfSfTfXf]O!#Vq$!#o/%!s+$!#VwAi2g!#nV%!yw%gi2h!s7&!z&%hi2i!s7&!$YK$ii2j!s7&!t6%ji2k!s7&!#nR$ki2l2r!se%li2m2q!s2%mi2n3H!$Z\%ni2o3H!$Zz%oi2p3H!$[@%pi2q3H!$[^%qi2r2H!#pS$!$[2$!#Xtx1BQ3Z!#G{$5!#Xv$eFS5U!sA'A!zw&V!s7$!yJ%!#Pn'dQ4ef@Q2M!#F7$2Q4hQ3[!#P}%WO2S5X!#Q$3B!#Q$$Y!#Q$%Z!#Q$3Y!#Q$>[Q5Z!#Q$&[O2Q!#W,$@Q4yf?!#W$&5\!#S511AQ5V!#qt$!u;2!tn1f!#T^&]!tc2f!#T]?^Q5]!tb'^O2Q!tN5Bf?Q2PO2S5_!ve8f!%+/$Q5W!#TQ1!~Q%3C!wf%3BO2S5`!ts&a!vX4`!#Zg,5b!tw5cQ5aO2O1S5dO2Q5c!tz7!tp7f0!th%!s]>24Q3B!uZ$!uW61Bf@!uv&ef0!so@f5!sf65eQ24f0!si$!sd:g00ebf5Q2P!uz'Q4y!s6$O2S5f!#Lym!tn$!%+71!$8n$!w=$g!#GiB35!#;i&g00fF!#=>pg00fjS5hQ!#@Y$34O3S5i!#@Q&!#=%@iQ26Q34!#G,'S5j!#>$:3O6S5kO7!#=>Gd!vS'!$k]&0!#8'$0!$g}%S5lg00gM!#T%+4yf1!x$&m!#T%%m!xk&S5nf2!$I[/!#9w$!|Q$1Q14Q2PQ4yf!zJ%S5o!#T1%o!#T1%fBfCO!#7-$!$T0_!s+$!#9^%!#{Qo!yp2!yf-!#pRE!#G^/4!$be&!~r,pO3Q5i!#qU+!x'@!}?+f!#nV%!|k-O2Q4y!}H+O3!wP%f0fBO1!v{qO6!~l&5fQ24!~0&O3Q!#:@$4yf6!xX&qQ!#4#7A!sE&r!z5$!#6Z5\!#6Z%[O2S5s!#6Z%t!#6Z3s!#8P:S5uO2S5vQ5!#h\$5wO2Q5v!#::'AQ4yf@!#::'x!#::5eQ5qO2S5y!u92f0Q!st,!s`424Q5`!#`7%z!us31AQ5rQ4yf7!|G+{!ut+f0Q!u'%|f0!#:W&|!t10S5}!#8^&`Q!s2+1A!t@$3O2S5~!t@3!t-'f0Q5s!s|%!#8:$!s{,60!s{,!s2&|g00gg!w4$!sr3f0!th%s!sk&i2s1b!sp$s!t^-y!t^%61!t^/!tR&Q!w471BQ61!#bI%`O2S6!#:P+f0!sX/!~4`!$X^'PO1S63O2!$XN+!s4%!$XK,6!u7$4!$XK0!$XH/63!$XH2!$XE/!sb0!sC$!$0-?!$-S13IQ3G!$-o:q!#]V&Z!#`='o!#]>LM!$q\-f2!s2-1!#]a+!$MWO!#TzE2}Q5N!#TlQ!$&9K4]!$-^-!#^4I!$Ee-~!s83!#==&65Q!#=N%U!s7$O3Q1xO3S66!$&F%!sZ$5!$ln%3!ta,!#\$/x!%+v0P!wj&!t9,2!s6$!t8%4L!s6&!#T5,!#T#^Q!z&5!#K&%Af3Q1Bf2!$%S&5O!%HB/37!$kI-!#RG&!#s3%f2!#E-$4yf3!#D1&!~R%!$%^$!sL&4!t&$f5!sF%!#so'!|+%!sm%1J!sC$4yf6!s2&!#RY3!#R/Cf0fDfNQ23!#l2&24!#kl%fEfOfBfHO8!#;Hp!s+$!#Q}%!v?&6!#Fy$eQ4bQ61Q5!$#D$hG!s3%Q1R!$>8'!#o{&!#sn'CQ4VO2Q3\!#og0C!#og44W!#4V$4W!#o]3D!#o]44Y!#BH$4Y!#oS3E!#o'13^!#oL1F!sG3bfG!sF,3!$j8%!s@$!#4~$R!$ie&6!#yR,I!uY,3h!w_%!$iZ%69!#y\,6:Q25!s@+;!#y\0k!ui%3k!ui0S6<Q2=!$ix&6=!#y\0n!uo%3n!#y\06>Q2@!$jD&6?!#rJ/!#sO$S6!%+x-S6AQ2A!sA+B!#rS/!#u:$S6CfM!sV,DQ23!s@+EQ10Q5K!vC$!#rUnQ!#9&-!$bp+q!$f7%U!#o=,q!#pQ+!%'T;t!%@^6!#c5n!%:7%!$^J'6F!#L3:4!#c5/!tQn5p!%'006G!tQ;5!#d`L!#e]$66!s{+H!#7TOd!s+$!xB1!#NO'1O2S6I!$T/$!{q%!%dR%1!%fE&!#?M$7!#@10!#6,3!#`d%f0Q12f[Q1Q!|\$fQQ2HO2fQf[fRfU!%;Z/!$8O~!$8O_R!$,^&6J!#3h+B!#3h,[O2Q3C!#3^-KQ25!$,`&6L!#3^0\!#3^%\!#3^1MQ2=!$,`&6N!#6O0W!#6O%W!#3^1OQ2@!$,m&6P!#3,+5!${_-S6QQ2A!$,n&6R!#6[,_fF!sL,SQ3^!s<$b!y$$R!#5o'T!um,J!um-mO2Q3k!um/UQ25!#5q'V!um1n!um&n!um2WQ2=!#5q'X!$%u2!#5Y&!#9H%6!#9H0S6ZQ2@!sK+[!uP,6E!uw0\Q2A!#5u']!vF-KfN!sL,^Q5J!s<$LQ!#69y!s%2!#6H2_Q10Q4?!$sb-!$P#13H!$P#/4!$r~%!$#X0!$#>'4=!$sF&!#7C+m!#Ia&|!$#c+!sA&!$&@'!tM-!$S-&4>Q2pO!$%X4!#JF5!$&_&!$&s,!$Su+!$&_'qQ43O3S6_O!$Qn8S6`!$%,B!#Jm-!$%2'7!$%2@7!$%2/!sQ-S6a!$qh{3P!#8D:9!#|8$S6b!#|;~!#|;14K!#{{0S6c!tL~!wE$!$U863UO3!$'~0S6d!#}We3UQ!#}I3S6e!#}L~!#}L6:O6Q5QO7S6f!t#[R!vtD!$qE16g!zIC!#}vF!#Pl$P!$UI$6h!#gYG6h!$/`3!#}Zu!#@I7!s%1!#9k$3Vf8!#8t+iQ3Y!#|++6!#:b'f4!$Ry$!#8Q+j!#Q,'f4Q1Bf3!$T1,S6kQ4^Q11f=Q1!%nV'6lO2S6m!#}M+9O2Q!s;%n!#;E+!#QN$7!#QN$8O2S6o!#;V$6o!$B2/!s+J!#|ZN!#Bh-Q13fP!#Bh$!%=?$f>fDfPf\f]fEf=!$lj%NfOfSfXO@S6!%wa$!#C#~!#C#cS6qO4O6Q4c!#a8&g00ilS6r!s6%!$@I~!#_#3!%R/'44!#;U0!%kt~!%ktL46O1!s$x2!#OY%n!#=d-!$A32=!#P75p!#P75!#b#9!%T+&!%TM&4O2S6s!#={-u!#>S-!#Pb[!#P5<6!#P5]2|!s|;7!s|G!#btN!%$]d6G!#siC2y!#sZ&QO2!#<T't!tA\!v;:8!$:ZB!%%f$!%iUM6!$CJA66!#:h;!#:dW!#:R&B!$8b=1Q6I!#Sd$1Q5T!%#q$@!$8d/>f3!$7P&!#TG13O2Q12f3!wO%2Q11f:!%$W%MO!#Tv,3!#dt+!#v8$Q5qO!#dm&u!#:+%u!#:+J!#9x<!$7632Q1Jf!$RV$fB!#e}%4fC!#U`$BfLfCfMfDfEfFfGfHO<!vr$!#y'l3O6Q4lQ5`!#dJ&kSQ5`O1O6Q5~g00l7!s5'4c!#u&&Q6r!s1%Q6JQ6KQ6LQ6MQ6NQ6OQ6PQ6QQ6RQ!#S716TQ6UQ6VQ6WQ6XQ6ZQ6[Q6\Q6]Q!#Ph~!#Ph8!#MS,!#LFD!#KCD!#J?D!#I0D!#HPf!#GqD!#G$m6h!#q+%v!#G$Hv!#G$~!#G$M!#Fm$6jQ!#F-$6mQ!#E`16!$/$$S6w!~T&w!#EZ~!#EZ,Q!#D~~!#D~jO3!$,>'!$#h%y!$+Z+5`!$+<%1}Q13Q!$;`56xQ5`!$&$%6x!$9O%eQ5zg00lX!$',$Q6q!#4E$hQ5`Q4yQ1>!$,%+O2g00m;S6y!sS$=!$2ql!&>q`!#>0,=!#>0'!&>q<]!&>q/!#7okd!$/I&g00ndf@Q5qQ2M!vB~!vBZ2M!vBE2O!vBsS6z!$@,~!$9;0!#E%S5k!#B|,3P!$>0HS6{!$>3/!#A,&0O2f1O2Q3V!#4@3dS6|!#n7$MQ1QO2fM!#y:$!$=?~!$=?y!w&:!$D#+Q5j!vfCQ10Q5lQ5n!vG/f0fCfDO2!v4qO6O6Q24!$<7%f0!#r?%LQ3Bf1O6Q54g010LQ3B!#BO$dQ5_!#Ta%123Q5_!s=%fg012Tf?Q2MQ!{8mQ6{Q!y/'L!y/%L!#of$!y/~!y/\!{[&!#j{8!$mN'h!#T&$eO!$mN$!#jd1!}le5kQ!#O:/!#A8@5!#A80!$IHPf1Q12f0!#L5'4Q1B!$I2%Q1!&[30!$Hv,!~o,L!x>yO5!zg%3@Q5V!zg$4;Q3AQ3@Q3p!#J=M1R!%qL&6}!#vN+H!#vN+23!$-H%O2Q3e!#bs-~Q25!$-d&7!$`r/Q69!#CI%9!#vU071Q2=!#wg&7!%I[1kO!$,|$k!#vK073Q2@!#we&74!$,|/!#wG$!#vR-75Q2A!#w_&76!#vy,YfL!sL,7Q6!s<%CQ!#Lhl!#==l3p!#==D3r!#==&S78!yOM!s+$!$$9~!$$94!#QcM}Q6~Q70Q71Q72Q73Q74Q75Q76Q!wyy!#?5\!#;H9!#vsGk!$r2/!#?YJ!tz&!#m`'!$9x+!#?S6!$hA$!$&c$fDfI!#4//!y@~!y@`58Q59Q5:Q5;Q5<Q5=Q5>Q5?Q5@Q5AQ!%3B-68Q6:Q6;Q6<Q6=Q6>Q6?Q6AQ6BQ6DQ!$8zuQ!#R,1!#k$:2cQ!#~{$!#h;8!s/+!%R[-!$%c%!#hQ0!s}+e!$$f,!$K]I6s!%qz-!s20!$#a1L!sC02Q2u!%%[~!%%[%!%QJ1!%RmO!#|XF!%gU&4N!%QJV!%PuD!%m5-!~D<!#hxC6Q4Q!#Z43!#Z-XQ!z[2!#yK'2!#yK+!$;0%!#;J&!#yH+1!$vQ$3!$Kw-!s3$1Q5TQ14!&8[%!#f1$!s8'!#yv$!#Y~Xf0f=fDfOf[fEfJfMfNfWO!#AJ$!#Yy~!#Yyd!#Je$!$_Z$!%<R'!#Jm,4ef@Q3pO2g015c!s2$!#4,k7!&o3/!s+$!#WX_if?!%N2%17HS79!s5$!#A@~!#A@X4`!#ZsE!$O3$`O2!#W_s7:!vL%mQ79f@Q4`Q!s8&3?f2O6Q4hf?Q4yQ4a!#^h-Q6y!vm%!sS&!|e$g018nf@f?f>Q13O4!$dk%>Q4yf=!$dk%O3ei2t2F!#=B$ti2u2F!u\%ui2v2F!un%v!s+$F!s+$Gi2w2H!&X,$wi2x2M!uI%xi2y2DM!s2$yi2z2H!#rI$zi2{2H!#3=${i2|2H!%+o$|i2}3HSL!s3$}i2~3HSH!s3$~i301!sW$30i311!sn$31i323SLo!s3$2i333SHi!s3$3o").
Qed.

Theorem f128_sub_exact : forall E T Tz L,
  packed 0 E T -> 0 <= Tz < T -> 113 <= E <= 32766 ->
  0 <= L <= 111 -> 2^L <= T - Tz < 2^(L+1) ->
  f128_sub (f128_pack 0 E T) (f128_pack 0 E Tz) = f128_pack 0 (E - (112 - L)) ((T - Tz) * 2^(112 - L) - 2^112).
Proof.
  intros E T Tz L PK HTz HE HL HD. destruct PK as [_ HE' HT].
  pose proof (T_split T HT) as (Htha & Htla & ETa). pose proof (T_split Tz ltac:(lia)) as (Hthz & Htlz & ETz).
  unfold f128_sub.
  rewrite !f128_pack_hi, !f128_pack_lo by (constructor; lia).
  rewrite sign64_eq. rewrite lxor_bit_clear; [|lia|lia|rewrite Z.div_small by lia; reflexivity].
  rewrite mk128_val by lia.
  replace ((0 * 2 ^ 63 + E * 2 ^ 48 + Tz / 2 ^ 64 + 2 ^ 63) * 2 ^ 64 + Tz mod 2 ^ 64) with (f128_pack 1 E Tz).
  2:{ unfold f128_pack. lia. }
  unfold f128_add.
  rewrite !f128_pack_hi, !f128_pack_lo by (constructor; lia).
  rewrite !hiword_abs by lia.
  replace (E * 2 ^ 48 + T / 2 ^ 64 =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  change SPEC_K with (2^63 + 2^48).
  rewrite !add64_small by lia.
  replace (E * 2 ^ 48 + T / 2 ^ 64 + (2 ^ 63 + 2 ^ 48) <? 2 ^ 63 + 2 ^ 48) with false by (symmetry; apply Z.ltb_ge; lia).
  replace (E * 2 ^ 48 + Tz / 2 ^ 64 + (2 ^ 63 + 2 ^ 48) =? 2 ^ 63 + 2 ^ 48) with false by (symmetry; apply Z.eqb_neq; lia).
  replace (2 ^ 63 + 2 ^ 48 <? E * 2 ^ 48 + Tz / 2 ^ 64 + (2 ^ 63 + 2 ^ 48)) with true by (symmetry; apply Z.ltb_lt; lia).
  cbn [negb orb].
  unfold add_main.
  set (tha := T / 2^64) in *. set (tla := T mod 2^64) in *.
  set (thz := Tz / 2^64) in *. set (tlz := Tz mod 2^64) in *. clearbody tha tla thz tlz.
  replace (if E * 2 ^ 48 + thz =? E * 2 ^ 48 + tha then tla <? tlz else E * 2 ^ 48 + tha <? E * 2 ^ 48 + thz) with false.
  2:{ symmetry. destruct (Z.eqb_spec (E * 2^48 + thz) (E * 2^48 + tha)). - apply Z.ltb_ge. nia. - apply Z.ltb_ge. nia. }
  cbv iota beta.
  rewrite !hiword_exp by lia.
  replace (E =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv iota beta.
  rewrite !hiword_frac by lia.
  unfold align_mirror. rewrite Z.eqb_refl.
  rewrite Z.shiftr_lxor, !hiword_sign by lia. change (Z.lxor 1 0) with 1.
  rewrite !shiftr_div by lia.
  rewrite (shl64_small tha 3), (shl64_small thz 3) by lia. rewrite impl3_hi_eq.
  assert (Hd1 : 0 <= tla / 2^61 < 2^3) by dlia. assert (Hd2 : 0 <= tlz / 2^61 < 2^3) by dlia.
  rewrite (lor_high_low tha (tla / 2^61) 3) by lia.
  replace (2^51) with (1 * 2^51) by lia.
  rewrite (lor_low_high 1 (tlz / 2^61) 51) by lia.
  replace (Z.lor (thz * 2 ^ 3) (1 * 2 ^ 51 + tlz / 2 ^ 61)) with (1 * 2^51 + (thz * 2^3 + tlz / 2^61)).
  2:{ replace (1 * 2 ^ 51 + tlz / 2 ^ 61) with (Z.lor (tlz / 2^61) (1 * 2^51)) by (apply lor_low_high; lia).
      rewrite Z.lor_assoc. rewrite (lor_high_low thz (tlz / 2^61) 3) by lia. symmetry. apply lor_low_high; lia. }
  rewrite (lor_low_high 1 (tha * 2^3 + tla / 2^61) 51) by lia.
  rewrite !shl64_val by lia.
  change ((0 * 2^63) mod 2^64) with 0.
  destruct (addsub_sub_exact (1 * 2 ^ 51 + (tha * 2 ^ 3 + tla / 2 ^ 61)) ((tla * 2 ^ 3) mod 2 ^ 64)
              (1 * 2 ^ 51 + (thz * 2 ^ 3 + tlz / 2 ^ 61)) ((tlz * 2 ^ 3) mod 2 ^ 64) E (T - Tz) L)
    as [SHi [SLo (EQ & R1 & R2 & SV)]]; try lia.
  { dlia. } { dlia. } { dnia. }
  rewrite EQ.
  rewrite !lt_s64_val by lia.
  replace (2 ^ 63 <=? E - (112 - L)) with false by (symmetry; apply Z.leb_gt; lia).
  change (2^63 <=? 32767) with false. change (2^63 <=? 0) with false. cbv iota.
  replace (E - (112 - L) <? 32767) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (0 <? E - (112 - L)) with true by (symmetry; apply Z.ltb_lt; lia). cbn [negb].
  apply round_mirror_exact; try lia.
  - assert (PS : 2^(112 - L) * 2^(L + 1) = 2^113) by (rewrite <- pow2_split by lia; f_equal; lia).
    assert (PS' : 2^(112 - L) * 2^L = 2^112) by (rewrite <- pow2_split by lia; f_equal; lia).
    assert (Pp : 0 < 2^(112 - L)) by (apply Z.pow_pos_nonneg; lia). nia.
Qed.

Theorem f128_sub_same : forall E T, packed 0 E T -> 1 <= E <= 32766 ->
  f128_sub (f128_pack 0 E T) (f128_pack 0 E T) = f128_pack 0 0 0.
Proof.
  intros E T PK HE. destruct PK as [_ HE' HT].
  pose proof (T_split T HT) as (Htha & Htla & ETa).
  unfold f128_sub.
  rewrite !f128_pack_hi, !f128_pack_lo by (constructor; lia).
  rewrite sign64_eq. rewrite lxor_bit_clear; [|lia|lia|rewrite Z.div_small by lia; reflexivity].
  rewrite mk128_val by lia.
  replace ((0 * 2 ^ 63 + E * 2 ^ 48 + T / 2 ^ 64 + 2 ^ 63) * 2 ^ 64 + T mod 2 ^ 64) with (f128_pack 1 E T).
  2:{ unfold f128_pack. lia. }
  unfold f128_add.
  rewrite !f128_pack_hi, !f128_pack_lo by (constructor; lia).
  rewrite !hiword_abs by lia.
  replace (E * 2 ^ 48 + T / 2 ^ 64 =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  change SPEC_K with (2^63 + 2^48).
  rewrite !add64_small by lia.
  replace (E * 2 ^ 48 + T / 2 ^ 64 + (2 ^ 63 + 2 ^ 48) <? 2 ^ 63 + 2 ^ 48) with false by (symmetry; apply Z.ltb_ge; lia).
  replace (E * 2 ^ 48 + T / 2 ^ 64 + (2 ^ 63 + 2 ^ 48) =? 2 ^ 63 + 2 ^ 48) with false by (symmetry; apply Z.eqb_neq; lia).
  replace (2 ^ 63 + 2 ^ 48 <? E * 2 ^ 48 + T / 2 ^ 64 + (2 ^ 63 + 2 ^ 48)) with true by (symmetry; apply Z.ltb_lt; lia).
  cbn [negb orb].
  unfold add_main.
  set (tha := T / 2^64) in *. set (tla := T mod 2^64) in *. clearbody tha tla.
  rewrite Z.eqb_refl, Z.ltb_irrefl. cbv iota beta.
  rewrite !hiword_exp by lia.
  replace (E =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv iota beta.
  rewrite !hiword_frac by lia.
  unfold align_mirror. rewrite Z.eqb_refl.
  rewrite Z.shiftr_lxor, !hiword_sign by lia. change (Z.lxor 1 0) with 1.
  rewrite !shiftr_div by lia.
  rewrite (shl64_small tha 3) by lia. rewrite impl3_hi_eq.
  assert (Hd1 : 0 <= tla / 2^61 < 2^3) by dlia.
  rewrite (lor_high_low tha (tla / 2^61) 3) by lia.
  replace (2^51) with (1 * 2^51) by lia.
  rewrite (lor_low_high 1 (tla / 2^61) 51) by lia.
  replace (Z.lor (tha * 2 ^ 3) (1 * 2 ^ 51 + tla / 2 ^ 61)) with (1 * 2^51 + (tha * 2^3 + tla / 2^61)).
  2:{ replace (1 * 2 ^ 51 + tla / 2 ^ 61) with (Z.lor (tla / 2^61) (1 * 2^51)) by (apply lor_low_high; lia).
      rewrite Z.lor_assoc. rewrite (lor_high_low tha (tla / 2^61) 3) by lia. symmetry. apply lor_low_high; lia. }
  rewrite (lor_low_high 1 (tha * 2^3 + tla / 2^61) 51) by lia.
  unfold addsub_mirror. change (negb (1 =? 0)) with true. cbv iota.
  rewrite !Z.lxor_nilpotent. change (Z.lor 0 0 =? 0) with true. reflexivity.
Qed.

Theorem f128_sub_zero_r : forall E T, packed 0 E T -> E <= 32766 ->
  f128_sub (f128_pack 0 E T) (f128_pack 0 0 0) = f128_pack 0 E T.
Proof.
  intros E T PK HE. destruct PK as [_ HE' HT].
  pose proof (T_split T HT) as (Htha & Htla & ETa).
  unfold f128_sub. change (hi64 (f128_pack 0 0 0)) with 0. change (lo64 (f128_pack 0 0 0)) with 0.
  change (mk128 (Z.lxor 0 SIGN64) 0) with (f128_pack 1 0 0).
  unfold f128_add.
  rewrite !f128_pack_hi, !f128_pack_lo by (constructor; lia).
  change (0 / 2^64) with 0. change (0 mod 2^64) with 0.
  rewrite !hiword_abs by lia.
  change (0 * 2^48 + 0) with 0.
  change (add64 0 SPEC_K =? SPEC_K) with true. change (0 =? 0) with true. rewrite Bool.orb_true_r.
  rewrite inf_hi_eq.
  replace (E * 2 ^ 48 + T / 2 ^ 64 =? 32767 * 2 ^ 48) with false by (symmetry; apply Z.eqb_neq; lia).
  replace (E * 2 ^ 48 + T / 2 ^ 64 <? 32767 * 2 ^ 48) with true by (symmetry; apply Z.ltb_lt; lia).
  change (0 =? 32767 * 2^48) with false. change (0 <? 32767 * 2 ^ 48) with true. cbn [negb].
  rewrite lor_eqb0 by (try apply Z.lxor_nonneg; lia). rewrite lxor_eqb0.
  replace (E * 2 ^ 48 + T / 2 ^ 64 =? 32767 * 2 ^ 48) with false by (symmetry; apply Z.eqb_neq; lia).
  rewrite Bool.andb_false_r.
  change (Z.lor 0 (Z.lxor 0 (32767 * 2 ^ 48)) =? 0) with false.
  change (negb (Z.lor 0 0 =? 0)) with false. cbv iota.
  rewrite lor_eqb0 by lia.
  destruct ((T mod 2 ^ 64 =? 0) && (E * 2 ^ 48 + T / 2 ^ 64 =? 0)) eqn:C.
  - apply andb_prop in C. destruct C as [C1 C2]. apply Z.eqb_eq in C1. apply Z.eqb_eq in C2.
    rewrite C1. replace (0 * 2 ^ 63 + E * 2 ^ 48 + T / 2 ^ 64) with 0 by lia. rewrite !Z.land_0_r.
    change (mk128 0 0) with 0. unfold f128_pack. lia.
  - rewrite mk128_val by lia. unfold f128_pack. lia.
Qed.
