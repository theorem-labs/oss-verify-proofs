(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_element/proofs/lib/U/F_f128_mul_top.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 2 of its 94 lines of code are new or changed and 44 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzFP/SF/F_f128_mul_top.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.Lib Require Import SFModelF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.SF Require Import F_sf_helpers F_sf_helpers2 F_f128_mul_core1 F_f128_mul.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_f128_mul_top () := KReplay.lz_vm "##MpI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>t!sB<3pow!s}@2!sD=8positive!sKI3C!ul78eq_ind_r!v282eq!vL49Datatypes4bool00C!sF<negb!sD<3orb!v6=ltbC:9OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only4GzFP4Spec9SoftFloat5add64!tK<6shiftr!tN~shl64!t-}4hi!t,~t5mk128!z2G!{{=3le!xO~8mul_core!tN<4lxor!sD>and!tm}6MASK48!xo~lo!{F>3eq!wB~6ABS_HI!t/~INF_HI!yq>o!}r~8QUIET!uW~at7QNAN_HI!#6w<prod00!tP}=norm_denormalK!tVA!~C>su!#81=ad!|qo2SF>F_f128_mul_top:!s3+wK!#:{:1!tPn3Lib8SFModelF:hi64_mk128!ux<>pow_pos_nonneg!#<p74True!#?}=:pow!sf&!wm=list01I4!sj&9micromega:ZM!s1';!t#%!uy$!#>2>!sr$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A!t8J5!t8E7!#Ff=N!tV>6option02!xW<8B!vY&C!{H@CZ!sT$Checker_soundK!#FZ@1!sxA=!sx0C!{\<4fi!#?5o!#3p0lo!#3p'!#;<|!#6J&".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac flia ::= flia_fast.
Local Ltac unfold_sf_in H ::= unfold_sf_in_recast H.
Local Ltac blia ::= blia_fast.
Local Ltac step ::= step_fast.
Local Ltac zsimp ::= zsimp_fast.

Definition f128_mul_entry := 0x11b54%Z.

Section Model.
  Variables a_lo a_hi b_lo b_hi : Z.
  Let aExp := shr64 (shl64 a_hi 1) 49.
  Let bExp := shr64 (shl64 b_hi 1) 49.
  Let signHi := shl64 (shr64 (Z.lxor b_hi a_hi) 63) 63.
  Let aSigHi := Z.land a_hi MASK48.
  Let bSigHi := Z.land b_hi MASK48.
  Let aAbsHi := Z.land a_hi ABS_HI.
  Let bAbsHi := Z.land b_hi ABS_HI.

  Definition FM_p2b (aSigHi1 aSigLo1 scale1 : Z) : Z :=
    let '(bSigHi1, bSigLo1, scale2) :=
      if shr64 bAbsHi 48 =? 0 then
        let '(nbHi, nbLo, nbClz) := norm_denormal bSigHi b_lo in
        (nbHi, nbLo, scale1 - nbClz + 16)
      else (bSigHi, b_lo, scale1) in
    mul_core signHi aExp bExp aSigHi1 aSigLo1 bSigHi1 bSigLo1 scale2.
  Definition FM_p2 : Z :=
    let '(aSigHi1, aSigLo1, scale1) :=
      if shr64 aAbsHi 48 =? 0 then
        let '(naHi, naLo, naClz) := norm_denormal aSigHi a_lo in
        (naHi, naLo, 16 - naClz)
      else (aSigHi, a_lo, 0) in
    FM_p2b aSigHi1 aSigLo1 scale1.
  Definition FM_inf : Z :=
    if Z.lor (Z.lxor aAbsHi INF_HI) a_lo =? 0 then
      (if negb (Z.lor b_lo bAbsHi =? 0) then mk128 (Z.lor signHi INF_HI) 0 else mk128 QNAN_HI 0)
    else if Z.lor (Z.lxor bAbsHi INF_HI) b_lo =? 0 then
      (if negb (Z.lor a_lo aAbsHi =? 0) then mk128 (Z.lor signHi INF_HI) 0 else mk128 QNAN_HI 0)
    else if Z.lor a_lo aAbsHi =? 0 then mk128 signHi 0
    else if Z.lor b_lo bAbsHi =? 0 then mk128 signHi 0
    else FM_p2.
  Definition FM_b : Z :=
    let bIsNaN := if bAbsHi =? INF_HI then negb (b_lo =? 0) else negb (bAbsHi <? INF_HI) in
    if bIsNaN then mk128 (Z.lor b_hi QUIET_HI) b_lo else FM_inf.
  Definition FM_a : Z :=
    let aIsNaN := if aAbsHi =? INF_HI then negb (a_lo =? 0) else negb (aAbsHi <? INF_HI) in
    if aIsNaN then mk128 (Z.lor a_hi QUIET_HI) a_lo else FM_b.
  Definition f128_mul_w : Z :=
    let aExpM := add64 aExp 0xffffffffffff8001 in
    let bExpM := add64 bExp 0xffffffffffff8001 in
    if negb (orb (aExpM <? 0xffffffffffff8002) (bExpM <=? 0xffffffffffff8001))
    then mul_core signHi aExp bExp aSigHi a_lo bSigHi b_lo 0
    else FM_a.
End Model.

Lemma f128_mul_words : forall a_lo a_hi b_lo b_hi,
  0 <= a_lo < 2^64 -> 0 <= a_hi < 2^64 -> 0 <= b_lo < 2^64 -> 0 <= b_hi < 2^64 ->
  f128_mul (mk128 a_hi a_lo) (mk128 b_hi b_lo) = f128_mul_w a_lo a_hi b_lo b_hi.
Proof. ltac2:(KReplay.run1z (kr_t_F_f128_mul_top ()) [] "##nwp%1p%2p'2g0000S10Q!s%'g000NS11g000iS12g001ES13f3O!s2$cS14f3g002?g002\S15g003:S16g003_S17O1O1S18Q15Q16!s%4!sE$!sI%9!s,%:O1S1;O2S1<O2O2S1=Q!s%'g004DS1>Q10f7!tl%4bS1?!s1%5<S1@!s1&\S1Ag006:S1Bg006WS1Cg0074S1Dg008TS1Eg0094S1Fg00:TS1Gg00<3S1Hf7f8O2O1S1I!u'$7O1O2Q!uO$=SS1J!u4-J!u70K!s,%LO2S1M!sa$J!ui7!s%;J!s%~!s%W!uP+O1S1N!s3,!s$~!s$-S1O!s/'P!wE$!vB'!s=+Q!zA$>8S1RQ1DQ1EQ1FQ1GQ1Hf5f6O2S1SO1S1T!x3/!wb$UQ!sy%PO2S1V!xY%Wg00>US1X!sk$Eg00@8S1YQ1TQ1I!tN&NO1S1ZO2Q1ZO2S1[Q1MQ1Ug00@VS1\Q1Ig00A4S1]O2S1^f0Q1\!sf$!s6$_g00BUS1`Q!te%aQ13O8Q!zp$!s+$@g00D4S1bQ!sr'DQS1cO2S1dg00F2S1eO2S1fQ1AQ1bf0Q13!u2%g!s8$CQ1dQ1e!s9%hn010!s#$20000Q1Hg00GSS1i!t%%H0S1jO2S1kf0O2!tT/Q!tO&TQ!tJ%l!sz$S1m!tE%Q!u/%2O1!tC'l!tC+n!tC4Q1i!sp$!t9$oQ1a!t:,b!sB$Y!u''S1p!tX%3!sI,A!sL'aQ1l!sB&S1qO1!t$'[!sa$!s>&r!u[%IS!s6&s!t\3!tF2!uO't!te&!tG5f0Q1d!t-+uO1Q1rQ!s~;u!tc$[!sS&v!s='qQ1vg00K5S1wQ1w!#6T$O2S1x!#6b&@!s=$x!s=&y!tI$E!v5$!{Y%!#3\%z!tW+{!sW+Q1yg00KUS1|Q1^!v^%!t1&Q1yf1g00M=S1}!sT'}!sB%f1f0O4S1~g00M]S20!t9$9O1S21f2O2O4i201pi214naHii224naLon20011!uk$120121122S22i231xi245naClz!sK&3!sK'0124Q!tP4!t|%4Q13O4!vm-100!u7-0f1!u`-!vH%!v=+\!~H&9f:O2S23O1S24!zq$Q!vI,25!vI/Q1|Q1\Q24!}H%26Q1`Q!s`%7!vX3!u%-~g00N:Q20f6f2O2Q21!v@%54nbHii264nb!v;55126S28i275nb!v697!v6626Q27O4f2!v6C!#4V%!{0$!v#$=f>!}<$29!s7&?f@!s7%:!#4`%!s'&EQ1FQ2:!#5l1!s>'9!#6+22;f5f4f1f0f2O8i287bSigHi1i29!s1$Lo1!us01128129S2<i2:6scale2!ut01!ut$:i2;7a!sq'<!s1$!sq6;12<i2=!sn%1!sn6=!}E01!s4<1!s43i2>6bIsNaNn0112>!sZ'i2?6a!s>,?!sr9g00NWS2=f8f7f6f5O4S2>O3i2@1zpB012@Q!#@6$5!wz$?!{#'0Q1W!x+$!#94%Q1^f8Q1_!#7u$!#8^/Q!#89'8!#89&2?Q!#8%5Q1kf8O!#7l1mQ1gQ!#797o!#8A-!#5e$p!sf%!#5Y8!#6y'2@!#5Y@!sr%t!#7n:f8!#6M,2A!sr@2AQ!#6B'2@!s2$!~h5{!~<4^!u>$22!#44L8!#44X!#3`426f4O2Q28!~HLf4!~G82<!|<7!{~7!{to!{j1!{`?Q2>O3!{I06!uI$!{I/AQ1BQ1C!#Bu'f0!#3]3B!#B^$2CQ1QO2Q!#Bf$!#5-0T!y`%!#BP'2DQ2B!|B$\f0!#7k%E!|L%6!|L6b!sN&cO2S2F!#>+$2GQ2?!#@H%!s:&O1S2H!|56!{b$jO2S2I!|l8!}P$6!}P+J!|{;6!|{3Y!tH'S2K!}-<6!}-/L!#A%'2D!#A%,2M!}AD6!}A<2F!sm+NO1Q!sr=2NQ1H!tG$!sS$O!s='LQ2O!#=6;2F!#<u+!|84E!}\Q!sV$!}\40!}\[:!}\R:!#<}Q29!xC%!#<`0f8!{h4PQ!#<J0!#<46!~i~!~ix4!v1$!~i@7!v#4Q!#NN%!~f$RQ2C!s6$!~n3f0f7!vv/S2RQ2Q!~p$\f7!~m&Sf8Q2E!~m=7!~m&T!|U%!~j,!s7%O1!~g87!~g$!~d42GQ2JQ!#3C62I!~U8!t3%!~R>!}K-U!~R,R!~R/V!~RA2K!~R?T!sm+WO1Q!sr=2W!u<$R!sS&X!s='UQ2X!~R=T!~R>S!~RRS!~R[!tZ%1\f!#J+2!#>k3!sI$!yL$Y!~sRY!~s60!~s?f8f?O!~r5?!#HS22P!~o~!~oK!s47!~oUg00P?S2Z!vO$=!#GK$f4O4S2[O2!#Ki%4f5O2S2\O1g00PYS2]f4f5g00R<Q18Q1;O2S2^Q14Q13Q1!|E$2!s1$;O2!s<'<O2pB1000!s+%S2_!sK'8O2S2`g00RdS2ag00S@!s|%f1!ts$000i2A2Ha!u#$AS2bQ2`Q2a!sf'!t$/!sF$c!#b;$Sdg00TDS2d!u-$U0Q!s0'P!xg$O2g00UnQ10!s<$VLg00W0S2e!s8'W[S2fg00X:S2gQ2gg00XZS2hg00Y:Q!sN&Q2fQ!sD$Q!s?%^S2i!sB:ZBS2j!tj%ZmS2k!z@$!#ew$[Pg00\7!s8$7O2S2lO4g00\ZS2mO7Q!sy9Q!st$Q2lg00]:g00]a!s6$!t#%8!t#$^DQ1:O1O3O4Q2mO7O7S2ng00^bQ2gO1Q2nO8g00_D!t/,h!s_$_ff0f2Q2Z!#^0$`XS2oO2Q1?!s6%a8!{b$2Q2oO3dg00ad!uE%f!t:$i2B4__ffpB212Bi2C8__varmap!s8$Ci2D5__wit!s5$Di2E4__x1!xP$ES2p!sr$1!xP%!#E4$4f0!xY$O2!s?,!}F$4f1!s?&!xt-ES2qf0f8f4O2i2F7__arith!t<$Fi2G6__sat3!s6$Gi2H!s6%4!s6$HS2rQ2^Q2_Q2bQ2cQ2pQ!st$7f3O2!si%!s_%!sU'sO4O6!|:&6f!x-$tO1Q2]f6f7!sq8:f6!sq9u!sU89f5!sU9v!tH%`Q!}S&bCS2wf4f5Q2rQ!tf'`Q!t]%w!t]%uQ!s]'!#kW%cfQ2tQ2\O2Q2[O3e!}&%!s+5i2I4b_hi!wl$Ii2J4b_lo!s4$Ji2K4a!sB'Ki2L4a!sB'Lo").
Qed.



Lemma sgn_eq : forall x y, 0 <= x < 2^64 -> 0 <= y < 2^64 ->
  Z.land (Z.shiftl (Z.shiftr (Z.lxor y x) 63) 63) 18446744073709551615 = Z.land (Z.lxor x y) 9223372036854775808.
Proof.
  intros x y Hx Hy. rewrite (Z.lxor_comm y x).
  apply Z.bits_inj'. intros i Hi.
  rewrite !Z.land_spec.
  change 9223372036854775808 with (2^63). rewrite Z.pow2_bits_eqb by lia.
  change 18446744073709551615 with (Z.ones 64).
  destruct (Z.lt_ge_cases i 63).
  - rewrite Z.shiftl_spec_low by lia. rewrite (proj2 (Z.eqb_neq 63 i)) by lia.
    rewrite andb_false_r. reflexivity.
  - rewrite Z.shiftl_spec_high, Z.shiftr_spec by lia. replace (i - 63 + 63) with i by lia.
    destruct (Z.eq_dec i 63) as [->|].
    + rewrite Z.ones_spec_low by lia. reflexivity.
    + rewrite (proj2 (Z.eqb_neq 63 i)) by lia. rewrite andb_false_r.
      rewrite Z.ones_spec_high by lia. apply andb_false_r.
Qed.

Lemma lxor_b2z_1 : forall b, Z.lxor (Z.b2z b) 1 = Z.b2z (negb b).
Proof. intros [|]; reflexivity. Qed.

Lemma nd_hi_range : forall h l, 0 <= l < 2^64 -> 0 <= nd_hi h l < 2^64.
Proof.
  intros h l Hl. unfold nd_hi, norm_denormal, shl128_mirror.
  destruct (is_neg64 _).
  - apply Z_lor_range. apply SoftFloat.wrap64_range. apply (zr_shiftr (Z.shiftr l 1)); [apply (zr_shiftr l 1); [exact Hl|lia] | apply Z.land_nonneg; right; lia].
  - apply SoftFloat.wrap64_range.
Qed.
Lemma nd_lo_range : forall h l, 0 <= nd_lo h l < 2^64.
Proof.
  intros h l. unfold nd_lo, norm_denormal, shl128_mirror.
  apply (zr_land_r _ _). { unfold sra63, ONES64. destruct (is_neg64 _); lia. } apply SoftFloat.wrap64_range.
Qed.





