(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/jsoncons/fuzz_json_cursor/proofs/lib/CJ/Spec/SoftFloatProps2.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 3 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)
From Stdlib Require Import ZArith Bool Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFP.Spec Require Import SoftFloat.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFP.Spec Require Import SoftFloatProps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_SoftFloatProps2 () := KReplay.lz_vm "##{zI47Corelib7Numbers7BinNums1Z00K!sD+4Init5Logic2eq01I!s@19Datatypes4bool00C:9OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit4GzFP4Spec9SoftFloat8is_neg64!t,y5shl!t&|add!t&|ltu!t&|mul64C56Stdlib6ZArith6BinInt1Z3lor!sC<6shiftrK!yz?2!sD=8positive01!sKG3!sKG2!vDy6zext32C!{|<negb!vc>t!sC>add!sC=sub!xf{k128!vLzINF_HI!y-@1!tIy:mul_finish!wU>ebI!#5P:!#50zmul_core!t,o?!t,+Props27mulc_p4!t2~28!t2$netI!t3n>!t316packed00!wl83and00!xL<2le!xK9or!s\>3pow!sy>t!s_=mul!yIzf128_!t,r!w029!t2$pack!uW<4lxor!tQ~7T_spli!w$>div!#9y<moduloC!x`78eq_ind_r!#7];3or!#6]y4hi!#<D=4land!#6zyMASK4!#8#y4lo!#>j>eq!vlz6ABS_HI!|vzQUIET!t,|7QNAN_HI!#Gx<prod!#9nz=norm_denormalK!tRA1!|U86eq_symK!#J0@2!}Y=ltb_ge!sF<>pow_pos_nonneg!#7c74True!#7e=:pow!sf&!tv=list01I4!sj&9micromega:ZM!s1';!t#%!wF$!#9v3!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A!uvG3!sj<6option02!tWE4!sIE7!#G~=N!t2G3!yB<8B!uC&!sH6!|3-CZ!sT$Checker_sound!~}B1!sxA=!sx0!sR6!|G&4find!#4T;in!#M`<6leb_gt!yHI5!#Gh~8xorbit!#Lpp!t33<!#Hu&_v!#8E>list!yI8!#5i:2!v_D5Psatz06!sOK!{X?3Pol!#Us>1Z!~;8!t68!~A=3nat!sEC1!vBN!sR7!#8G+3!sD@!#5%I!#5sE!#75F6!zA~2=!#QD%_exact!#J`}:pow2!#JcA9mul_assoc!ui~2@!#U<&_restage!ul~;hiword_frac!t5~;shl64_small!|yK5!sOK7!v>~!v>'sign!y,<;!#cH$_lx!#cm=9mod!uw%!t}~9add64_va!t3~s:!v2&exp!t4~<!#VS'_loK!t6}!#[m&1!uB~!uB-hi!#LQ@!#[k=6leb_le!#@f'4Bool!s'$:orb_true!#WL3!#^'%no!s}=7eqb_neq!#::M3!#8dE:!sJ<!#J'$2!sjF!#GWF7!#OQ75False00!#k2<andb!}@~9mk128!}@~!t3$lxor_eqb0!t3~8l!t2'!yq8iff!#5o<!tn$!#SX&!x9D9!vI~9inf_hi_eq!#5p~!#5p%abs".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac dlia := Z.div_mod_to_equations; lia.
Local Ltac dnia := Z.div_mod_to_equations; nia.

Definition mulc_net (aSigHi aSigLo bSigHi bSigLo : Z) : Z * Z * Z * Z :=
  let bLo15 := shl64 bSigLo 15 in
  let bHi15 := Z.lor (shr64 bSigLo 49) (shl64 bSigHi 15) in
  let A1 := Z.lor (shr64 aSigHi 32) 0x10000 in
  let A2 := zext32 aSigHi in
  let A3 := shr64 aSigLo 32 in
  let A4 := zext32 aSigLo in
  let B1 := Z.lor (shr64 (shl64 bSigHi 15) 32) 0x80000000 in
  let B2 := zext32 bHi15 in
  let B3 := shr64 bLo15 32 in
  let B4 := zext32 bLo15 in
  let p13 := mul64 B3 A1 in
  let p23 := mul64 B3 A2 in
  let p24 := mul64 B4 A2 in
  let p33 := mul64 B3 A3 in
  let p43 := mul64 B3 A4 in
  let p44 := mul64 B4 A4 in
  let p11 := mul64 B1 A1 in
  let p14 := mul64 B4 A1 in
  let p21 := mul64 B1 A2 in
  let p22 := mul64 B2 A2 in
  let p41 := mul64 B1 A4 in
  let p31 := mul64 B1 A3 in
  let p34 := mul64 B4 A3 in
  let p42 := mul64 B2 A4 in
  let p12 := mul64 B2 A1 in
  let p32 := mul64 B2 A3 in
  let s2a := add64 p24 p33 in
  let sum1 := add64 p34 p43 in
  let c2a := ltu64 s2a p24 in
  let sum2 := add64 s2a p42 in
  let s3a := add64 p14 p23 in
  let s4a := add64 p31 p13 in
  let c1 := ltu64 sum1 p34 in
  let c2b := ltu64 sum2 s2a in
  let c3a := ltu64 s3a p14 in
  let s3b := add64 s3a p41 in
  let sum5 := add64 p12 p21 in
  let sum1Shr32 := shr64 sum1 32 in
  let sum1Shl32 := shl64 sum1 32 in
  let c4a := ltu64 s4a p31 in
  let sum4 := add64 s4a p22 in
  let sum2Hi := add64 c2a c2b in
  let c3b := ltu64 s3b s3a in
  let sum3 := add64 s3b p32 in
  let c5 := ltu64 sum5 p12 in
  let c1Shl32 := shl64 c1 32 in
  let lo_lo := add64 sum1Shl32 p44 in
  let sum5Shr32 := shr64 sum5 32 in
  let sum5Shl32 := shl64 sum5 32 in
  let c4b := ltu64 sum4 s4a in
  let hh1 := add64 c4a p11 in
  let c3ab := add64 c3a c3b in
  let c3c := ltu64 sum3 s3b in
  let r0c := ltu64 lo_lo sum1Shl32 in
  let sum1Mid := Z.lor sum1Shr32 c1Shl32 in
  let sum3Shr32 := shr64 sum3 32 in
  let sum3Shl32 := shl64 sum3 32 in
  let c5Shl32 := shl64 c5 32 in
  let hh2 := add64 hh1 c4b in
  let m1 := add64 sum4 sum2Hi in
  let sum3Hi := add64 c3ab c3c in
  let r1a := add64 sum2 sum1Mid in
  let sum5MidHi := Z.lor c5Shl32 sum5Shr32 in
  let cm1 := ltu64 m1 sum4 in
  let m2 := add64 m1 sum5Shl32 in
  let cr1a := ltu64 r1a sum2 in
  let sum3HiShl32 := shl64 sum3Hi 32 in
  let r1 := add64 r1a sum3Shl32 in
  let hh3 := add64 hh2 cm1 in
  let cm2 := ltu64 m2 m1 in
  let cr1b := ltu64 r1 r1a in
  let lo_hi := add64 r1 r0c in
  let sum3Mid := Z.lor sum3Shr32 sum3HiShl32 in
  let hh4 := add64 hh3 sum5MidHi in
  let r1Hi := add64 cr1a cr1b in
  let carry := ltu64 lo_hi r1 in
  let hh5 := add64 hh4 cm2 in
  let m3 := add64 m2 sum3Mid in
  let cm3 := ltu64 m3 m2 in
  let m4 := add64 m3 r1Hi in
  let hh6 := add64 hh5 cm3 in
  let cm4 := ltu64 m4 m3 in
  let hi_lo := add64 m4 carry in
  let hh7 := add64 hh6 cm4 in
  let cm5 := ltu64 hi_lo m4 in
  let hi_hi := add64 hh7 cm5 in
  (hi_hi, hi_lo, lo_hi, lo_lo).

Definition mulc_p4 (signHi aExp bExp scale : Z) (w : Z * Z * Z * Z) : Z :=
  let '(hi_hi, hi_lo, lo_hi, lo_lo) := w in
  let expSum := add64 aExp bExp in
  let scaleAdj := scale - 0x3fff in
  let productExponent := expSum + scaleAdj in
  if is_neg64 (shl64 hi_hi 15) then
    let productExponent1 := productExponent + 1 in
    if negb (productExponent1 <? 0x7fff) then mk128 (Z.lor signHi INF_HI) 0
    else mul_finish signHi productExponent1 hi_hi hi_lo lo_hi lo_lo
  else
    let hi_hi1 := Z.lor (shl64 hi_hi 1) (shr64 hi_lo 63) in
    let hi_lo1 := Z.lor (shl64 hi_lo 1) (shr64 lo_hi 63) in
    let lo_hi1 := Z.lor (shl64 lo_hi 1) (shr64 lo_lo 63) in
    let lo_lo1 := shl64 lo_lo 1 in
    if 0x7fff <=? productExponent then mk128 (Z.lor signHi INF_HI) 0
    else mul_finish signHi productExponent hi_hi1 hi_lo1 lo_hi1 lo_lo1.

Lemma mul_core_restage : forall signHi aExp bExp aSigHi aSigLo bSigHi bSigLo scale,
  mul_core signHi aExp bExp aSigHi aSigLo bSigHi bSigLo scale =
  mulc_p4 signHi aExp bExp scale (mulc_net aSigHi aSigLo bSigHi bSigLo).
Proof. ltac2:(KReplay.run1z (kr_t_SoftFloatProps2 ()) [] "##;Gp%1p'2g0000S10Q!s%7g000N!s-&hS11!s1%1Hg002gS12g004CS13Q!s%7g005_S14!s1%7;S15g008WS16g0094S17Q12f2g009TS18g00:2S19Q!s%$g00:WS1:O1O1O1S1;O1S1<O2S1=Q!sR$;<S1>Q!s%0!sS&!sW%?O1S1@O2Q18Q!sO3!s%b?!t6,!s$/S1A!s?9!s$-2S1BQ17f3Q1@O2S1CO2S1DQ15Q!v+%1Q!u[%E!sF&FQ16Q17f4Q!uB+A!sm%GO2O2S1HQ1DO2!sg$BQ!s;%Q!w:$Q1HQ!w8$;aS1I!sm&1!sh$9!uB-9!vU0O1O2Q1=O2O1S1JQ1If4O1!t7%KQ1H!t+/K!s+$!s2%5Q1IQ1EO1S1L!s[+S1M!s@$FQ1C!si%NQ1M!sg,N!sD$!t3$3!t3'OQ1NO2!s2%PQ1K!t?%6Q12!t9-J!u^$S1Q!ul'!tt-RQ1QO2!vK&7Q1R!s1$!u-/P!ss$!s>'S1SQ1P!sF/S!vI%!{0-5Q1L!tA&T!uH'!tA-U!tU,!u>+V!tw'!up&W!t`&2!sz'4Q1UQ1T!tE&VQ1U!tR+WQ1V!s3%!u0&S1XQ1S!tr/X!wB-O!t~-!tx%!yj$Y!tx,!td+Z!tT,4Q1ZQ1Y!t40[Q1O!t2,[!sN$W!vF+\Q1[!sP']Q1X!t^/]!s/'\!s/'2Q!t<&S1^!tf'!tX-_Q1^!s0%`Q1\!s0%aQ1]!s0%b!{k$O1Q!#3x&=>g00=\g00>9S1cQ1cQ13f6f5O2g00>Vf0!{>'!s%>;O!}Z$d!}J3S1e!te'f!sm$:!z|%g!sz'e!sL%hO2O1g00?3Q16f7g00@O!tN$AlO2S1ig00BJS1jf7Q1gQ1bQ1aQ1`Q1_O6n010!s#$2000!uM,CkQ1hQ1fO2Q1iQ!s`%f!{U'b!tZ,!xM$a!s6$dO1S1kO!{}-a!sN2`Q!sF1`!sF2_!sF+2!s3$!sC'!tt3!s4-101S1l!ub$DHS1mQ10Q1lQ1lO3eQ!s5$g00Dbf7f6f5f4f3f2f1f0O8g00FA!s=&0g00Ge!sD'O4O5O3ei205scalepB0120i216bSigLo!s6$1i22!s6$Hi!s6$2i236a!sF,3i24!s6$!sF&4i254bExp!s4$5i264a!s4'6i276sign!sR&7o").
Qed.

Lemma L_mul : forall b a, 0 <= b < 2^32 -> 0 <= a < 2^32 -> mul64 b a = b * a /\ 0 <= b * a < 2^64.
Proof. intros. assert (0 <= b * a < 2^64) by nia. split; [apply mul64_small; lia| lia]. Qed.
Lemma L_addc : forall x y, 0 <= x < 2^64 -> 0 <= y < 2^64 ->
  add64 x y + 2^64 * ltu64 (add64 x y) x = x + y /\ 0 <= add64 x y < 2^64 /\ 0 <= ltu64 (add64 x y) x <= 1.
Proof.
  intros x y Hx Hy. unfold ltu64. rewrite b2z_val, add64_val.
  destruct (Z.lt_ge_cases (x + y) (2^64)).
  - rewrite Z.mod_small by lia. destruct (Z.ltb_spec (x + y) x); lia.
  - replace ((x + y) mod 2^64) with (x + y - 2^64).
    2:{ apply Z.mod_unique with (q := 1); lia. }
    destruct (Z.ltb_spec (x + y - 2^64) x); lia.
Qed.
Lemma L_shl32 : forall s, 0 <= s < 2^64 -> shl64 s 32 = (s mod 2^32) * 2^32.
Proof.
  intros. rewrite shl64_val by lia.
  rewrite (Z.div_mod s (2^32)) at 1 by lia.
  replace ((2 ^ 32 * (s / 2 ^ 32) + s mod 2 ^ 32) * 2 ^ 32) with ((s mod 2^32) * 2^32 + (s / 2^32) * 2^64) by lia.
  rewrite Z_mod_plus_full. apply Z.mod_small. pose proof (Z.mod_pos_bound s (2^32)). lia.
Qed.

Local Ltac defbody x := eval cbv delta [x] in x.
Local Ltac nobodies := repeat match goal with x := _ |- _ => clearbody x end.
Inductive boxed (P : Prop) : Prop := box : P -> boxed P.
Local Ltac fact_mul p :=
  lazymatch defbody p with mul64 ?b ?a =>
    let H := fresh "M" p in let R := fresh "R" p in
    assert (H : p = b * a /\ 0 <= b * a < 2^64) by (cbv delta [p]; nobodies; apply L_mul; lia);
    assert (R : 0 <= p < 2^64) by (clear -H; lia);
    apply proj1 in H; apply box in H;
    clearbody p
  end.
Local Ltac fact_addc s c :=
  lazymatch defbody s with add64 ?x ?y =>
    let H := fresh "C" s in
    assert (H : s + 2^64 * c = x + y /\ 0 <= s < 2^64 /\ 0 <= c <= 1) by (cbv delta [s c]; nobodies; apply L_addc; lia);
    clearbody s c
  end.
Local Ltac fact_adds s :=
  lazymatch defbody s with add64 ?x ?y =>
    let H := fresh "S" s in
    assert (H : s = x + y) by (cbv delta [s]; nobodies; apply add64_small; lia);
    clearbody s
  end.
Local Ltac fact_shr s :=
  lazymatch defbody s with Z.shiftr ?x ?k =>
    let H := fresh "R" s in
    assert (H : s * 2^k <= x < s * 2^k + 2^k /\ 0 <= s)
      by (cbv delta [s]; nobodies; rewrite shiftr_div by lia;
          pose proof (Z.div_mod x (2^k) ltac:(lia)); pose proof (Z.mod_pos_bound x (2^k) ltac:(lia));
          split; [lia| apply Z.div_pos; lia]);
    clearbody s
  end.
Local Ltac fact_shl32 s q :=
  lazymatch defbody s with shl64 ?x 32 =>
    let H := fresh "L" s in
    assert (H : s = (x - q * 2^32) * 2^32 /\ 0 <= x - q * 2^32 < 2^32)
      by (cbv delta [s]; nobodies; rewrite L_shl32 by lia;
          replace (x mod 2^32) with (x - q * 2^32) by (apply (Z.mod_unique x (2^32) q); lia); lia);
    clearbody s
  end.
Local Ltac fact_shl_small s :=
  lazymatch defbody s with shl64 ?x ?k =>
    let H := fresh "L" s in
    assert (H : s = x * 2^k) by (cbv delta [s]; nobodies; apply shl64_small; lia);
    clearbody s
  end.

Lemma mulc_net_val : forall tha tla thb tlb,
  0 <= tha < 2^48 -> 0 <= tla < 2^64 -> 0 <= thb < 2^48 -> 0 <= tlb < 2^64 ->
  let '(hh, hl, lh, ll) := mulc_net tha tla thb tlb in
  0 <= hh < 2^64 /\ 0 <= hl < 2^64 /\ 0 <= lh < 2^64 /\ 0 <= ll < 2^64 /\
  hh * 2^192 + hl * 2^128 + lh * 2^64 + ll = (2^112 + tha * 2^64 + tla) * ((2^112 + thb * 2^64 + tlb) * 2^15).
Proof.
  intros aSigHi aSigLo bSigHi bSigLo Htha Htla Hthb Htlb.
  unfold mulc_net. cbv zeta.
  set (bLo15 := shl64 bSigLo 15).
  set (bHi15 := Z.lor (shr64 bSigLo 49) (shl64 bSigHi 15)).
  set (A1 := Z.lor (shr64 aSigHi 32) 0x10000).
  set (A2 := zext32 aSigHi).
  set (A3 := shr64 aSigLo 32).
  set (A4 := zext32 aSigLo).
  set (B1 := Z.lor (shr64 (shl64 bSigHi 15) 32) 0x80000000).
  set (B2 := zext32 bHi15).
  set (B3 := shr64 bLo15 32).
  set (B4 := zext32 bLo15).
  set (p13 := mul64 B3 A1).
  set (p23 := mul64 B3 A2).
  set (p24 := mul64 B4 A2).
  set (p33 := mul64 B3 A3).
  set (p43 := mul64 B3 A4).
  set (p44 := mul64 B4 A4).
  set (p11 := mul64 B1 A1).
  set (p14 := mul64 B4 A1).
  set (p21 := mul64 B1 A2).
  set (p22 := mul64 B2 A2).
  set (p41 := mul64 B1 A4).
  set (p31 := mul64 B1 A3).
  set (p34 := mul64 B4 A3).
  set (p42 := mul64 B2 A4).
  set (p12 := mul64 B2 A1).
  set (p32 := mul64 B2 A3).
  set (s2a := add64 p24 p33).
  set (sum1 := add64 p34 p43).
  set (c2a := ltu64 s2a p24).
  set (sum2 := add64 s2a p42).
  set (s3a := add64 p14 p23).
  set (s4a := add64 p31 p13).
  set (c1 := ltu64 sum1 p34).
  set (c2b := ltu64 sum2 s2a).
  set (c3a := ltu64 s3a p14).
  set (s3b := add64 s3a p41).
  set (sum5 := add64 p12 p21).
  set (sum1Shr32 := shr64 sum1 32).
  set (sum1Shl32 := shl64 sum1 32).
  set (c4a := ltu64 s4a p31).
  set (sum4 := add64 s4a p22).
  set (sum2Hi := add64 c2a c2b).
  set (c3b := ltu64 s3b s3a).
  set (sum3 := add64 s3b p32).
  set (c5 := ltu64 sum5 p12).
  set (c1Shl32 := shl64 c1 32).
  set (lo_lo := add64 sum1Shl32 p44).
  set (sum5Shr32 := shr64 sum5 32).
  set (sum5Shl32 := shl64 sum5 32).
  set (c4b := ltu64 sum4 s4a).
  set (hh1 := add64 c4a p11).
  set (c3ab := add64 c3a c3b).
  set (c3c := ltu64 sum3 s3b).
  set (r0c := ltu64 lo_lo sum1Shl32).
  set (sum1Mid := Z.lor sum1Shr32 c1Shl32).
  set (sum3Shr32 := shr64 sum3 32).
  set (sum3Shl32 := shl64 sum3 32).
  set (c5Shl32 := shl64 c5 32).
  set (hh2 := add64 hh1 c4b).
  set (m1 := add64 sum4 sum2Hi).
  set (sum3Hi := add64 c3ab c3c).
  set (r1a := add64 sum2 sum1Mid).
  set (sum5MidHi := Z.lor c5Shl32 sum5Shr32).
  set (cm1 := ltu64 m1 sum4).
  set (m2 := add64 m1 sum5Shl32).
  set (cr1a := ltu64 r1a sum2).
  set (sum3HiShl32 := shl64 sum3Hi 32).
  set (r1 := add64 r1a sum3Shl32).
  set (hh3 := add64 hh2 cm1).
  set (cm2 := ltu64 m2 m1).
  set (cr1b := ltu64 r1 r1a).
  set (lo_hi := add64 r1 r0c).
  set (sum3Mid := Z.lor sum3Shr32 sum3HiShl32).
  set (hh4 := add64 hh3 sum5MidHi).
  set (r1Hi := add64 cr1a cr1b).
  set (carry := ltu64 lo_hi r1).
  set (hh5 := add64 hh4 cm2).
  set (m3 := add64 m2 sum3Mid).
  set (cm3 := ltu64 m3 m2).
  set (m4 := add64 m3 r1Hi).
  set (hh6 := add64 hh5 cm3).
  set (cm4 := ltu64 m4 m3).
  set (hi_lo := add64 m4 carry).
  set (hh7 := add64 hh6 cm4).
  set (cm5 := ltu64 hi_lo m4).
  set (hi_hi := add64 hh7 cm5).
  cbv beta iota.
  pose proof (Z.div_mod aSigHi (2^32) ltac:(lia)) as DMa1. pose proof (Z.mod_pos_bound aSigHi (2^32) ltac:(lia)) as MBa1.
  pose proof (Z.div_mod aSigLo (2^32) ltac:(lia)) as DMa2. pose proof (Z.mod_pos_bound aSigLo (2^32) ltac:(lia)) as MBa2.
  pose proof (Z.div_mod bSigHi (2^17) ltac:(lia)) as DMb1. pose proof (Z.mod_pos_bound bSigHi (2^17) ltac:(lia)) as MBb1.
  pose proof (Z.div_mod bSigLo (2^49) ltac:(lia)) as DMb2. pose proof (Z.mod_pos_bound bSigLo (2^49) ltac:(lia)) as MBb2.
  assert (HA1 : A1 = aSigHi / 2^32 + 2^16 /\ 0 <= aSigHi / 2^32 < 2^16).
  { assert (0 <= aSigHi / 2^32 < 2^16) by (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
    split; [|lia]. cbv delta [A1]; nobodies. rewrite shiftr_div by lia. change 0x10000 with (1 * 2^16). rewrite lor_low_high; lia. }
  clearbody A1.
  assert (HA2 : A2 = aSigHi mod 2^32) by (cbv delta [A2]; apply zext32_val). clearbody A2.
  assert (HA3 : A3 = aSigLo / 2^32 /\ 0 <= aSigLo / 2^32 < 2^32).
  { split; [cbv delta [A3]; apply shiftr_div; lia|]. split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]. }
  clearbody A3.
  assert (HA4 : A4 = aSigLo mod 2^32) by (cbv delta [A4]; apply zext32_val). clearbody A4.
  assert (HbHi15 : bHi15 = bSigHi * 2^15 + bSigLo / 2^49 /\ 0 <= bSigLo / 2^49 < 2^15).
  { assert (0 <= bSigLo / 2^49 < 2^15) by (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
    split; [|lia]. cbv delta [bHi15]; nobodies. rewrite shiftr_div by lia. rewrite (shl64_small bSigHi 15) by lia.
    rewrite lor_low_high; lia. }
  clearbody bHi15.
  assert (HB1 : B1 = bSigHi / 2^17 + 2^31 /\ 0 <= bSigHi / 2^17 < 2^31).
  { assert (0 <= bSigHi / 2^17 < 2^31) by (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
    split; [|lia]. cbv delta [B1]; nobodies. rewrite (shl64_small bSigHi 15), shiftr_div by lia.
    replace (bSigHi * 2^15 / 2^32) with (bSigHi / 2^17).
    2:{ symmetry. rewrite <- (Z.div_div _ (2^15) (2^17)) by lia. f_equal. rewrite Z.div_mul; lia. }
    change 0x80000000 with (1 * 2^31). rewrite lor_low_high; lia. }
  clearbody B1.
  assert (HB2 : B2 = (bSigHi mod 2^17) * 2^15 + bSigLo / 2^49).
  { cbv delta [B2]; nobodies. rewrite zext32_val. destruct HbHi15 as [-> _]. symmetry. apply Z.mod_unique with (q := bSigHi / 2^17); [lia|]. nia. }
  clearbody B2.
  assert (HbLo15 : bLo15 = (bSigLo mod 2^49) * 2^15).
  { cbv delta [bLo15]; nobodies. rewrite shl64_val by lia. symmetry. apply Z.mod_unique with (q := bSigLo / 2^49); [lia|nia]. }
  clearbody bLo15.
  assert (HB3 : B3 = bLo15 / 2^32 /\ 0 <= bLo15 / 2^32 < 2^32).
  { split; [cbv delta [B3]; apply shiftr_div; lia|]. split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]. }
  clearbody B3.
  assert (HB4 : B4 = bLo15 mod 2^32) by (cbv delta [B4]; apply zext32_val). clearbody B4.
  pose proof (Z.div_mod bLo15 (2^32) ltac:(lia)) as DMb3. pose proof (Z.mod_pos_bound bLo15 (2^32) ltac:(lia)) as MBb3.
  set (qa1 := aSigHi / 2^32) in *; set (ra1 := aSigHi mod 2^32) in *;
  set (qa2 := aSigLo / 2^32) in *; set (ra2 := aSigLo mod 2^32) in *;
  set (qb1 := bSigHi / 2^17) in *; set (rb1 := bSigHi mod 2^17) in *;
  set (qb2 := bSigLo / 2^49) in *; set (rb2 := bSigLo mod 2^49) in *;
  set (qb3 := bLo15 / 2^32) in *; set (rb3 := bLo15 mod 2^32) in *;
  clearbody qa1 ra1 qa2 ra2 qb1 rb1 qb2 rb2 qb3 rb3.
  fact_mul p13. fact_mul p23. fact_mul p24. fact_mul p33. fact_mul p43. fact_mul p44. fact_mul p11. fact_mul p14.
  fact_mul p21. fact_mul p22. fact_mul p41. fact_mul p31. fact_mul p34. fact_mul p42. fact_mul p12. fact_mul p32.
  assert (B11 : p11 < 2^32 * 2^17) by (destruct Mp11 as [E]; rewrite E; clear -HA1 HB1; apply Z.mul_lt_mono_nonneg; lia).
  fact_addc s2a c2a. fact_addc sum1 c1. fact_addc sum2 c2b. fact_addc s3a c3a. fact_addc s4a c4a.
  fact_addc s3b c3b. fact_addc sum5 c5.
  fact_shr sum1Shr32. fact_shl32 sum1Shl32 sum1Shr32.
  fact_addc sum4 c4b. fact_adds sum2Hi. fact_addc sum3 c3c.
  fact_shl_small c1Shl32.
  fact_addc lo_lo r0c.
  fact_shr sum5Shr32. fact_shl32 sum5Shl32 sum5Shr32.
  fact_adds hh1. fact_adds c3ab.
  assert (HsM : sum1Mid = sum1Shr32 + c1 * 2^32).
  { cbv delta [sum1Mid]; nobodies. rewrite Lc1Shl32. rewrite lor_low_high; lia. }
  clearbody sum1Mid.
  fact_shr sum3Shr32. fact_shl32 sum3Shl32 sum3Shr32.
  fact_shl_small c5Shl32.
  fact_adds hh2. fact_addc m1 cm1. fact_adds sum3Hi. fact_addc r1a cr1a.
  assert (Hs5M : sum5MidHi = c5 * 2^32 + sum5Shr32).
  { cbv delta [sum5MidHi]; nobodies. rewrite Lc5Shl32. rewrite lor_high_low; lia. }
  clearbody sum5MidHi.
  fact_addc m2 cm2.
  fact_shl_small sum3HiShl32.
  fact_addc r1 cr1b. fact_adds hh3. fact_addc lo_hi carry.
  assert (Hs3M : sum3Mid = sum3Shr32 + sum3Hi * 2^32).
  { cbv delta [sum3Mid]; nobodies. rewrite Lsum3HiShl32. rewrite lor_low_high; lia. }
  clearbody sum3Mid.
  fact_adds hh4. fact_adds r1Hi. fact_adds hh5. fact_addc m3 cm3. fact_addc m4 cm4. fact_adds hh6.
  fact_addc hi_lo cm5. fact_adds hh7. fact_adds hi_hi.
  assert (NET : hi_hi * 2^192 + hi_lo * 2^128 + lo_hi * 2^64 + lo_lo =
    p44 + 2^32 * (p34 + p43) + 2^64 * (p24 + p33 + p42) + 2^96 * (p14 + p23 + p41 + p32)
    + 2^128 * (p31 + p13 + p22) + 2^160 * (p12 + p21) + 2^192 * p11) by lia.
  assert (R4 : 0 <= hi_hi < 2 ^ 64 /\ 0 <= hi_lo < 2 ^ 64 /\ 0 <= lo_hi < 2 ^ 64 /\ 0 <= lo_lo < 2 ^ 64) by lia.
  destruct R4 as (R1 & R2 & R3 & R4). split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
  rewrite NET.
  destruct Mp13 as [->]. destruct Mp23 as [->]. destruct Mp24 as [->]. destruct Mp33 as [->].
  destruct Mp43 as [->]. destruct Mp44 as [->]. destruct Mp11 as [->]. destruct Mp14 as [->].
  destruct Mp21 as [->]. destruct Mp22 as [->]. destruct Mp41 as [->]. destruct Mp31 as [->].
  destruct Mp34 as [->]. destruct Mp42 as [->]. destruct Mp12 as [->]. destruct Mp32 as [->].
  transitivity ((A1 * 2^96 + A2 * 2^64 + A3 * 2^32 + A4) * (B1 * 2^96 + B2 * 2^64 + B3 * 2^32 + B4)); [ring|].
  replace (A1 * 2^96 + A2 * 2^64 + A3 * 2^32 + A4) with (2 ^ 112 + aSigHi * 2 ^ 64 + aSigLo) by lia.
  replace (B1 * 2^96 + B2 * 2^64 + B3 * 2^32 + B4) with ((2 ^ 112 + bSigHi * 2 ^ 64 + bSigLo) * 2 ^ 15) by lia.
  reflexivity.
Qed.


Lemma mul_round_exact : forall signHi resHi resLo,
  mul_round signHi resHi resLo 0 0 = mk128 (Z.lor resHi signHi) resLo.
Proof. intros. reflexivity. Qed.

Lemma mul_finish_exact : forall signHi pe hh hl, 1 <= pe ->
  mul_finish signHi pe hh hl 0 0 = mul_round signHi (Z.lor (shl64 (wrap64 pe) 48) (Z.land hh MASK48)) hl 0 0.
Proof.
  intros signHi pe hh hl Hpe. unfold mul_finish.
  replace (pe <=? 0) with false by (symmetry; apply Z.leb_gt; lia). reflexivity.
Qed.

Lemma words_of_aligned : forall hh hl lh ll M,
  0 <= hh < 2^64 -> 0 <= hl < 2^64 -> 0 <= lh < 2^64 -> 0 <= ll < 2^64 -> 0 <= M ->
  hh * 2^192 + hl * 2^128 + lh * 2^64 + ll = M * 2^128 ->
  ll = 0 /\ lh = 0 /\ hh * 2^64 + hl = M.
Proof.
  intros hh hl lh ll M Hhh Hhl Hlh Hll HM E.
  assert (ll = 0) by lia. subst ll.
  assert (lh = 0) by lia. subst lh. lia.
Qed.

Lemma shl1_words : forall hh hl lh ll,
  0 <= hh < 2^63 -> 0 <= hl < 2^64 -> 0 <= lh < 2^64 -> 0 <= ll < 2^64 ->
  let hh1 := Z.lor (shl64 hh 1) (Z.shiftr hl 63) in
  let hl1 := Z.lor (shl64 hl 1) (Z.shiftr lh 63) in
  let lh1 := Z.lor (shl64 lh 1) (Z.shiftr ll 63) in
  let ll1 := shl64 ll 1 in
  0 <= hh1 < 2^64 /\ 0 <= hl1 < 2^64 /\ 0 <= lh1 < 2^64 /\ 0 <= ll1 < 2^64 /\
  hh1 * 2^192 + hl1 * 2^128 + lh1 * 2^64 + ll1 = 2 * (hh * 2^192 + hl * 2^128 + lh * 2^64 + ll).
Proof.
  intros hh hl lh ll Hhh Hhl Hlh Hll. cbv zeta.
  assert (SH : forall x y, 0 <= x < 2^64 -> 0 <= y < 2^64 ->
     Z.lor (shl64 x 1) (Z.shiftr y 63) = (2 * x) mod 2^64 + y / 2^63 /\ 0 <= y / 2^63 <= 1 /\ (2 * x) mod 2^64 = 2 * x - 2^64 * (x / 2^63)).
  { intros x y Hx Hy. rewrite shl64_val, shiftr_div by lia. change (2^1) with 2.
    assert (Hq : 0 <= y / 2^63 <= 1) by dlia.
    assert (Hm : (2 * x) mod 2 ^ 64 = 2 * x - 2^64 * (x / 2^63)) by dlia.
    split; [|split; [exact Hq| exact Hm]].
    rewrite Z.mul_comm. rewrite Hm.
    replace (2 * x - 2 ^ 64 * (x / 2 ^ 63)) with ((x - 2^63 * (x / 2^63)) * 2^1) by lia.
    rewrite lor_high_low; try lia; dlia. }
  destruct (SH hh hl) as (E1 & Q1 & M1); [lia|lia|].
  destruct (SH hl lh) as (E2 & Q2 & M2); [lia|lia|].
  destruct (SH lh ll) as (E3 & Q3 & M3); [lia|lia|].
  rewrite E1, E2, E3. rewrite shl64_val by lia. change (2^1) with 2.
  assert (M4 : (ll * 2) mod 2^64 = 2 * ll - 2^64 * (ll / 2^63)) by dlia.
  rewrite M4.
  assert (hh / 2^63 = 0) by (apply Z.div_small; lia).
  pose proof (Z.mod_pos_bound (2 * hl) (2^64) ltac:(lia)). pose proof (Z.mod_pos_bound (2 * lh) (2^64) ltac:(lia)).
  dlia.
Qed.

Lemma mulc_p4_exact : forall s aExp bExp scale hh hl lh ll M k,
  0 <= s <= 1 -> (k = 0 \/ k = 1) -> 2^112 <= M < 2^113 ->
  0 <= hh < 2^64 -> 0 <= hl < 2^64 -> 0 <= lh < 2^64 -> 0 <= ll < 2^64 ->
  hh * 2^192 + hl * 2^128 + lh * 2^64 + ll = M * 2^(127 + k) ->
  0 <= aExp -> 0 <= bExp -> aExp + bExp < 2^63 ->
  1 <= aExp + bExp + scale - 16383 + k <= 32766 ->
  mulc_p4 (s * 2^63) aExp bExp scale (hh, hl, lh, ll) = f128_pack s (aExp + bExp + scale - 16383 + k) (M - 2^112).
Proof.
  intros s aExp bExp scale hh hl lh ll M k Hs Hk HM Hhh Hhl Hlh Hll E HaE HbE Hsum Hpe.
  pose proof (Z.div_mod M (2^64) ltac:(lia)) as DM. pose proof (Z.mod_pos_bound M (2^64) ltac:(lia)) as MB.
  assert (QM : 2^48 <= M / 2^64 < 2^49) by dlia.
  set (q := M / 2^64) in *. set (r := M mod 2^64) in *. clearbody q r.
  unfold mulc_p4. rewrite add64_small by lia. change 0x3fff with 16383. change 0x7fff with 32767.
  assert (FIN : forall pe hh' hl', 1 <= pe <= 32766 -> hh' = q -> hl' = r ->
     mul_finish (s * 2^63) pe hh' hl' 0 0 = f128_pack s pe (M - 2^112)).
  { intros pe hh' hl' Hpe' -> ->. rewrite mul_finish_exact, mul_round_exact by lia.
    rewrite wrap64_id by lia. rewrite (shl64_small pe 48) by lia. rewrite land_mask48.
    replace (q mod 2^48) with (q - 2^48) by (apply Z.mod_unique with (q := 1); lia).
    rewrite (lor_high_low pe (q - 2^48) 48) by lia.
    rewrite lor_low_high by lia. rewrite mk128_val by lia. unfold f128_pack. lia. }
  destruct Hk as [-> | ->].
  -
    rewrite Z.add_0_r in *.
    assert (Hhh63 : hh < 2^48) by lia.
    rewrite (shl64_small hh 15) by lia. rewrite is_neg64_val by lia.
    replace (2 ^ 63 <=? hh * 2 ^ 15) with false by (symmetry; apply Z.leb_gt; lia).
    destruct (shl1_words hh hl lh ll) as (R1 & R2 & R3 & R4 & E2); [lia|lia|lia|lia|].
    cbv zeta.
    set (hh1 := Z.lor (shl64 hh 1) (Z.shiftr hl 63)) in *.
    set (hl1 := Z.lor (shl64 hl 1) (Z.shiftr lh 63)) in *.
    set (lh1 := Z.lor (shl64 lh 1) (Z.shiftr ll 63)) in *.
    set (ll1 := shl64 ll 1) in *. clearbody hh1 hl1 lh1 ll1.
    rewrite E in E2. change (2^(127+0)) with (2^127) in E2.
    replace (2 * (M * 2^127)) with (M * 2^128) in E2 by lia.
    destruct (words_of_aligned hh1 hl1 lh1 ll1 M) as (-> & -> & W); try lia.
    replace (32767 <=? aExp + bExp + (scale - 16383)) with false by (symmetry; apply Z.leb_gt; lia).
    replace (aExp + bExp + (scale - 16383)) with (aExp + bExp + scale - 16383) by lia.
    apply FIN; lia.
  -
    change (2^(127+1)) with (2^128) in E.
    destruct (words_of_aligned hh hl lh ll M) as (-> & -> & W); try lia.
    assert (hh = q) by lia.
    rewrite (shl64_small hh 15) by lia. rewrite is_neg64_val by lia.
    replace (2 ^ 63 <=? hh * 2 ^ 15) with true by (symmetry; apply Z.leb_le; lia).
    replace (aExp + bExp + (scale - 16383) + 1 <? 32767) with true by (symmetry; apply Z.ltb_lt; lia). cbn [negb].
    replace (aExp + bExp + (scale - 16383) + 1) with (aExp + bExp + scale - 16383 + 1) by lia.
    apply FIN; lia.
Qed.


Lemma xorbit01 : forall sa sb, 0 <= sa <= 1 -> 0 <= sb <= 1 -> 0 <= Z.lxor sb sa <= 1.
Proof.
  intros sa sb Ha Hb.
  assert (Da : sa = 0 \/ sa = 1) by lia. assert (Db : sb = 0 \/ sb = 1) by lia.
  destruct Da as [-> | ->]; destruct Db as [-> | ->]; cbn; lia.
Qed.

Theorem f128_mul_exact : forall sa Ea Ta sb Eb Tb M k,
  packed sa Ea Ta -> packed sb Eb Tb -> 1 <= Ea <= 32766 -> 1 <= Eb <= 32766 ->
  (k = 0 \/ k = 1) -> 2^112 <= M < 2^113 ->
  (2^112 + Ta) * (2^112 + Tb) = M * 2^(112 + k) ->
  1 <= Ea + Eb - 16383 + k <= 32766 ->
  f128_mul (f128_pack sa Ea Ta) (f128_pack sb Eb Tb) = f128_pack (Z.lxor sb sa) (Ea + Eb - 16383 + k) (M - 2^112).
Proof.
  ltac2:(KReplay.run1z (kr_t_SoftFloatProps2 ()) [] "#'p|p%1p%2p%3p%4p%5p%6p%7p'2p'3g0000S10Q!s%7g00IJS11f7f6f5O3Q11f5f4f3O3g00JnS12g00KIS13g009TS14g00:WS15O1f8O2Q13f8Q!s<$;<S16g00:2S17Q!s%H5O1O1S18O1S19!s2%:O1S1;O1!s$/S1<!s,%=O2O2Q12Q13Q14!sf$f6!tS%6Q!sD%g00KeS1>g00DHS1?Q10f4g00AlS1@O3Q!s8&!se'O3O2S1A!sz%g00L?S1B!sC$6!tm+C!s6'!s%+8!tf'DO1S1EO1S1FO2S1Gf6!tP$L\S1Hf6Q1BQ!sd&7Q!sR%IO1S1JO2S1K!uB%?!wL%M8S1Lg00>9S1MQ1Gf;O2Q!s0%8!sO%Lf7!sv'MQ1Ff6O2!s$$3!v-1Q1Mg00>VS1NQ1Mf=f:O2!sB$<O1S1OO2f7O2S1P!vT$Q1P!vU&Q11f?f>f=!t`,US1Qg00O4S1Rf@f?f>O3Q1Rf=f<f;O3O2Q1Rg00PYS1Sf=f@!u#&!tE$?f<O2Q!t=$9O2Q1Nf:Q1GO2O3O3f7!u$'@fBO2S1TQ13fB!wX+!xQ'!s=-7!u5&UO1S1V!sH/HfB!t#%!u8$BfAf@!u8%Q1QQ1RfFfEfD!u-%CfBfA!u-&Q1SfCfF!u%/EfB!u%'?!u%%@!u%,<!u%,EO2S1WQ13fE!u%4!s='V!s8/HfE!tq&g00Q7S1XfI!zt%!{1+@g00RZS1YfI!yJ-6!s%4!zO&ZO1S1[O1S1\!s7%]O1S1^O2S1_O2S1`O2Q1HQ1`!ss:!}0'!sc%aO1S1bO1S1cO2S1d!u2+!tj,S7S1efIQ!t,%f!t,&f!s6$O!{'&fI!vj$L!tE$_O2Q1f!v[$!st2Q1YfJ!so&g!so&gQ!tD5Q1e!sN+h!sN&h!t?1J!t?'g!t?&h!t?%!xo0MfLfK!xo%JfIfH!xo-JfMO!xo-LfIO!xo&!y/$NfG!xo,0!u70L!tg&i!tg&i!u7:M!sN&j!sN&j!u71M!u7'Y!sP&!s'&j!u>'!st1N!st&k!st&k!st1N!st,N!st/k!#3'$!v2-QfPfO!v2%NfMfL!v2-NfQ!v2/P!vA%OO2fJ!v2%K!v29efP!tl&l!tl&l!tl&S1m!to&Q!to,Q!to/e!s5&!tv%XfO!#3:$!yJ1O!t,&n!t,&n!w9:!sN'o!sN&o!vC1O!tR'n!tK&o!zc;!uF'p!so&p!t?/!uI'P!su'p!su&l!zA6VfUfT!w5%SfRfQ!w5-SfVO!w5-UfRO!w5&OO!w5$P!zA;R!tm&q!tm&q!v-:S!sN&r!sN&r!v-1S!wZ,S!wZ/r!zA9T!st&s!st&s!st1T!st,T!st/s!zA4ZfYfXO3S1tQ1RfWfVfU!v5-WfZ!v5/Y!vD%OO2fS!v5%T!zD;V!to&u!to&u!to1W!to,W!to/e!s5&O2O3g00SWS1v!t{$!}Y&f]!#6I,:O1S1wO2S1xO2Q1Lf\!wB+Yf[!tO&yO2S1z!sj$!#<?%0hS1{!s1%=>S1|g00T5S1}g00=\S1~g004CS20g0094S21g002gS22f0!#9^+!#;T&aO1O1S23O2S24!s;'6!s%L7!s%~!s%,U!#CL0!s$sS2!#:c%S26O2S27!#;-&7Q!s@,8O2g00CkS29Q20Q21Q22g00TRS2:Q1Rf[fZfYO3S2;O1S2<!w0-!v{%=Q26O2!s'$O2O1g00DbS2>Q22Q21Q1SQ2<f0O2Q1w!s'&S2?Q24Q2=g00UmS2@f0g00VKS2AO2S2Bg00WhS2CQ1Rf^f]f\O3O1S2DQ2@Q2<Q2AO2Q2CQ!t^%EQ1@O8Q!yM$!s+${g00YCS2FQ!t#&Y`S2GO2S2Hg00@OS2IO2S2JQ1|Q2FQ2DQ1@O2O1S2KQ1|Q1~Q2HQ2I!s9%Ln010!s#$20000g00?3S2Mg008WS2N!t-$[=S2OO2S2PQ2DO2!tY/!t/$!u'%!tP$Q!t#$!tH'E!tH+R!tH'!sG%O1!tE1Q2MQ2N!sm$OO2Q2E!t4+2FQ2N!w&$!u&%S2S!tS&@!tX,!t<%NQ2EQ2Q!sB&S2TO1!s~'?!te&!s>$UQ!uV$\\!s6&V!tZ2!tG3!uJ&!tc%!tD7DQ2H!t++WO1Q2UQ!s|;W!ta$?!sS&X!s='TQ2Xg00^:S2YQ2Y!#NW$O2S2Z!s1%!w1$YQ!s5$O2S2[!tJ$1Q2HQ1c!tf'!sG'Q2[g00^ZS2\Q2B!vM%!sz'Q2[f1g00`>S2]!sU']!sB%f1f0O4S2^Q1N!{k$\O1S2_f2O2O4i201pi214naHii224naLon20011!uW$120121122S2`i231xi245naClz!sK&3!sK'0124Q!tK4!tx&4Q1@O4!vZ-100!u3,10f1!u],!v5&!v&+@Q!~-%_f^f]O3S2aO1S2b!zY$!vE9Q2\!s]$b!}&$S2c!},$!s]$d!vS3!u%-^!#:5$f6f2O2Q2_!v>%54nbHii264nb!v955126S2ei275nb!v497!v47cQ2dO4f2!v3C!#4=-!u|$cfbfa!#3_$f!#TT$!#4M&!#5X$f8!#5?3g!s@%Q2f!sA2f5f4f1f0f2O8i287bSigHi1i29!s1$Lo1!ue01128129i2:6scale2!uc01!uc$:i2;7a!sn'<!s1$!sn6;12<i2=!sn%1!sn6=!|v01!s4<1!s43i2>6bIsNaNn0112>!sZ'i2?6a!s>,?!sr9!#@3%[f^O!#@3,]!#@B$OO2fWO2Q1NfX!#@3%S2hO3i2@1zpB012@Q!#?B1ZQ!#?/&Y!#?/,X!#?/$2iO2S2j!sW$!#Av$!#40&1}Q1~!#:s'!su,^!su+]!su-\!su&kO2S2l!xm4m!#;-%8O2S2nQ29Q27!#;<'!yx/f0Q2l!yh/S2oQ2mQ24!|\$l!|\&pQ2D!~5$!#:a4!#9-&l!#9-%q!#8'%rQ!#:C+q!#:C's!xD1!#7|&lQ!#:5$t!#:55JQ2RQ!#:|2!s_$P!#9U8!tP'u!#9U@!#87+v!#9U+o!#9U-w!#8J01!#9H12S!#9@@q!so+xO1Q!st>x!tL$o!sS&y!s='vQ2y!#5y<q!#5^+S2z!#5a3p!#8{%`!#7ZJp!#7Z91!#7ZKf4!#7FCf4!yg&{Q!#7=$e!#6;J{!#6;Sf8!|S,f!|S+e!|S-d!|S&|O2S2}O!#6V3Q2}!|h4~Q2g!#6B-!#6+6!#5z6!#5d6!#5ZA1!#5L@!s44!#5P,!#5F,!sP4Q2hO3!#4i0e!#LV&3!vh%!#4H3!#3J%!#4K3[!vv+Z!vv-Y!#N;%S31!v^332!#HP+S33!~s$34!#;:/31!#4A235Q2mQ32Q2pf0Q2@!sI$AO2S36!#4@8r!}?%f0!zE$O1S37Q!#4%7t!#Id$!#4|331!#4|$38!#3R$39Q!#Fw'!s:&O1S3:!#4|731!#4|$3;!#4N42u!t@%!#4B838!~0'3<!#4B'35!#4B,3=!#4B@1S!tn'S3>!#4M;f0!#4L,3?O1Q!s~=3?Q2MQ35!sS&@!s='<Q3@!~k7!#495!ui$!#48Mf0!#47`!z^,_!z^+^!z^-]!{S&!yY$B!xX&C!#6N,3D!#E153B!z3&E!#4jQ!sW%!#4j41!#D#=!u8+c!u8+b!u8-a!u8&FO2S3GQ!#4k0S3HQ2~!}a&3G!}94I!#4nBS3J!#4q~!#4qE1!#4qU!#B@$!s3$!#4n,!#3c$!#3H,Q1e!#At&3KQ36!#3'$!#3G8Q3K!#3H%!#3E3S3L!#3H$Q3KO2S3M!sg039Q37Q!~~73;!#3y,!~r'!sj$!z9&N!}b5!~u-O!}b@!sv%3>!#3j;3K!~W/P!ss9S3Q!v['PQ!~O,O!~OM!uF%!#?bN3K!~Q8S3R!~TD!}c53Ef4!}WQf4!}V8!{n~!{nyf\Q1!#Jx;f0!#<e%SQ28O2Q!#<m$!|,%f0!|+&!{z$Q1e!#=[%S3T!|,/3LQ!{P5!|9&T!|9'!{]3S3U!{`%Q3TO2S3V!ss'!{Q3Q3T!{R/W!z];X!{U2!s~$!s[&YQ!z|9W!z|3!ypZQ1e!#96'ZO2S3[!#8WO3ZO4S3\!z&5S3]!#8]43Hf8Q!#7VD!zc~!zcx!u]%!zc:]!#Qq+Q29Q3S!#Qn/35f]f0!zg,!z]=3UQ!z$/!yK+!y8j!wu:ef8!wt~!wt~!wt<Q1eQ1Mf\!w]%!#<Q6!x+'f0!w|+20fZ!#k10!x'+Z!x'4S3^!x-~!x-Sb!x-~!x-xS3_!x1IY!x1E!sP&]!sP-!xA&!#93%!#8/$^Q!tBFMf\Q1NQ1_Q1VO2S3`O2S3aQ!yS=!sS&=O2S3b!y^%!t]%ZQ!sc%c!t`%3`!tVRY!sf&d!um=Mf]!sK&eQ3bO2S3f!uk%!t;Jg00`^S3g!t#$~Q3a!sl&hg00a:S3i!z%'!#zY${Q1~f1f0O2Q3iO3Q13f1f2O2S3jpB1000Q13f0f1O!sU-2!s5$3iO3!sI%S3kQ3j!sF,3f2!sF0g00aZ!t3%f0!zK$!u1%!ze%000i2A1y!u5$A!s+$3!tr&3kpB1!s;$1123f0Q!v2$g00b:S3l!$9i+WO2S3mO!#}0$@Q1CO2S3n!#}S&!sI$XO2S3o!sI,!$:O,YO2S3pO2S3qO2!u$%!uq+!su,rg00bbS3sg00c>S3t!sg,ZO2S3uf1!wI$!uE$B2Ha!u@$BQ3rQ3s!sp'!tD$3uO2S3v!t:-!sN$!uF%cO2S3wQ!u4,c!u&,d!tm1S3x!t+&!t[&c!tQ,!tK%S3y!tN1d!tC1S3z!tF'JO2S3{!tF-J!tF,K!tF3|!tF1J!tF5}!tF1K!tF3~!tF'^O2S40!tF-^!tF,_!tF241!tF1^!tF442!tF1_!tF243!tF'FO2S44!tF-!s7$5!tI'G!tI36!tI1F!tI57!tI1G!tI38p-0!$'+$cbS49g00dBS4:O1g00dnS4;Q!s3&eNS4<Q1!}'$S4=g00elS4>Q10!sE$fJS4?g00fnS4@!s;'gYS4Ag00h8S4BQ4Bg00hXS4Cg00i8S4DQ!sQ&Q4AQ!sG$Q!sB%\S4E!sB:j@S4F!u#%jkS4G!}J$!#To&S4Hg00kNS4Ig00l5S4J!sF$5O2S4KO4g00lXS4LO7g00m8S4M!t47f3O6S4NO7S4Og00m\S4PQ4BO1Q!td9Q!t_'n>S4Q!s1&aS4RQ10Q!tp&CO2S4Sg00oDS4TQ1]O1O3S4U!sF'=O2S4VO3Q!u0$obS4W!sd$KQ!sx$Q!sP,VO2S4XO3S4YO3S4ZO4Q4LO7O8g010!tn-!t@$[g010gf0f2g000NQ1{g011YS4\!#68&g0129f0f2O2Q4\O3dg012e!t8$@f1O3O4S4]i2C4__ffpB212Ci2D8__varmap!s8$Di2E5__wit!s5$Ei2F4__x1!zB$Fi2G4__p!s4%G!z,%!$43&!$K[%0O2!ym%^Q13Q3bQ1Mf1!#9f$4!|;1F!s+$Gf0Q13fh!vV$fhf_O3i2H7__arith!tS$Hi2I6__sat0!s6$Ii2J!s6%1!s6$Ji2K!s6%2!s6$Ki2L!s6%3!s6$Li2M!s6%4!s6$Mi2N!s6%5!s6$Ni2O!s6%6!s6$Oi2P!s6%7!s6$Pi2Q!s6%8!s6$Qi2R!s6%9!s6$RO3i2S1H!s3$SO4!#:F%3iQ3hO3g013DS4`!s9&1{!#=,4f0Q29Q1Mf[!vG&a!s-&b!#tr2!#^k+\!#^k'[!#^k,Z!#Nm$4cO2S4dQ3BO!#^f%4e!s-&ff^f[!#N]$Q2@Q4d!$1/$1e!sb+g!#F$$4h!tq'!#gS&3C!$/N-3Z!#Rc&!#gR%C!$/K6!#fX'B!$/K$3ZO!#hS64d!#by$4i!t1/!tY%!t1,!sD&!t1:4d!t1%4gO!#v#3!u1'!tM%!#[t54gQ4i!sB&S4j!#h`'4f!#h`,4k!#h`C!u7'!tS%!#],6ZQ3C!sw+lO1Q!s|=4lQ2MQ4f!sS&m!s='jQ4m!#TrD3[!#],C3\Q!#hJg`!zK+_!zK-^!yg&nO2S4o!xO&p!#hJ,4qQ!#hJ44o!#hJ$4rQ1e!sj+sO2S4t!#V~L4rQ4sO4S4u!#hZXd!uH+c!uH-b!t\$O!#rt,g!sN+f!sN-e!u+&v!s7%!#h|&fffc!#N1~!#N1w4w!v\2!$+r$\f!uX$x!u~$NQ1Mf^f[O!$+u%XO2Q1NfY!$+u&4yO3i2T1bpB012TQ!#J[$29Q3c!#5@%zQ!#JV429!#JV/H!#JV%4{!#Gc&H!#JV/29!#JV44|Q4{!sF,!#JV413`!#JV>!#JQ54|!#JQ14aQ3`!#C|%3oO2S4}!#C|+3!$M[&@Q!#H_/!tk$~!#Cy0MQ1Ff[O2S50!#D'351!#I^550O2S52!#D6153Q3wQ3xQ3yQ3zQ3{Q3|Q3}Q3~Q40Q41Q42Q43Q44Q46Q47Q!#Df&Q49Q4:O1Q!#DW%Q4=Q!#DC%Q4?!#Ad8OQ!#B-FQ4Yg014@S54Q!#@t,Q4[Q4]!#?o$!#?c$!#?Z$!#?R$!#?J/4^Q1HQ3`Q!#?&>f!#?&$ff_O!#>7$!#=$$I!#>c$!#>Y$!#>O$!#>E$!#>;$!#>1$!#>#$!#=u$!#=k&!#=f44zO3Q!#=a?Q3if0!#=L4zQ4o!~h/S55f_f\!#4U$Q2@Q1z!#5L$56Q3!#q\6FQ4p!#;a/s!#;a1p!#;a?o!#;a%sO!#<l61z!#7C$57!#=w/0!t11!sD&!t1:1z!#=w%!#rQ21S!u1+!tM%!#;[60Q57!sB&S58!#<l'5!#~N-59!#<lC!u7'3!#rs:4sQ4p!sw+:O1Q!s|=5:Q2MQ5!#~L%5;!s='8Q5;!#;\5!#:k14t!#<lC4u!#<lha!#9z'`!#9z,_!#9z$5<O2S5=!$D=D5=!z@&>Q1e!sd+?!#scN5>Q5?!#~<Ze!u<+d!u<-!#^F$S5!$k&&!sQ$h!sQ+!$dn+Yf!$ek$S5A!#<c1gfd!#hv~!#hv~!#hv%!#<`$]f`O2S5B!#<`+_f\O!#<`%YO2Q1NfZ!#<`&5C!#`=%T!#aR&SQ21Q4d!#4,%DQ21Q3B!s4&EO!#dU,!wd$f0!v[%!#4S+!#4H,!t'+!#w15!xJ%!$Ad$1Q4o!sm$!wQ'!stI_!st6]!$Vj'!skCg014gf_f\fLfFO4!$^b+4!yJ$3Q4x!#Vd+O2!v='LQ5B!ym$S5F!tN/f0f`f]!{A%!#l=%!#7D$!wZ$^faO2S5G!wZ,`f]!wZ'Z!wZ%[!wZ+H!u_1Q4n!u`01LQ5G!tR&If`f]f0!tC2!sh41y!sh0!s]%Q5<Q5?f0!s]<g00FAS5JQ5F!vl$1@g00GeS5KQ4nQ4sQ1yQ30O4S5LO5!t/+f0!so-g016L!sT/fAf=f8f4O8Q2YQ2[Q10p-0Q5L!#3q'p-!#5#%!~e$!s4%!$e;,f1O2S5MQ1Hf1!#H5%S5N!sH00O2S5OQ1Hf0!sH+P!sH0!x?$Hf2!sE+Q!sE04!sE%4!sE+R!#=X&M!#3d+1!$sB3b!$_:%5SO2S5T!#4%$0!sM1]O1S5UO1S5VO2S5W!t-%XQ1L!t\&S5YO2f4O2S5ZQ1L!t>'GQ1LQ2|!#Jw'e!$BI%O2S5[!sN33F!sN-a!s2+!tV+9O1S5\O2S5]O2!$lM&O2O2i2U2p0i2V2hhi2W2hl!#4y%U!#4y&V12Wi2X2lh!#5O2U12Xi2Y2ll!#5U5YQ5K!z-%Q2k!$-Y$!xm'!#9\%[!zZ$!y%,f0!y$C!xd%!xH%!x/%!wn+!vY51Yf!$u[&!v8+g!s2+LQ5[Q!v'3!uq7!uk7!ue8!tV&J!tJ$SfafdO2S5!$Q0$fcf`!{0%5Q1RQ5^!~u,cf`!~u'!~~$Nf^!$l7'i2Z2NVpB112Zf!#=$$!#>4,!vKri!zK&_!vN-i!z0+`!sX35A!sN-!${='!vp[!v\3efhO2S5!#@O$fgfdQ1@Q2]!yB%f2f1O4!vi&a!vi,gfd!vi'a!vi%b!vi+!vc%!s+$@f0Q2Z!#?`-!vl&!v^+2!v^3!#3-'3!#3-$3!v6+b!v}'!#34,!~;%!sJ%S5cO2!#4+$!w84k!z]3!$z\+!sR4!$}~$S5d!sU-h!w<O!w$3iflO2S5!#B;$fkfh!w$/!#CI'f3f2O4!w5-e!w5,kfh!w5'e!w5%f!w58!w;+!w5/12Q!vZ,!w3/!#6t33Q!#6W&2Q!#6<$!#72%!v-$fO2!#>?$!vP4l!v|3l!v|-5`!vS4!|0'!tg5!ta44!ta+3!ta'5Y!#iU$!tW6m!tW3m!yT+g!sU6j!sU3j!xU9!x?3mfpO2S5!#G%$fofl!x?8!#Hb'f5f4O4f3!#Hd$!xL&h!xL,ofl!xL'i!xL%j!$yW6!%1+$Hf6!uJ+i!vU$i!|E05!sK%5!sK+jQ!#4>-!vz/7!vz+6!x]-!s`'!#=?$!vR4p!vR3p!xZ/g!vX4!ti-7!ti%7!sW+!u3'5j!tl68!tl+7!tl-!us'!u^%!tl4q!tl3q!u~+k!sU6n!sU3n!xo7!xm3qftO2S5l!xm%sfp!xmB9f8O4f7O4f6!xm+l!xm,sfpO!xm&mO!xm$n!xm89!v]%9!uH+m!vZ$m!w&08!sK%8!uJ+!vv4;!vv+:!vv-!s|'!sg%!vG4t!vG3t!xd/k!vM2!t^-:!t^%:!xb/m!td6<!td+;!td-!s]'!ur%!td4u!td3!%&N&S5n!sU6r!sU3r!x\5!xZ3ufxO2S5o!xZ%wft!xZB=f<O4f;O4f:!xZ+o!xZ,wftO!xZ&qO!xZ$r!xZ8<!vU%<!uF+p!vX$p!vX6?!vX+>!vX-=!vX'<!vX8x!v%3x!x>/n!v/0!x<-=!te%!t''!t\6@!t\+?!t\->!t\'=!t\8y!t\3y!un+q!sU6v!sU3v!x63!x43yf|O2S5r!x4%{fx!x4BAf@O4f?O4f>!x4+r!x4,{fxO!x4&uO!x4$v!x48?!vM%?!vM=C!vM+B!vM-!#Cv&!%El$!uv4|!uv3!#L$&S5s!x-$q!v#,!$5W-x!sV$!$5I1y!sk%!$5F3zO2S5tO2!$5C1!#jK4{O2S5u!#jK2!#jH6uO2!$4}7!#O9$v!th,5S!ta+5T!#kw15w!tR05S!#km4x!tK0!sh0!sF$y!tF'\O2S5z!tF-\!tF,]!tF3{!tF1\!tF5|!tF1]!tF3}!#m&0!tR%VO2S5~!tR-V!tR,W!tR26!wF15V!tR46!#na0!sh0!sF$2!#nJ0!#n>+!#nV/!#Dj+0g0185S63Q4:g018US64g019AS65!sD%9jS66!s1%:S!s-%;!$2_'67g01;RS68!s@%<;S69Q69g01<ZS6:O1!sM%;O3S6<Q!sM$Q6:O2S6=O3g01=9S6>O2S6?Q!tR$Q6?!#p2&O3O3!#p6&g01=eS6@Q10Q!$5m$2O2S6Af1Q!s;%!sA/4O2f4g01>CS6BQ10O1O4f3Q!s2+O4!#q&C!#pw?Kg01>aS6CQ4W!um%?HS6D!sB$!$5W$6!v>+EQ4UO3S6F!sA'7!sA+GO3!#q]%!#r?+!t]8g01?kS6H!tyV!tB+Z!tB%IQ6C!$50&@O2S6J!tQ+!sn?!s^&H!#s]&7!#tAI!$6S$!$7?$SQ4TQ1EO1O3S6KQ4KO3Q!va'!s+&6KQ6FO3Q!v9-O8!#trBi2[4__x2!s4$[i2\4__x!#_$$\i2]4__x4!s4$]S6LQ!{`-!#7U$f0Q1MQ5ff!#9O%A!#7l,G!#P|$!#7D&5c!#G\$O3!}l/!#uz,[!s+$\!s+$]S6Mf0p+01JQ1ep+01!%Ir$Q1Y!s3,!s0$flp+01EO6!#vN,!#v0;i2^7!$6U$!$6f$^i2_!s7&!$6g$_i2`!s7&!$6h$`i2a!s7&!#vl$ai2b!s7&!$6j$bi2c!s7&!$6k$ci2d!s7&!tc%di2e!s7&!$6m$ei2f!s7&!$6n$fi2g!s7&!$6o$gi2h!s7%2!tx%h!vw0}O2S6N!#;@2}!#;@2}!#;@&6OO3!%-X0!sZ'~!sZ3~!s2+0!#=$5F!#=$'E!#=$,D!#=$&C!s6%!#h{$s!#<V'!#eg$f1!u4&~O2S6Pf0O6!t06E!t0+D!t0-C!t0'B!s6$Q6P!#>85{!uB3{!s2'!#>/15t!#>$-5!%Jn&!#=y0|O2S6Q!#=yE!wS$R!#=yE6RO2S6S!#=|15vQ5wQ5xQ5yQ5zQ5{Q5|Q!#;T15~Q60Q61Q!#:@I6LQ!|N'L!|N&N!|N/N!|N+Nf!sD$G!|NI!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$!$Bg$g!s+$!{,1|O2Q5s!zY+6O!z39H!y%+G!y%-!#h7&fEO!#D5'Gp+01B!zC'5]O2S6T!z@06N!z6:G!t3+F!t3-E!t3'D!t32A!zF&N!yr36Q!yr/6R!yr8!{h$UO2S6V!yuCp+0!#9b$W!yxGWO2S6X!yxo!$0^8!#8U+!$0a2!#?7%Af1!#?6%3O2S6YO4S6Z!#>w+!#;>EQ!s2-!$J}&6EO3S6[Q6JO3!#<w&OO2S6\!#;>%S6]!#;],!si$6[Q6\O3S6^!sH&_!#=K'!$1SC[!#;O$Q!#;;0!w_$!#6|%!$7F$S6`!$'S%O!#e;&!sI$6`!s8+S6a!#bl%!#;4/!}[%Np+01Qp+01TO!$27-!}?~!}?-!uA&p+01C!z,+b!uG-|!uG,b!s8+!$3-%!si4D!|,&S6c!si-}O!#9H,!#Q0&!t@+FO2S6!$?w$p+01E!}}$Q!#Q<@JfIO4fHO4fG!#Q<&6df0Q!vk%!%lN+!#x\'@O!tA&B!t2$!t9%!t|%Q1@fIfHfGfFf~f}!~%'RO2S6e!~+-U!~++!|s0000S6f!}r9!v$$g!#KQ4h!}u7gO!$;126i!}u{!$;RUD!#GjT6JQ4IQ4K!}&&S6j!#J=B!sV$!#GR&S6kO7S6l!#GX'6l!#FPBS6m!y8$2Q5OQ13f!$Yh-6nO!#_K$MQ13f!%:-,!$<a0S6of0!yC&!s'$V!#mq$!t5$!}P~!}P&6eQ6fQ6hQ!xk}!#P<%4Q65!s5$!#Pk'9Q6:!vI%pO3Q!#Pk$q!sU'q!#Pk6!yOF!#N;WKQ6CQ!#MxI!sS%!#Mx,S6r!yI,r!yIC!yF$>!#L@+!&#2+!yS,3O2S6s!sM,1!sM/1!sM/!y`/!#8,$Op+01JO2S6!$\b$!yY~!yYs!#XQ<!#3F~!#3F,K!#3F/!xuD54!#S80I!wZ$!y,,u!y,,u!y,H!#c4$G!#x&$Hf0Q!&'c&!s?'1!s?%1!s?&!xl5Pp+01I!#3D~!#3D~!#3D6!xil!#8\E54Q4U!x/-v!x/,v!#8YDwQ10Q5PQ5N!#8-0xf0fZfS!w[~!w[~!w[66wQ!uJ$YfO!uJ~!uJ~!uJ>XfK!uJ~!uJ~!uJ>WfG!uJ~!uJ1!$D,'!#Qs'CO2S6y!s90@O2S6z!#R'%S6!$Pb$!#;I&L!#Gx%!#Qx'4Q1;O1S6|f~O2!sX%}!#H8&S6~!tA-LQ6yQ6zO2S7!#T?$Q!sE-f~Q6S!#J7-6TQ!so,!sl-!#GD$|O2S7!$@J%f}O2S7!#]>0L!tx+6V!#[;%!s8'f0O2S73!t%6GQ!sl473!sb0!s9$!tE'!uf&!so+!yG0!y;-!yS/!#<W^3lQ!#M9$N!#VU,p+01OO!#VW/p+01P!#]C>p+01Q!#VAD!sM$O2S74!#VC11!#UDB!#m7'!#U<H!#l`$!#lf%K!s5'!#U9$O3!#=[09O1O3S75!#ij$!sZ3!s`'!sF%!se$!#U8M!uO&!yY-!#cE$!#=p$!y],!s<&!yH$5]!$5z$!#iC%!#U%'f0Q74p+01R!~;~!~;0i2i!#gM%!#i6$ii2j!s7&!tP%jQ6Sg01B9S76Q1Ff}!#59~!z|%!y93!y-%!y+J!#P=$!#Zx$FO2!x7BQ45f!#j>$!#NT~!#NT~!#NT?6!s+$7Q!#NJ$=O3S77!#NR$78!sS&78!#NRZ!#M7,j!#G0F6sQ5M!#A|-Q!#L<~!#L<-S79O4O!&MH'MQ6|f}!}R$76!s2$!{:~!{:r6|!{:E!#\Z%|O2!{B~!{B1!w#&70fvO6Q6{g01C_!#=P$Q5]O3O6!#`n$!s%$LfI!#jJ'H!#jJ,G!#jJ&FO2f1O6!w\~!w\$!$r2\!#KS<N!#}3,!{}E!s+$GS7:!%2F+5Of1O2!|82!s+$GS7;f0Q13p+01UQ1V!#b_$Up+01B!#ft~!#ft/!|8~!|8$7:Q!u]-R!u]+Rf{!uZ~!uZ=!$7H%wO2S7<!$7D,!s7$=!#Ax&x!#fK17>!#fK0w!#f>37?!#Ar0x!#f617@!{Y~!s%%!#8|2;Q77!#`B&7A!#8n&A!#8n7!#C>-!s1%!#5$$f3Q6Y!$1ZG!#Zj9!%?J85O6!#rRF6^!$0B&8O2S7BO3Q4IQ4V!$/_5!#bGl7B!#bGM!sS%!$1AS6[!#]/3!wX$S7CO!$0xJ!#F,$!s+$\!#4#$!x|012f3Q13Q6a!%B>$7DO2!#c4+3!#c4-3!#c4-!{i$Mf2!$[X$!{o2!#t^4!#4y$!~?$!sl'!#r_'p+01Wp+01TO!#rT$!#Jk%!s/&!s@$!sJ+Ip+01L!$#]~!$#]-!s+$i!s+$j!#CP~!#CP&!#MD9Z!#dQv4HQ4IQ!#zu,!zH@_!|a<!tI]]!tII]!tI2!{XO!{O/!z:/6aO2Q!{R%2!zR7Q1M!%5k$!#z&,3O2S7EO!sV$7E!&i[%!{W;!#l0,R!#=F'GO!$7b$!zv~!zv%OF!#|g&c!#|6'f0!|D&Si2k1E!s1$k!s7%!s21012ki2l2R!$<p$l!%7m$n201100001012!s/$!#:s%Si2m2R!#X#$m!sREn2R!$>4$n!sREo2R!%M$$o!sRBZ!s+$Y!s+$X!s+$W!s+$V!s^+!$k8$!s^$12@12@!sF$0!sF90!sFFf1O!#SB$!#H;$ZQ2>!$y+&!$xK,Q1@O8g01DB!sC;O6Q56g01EoS7Ff]f\!sB$!%;:$pO2S7G!%;:,!$9%+5!#ZR1S7H!$8r5\O2S7I!#?l4J!$#+57I!{62BS7K!#5#/!#c0GmQ6of0fhf!#Ws0!%8zYQ7GQ7HQ7JQ!tZV!#n1~!#n154IQ4X!#n1+7L!#5z'7L!#n1C7M!#4S%!$#d'!&rO'!$#\'V!#3w2S7Nf0fgfQO2S7O!w4~!w4~!w4[!#AO2b!#wX07P!wD,P!wDEQ!wD-Hf0!%5S'!wD%Hf1!s8&!wD1Rf0Q5AfC!{PgO6O6Q4rQ7Ff`f_Q4n!wS`!}='kfX!}=~!}=I7MQ!zf$jfWO2S7S!t]~!t]HQQ!x#%_fL!x#l22Q5!%8B$g01GV!s3%!tu`!#d>lw!#\&D7=!#[z/!w]~!w]=!#UX'Q1SfhfkO2S7T!&>v,7Tf;O3!ttr7<Q7>Q7?Q7@!u$S!#M]+!#SX0g01I=!s-&f!sH$4!&pME!s%~!s%N5!&pn~!s$;2Q6;!#hw%!#W+%U!#W+&U!#W+>!s+/Af2!#sP+!s20!#sh7!#WCf4O6S7VQ6k!#V^x!#Wx%[O2S7W!#ViNW!#ViX!#ut&7CO3!$/d0!#VaN!#V[-2f2Q!$A0$!#VM&2!#VM-2!#VM3Lf!#VI$!$U|$!#VN>!#VH&@Q1SfjfmO2S7XO2ffQ7Xf=faO5!#3-d!s+$!#ND%O5O6i2p2Hx!s6$pQ5Eg01JOS7Yf_f^Q3AQ4}Q4~Q51Q!%[lT!#=D$Q!#;`g!tU_!#=?&ifV!#>sg!tZ`!#=<&d!$1=1!#=<^5DQ7Yf\f[Q4c!wwg!#HAf!wwgffP!ww~!wwQ4vfB!#G6leg01L6Q4d!%SY%3!$_'+!%aQ/Q3iO2O1Q4hQ!%ju34yO3eQ4b!#XO+Q3f!s3-1eQ3!%>U$g01L[S7Z!s6%!$}=/VO2O2S7[!#T;,!&3|,BQ!%hq%!#TC2\!#TC/3p!#T94]!#T9/!&46/!sF$^!#?~U!#u9r4N!#R[G!#k7L!#O]<7V!#b:a!#Fy%Z!#;sG4Z!$Co1!#;3IGi2q4__p!#]`$qS7_!w<,12f1!#Tq%!'P&'5Mf3!#bJ+@Q1Mf!&?%$S7!'G?%7!'Ex$!#;>;G!s+$qS7af0Q13fdQ1VO!#cA-fdO2fdf]fN!#;Cf!|w%eQ3!%Rj$Q7Z!s1%Q7[Q7\Q7]Q!zWUQ7_Q!u5'g!u54gO2fgf^fT!u5l20!&ED%g01M>S7b!s5&!sA%!&Jj%7b!s0&O6!&p~&j!#K;,23!se$NcS7cfZfYQ2i!uy`!#TF&e!$GW1!u^ZS7d!wXa!#97%dfN!t]ie!t]a!#>3&@f@!#TIl!&s4$z!xD2Q7c!#eD&!x?ghfU!v`if!x?hgfT!t]ig!x?iAfI!x?mCQ1tO1g01PIS7h!'I-$g01R1S7i!s4%Q7dQ!zJK!t}-!u=/!#cU~!#cU86K!#cE,j!#cE+!$2nCS7kQ!#cE1G!#cE3G!#cE4lf0fcfM!w_iS7mO4!wd&Rf]f\f[O3S7nO1Q7h!s6%Q7i!s/'fQ!ypK!we:7kQ!u6$f!$YD1!u6^o!u6%:!yt'SUS7p!yf'!uS&:Q!uH%p!u?'!s[%!#Ei%QQ7nQ1tO!'PB&Z!%bq$!%E8&\!%sS$OO2!'PK$NfW!$s5'ei2r3ET!&1>$ri2s4Htl!s4%s!#t3&1!#v#;t4Hth!sT%t!sT?!#xL$u3ET!&QZ$ui2v4Htl!s4%v!t7Ew4Hth!sT%w!t7Ex3H!uH&xi2y4HEb'!s4$yi2z3Hs!sA%zf2!sp$3i2{4pk_si2|4pk_Ei2}4pk_Tn30!&2^%1013112{12|12}i2~3H!u?&~i304HEa!t-$30i313Hs!sA$31!t-'!sn<323Hpe!sS$2i334PROD!s4$3i342HM!s2$4i352Hk!s2$5i363HE!u6$36i373HE!t;%7i382PB!s2$8i392PA!s2$9i3:1!sc%:i3;1!sz%;i3<2!v@%3<i3=2!sy&=i3>2!v=%3>i3?2!u\%3?i3@2!t8&@i3A2!uY&Ao").
Qed.



Theorem f128_mul_zero : forall sa Ea Ta sb Eb Tb,
  packed sa Ea Ta -> packed sb Eb Tb -> Ea <= 32766 -> Eb <= 32766 ->
  ((Ea = 0 /\ Ta = 0) \/ (Eb = 0 /\ Tb = 0)) ->
  (Ea = 0 -> Ta = 0) -> (Eb = 0 -> Tb = 0) ->
  f128_mul (f128_pack sa Ea Ta) (f128_pack sb Eb Tb) = f128_pack (Z.lxor sb sa) 0 0.
Proof.
  ltac2:(KReplay.run1z (kr_t_SoftFloatProps2 ()) [] "#,g4p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000S10Q!s%1g00IJS11f5f4f3O3Q11f3f2f1O3g00KIS12f6g009TS13g00;<S14g00:2S15Q!s%Fg00:WS16O1O1S17O1!s/%8O1S19!s4%!s$'S1:!s,%;O2S1<Q12f4Q1;O2g00KeS1=g00JnS1>g00DHS1?Q10f8g00AlS1@O3S1AQ!s;%7Q!s6%BO2Q1>!s;&5!s;&C!s6&4!s6&DO2O2!s:&9!s:&EQ1EpB1000Q1BQ1B!s2'1f<f;f:!sT%g00MUS1Fg00O4S1Gf=f<f;O3Q1Gf:f9f8O3O2Q1Gg00PYS1Hf:f=O2Q1@!t3$O3f6!tk$2Q1@f?O2S1IQ12f?Q13Q!vN$2!u4&!s=-5Q1:O1S1JO1S1K!sH,g00L\S1Lf?g00L?S1M!sU$4Q!w?'N!s6'!s%+7!w=,OO1S1PO2S1Q!sy%1f?f>f=!u]%Q1FQ1GfCfBfA!uS%@f?f>!uS&Q1Hf@fC!uN0;!uN,BO2S1RQ12fB!uN4!s='K!s8/LfBQ!tU%g00Q7S1SfFf6!sF&!s|&g00RZS1TfFQ1MQ!uR64!uq/UO1S1VO1S1W!s7%XO1S1YO2S1ZO2S1[O2Q1LQ1[!ss:5!sp+\!s,%]O1S1^O1S1_O2S1`!u5+!tm,S7S1afFQ!t0%b!t0&b!s6$!z'+Fg00>9S1cg00M8S1d!tR$ZO2Q1bO2O3!s~3Q1TfG!sy&e!sy&eQ!tN5Q1a!sN+f!sN&f!tI1GQ1cQ1d!sf$!t?$f!t?%!x`0JfIfH!x`%GfFfE!x`-GfJO!x`/0!ts0I!tK&g!tK&g!ts:J!sN&h!sN&h!ts1J!ts'T!sP&!s'&h!tz'!st1K!st&i!st&i!st1K!st,K!st/iO2O3!un0NfMfL!un%KfJfI!un-KfN!un<afM!tP&j!tP&j!tP&S1k!tS&N!tS,N!tS/a!s5&!tZ%SfLf9!uW3TfL!t,&l!t,&l!vu:!sN'm!sN&m!v#1L!tR'l!tK&m!z';!uF'n!so&n!t?/!uI'M!su'n!su&j!ya6SfRfQ!vq%PfOfN!vq-PfS!vq<TfO!tQ&o!tQ&o!uj:P!sN&p!sN&p!uj1P!w>,P!w>/p!ya9Q!st&q!st&q!st1Q!st,Q!st/q!ya4WfVfUO3S1rQ1GfTfSfR!uq-TfW!uq<afS!tS&s!tS&s!tS1T!tS,T!tS/a!s5&O2O3g00SWS1t!t_$c!sW%fZ!#5>,8O1S1uO2S1vO2Q1dfY!v~$S1wO2Q1TfX!tR&xO2S1y!sm$!#;@%0hS1z!s1%=>S1{g00T5S1|g00=\S1}g004CS1~g0094S20g002gS21f0!#8V+!#:q&]O1O1S22O2S23!s;'4!s%L5!s%~!s%,J!#@;0!s$sS24!s/'5O2S26!#9~&5Q!s@,7O2g00CkS28Q1~Q20Q21g00TRS29Q1GfXfWfVO3S2:O1S2;!w0-!v{%<Q25O2!s'$O2O1g00DbS2=Q21Q20Q1HQ2;f0O2Q1u!s'&S2>Q23Q2<g00UmS2?f0g00VKS2@O2S2Ag00WhS2BQ1Gf[fZfYO3O1S2CQ2?Q2;Q2@O2Q2BQ!t^%DQ1@O8Q!yM$!s+$zg00YCS2EQ!t#&Y`S2FO2S2Gg00@OS2HO2S2IQ1{Q2EQ2CQ1@O2O1S2JQ1{Q1}Q2GQ2H!s9%Kn010!s#$20000g00?3S2Lg008WS2M!t-$[=S2NO2S2OQ2CO2!tY/!t/$!u'%!tP$P!t#$!tH'D!tH+Q!tH'!sG%O1!tE1Q2LQ2M!sm$NO2Q2D!t4+2EQ2M!w&$!u&%S2R!tS&@!tX,!t<%MQ2DQ2P!sB&S2SO1!s~'>!te&!s>$TQ!uV$\\!s6&U!tZ2!tG3!uJ&!tc%!tD7CQ2G!t++VO1Q2TQ!s|;V!ta$>!sS&W!s='SQ2Wg00^:S2XQ2X!#K+$O2S2Y!s1%!w1$XQ!s5$O2S2Z!tJ$0Q2GQ1_!tf'!sG'Q2Zg00^ZS2[Q2A!vM%!sz'Q2Zf1g00`>S2\!sU'\!sB%f1f0O4S2]g00>VS2^!{p$WO1S2_f2O2O4i201pi214naHii224naLon20011!u\$120121122S2`i231xi245naClz!sK&3!sK'0124Q!tP4!t}&4Q1@O4!v_-100!u8,10f1!ub,!v:&!v/+?Q!~3%\f[fZO3S2aO1S2b!z^$!vJ9Q2[!s]$b!}/$S2c!}2$!s]$d!vX3!u%-]Q1cQ2^f6f2O2Q2_!v>%54nbHii264nb!v955126S2ei275nb!v497!v47cQ2dO4f2!v3C!#4B-!u|$`f_f^!#3d$ff8!#4R-!#5]$f8!#5D3g!s@%Q2f!sA2f5f4f1f0f2O8i287bSigHi1i29!s1$Lo1!ue01128129i2:6scale2!uc01!uc$:i2;7a!sn'<!s1$!sn6;12<i2=!sn%1!sn6=!|{01!s4<1!s43i2>6bIsNaNn0112>!sZ'i2?6a!s>,?!sr9!#?w%Xf[O2S2h!#?z&S2iO3i2@1zpB012@Q!#?11WQ!#>v&V!#Bv'TfU!#>s$2jO2S2k!sW$!#AI$!#3t&1|Q1}!#:_'!su,[!su+Z!#?m$2l!sx%Y!sx&mO2S2n!xW4o!#:u%7O2S2pQ28Q26!#;''!yb/f0Q2n!yR/S2qQ2oQ23!|F$n!|F&rQ2C!}w$!#:P4!#8u&n!#8u%s!#7r%tQ!#:2+s!#:2'u!x-1!#7k&nQ!#9|$v!#9|5IQ2QQ!#:k2!s_$O!#9D8!tP'w!#9D@!#7~+x!#9D+q!#9D-y!#8901!#9712R!#9/@s!so+zO1Q!st>z!tL$q!sS&{!s='xQ2{!#5c<s!#5H+S2|!#5K3r!#8j%`!#7DJr!#7D91!#7DKf4!#70Cf4!yg&}Q!#7#$e!#5}J}!#5}Sf8!|V,c!|V+b!|V&~!|V%a!|V%30O2S31O!#6C3Q31!|k332Q2g!#6/-!#5q6!#5g6!#5Q6!#5GA1!#59@!s44!#5=,!#53,!sP4Q2iO3!#4o0a!#LH&33!s6$!#4N3!#3M$!#4Q4X!vy+W!vy%34!vy%V!sv&5O2S36!vd47!#HH+S38!~|$39!#;,/36!#4J23:Q2oQ37Q2rf0Q2?!sI$@O2S3;!#4I8t!}H%f0!zN$O1S3<Q!#427v!#I\$!#5,336!#5,$3=!#3[$3>Q!#Fo'!s:&O1S3?!#5,736!#5,$3@!#4W42w!t@%!#4K83=!~9'3A!#4K'3:!#4K,3B!#4K@1H!tn'S3C!#4V;f0!#4U,3DO1Q!s~=3DQ2LQ3:!sS&E!s='AQ3E!~t7!#4B5!ui$!#4AMf0!#4@`!zd,\!zd+[!zd&F!zd%Z!zd&GO2S3H!x[&I!#6Z,3J!#E#53H!z6&K!#4vQ!sW%!#4v41!#Cu=!u;+`!u;+_!u;&L!u;%^!u;&MO2S3NQ!#4w0S3OQ3!#4}'N!}?4P!#4zBS3Q!#4}~!#4}E1!#4}U!#BR$!s3$!#4z,!#3i$!#3N,Q1a!#B'&3RQ3;!#31$!#3M8Q3R!#3N'S!#3N3S3T!#3Q$Q3RO2S3U!sj03>Q3<Q!#3/63@!#4&,!~{'!sj$!z?&V!}k5!~~-W!}k@!sv%3C!#3s;3R!~`/XO1S3Y!sv7S3Z!va'XQ!~[,W!~[M!uI%!#?wN3R!~]8S3[!~`D!}l53Kf4!}`Qf4!}_8!{t~!{tyf!v9%!#K88f0!#<q%\Q27O2Q!#<y$!|3%f0!|2&!|$$Q1a!#=j']!|3/3TQ!{S5!|?&]!|?&!{`4S3^!{c%Q3]O2S3_!ss'!{T3Q3]!{U/`O1S3a!z`9b!{[2!t%$!s^&cQ!{#9`!{#3!ysZQ1a!#9B'dO2S3e!#8cO3dO4S3f!z,5S3g!#8i43Of8Q!#7_D!zf~!zfxVQ!zf>Z!#R1+Q28Q3\!#R-/3:fZf0!zj,!z`=3^Q!z'/!yK+!y8j!wu:bf8!wt~!wt~!wt<Q1aQ1cfY!w]%!#<Z6!x+'f0!w|+1~fW!#k80!x'+W!x'4S3h!x-~!x-S_!x-~!x-xS3i!x1IV!x1E!sP&Z!sP-!xA&!#96%!#82$hQ!tBF!yJ$^Q1ZQ1KO2S3jO2S3!#^S;f0!sS';O2S3l!y^&!t]$WQ!sc%!#}e$!s3$!tVPV!sf&n!um=cfZ!sK&oQ3lO2S3p!uk%!t;RHQ20Q2k!#H_%qQ20Q1y!s4&r!w>;!t:$Q3m!t;&S3sO1S3t!#J;$f0!se&u!|K8!|HE!s/&a!#Pl&u!#Pl-v!#oL:3c!s/'YQ!sL>XQ2LQ3u!st&w!}B-w!}Ba!#iN$uO2!}I@0!}I60!}I\!#hEO!#;G^WQ!xv2!x['!#f$%0Q2n!us$O!#OA&x!xkjx!xk/!#c0;!xk0!sL=!xk%x!st&z!xk-z!xkc!#`f$20Q31!v#/!#7F~!#7Fz!x{CZQ!x{>X!$#|'S3{!xrj{!xr/|!~_H|!~_B{!st&}!xr-}!xrg`!#uH'!~f~!~f~!~f:g014gfZfWfJfDO4!$4l,HfWfZO2S3~O2Q12Q3~!$D+0!#9]$dQ2h!#[k%!#:p<[Q3jO2Q!#<:'cfX!s8&!#9]$40O1S41Q2=f0f[fX!#Kf$!#_5/Y!#\x'X!#\x$4!#u@%W!#Lq$43O2S4!#l[%45Q1a!s@+6Q!#sH63I!$,4-3d!#PE%S47Q!#eC%I!$,46!#dI'H!$,4$3dO2S4!#tN64!#n[$S49!t7/!t\%!t7$:!t7&!sG&!t73S4;!t:&44!t:%46O2S4<!t:&!#eL+!u@&3dO!#Yh846Q49!|v'4=O1S4>!t%%f0!}8-4?Q!$-=B!uB'46!s[+@!t<33dQ3I!sE+AO1Q!t#=4AQ2L!#jJ%S4B!s<'=Q4BQ!#RdC3e!#Zz9S4C!#RR+3fQ1@O4S4D!{j3!#fQS]!zB+\!zB&E!zB%!$Ii$S4!x]$G!$+LD4G!zf&HQ1a!sd+IO2S4J!#Ts9S4K!#Tv54HQ4IO4S4Lf2O4S4M!uZ1S4N!#4}3f8fcf`!#4n~!#4n~!#4n%!$%a$Yf\O2S4O!$%a'4P!#HA3Q2lQ2mO2S4Q!s7$!#4P,41Q2=Q1dQ4O!xG$S4R!#4',45!}b&8S4S!~=2!|E&S4TQ!#35&!s9&O1S4!{Q3!~|+4;Q!}t4!sq+V!}v4!}['Q4R!}\/W!|[<!}A6!#e\'S4XO1Q!sc>XQ2LQ4!#h=$S4Y!}A-Y!|';f0!{L-4CQ!|qN!zW6Q1dQ1HfafdO2S4Z!wY&[!zlGS4\!zo~!zog!zX734Q35O!#<#341Q!z/4!sU$FQ3GO2S4]!#7&%!#:G&!s7&!$@U3!#:414TQ4:Q!z\5!#9F3!t/'!#9F=!ym-^!ym@!sW&V!#9$+!zb5Q4!#dc'4_O1S4`!zf?_Q!z[,^!z[>Q4]!z\AS4a!#8RHf4!so/KQ!#6d2Q!z<~!z<{dQ1K!#:b%bQ!z?G4]!xb$!z3-f0!z2E!zx%42Q!#B}$c!sj%!#A/'c!sj9!zP6!s_$!#@o?c!yZ+dO1S4e!#6:'!zj-f!#@oD!tq&!zl24`Q!sc=!zQ0d!zQ3!y|K!vG$EQ!#?&$g!#~M,4h!z3~!z37S4i!z6v=Q1!$l4&ZQ!#=D$j!s6&Y!s6&kO2!sK,W!s;&l!s6&V!s6$O!$Y1$zQ40g011YS4mO3fQ!s],[!s]&nQ4j!su/\!s>&oQ4n!si&!#Ke']!#Ke03o!#K^%Q4mO3S4pf!|-&f^!sk&q!|U'@!s+$!#MI%f0O2S4rQ12f0!$j0%S4sQ12f1!#b&$4t!sn&2!sn&u!s6&b!s6&v!$nb%4v!tq34!#aJ$4w!#M[-a!#M[-!t{$!sf%i2A3Ha0pB112Ai2B3HEa!s3$Bi2C4HEa'!s4$Ci2D2Ea!wg$D!#O_,!z3$x!s4'!u>&y!s6'!u?$z!#37&!#BW&{!u@&a!s6&|!u@'|g00`^S4!#T>$}Q1cQ1@!uC&~!#cg$50Q4m!{w'>!up'}f1!}A%mO3Q1Lf2f1O2S51!$q}&L!sF&!sU+!sG$!u|-S52Q51!sF,3f!vD1g01U=!sk%f0!|2$!zy%!|L%!ve$E1m!v<$Ei2F1n!s1$FS5!$9e$0Q52!ve$E!s+$FS54f0Q!uJ$g00b:S55Q1N!}~$S56Q1L!vK$NO2S57!vj'!~B$!s?%`O2!te%!u3'8!sK'!sY$9g00bbS5:g00c>S5;!t&%f1!|o$!t{$G2H!x:%GS5<Q59Q5:!si'!t'/!sF$=Q!tl&YO2S5>Q!ta,Y!ta,ZO2S5?!td1@!t#&!tO&Y!tO,!tI'A!tI1Z!tI3B!tI'PO2S5C!tI-P!tI,QO2S5D!tI1E!tI1P!tI5F!tI1Q!tI3Gg00cbS5Hg00dBS5IO1g00dnS5JQ!s3%1>CS5KQ10!s@$elS5L!s3'i\S5Mg00fnS5N!s;'gYS5Og00h8S5PQ5Pg00hXS5Qg00j@S5R!$e3$obS5S!s1%jkS5T!|H%O2S5Ug00n>S5V!sD%naS5W!yq$!sJ%!xi$Xg00oDS5YQ1XO1O3S5Z!sF'KO2S5[O3S5\O3S5]g014@S5^Q!sw$Q!sO,;O2S5_O3S5`O4g00lXS5aO7g010EQ!uE&Q5!w<$bg010gf0f2g000NQ1zQ4mO2S5c!|Y%g0129f0!|[+dg012e!uI%f1O3O4S5di2H4__ffpB212Hi2I8__varmap!s8$Ii2J5__wit!s5$JQ1L!|H%O2f0i2K7__arith!sD$Ki2L6__sat1!s6$Li2M!s6%2!s6$Mi2N!s6%3!s6$Ni2O!s6%4!s6$Oi2P!s6%5!s6$Pi2Q!s6%6!s6$QO3i2R1H!s3$RO4!#9W&mQ50O3g013DS5e!s9&1z!#7@'f0!#7,%b!#7,3i2S1b!zT$SQ5cQ50f0O!t;%Ri2T2_H!sB$T!s+$A!s+$B!s+$Cf_f0fOfXfUO9!s8$R!#4O$!#4M'1012!#4V%!sF&0O1!#;++X!#6}$5fQ4l!#;D$4kQ5fQ4pf0Q4n!#:U/4sQ4tQ!#9z'_!sa&g!#6_%5g!#9z2d!#;m+S5hQ28Q4w!#9s6U3Hb!}&%Ui2V3HEb!s3$Vi2W4HEb!#9s$Wi2X2E!vC%XQ4yQ4zQ4{Q4q!#9/&qQ!#9&$28!y1$jO2S5i!#8w528!#8w/2!#8w&j!#8w&2!#8w/28!#8w5kQ5j!sF,!#8w6]!#8w>!#8r$!#8m$!#8j&k!#8j-!#8g%jQ56Q58Q5<Q5=Q5>Q5@Q5AQ5BQ5CQ5EQ5FQ5GQ5HQ5IO1Q!#4C%Q!#4>%Q!#49%Q5M!}h,OQ5P!s%$QQ5R!tF$]g00kNS5lQ5\O4Q5aO7Q5bQ5d!}A%!}5%!}+'2!vy'f0!|y%!|o%!|e%!|[%!|Q%!|G%!|='!|86iO3Q!|37!yQ&e!yQ,!wr+!|-%g01V=Q5hO1Q5i!|5,!|/-U!s+$V!s+$Wf\f0fIfWfT!|/O!sD-211000!s'$!ts&3s!yQ&t!u51!#IU&1{!|r$!#WG'Zf]O2S5m!#WG$5nf\fY!#_o$Q2?Q1y!$p@$33Q!#hD64gQ4bO2S5o!#g6&I!#8Y%pO1S5q!#M0&!sM'rO1S5s!#Hn0!#LH&G!#g<%IO2S5t!t831cQ1wQ1xO2S5u!st$!#ia&!th$2O1!t:&!sD&!#i^91y!#i^%3O!$]N3!tt+v!tS$!u?&!#|i&!#U8+3Q5u!sE+!$]Q+5n!te&!s>$!$]QA1H!tw'!tY&!#Om6IQ4g!sw+zO1S5{Q!t#=5zQ2LQ5n!sV&|!s='xQ5|!#Nd54h!#fH/4J!$DHC4LQ!$Oq[!#h@'`O2S5}Q1Tf\!#Bq%~O2S6!#_a,S61!#h25!#i+'^!#i+$5}O2Q!sb%2!#hL$63Q1a!s|'64O2S65!$>AL63Q64O4S66!$P%F!|I%bfeO2!t]$fdfa!#hR~!#hR~!#hR+5m!#Lp&!#4}&!#:S&EQ4]!|'%67g00a:S68!v1'!#:X'E!#:8%68O3g01V[S69!#<|%2f1O3O1S6:!#:e%!s@+1f0O3O1!sj,!#:m$68!#:m'6;Q6:!sF,!#:m$!sF,g01W4!#Lf@Y1y!uE$Y!s+$3S6<!xc';pB1!s>$1!s>$=f0!~d%!#:xFp-0!s%2!y;+!s%%g0185S6>Q5Ig01WUS6?g019AS6@!sD%;RS6A!s1%<;S6BQ!s%1g01<ZS6CO1O1S6DO1S6EO1S6FO1S6GO1S6HO2S6Ig019jS6J!sp%:SS6K!t-&4S6L!#{%%S6MQ!t;$Q6CO2S6NO3!wl$8US6OQ!t`$Q6N!sI'FO2S6P!sG$=9S6QO2S6RO2S6SQ!uF$Q!sZ,J!s+$!t'+!u2%HO1S6TO1S6UO2O3S6V!sU'!sL%TO2S6W!s:1GO2S6XQ!v;'I=S6Y!s1&fS6!$'S$3!%0SN!s%~!s%~!s%~4!#N1$!s$tS6[!sGC\O1S6]!sLA!s$h2S6^!yh'EO2S6_O3S6`!zf'K!s+$LQ!tZ$2Q6NO3S6aO3!s$%Q!{P%b!{K4!z}+!zr+!zg&Q!zb$Q6^Q6PO3S6cQ!st4d!st'!s/+b!#G;&!sP'O3Q!#Tb+=eS6e!s{$!s+,g00eNS6fQ10f5O2S6gf3!#Gp&O4f2Q!sA%4O2S6hO4f!#H5'O4S6iQ!#UM+fJS6j!#H?6g01XAS6k!sB4g01?kS6l!s?7XeS6m!#I876m!#I8&!#V$%l5S6!$Cm$6O2S6oQ5\O3S6pQ5^Q5`!#IQ'!sqDQ!sl&\O2S6q!sl$Q!#J<-S6rO7g01YE!sp7O5S6sO6S6tg00m\S6uQ5PO1Q!v29!#Kb@!tW&UO2S6vg01>aS6w!uf'1?HS6x!sM-4!#7-'yQ5ZO3S6z!sA'VO2S6{O3!u8+|Q!tfAg00i8S6}!u&U5UQ5lQ6{!t9&g00m8S6~!sX7f7O6S70O7S71!t^BQ!tY:!t#:8O6S72!v{By!y/$!#\+$XQ5YQ1^O1O3S7!vE'O7S74!tgD!xFWoQ6wQ5U!wU'75!t4+!s^Av!s^26O8S77!tqDl!vqO75!vt;9O6S78O7Q!y-W6q!u229!t5;:O6S7:!wE%;Q!|N`o!}o$_!tB+<!y}Z!{XGq!t4+=!uP;;O6S7>O7S7?!tW~o!tW+@!tW;<O6S7AO7S7B!tW'g01Yi!tBV!#60$!#46$oQ73O3Q6yO3S7CQ6w!s?&5[!s?$S7D!|h'6S7EO8!s$3!#Yn:i2Z4__x1pB012Zi2[4__x2!s4$[i2\4__x!#Jl$\i2]4__x4!s4$]i2^4__x5!s4$^i2_4__p!sl%_i2`4__p!sl%`i2a4__p!sl%ai2b4__p!sl%bi2c4__p!sl%ci2d4__p6!s4$dS7F!#HsC!#Zy2!$VW$S7G!#tH-3!s;&H!s-&I!#vK&7J!#L5%3!#QT%!$Z:$f5O2S7KO3S7L!#vN+6O2S7Mf7O2S7NQ1>f9Q1Lf4!#Rr$7OO2S7PQ1D!%er'S7Q!#y^&Cf<!#d-$1Af=O2O2S7RQ1<!t&,:O2S7Sf@O2S7T!s=,8O2S7UfBO2S7V!#[M&!tw$9!tE&W!sa%XQ4bO3g01ZM!tK'Y!#nn-!s+P12Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$!#wp$!#e%$c!s+$dS7Zf0Q12fc!#m%$7[Q12f`!s3&\Q5gQ4v!#o|&Tf!%ba$S7]O2S7^Q1LQ1a!s;+_!s-&`Q7_f`fbQ7]fcf8fCfDfHfYfZf\fMfSOD!#ag]68Q67!#ag'6!#^c$!#_X-zQ1zf!#Zw&64!#X4$7a!#]I'60!#Sb$7b!#]L962!#]L$64O2S7cQ!#_l2Q!sf&dQ3S!#_Y&Q!#^E8!$QB'!#\v'!tL+e!t-$!tl&fQ!#^52RQ4Q!sE+g!#^5'!#XY$[f^O2S7!$Lj$S7i!#^I,7j!#^IC!t{&!$|b+!tK364Q6!$-v'7kO1S7lQ!t#=7kQ2LQ7i!sV&m!s='gQ7m!#]95!#\_165!#^IC66!#^Ib^!}6&nQ1Tf]!zd&oO2S7p!#^I,7q!#^I>_!#^I$7nO2Q!sb%r!#^I$7sQ1a!s|+tO2S7u!#^IL7sQ7tO4S7v!#^ILcffO2S7w!xn&xfefb!#^O~!#^OvQ1GQ7h!#^A95rQ4mQ53Q54f0!|B%!#[kg!#Py3I!#Pg0!#XF&6[!#Qg$_O3Q!#Z[$!#Pm$7y!#QcN`!s}4!#Rf,7z!#Qp07{!t%OcQ!sf4|!sf&!s/,{!#RX<Q!#Q^+!#BU;t!#BwC!#MQBQ!#L;D!#JtD!#IKD!#GAD!#FlD!#E]D!#DN+!#D5@7CQ5^Q!#Cf'S7}!#CdL!#C\$!#CT$!#CL$!#CD$!#C<$!#C4$!#C+$!#B|$!#Bt$!#Bl$!#Bd$!{iE7JQ7LQ7NQ7PQ7QQ!#@i$7TQ7VQ1LQ!#@&$2S7~!#?w~!#?w>!#?t$d!#?g$8!s3$a!s3&!#i/$0f`Q1@O3S8!%o1&c!s6&3!#@6+c!#75$84O!$26$a!s8+5!s-$Q85fafcQ84fdf9fDfEfIfZf[f]fNfT!#@0_4mQ5r!#zq5!#xb2LQ2MQ7r!#?S$7tO!%Gw067!$M{/!w[$86!$`6387!$Fu+!#=x'7p!#=x$!s{%!$Dx/!#?,-\f_O2S88!#9=$89!#?,,8:!#?,D!tc%!$G?+S8;!#?027tQ7p!sE+<O1Q!t#=8<Q2LQ89!sS&=!u&'_Q8=!#=u5!#=C17u!#?,C7v!#?,_3LQ3MO2S8>!#>q,8?!#>q53N!#>W$8@Q1a!%ED&8AO2S8B!#>WL8@Q8AO4S8C!#>WLdfgO!#uz%ffc!#>Q~!#>Qz88!#>Q97dQ68Q6<Q!#s>$]!#>Q{!#h1'!#pq'UO1O2O3S8D!#=0?!#hY18E!t%&!s/+!#ia+!#hk'S!#=9>!#hf-fQ10f3O2S8Ff2!s;'gf5!#hI+O4f!sZ'!s:&f5Q6hO4O4S8G!#>+C!#hZ4!#^k7!#hPGQ6v!#gR%!#h=K6p!#h#/O7Q6sO6S8H!#^4`!#fr$7O2S8IQ!#gW&Q!#g4+!%~<$!&7R&O1O2S8J!#gC+8K!#]3|8J!v7'70O7S8L!#Aad!s_;!#e&I!vA&!#bv&O8S8M!tAD!#e#P6Q!#dd>75Q!#ct%8N!#CYd!t3;@Q7>O7S8O!xJ}6v!yX+PQ7AO7S8Q!t<+!#`}N!#D?dS8R!#5ZD!#_}1!$D~$S8S!#_}'7G!$W=/8T!#BX%4Q7KO3S8U!#E#%1DQ1A!#D8$S8V!#_7&Bf<O2S8W!#_D%!#_:$8X!#_:/!}Z$Yf@O2S8ZQ1>Q7SfBO2S8[Q!#^[~!#^[A8\!#Ee$e!#EX%]Q12fb!s3$Q4|!u{&d!#EU%^!#EU%30!#EK'!%jO%8!#^X$Q8_fafeQ30fbf:f<f=fAfZf\f]fOfU!#^Ub7d!#^U>{Q4m!%dJ+N!#EL$!#?{$`Q!#EO,f0Q5qQ!$>53!$=z'!#D-'8>!#Ek%a!sm$!#AF%!%E6&5{!#EA/]f`O2S8!%mo$S8d!#EA-e!$;j;!$=d38AQ8>!s_+fO1Q!sd=8fQ2LQ8!%&:$S8g!s{'zQ8g!#Cn5!#CP18B!#D~C8CQ!#],a`!#],$8hQ1Tf!#dk%8iO2S8j!#E:-k!#],>a!#],$8hO2Q!sb%l!#ET%mQ1a!s|+nO2S8o!#ETMmQ8nO4S8p!#ETLefh!#ET&gfd!#ET~!#ETZS8q!#EWCc!#EW&S8r!#EZ186!#],-!$9rl!#EZ2!#E?@!#[@28s!#E?&s!#[@+!#[R2y!#E?=!#DLD!#BeD!#A`D!#@of!#?vD!#>wf!#>XD!#=d-!#Z}~!#Z}U8TQ!#<|'8VQ!#<T$8ZQ8[Q!#Zr~!#ZrFf!#<3%tQ7[!$m}&0fe!|{&uQ7^Q!#sA$bff!#sA$;f=f>fBf[f]f^fPfV!#Z7b86!#Z7?!#;j-8l!#;j%n!#Z8+!#ZX$!#rr'!#;R+j!#;R%v!sU&!#Yj+7l!#;O/^faO2S8!#l%%8x!#;O-!$P;4S8!%J,&!#s%48nQ8j!sb+{O1Q!sg8!$Ph&8{Q2LQ8!%K,%8!%E9&7kQ8}!#;U6!#9k08o!#;UDp!#;Uba!#;U%~Q1Tf`!#:W$90O2S91!#;U,92!#;U>b!#;U%~O2Q90O!$P|%93Q1a!sy+4O2S9!$P|M93Q94O4S9!$P|Mffi!#;R&hfe!#;R~S97!#;ULS98!#;f3!#;U@w!#;U'99!#;U'1t!$kS$ZjS9:Q2EQ8a!wc&;!s4$A!s4&<!{m&!|s,f0Q8zQ!tT3Q!t&3Q9:Q5pQ!$]K$1@!%I'$!}d1!tG&v!|{%2EQ8!$YC%9=O2S9>!}j1!|&79?!|k,!|6/!|''f0Q8}Q!v}O!uLF2EQ5!u&%S9@Q5p!uO6!u1,Q9:Q7aQ2EQ6!&0b%2S9A!uE;B!u,,!uD6Q9A!uE7S9C!uHb9<!wD$>!to+D!uH6!tk'!uy&7e!w}%7aO2S9EQ!wQ'!w9&!ta`!t[%4bO2S9F!tY4:f0Q9=O2!t`-E!w609=!sh$j!uE+G!w6;H!sg'G!u'7S9I!u-Q5o!t{5!tY&!uC%J!u/3:f0!v`$Q9HQ!t<M!#FJ$9F!#d~-!t2$!$m8G7FQ!$2P&g!#=f$9KQ80Q8!&bW%ff!#34%L!#qC+!&lk$S9M!#Rv'!s8'!&hS%9NfdffQ9Mfgf<fGfHfLf]f^f`fQfW!#Rvb9F!#Rv=!vb$2EQ9!$2G%9O!#>+,!zk't!sB&P!s4$p!y0+Q!$0f1_f!wn$R!#=s$9S!#=s,9T!yW6U!xV0!#ql%S9VQ9P!tT29O!ts$1!tI+WO1Q!sz8X!sz'WQ2LQ9S!tM&!%82&9QQ9!%?]6!#<D19!$0dD9!$0d`2~Q30O2S9Z!#=r-[!#=r531!#=[%\Q8_O2S9]!#=QM!sZ$4S9^!#=QLgfj!#=Q&iff!#Q}~!#Q}>S9_!~/@1GQ9R!#=2+`O!$g'3!$8y&9a!~H/!y|$!~HH8RQ!#^=&h!#^0$8]Q8^!~E&g!tG&b!~E,d!~3&c!~E+!s8'!s-%Q9dfdfhQ9cfef=f?f@fDf]f_f`fRfX!~Eda!~E@Q68Q2EQ8_!z$&e!|p0D!~$2`fcO2S9f!~$&g!~$/h!#\`:!#9R$<!}q3e!}q$Z!}q+iO1Q!sk>i!}n$!#A+$S9j!s='DQ9j!}n7!|@19]!}nE^Q!#Hvac!#Hv$9kQ7]O2S9l!}x/m!#Hl>d!#Hl$9kO2!sb$!~7&nQ7!~7$!#]6M!sZ%4S9!#]6MhfkO2S9q!~:%jfg!#]9~!#]9Z!~7$f!~7,r!#>d/!wI&Q9!&wC$!w:&s!s?$!}M$0Q!sX+@!%:K&uO2S9t!%:K,!s7$u!%:N&v!%=T19v!%:K0u!%:K39w!%:K0v!%:K19x!#3g<5!&xI&9O1S9yO2!tf,!s4$!tc&MQ1N!s7$S9z!tn1!tk09y!tk3!th0!sb0!sC$!#56,10!%-m3!#|U$1O2S9{!%-rI!$Tc-!$Ti&!$^H/8!#_Z$S9|Q5ZO3Q5UO3!#z%+!$UK1!s`09!s`%!$UP&U!sD1OO1O3S9}!#`Y$U!#zS'!#\k@!y@+!y_&1df0!}K%!yf+!}e,0!v_$!sM$!%?y$!sH&O3!#[Y$f0Q1HfjfmO2O1!#7dLi2e!%:b$7!s6$ei2f!s6%8!s6$fi2g!s6%9!s6$gi2h7!%<2$!%2H$h!u8&9sQ9`O3eQ9Yg01[H!#@|$Q9tQ9vQ9wQ!zE?!#et;Q!#3@&!#ek&?Q6NQ!$vt/X!#eP%O2S9~!sM&!s/8!#eI1!$'`7!$'2&3Q8F!$'I$!zB$2O2O4S:0!$'>~!$'>5!$%L$!'9$%2S:1!$'N56r!$&|%!#|o\!$_295O6S:2O7S:3!$#^p!}y@:1!$d}0:4!tn;6O6S:5!$$N=9Q70O7O7S:!v;\=Q7!ux$7!$$+|:1!ua+8Q78O7S:9!t<+!sfF9|!$+P'!#ihY!#i\<!#iS;!$$001!%=&+Q28Q8S!$$,-!$#;+!{&$:f4O2!%Zb/3!#<J$:;f6O2S:!$#l$Df7!#57$!sc'5O2S:=!':g&:=f;O2!#;8&df5Q1vO2!#:90!#jYK!#jM;!#H=$j!#H=$9KQ9L!u%&i!u%&!tk$9q!&$\+fgfjQ9qf?f@fafTfZO=!#70L!#6~$!#6t$!%Cfg!zS]!}6+!sSE^Q5Z!$86+!%DO;>Q4xQ5?!%DOQ4O6!#9U&YQ9`O3!yP&4vQ4|!xy%5gQ4qO2!#ZI57!#J|$Q2EQ9l!#Ig%Q2LQ4[!#C0$:!#bP&9GQ:?!#IE6!#Ge09!#k=D9!#k=cd!#IE$:@Q!$L\$!%~:=!#>X'e!#>r$:@O2!s\%2!uU$AQ85O!&[<M!sW%4!#I9LiflO!#TJ%kfh!#I6~!#I6>Q1GQ4Z!#Hr&O3fYQ1>Q83Q4v!y8%8^!#^N'!y609d!y6+!vf+!wB$BQ9cO2S:C!yK-7!#qb%:D!#P%+:D!x;<:C!x%I!#R2$Q:BO2!tC$!x%&EQ9dO!&agM!sW%4!z;cf!uw&FQ1Tf!'O3$S:G!zEKg!uB&FO2Q!s\$!uB%HQ1a!ss+I!zOPHQ:I!zOOkfnO2S:J!#V#$:Kfmfj!zU~!zUD7!#qf'O3S:Lf0Q9L!%Y0>j!#9N%!$sO%!#<V/7H!$vU-h!%[p3!si&k!si$!{T61af!'Na$S:N!{1&O!{a,5!xh&PQ1T!sN+QO2S:R!{k-:K!s`&S!t%3i!#R`,:T!s~,j!s~$Q1T!sH&S:U!#K}&2Q:S!|N=R!z2In!xY&VQ:PO2Q:Q!z5+WQ:N!|QP!sW$!|Qd!'R4$S:XQ1Tf!&TK$S:YO2S:Z!uHIo!uH&[Q:XO2Q:Y!uH+\Q1a!sy+]!|WP\Q:]!|WOsfv!#8$%S:^f=fr!|T~!|TD:J!#Yw':_O!%aS'i4CAS!%^U$i!s+$A!s+$B!s+$CpB012D!%aE+:>!|b35!%eL&g!|Z5:M!%w>24rQ1Lf0!#T#%S:`Q4{Q4u!#ZD%:a!#F$'Q1T!%$Y%S:!'`9%:!'0G$O2S:c!sN-af3!sN&d!sN&!#ep$O2S:e!~,&4!y+%Q1Tf4!|q&!'TF%!s5%O2O3S:f!~N9!$dK$S:!#cE$!}K+!tK$!zc$hQ1T!sL+iO2S:!#vg':kQ2L!x|&pfsO2S:l!#WA%!zK$m!t;3n!~`,!~],o!~]+!sE%!~Z-m!~Z=j!|8Is!z_&nQ:hO2S:oQ:i!|;+pQ:g!~]P!sW$!~]ds!vx&qQ1Tfr!vx&rO!#<0It!uH&sQ:qO2Q!s_$!uE%tQ1a!sv+u!~ZPtQ:u!~ZOxf{!~Z+vQ1@fw!~[~!~[El!~[,wO3i2j3ET!#Nd$ji2k4Htl!s4%ki2l4Hth!s4%l!~p%i2m3H!sU&mi2n2T!#R?$n!#KW&DO2S:x!~&${!~&'y!~&/!s+$!w<$z!}[&z!~'+{!~'/!sO,|!sO&|!~++}!}V'@!}8&:z!|<%:|!}w%~f?!}y34m!%v+$;0!}?,ofrO2S;1!}?-;2!}?0:]!}8+:!#oK&Q;2!zt?:hQ!uR%!#mM';3!zc?r!y2%;4!},$!sb%!zc$;5!uF$!}&M!sW%!}&dr!}&%;6Q1Tf!'e3$S;7O2S;8!uK/9!uK<:nQ;6O2Q;7!uA+:Q1a!sr+;O2S;<!}%M;:Q;;O4S;=!}+Mwfz!}+';>Q1@fv!}+~!}+D;1!}++;?O3e!|C$j!s+$k!s+$l!s+$!%yh$mfkf0f[f2fQfMfLO;!s<$!%q/$i!sN-!%z8&gf0fWf`f]f<O:!sR%f!%z:I82Q5gO!%z,$|Q82Q:Lf!$-l$!#G{69b!#Gn51cfk!#]F,!%?7'!#<_%hQ!#Gf6!#GQ-m!z,&@Q:QO2S;A!#:q'!#G<,!#G&':PQ!#FqI;A!#8sE:VQ;@!#Fg/;B!#FgQ!sW%!}+a7W!#Eo$!u#F[Q7W!#FF/;CQ!#F<P!sW%!#:`G:^fuf=!|H~!|HA!#Eu+!#Em,U!s+$V!s+$W!{5$!&$4,9L!za9j!za-5i!za'9b!{O0:`Q:aQ:cQ:eQ!#D27;;!#8\';8!zA+!#CA&:k!#Bd8!#6$1;<!yrD;=!yd`!#E^$9!#6l%D!ynIs!#9u$!sU$!yn%EQ1a!sl+F!yxPEQ;F!yxJvfzQ1@!yy~!yyBwO3i2o3ET!#hs$oi2p4Htl!s4%pi2q4Hth!s4%q!z>%i2r3H!sU&ri2s2T!#lN$sQ:xQ:yQ:{Q:}Q:~!#IB+!'{6$S;GQ!#IE0q!#5Q%HQ1T!sK+IO2S;J!yt&S;K!yt$!$JE2!#@Q'qftO2S;L!#@Q-MQ;!&Jr-!{u$GQ;L!#Y3+f0f@f@n0112S01!sJ%pB212S!{\0;KQ!#AF';0!#A->;J!yzF;4Q;HO2Q;I!yz+NQ;G!#6kO!sW$!#6kW!#Bd::o!#BR-O!#BR%!{QL!sW$!{QH;>fy!{Q~!{QD!#?`+o!s+$p!s+$q!s+$!&1A$rfhf0fUf2fHfDfC!#?`5!&1i0df0fQf_f\!#?`P!sD-!&1k,i2t2M!#o,$t!#6z268Q9OO2Q!$DC-68!$D8$9XQ!$>LA!$%~%V!&43+Q9J!s3/@g01\mS;P!&/_&O6Q9;Q;P!$MB&O6Q8fg01^RS;Q!$pw$!$&\_!#sp2!$%AD!#~sD!#}+D!#|eD!#{q,7@!#{ErS;R!#{H<>Q4rf3O!#zi&4uf5O2Q:<O2S;S!#O~'f4O2S;Tf8O2S;UQ1>Q;Tf:O2S;VQ;T!#zFjS;Wf0Q!$e`'8uQ1LQ:!+;>$fcffQ:IfGf]fPfVO<!#v|LS;X!$owX!%6VE!%L&'!%xj1[O1O2S;YQ6P!%N+1;Z!$1z,!sk+NO3S;[Q!&%~5DO2!$28+;\!sc&!s/,Z!$2/<!%L|~!%L|'!$,I:0!%4sA{!#|a1S;]!$,s|6y!%4E'2O7S;^!$qFC!%N<D?!$qFM!$4:j=O6S;_O7S;`!$0&N7C!$0j&;a!$ru~!$ru0i2u4__p7!s4$u!|mH!%O,$1>f7Q1Lf6!#\g&;b!#3y%9O2S;c!$0E&Df;O2Q8WO2S;dQ1>Q7Uf>O2S;e!s3&@O2S;fQ1>Q8YfBO2S;g!#]~&cQ1df8Q1`O2f9!t3%h!#4v=!#56N!$t1M!s+$u!#5K$1LfeQ1QO2!#5U0G!#hI%!u,$:IO2Q:IfcfeQ:Gfff;fFfGfKf]fPfU!$t8Q4O6Q5wQ;QQ5vQ4I!wL'!'3u,1f0O2O2g01`6S;i!#8Z%2O2Q::O2S;!&Ox&;iQ::Q4r!tv+1H!&<3$!$48&S;kQ;j!sC,3f2!sC,g01`Of!&OtBSi2v1!y|%vS;l!t|&;!&O|$S!s+$vS;m!%_@`!#8@<!#7S'I!#7S%nQ6RO2S;o!#7/&!s/7!#7A:!%$k~!%$k+!#7AY8J!#7A3p!t9C!#6PD!%%:D!%EL]I!#8,'>O7S;q!#7cCB!t[Z8PQ!#6~$r!sg'g01a4!v29a!#7BGD!w--s!#7D~!#7D0!#7<M!%'D$;bQ!#6y+?Q10f6Q1@O3!$?h$>Q1Df<!#6G$tQ!#7$%M!#7$$u!#Dv+9O2!#7/$vQ;iQ;h!~q&4b!s`%w!#7%~!#7%A!$mH$1Lfc!#7+$83Q9LQ1LQ84!#7%-85!%_N$cfg!%_N$<f>f?fCf^fP!$m/Z!$@tG;RQ!#GF37`fcffQ7_f>!#G>Vx!#8R$zQ;Q!&UA$Q;x!#67t!#FV2_!#G1'yO2S;z!#6,&!s/7!#6?~!#6?D!#5N~!#5N+!#4]f!#4>+Q!#Ci~!#Ci2!#3KY!#3$$;uQ;vQ!#BU~!#BUF7[Q1Lfb!~R%!#BU'7]!~R/7_O2!%7i7]fO!%7gS4O6Q8bQ;QQ8aQ8AQ;lQ;m!${4N!}4O!%xb4JQ10Q;Y!$[w%!#QO-{!}i-nQ!}S%!%BI&!s/,{!#P~~!#P~E!#P5D!#OD~!#ODN!#Nb,!#=o~!#=o]!#N,$!}J&d!}J$fQ;gQ!#<v~!#<vF1Lff!#<s%0!#<v+9M!}J/9N!%'%9^fQfV!#<vY;X!$Sq,!#cx$!%Av&!%VO+!s7&5tQ!%N7A8rO3eQ5r!#cy,67!s3-7b!s3-5o!s3-!tO7!'>@'!%ut-1!&7#'c!$x\$!'=a,!#B4$!#h\2!'=b'!%u/'!'=0,!$yH,;}!%v'D!tB'!'=24!sd7!':coeQ4!&~B+iQ2Hg01aXO6Q3=g01c=S;~fXfWQ35!#B;G!#gB5!$p{,!#4[:!#Z];!#^9@!&K<$!'+v$!'`N'!#Z?%<0O7S<!&,8+<1!#32BS<!'Kw$!$Bz$2f!s{-S<!+q=%::!';;%!'ae+!}n/S<4f0f_fLO2!|CM!vv~!vv`[!#Mf+<!%m:+<5!vfE6!z{$s!vO0K!vJ57f0f^fKO2S<8!vMq!#7R8!#nsT!v_^^Q!&X,-<9!#=GC!$oYO:4Q:2!$ni?:5!%u~$!tDB!$nf<0!sd\:8Q72!sd-<9!#=CY!#=75S<:!#<w9!$Mi,!+`z%!#q?&4!}r&;f5!s?%>Q;Tf7O2Q;c!s3%Q7O!$lZ?!#q4IS<;f0Q81Q12f^!%A5$<<!#U:%]Q1@O3S<=Q82f^faQ7of=fXfKfQO;!{dMO6O6Q2sQ;~f[fZQ2m!#3DG<2Q<4f0fbfR!#4Hs<6Q!~$$afQO2S<>!t,s:Q!vt'<<Q!v],90fF!v][1Q2hQ1uO2g01GV!s3%!$p/g!$opF!#:M$u!#:H'!$oI;9u!$oAN!#XIP!vk,Q12Q9R!$sx,!v{$Rf7!v{&!#XVM!%&zr!&0C1!&Ff'\!&Ff$!#x_&!#N4$<?!s]&<?!#Mo-!#8;d:2Q<!#5bE!$$Lq!y`@9|!#h#0!#6\k!s+$!$}==>f3Q<3O2Q;SQ;UQ;VQ1LQ1df4!$6|%Z!#6Df!s+$cf0Q7[Q!&[i14ZO2f`fcQ4Zf9fZfMfS!z_O!s+$!${W%O5O6i2w2Hx!s6$wQ3rg01JOS<@fZfYQ1x!#6XLQ!#5LNS<A!#6VO`fP!#7ZNS<B!#6VO7\Q12f]!#:L%CQ4oQ5gf]f`Q8ifEfWfJfP!#6`NS<DO6O6Q3qQ<@fWfVQ2j!vhO!#D8MS<E!vhP]fJ!vhQF!vhS!v^05~f<!v^WG!#:C$!+@7$kQ1yO2!#:K&L6!s8%Q1uO3O6Q1aQ3!$d7$g01L[S<H!s6%!#6|IQ!#JtW!&5r^!$&m93O6!#6`-!$,u\p!%,=G!'$9%!#w?+!#6<I_S<I!#5g&2f!'V{$!#LS$f!%2z-Q8SO2Q1LQ8!%HV$!#5k3!#5_&_S<Jf0Q<Cf]fXfJO4!y=M!xm+k!$a/$<H!s1%!zpIIQ!tG$7\f`fYfP!tGU~!+Ko%g01M>S<K!s5&!sA%!+Q=%<K!s0&!{4%21!zz$!+ig/g01NcS<L!#3-&<EQ<FQ!{h,21!{S$!sZ0Q<L!#7G&<AQ<BQ!#3w%2BQ1rO1g01PIS<M!,Es$g01R1S<N!s4%!t-&!vA0!#Cd-!vM-!#Sv~!#Sv6^Q9}!#P=,!&#J+<O!#SvDPQ!$Tk$!#Sv%Lf1!$s]%!#Sv0Qf0f\fI!#5ZNO6S<RO4!v}&GfZfYfXO3S<SO1Q<M!s6%Q<N!s/'!wW$!v~G<PQ!t^$_fO!t^ST!t^%9!x]'SUS<U!xO'!t{&9Q!tp%U!tg'T!#bn-FQ<SQ1rO2Q1GQ3~!$O}+!$J</!$I@&11!#^s%!$I@1!s+$q!sL?!'UE'!$cp%!sxHl!sxHr!s+$Wi2x3Hs!#C>$xf!'[V$3i2y4pk_si2z4pk_Ei2{4pk_Tn30!$22+3112y12z12{!sd$!'l}$Ci2|3Hs!#D=$|!sw'!s_@!$M$$Ai2}2H!,6G$}!s+$!$M:$Bi2~2P!$f$$~i302PApB013!uh%s!s+$Xi312!u;%3!&~s$!'nO$Di322!tZ%32o").
Qed.
