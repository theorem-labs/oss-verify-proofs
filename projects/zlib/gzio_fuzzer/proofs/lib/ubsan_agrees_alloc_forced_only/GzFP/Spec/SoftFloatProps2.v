(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/jsoncons/fuzz_json_cursor/proofs/lib/CJ/Spec/SoftFloatProps2.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 4 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)
From Stdlib Require Import ZArith Bool Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzFP.Spec Require Import SoftFloat.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzFP.Spec Require Import SoftFloatProps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_SoftFloatProps2 () := KReplay.lz_vm "#$7xI47Corelib7Numbers7BinNums1Z00K!sD+4Init5Logic2eq01I!s@19Datatypes4bool00C:9OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only4GzFP4Spec9SoftFloat8is_neg64!t2~5shl!t/~at5add!t/~at5ltu!t/~at5mul64C56Stdlib6ZArith6BinInt1Z3lor!sC<6shiftrK!z;?2!sD=8positive01!sKG3!sKG2!vI~6zext32C!|B<negb!vh>t!sC>add!sC=sub!xp~5mk128!vV~6INF_HI!y=@1!tN~:mul_finish!wd>ebI!#5}:!#5]~8mul_core!t2t?!t2+Props27mulc_p4!t7~!t7%8!t7$net!vo83and00!wO<2le!wN9or!s\>3pow!sy>t!s_=mul!sC<7div_mo!}P=>pow_pos_nonneg!u/84True!u1>:pow!sf&K!#3`;list01I4!sj&9micromega:ZM!s1';!t#%!x@$00I!srA0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula07!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr07!sIE!#;7=1N02!t]D3Op2!sk/!v881!vw<8B!uE&C!yh@CZ!sT$Checker_soundK!#D`@1!sxA=!sx0C!y|<4f!xg5!|]%5Fals!|^?3div!#@@<modulo!sF<=mod!~/$b!ub%!wMG5C!#5=7not!t5Aneg!t5%!sM+5!s{$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#3IA!yp7!#3I:!zDE5Psatz06!sOK2!tl<3nat!sEC1!t5K5!sOK7!v+N!tLL4!~\>3Pol!~Z@Z03K!{{<1t!sDB2!#5AE8!w'<6option!slH5!|%I3!#5`D2!sIE!slF5!u&F6!}^88eq_ind_r!#AMs>!#AM09f128_pack!#D|}9mul_round!#IF~wrap!#PB=4la!tN~at6MASK48!#B0<mod_unique!yPE4!yPF3!yP86!yP%!yN~!yN%mk128_val!#4\M3!td~!td$<lor_low_high!t;~!t;,high_low!t;~!t;$;land_mask48!t:~!t:%shl64_small!y^~!y^%!}l%_id!#Og~rops2?!#44'_exact!t?~!t?%@!#U8+!t@&!#O9;add_0_r!~0<sym!#FaA2!#E4<leb_g!ue~!ue&:shl1_words!vy~!vy&!t5$_of_aligne!#5F~!~K%!#g>&_val!w1Ale!sF>tb_lt!}w~!}w%add!}w'!yM=prod!#k2>!sF$0I!tz~rops6packed!#]d~t8f128_!#YJ>4lxo!#BJ~!ua$7T_split!#f%;3or!#e%~4hi!#k{~t4lo!#kz>eq!uS~t6ABS_HI!y\~8QUIET!t2~oat7QNAN!t1~oat=norm_denorm!#4y?tb_g!#f~~!#f~$8xorbit!#k1u!t83<!#g#&_val!t<~!t<%=!#iN%!#?Ry!#3a1:pow2!#3d%!x@;9mul_assoc!#=5~!#=5$!#mU&_resta!y]v!#;82hiword_frac!t:~!t:0sign!w3<;!#y{$_lx!#zH=9mod!#H5~!#H5,!#>P$!{_w!zH3!v<&exp!t9~!t9$<!#Wb'_loK!t;~!#@6-1!uL~!uL3hi!#hZ'4Bool!s'$:orb_true_!yo=7eqb_neq!#VDE:!sJ<!#ng$!#_^F1!$#c<andb!{C~!{C%lxor_eqb0!t8~!t8$8l!t7'!#j{7iff!~o=!ts$!#vP&!vqD9!vS~!vS%inf_hi_eq!~p~!~p0abs".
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
Proof. ltac2:(KReplay.run1z (kr_t_SoftFloatProps2 ()) [] "##;Gp%1p'2g0000S10Q!s%7g000N!s-&hS11!s1%1Hg002lS12g004MS13Q!s%7g005nS14!s1%7OS15g0090S16g009MS17Q12f2g009mS18g00:KS19Q!s%$g00;0S1:O1O1O1S1;O1S1<O2S1=Q!sR$;US1>Q!s%0!sS&!sW%?O1S1@O2Q18Q!sO3!s%b?!t6,!s$/S1A!s?9!s$-2S1BQ17f3Q1@O2S1CO2S1DQ15Q!v+%1Q!u[%E!sF&FQ16Q17f4Q!uB+A!sm%GO2O2S1HQ1DO2!sg$BQ!s;%Q!w:$Q1HQ!w8$<:S1I!sm&1!sh$9!uB-9!vU0O1O2Q1=O2O1S1JQ1If4O1!t7%KQ1H!t+/K!s+$!s2%5Q1IQ1EO1S1L!s[+S1M!s@$FQ1C!si%NQ1M!sg,N!sD$!t3$3!t3'OQ1NO2!s2%PQ1K!t?%6Q12!t9-J!u^$S1Q!ul'!tt-RQ1QO2!vK&7Q1R!s1$!u-/P!ss$!s>'S1SQ1P!sF/S!vI%!{0-5Q1L!tA&T!uH'!tA-U!tU,!u>+V!tw'!up&W!t`&2!sz'4Q1UQ1T!tE&VQ1U!tR+WQ1V!s3%!u0&S1XQ1S!tr/X!wB-O!t~-!tx%!yj$Y!tx,!td+Z!tT,4Q1ZQ1Y!t40[Q1O!t2,[!sN$W!vF+\Q1[!sP']Q1X!t^/]!s/'\!s/'2Q!t<&S1^!tf'!tX-_Q1^!s0%`Q1\!s0%aQ1]!s0%b!{k$O1Q!#3x&=\g00>:g00>WS1cQ1cQ13f6f5O2g00?4f0!{>'!s%>;O!}Z$d!}J3S1e!te'f!sm$:!z|%g!sz'e!sL%hO2O1g00?QQ16f7g00A2!tN$BTO2S1ig00C2S1jf7Q1gQ1bQ1aQ1`Q1_O6n010!s#$2000!uM,DXQ1hQ1fO2Q1iQ!s`%f!{U'b!tZ,!xM$a!s6$dO1S1kO!{}-a!sN2`Q!sF1`!sF2_!sF+2!s3$!sC'!tt3!s4-101S1l!ub$E5S1mQ10Q1lQ1lO3eQ!s5$g00EOf7f6f5f4f3f2f1f0O8g00G3!s=&0g00H\!sD'O4O5O3ei205scalepB0120i216bSigLo!s6$1i22!s6$Hi!s6$2i236a!sF,3i24!s6$!sF&4i254bExp!s4$5i264a!s4'6i276sign!sR&7o").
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
  ltac2:(KReplay.run1z (kr_t_SoftFloatProps2 ()) [] "#,gmp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000S10Q!s%=g00JFS11g00JaS12g00BTS13f9O2Q12f9g009mS14g00;0S15O1O2O2g00K=S16g00E5S17Q10f1Q13O3Q!s3+4Q!sT$3O2Q11Q!t%$KWS18Q!ss%US19!sH%1S1:!sU$9!s%+g00:KS1;Q1;!sJ+<O1S1=!s2%>O1S1?O1S1@O2S1Af3!tb$L4S1Bf3Q18Q!sy&;Q!sR%CO1S1DO2S1EO2!t`'Q13f8O2Q1Bf8!sZ-9!s%4!tP&FO1S1GO1!s4%HO1S1IO2S1JO2O2S1KQ!s%,7!vz%>WS1LQ!s%$g00LPS1Mf<!t9@!uf,NO1S1OO1S1PO1S1Q!s<%RO1S1SO2S1TO2Q1Mf;!su1!td$UO1S1VO2S1W!ud%Mf:Q!tu'X!xJ%M!uj,L!vI'!s%+!w2$Y!t@%ZO1S1[O1S1\f7O2!s$$3!v\&!wD$]Q1]Q1BQ1LfBfAO2!t_-!sb$^O2S1_!w;,!y/%!v1%?4S1`!v?%fCfBO2!sg%!t]2!s%+[!wC%!s$'S1aO1S1bO2f;O2S1c!zs$Q1c!v+'a!sL%d!zr&LmS1ef=Q1Jg00MNS1f!uv'\f<!vH%BQ13Q1:O2S1g!u[%!sF&=O2S1h!sI,!vY+\f>O2S1iO2O2pB1000!s+%!sd'!sr$jg00N6S1kg00NRS1l!sd,?O2S1mf1O3pB0000i202HapB0120Q1jQ1k!sp'!tA%mO2S1n!t:-!sN$!u@%!w1$oQ!u1,!s7$p!u&'_!tp1S1q!t/'!t^%^!tT,!tN%S1r!tQ1_!tF1S1s!tI'!zR$t!tI-S!vJ,T!tF3u!tF1S!tF5v!tF1T!tF3w!tF'!{M$x!tF-V!tF,W!tF3y!tF1V!tF5z!tF1W!tF3{!tF'DO2S1|!tF-D!tF,E!tF3}!tF1D!tF5~!tF1E!tF2!xQ,IO2S21!tF-I!tF,JO2S2!tI123!tI1I!tI424!tI1J!tI35!tI'@O2S26!tI-@!tI,A!ui227!tF1@!tF58!tF1A!tF39g00O6S2:g00OVS2;O1g00PBS2<Q!s3'bS2=Q10!s3$Q@S2>!s3+^g00RBS2?!s8'RmS2@g00SLS2AQ2Ag00SlS2Bg00TLS2CQ!sQ&Q2@Q!sG$Q!sB$U0S2D!#7t$U[S2E!s1%V>S2FQ10!~=%2Gg00VaS2HQ1HO1O3S2Ig00W?S2JQ!sN&3O2S2KO4g00WfS2LO7O6S2Mg00XF!tI,BO2S2Ng00Xhf0f2g000Ng000hS2Og00YZS2PO2Q17Q!s6$Z:f0f2O2Q2PO3dg00Zf!t;%f1O3O4S2Qi214__ffpB2121i228__varmap!s8$2i235__wit!s5$!#=U%Q1JQ13O3S2Rg00[E!xB'Sf0i247__arith!sX$4i256__sat0!s6$5i26!s6%1!s6$6i27!s6%2!s6$7i28!s6%3!s6$8i29!s6%4!s6$9i2:!s6%5!s6$:i2;!s6%6!s6$;i2<!s6%7!s6$<i2=!s6%8!s6$=i2>!s6%9!s6$>i2?7!t^%!to%?i2@!s7&!tp%@i2A!s7&!tq%Ai2B!s7&!tr%B!#@e'=Q1LQ1M!#97$[bS2Tf=!#<G%g00\?S2U!s7+O3g00\_S2Vf>!vo$!|S%hO2!|P-i!|P,n!#952!|M/LQ1\f!}6$W!|W3!#8r52W!#:'/!sK$oQ1qQ1rQ1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1{Q1|Q1}Q1~Q20Q21Q23Q24Q25Q26Q27Q28Q29Q2:!}2$Q!}:&Q!}5&Q!}0&Q!|V9Q!|Q$Q2Kg00]FS2XQ2IO4Q2LO7S2YQ2NQ2Q!w1$!wY%!wN%3Q22f!w{%!y2%!y$%!xv%!xl%!xb%!xX%:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$!xD$!#D5%Q2U!wk$O2S2Z!wY%2Z!x6&Q1ef?!s2$g00]mQ2RO1!x}&@!x}+Q2Tf@!sg&[O2Q2U!s5&O2O3!x?&2V!s:&Q22!tH0A!s_&\!tH&\!s`&!s^%g00^F!sJ&!yB$!}R$!sh%!s4$2UfB!sh&]!#A7$2]!sI$!sh/m!sJ&Q2R!~B&2TfC!s{&3!tr'g00_S!s='!sP,UfD!s9$fD!uC,T!s:&!sG&E!s3+!#B3-!#H;%!#B$0F!#BH-!#A},GO2S2^!#A}4!{n4HO2S2_!{nG_!{n5!tl%!#E7$PO1S2`O1S2aO2S2b!tx,2a!tq2!sH%c!#;+2d!tm02a!#;+4e!tf0!sh0!sF$f!ta-QO1S2gO2S2h!tY-!s7$i!t\1!s:$j!t\3k!t\1g!t\5l!t\1j!t\3m!#3/k!#Ps0`9S2nQ2;g00`YS2og00aES2p!sD%anS2q!s1%bWS2rQ!s%-g00c6S2sO1O1S2tO1S2uO1S2vO1S2wO2S2xQ!sn$Q!si$Q2vO2S2y!s:1uO2S2zg00cUS2{!t8%d>S2|!to$!#NG7!s%~!s%aU!#Lr0O1S2}!s93!s$US2~!sGB30O1S31O1O2S32!vx'sO2S33O3S34O3O!s/$5g00dgS36O2S37Q!xf$Q2o!wX1rQ2wO1S38O2S39Q!xx'eSS3:!s1%f<S3;!s1&]S3<!#Rw$2S3=Q2yO3!su1tO2S3>Q34O3S3?!tV%@Q!tQ%A!tQ&!s/,7!#:e&!u%%O3Q!#E%+g;S3BQ10Q!s+$g00gYS3CQ10f3O2S3Df4!#;:&O4S3Ef1Q!sU-!sA'f4Q!sZ%4O2S3FO4f2!s\,O4Q!#E~+h7S3G!#;y7!s=:2Yg00h[S3HQ2A!si$i=S3I!sR9!#<{CiaS3Jg00jHS3K!{s$;Q1N!w-%L!#=8%!smA3LQ!#=e-O7S3MO8Q!tm&Q!uSRM!s_+!tCA!tz%FO2S3NQ2!u8$kS3O!wx%kNS3P!uY$I!sP'5O2S3QO3Q3LO3!ty'!ttE!vuWE!s+$GQ2HQ1?O1O3S3RQ3JQ3N!vnIN!vn$!sl/C!sl%S!w%+!u-Bg00l1S3T!u3U!xr,!|z&UQ2JQ2K!u0I!sS%!#L]$4!si+V!u,6!vvcQ!v0%W!vv$Q!tlIQ!vv32`!sl%X!zy-YO8!s$%!#Ej:i2C4__x1pB012Ci2D4__x2!s4$Di2E4__x3!s4$Ei2F4__x4!s4$!v3%!s%'!#D-,f4O2Q1Bf4!#Cz/Q2S!#E9%4!#E9'f2O2S3Zf5!#E%,!sl&A!sl-!#BQ%6!sf,3O3S3[!s6,!#eo2Q2j!sf,2c!#B_2!s+212C!s+$D!s+$E!s+$Ff0fCfYfXfDfHfIfUfVO!#Hi$4!#Ho^i2G!#NF%!sm%Gi2H!s7&!#J%$Hi2I!s7&!#J4$Ii2J!s7&!#J?$Ji2K!s7&!t_%Ki2L!s7&!td%Li2M!s7%2!#K2$Mi2N!s7&!xh%Ni2O1r!s1$Oi2P1q!s1$Pi2Q2H!#P/$Qi2R2H!y8%Ri2S2H!s`%Si2T2H!s}%Ti2U1H!s1$U!w>+Q2T!#Jz%S3!#It%3\!wJ&Q2[!yB$\!#5'$lUS3]!yV$LfIfHO2S3^!s5$!#Hq$!#5Q%1HS3_g002lS3`fG!x[$YO1S3aO2O1!sM+=\S3bg00>:S3c!#eU%0Q1`fHQ1bO!z#$d!}z/e!#GX&!#e#$3fO2O1g00?QS3gg0090S3hQ1MfKQ1_O2S3ig00A2S3j!#J}$2S3kg00C2S3lQ3iQ3efGfFfEfDO6n010!s#$2000!tq,DXS3mQ3fQ3dO2Q3kQ!s`&dQ3hQ!uR+!tn$g009MS3nfFQ1^!u4%o!sL&F!sL,Q3nfE!sG+p!sG&E!u]/qQ3nfD!sJ&Q3`fD!sD,!tw3!s4-101g00m3S3rfK!vl$!#iI&JfIO2fHO2!vu$fBO2Q1`fCQ1AO2O3O3i2V1zpB012V!#3#,!#jE-f!~+$2f2Q!#i<$S3s!~$&2f5O3S3tQ!y,$f6!x{+f3f6!#WX&Q3lQ1MfQ!w]&uf6f1!~r$Q13O6Q3rfQf6Q1`fI!tb$S3vO3S3w!#3g&i2W3hh'!tp$WQ!t:6!w\$uf6f8f0!s|,wO3i2X3hl!s`%X!s]%g00n]Q1MfP!t\&x!wJ%g010BS3yf5O1Q2gO2g011dS3zf7g012BS3{O2S3|O2S3}f6!t5&5S3~!ui,0!tC$!vh%S40!t?%Q3g!t0$}Q3xO2f6O2Q!sA'f5!u9-!sL%!x}$0!tO$Q3zf8Q!tE$4!yP$uO2f7O2!t3-!t0&1Mf5Q2jO2S42!sx5f0Q!sfB2Uf7!sf&3!t`61Mf6!sE&4f0!sp9g013d!sl$!#pi+`!s|+!#f;&2^O2S4!#f;,2_!#T37IO2S47!#8R2S48!#T65JO2S49!#Ps34:!#T9549O2S4;!#P~14<Q2bQ2dQ2eQ2fQ2hQ2kQ2lQ!#Q>lp-!#<`$!#]M1!#Hl$1O2S4=!#]R'!#D4:Y!#@G+T!#DVlKQ3Jg014HS4>!xc$QQ3WO3S4?!#@^G4?Q2XQ3W!#@K+4@g014kS4A!s]7f3O6S4BO7!#@j<!#@b&Y4__p!#@p$Y!v^&!#>g'0!#>g$0!#:C%S4CQ16!#]d+1`f1!z8&!#ov%4D!s6$O2S4Ef!#Z+0!#?/$Yf!t,%B!{$$`fJ!sf&FO2Q12Q4F!#]b%fJfKO!#<^$!#aEw!s+$G!s+$!#==$I!s+$JQ46Q48Q4:Q!zl~!zl&!zi7!z_-!#F_CJQ3O!s2$P!s+$WQ3VO3Q4?!#Lb'!xiAQ!#6N,!#EM$!#3[+!#:Y$0!x;&O3!x0%f0fJO!sp%!w[~!w[5O!#F^%Q45Q43O3g015OS4G!u8$`f8!yZ&H!#6R8!#5s$!{2%MfR!#:,$4IO2f8O2Q3rfRf7!zI%!#=?$S4J!#8F2LQ44Q4HO2S4K!t32f0Q!sr+!s_73uQ4KO2S4L!s_/f0!sW<1MQ4L!#eW$7O2S4M!wn/!sW-!#88%!uC$N!#88+47!#88'!#7#/000S4O!#7~5!tk$P!#7~4Q!#7~6P!#e92S4R!|50!|%/!|A0!|5R!#dU%\O2S4S!#gz,\!#:f2!sH$!$#Y24U!u_1\!uU5V!uU04!$#Y24W!#cf:!s%&!#^#13:!s+$=Q3>O3S4XQ33O3!#]%$4Y!sS&4Y!#\x-!#:<+!#\@,3Ff2!#:M%!sa$ZO4!#\b+!s=$5O2S4[f3!#]-,4\!#\S+!#Yb;!#U_H!$4m'4]O2S4^!#3k22IQ3UO3Q3N!#3k+!#YMB!#W@\NO2S4_!#W;M!sS%!#W'6!t=A!#6E-!s2/Q!#W/0ZO1O3S4`O3!sM1!t|%!vZ&2S4aQ3WO3Q!#>$%U!s4$O3O3S4bQ2I!v]&!vy-!tA>[!tA%cO3S4d!sJ&4aQ3R!yY$!t0%4^!s6&!#^%'!#>4B!s+$D!s+$E!s+$Fi2Z4__x5!s4$Zi2[4__x6!s4$[Q!{d5!#V]'LQ3Zf3!$83$!#W+&6!#W+$4e!s6,!#W++S4f!#5\%!#X9%LQ1Mf2Q!$8B$!s3$!#ni$Q1`f4!#9w&2!#5g$5!sJ&!sZ&4TO2S4g!sZ%1A!sN%`f6!s2&!#LF&!#Wt@!s+$Z!s+$[f0f]f^fLfMfKfffPf[!#X$/!#;5~!#;5,!s+$K!s+$L!#;?&MQ3wO3eQ3gQ4Lf7O2g015k!s2$Q4NQ4OQ4QQ!#72y!#H/0!s%%Q!#5b3g017US4h!#kq&z!#5Y$!#5x+!#l3'xQ2{!s/$!#qG&2}!|F%i!#6<%jO!#6;&O2S4k!#6=&k!#6=H!#5o,lf1Q3D!#5tD!#IIV3VQ3JQ4a!#4G&!#HW96O6S4m!#5}E!tQW!#dA$U!tQB7O6S4n!#7PyN!#gZNN!#7E1S4o!#k\wK!#gQ/S4p!v9;8O6S4q!#8vJ!s~%4b!#6f,!#6jV!s+$Yi2\4__p!#gt$\i2]4__p!sZ%]!|u9!#[q0!|@$r!#fJ$!#Nn&3!#XG%!#71'5!#71%s!s6,!#71-t!#hh+!s6$u!$O0%Q!$'E%Mf4!#7?'4!#6Z%!#OF&vO!#gaU!#Oj$!s+$\!s+$]f0Q12f!#b^-4wQ1BfKQ2!$Ho$fIQ1dO2S4xf[fKfIfdfFfLfYfZO!#6j$!#P-~!#P-5!#6k9!#P-~!#P-8!|?Q4p!#p@G!#x$,4y!{|+4y!{LCS4z!za-3f0O2S4{!#V;$!#oR$S4|!sE,!xV$}Q1Bf1!sE+~!yQ/S50f0fJfMO!t5%!#P~~!#P~44O6Q3hQ4KQ3uO2g018AfQQ4KQ1^!xo~!xo5!$<-aQ3!#wH'^O2!#UkAQ1p!$<-~!s+$!|_~!|_G!#aU9!|b_4BO7S51!|8,p!#8^GYS52!#_S+4{f1O2Q4}!#^m4S53f0Q4wfdfZ!#^N~!#^N<!#5F~!#5F4!#E,3!$2j,!#Dc019!s%~!s%V3!$5g?!s$gS54O1O2S55!$5n,rQ38O1S56O1S57O2S58O3Q35!#V|&59!vf9!sk+5!sL$:O3Q3@!s[+;!s[&!s/,9!$5\:!#HO0Df2!$5315Q4[O4S5<!#Wq-Ff5!$596!#Hnt!#D3+5=!#;GC!#6,+dO2S5>!sa+?O7S5@!#F%}!#V@$=O2S5A!#GqG5A!#=E1!tkC!#Y-@!#[/64aO3S5BQ5A!#[2L!wnWRQ3JQ4^!umH4^Q2XQ!$53LQ!#K#-!we]!#Z?03WO3S5C!#Yt&!#[4$O3S5D!x%IDQ2XQ4`!u:+!#Jf&!#JhYZQ1!#JF>0O2S5EQ12f!{>'FO2S5G!#Bk+5O2S5HQ1Bf5!$,t$5IO2S5J!#JR+!$3[&!#J~%S5K!$Rm+A!#K8$Bf6!$3U%S5LQ4f!#s++4v!#f2$4vQ1_!#JSA!#ZFCf0fJf\!#J$%FfMfNfXfYO!#;6$!#nS~!#nS5!#DS%!#m0$g019nf6Q4HQ2g!#DS~!#DS|2g!#DSD2i!#DS~!#DS-S5M!s/$!#DV~!#DV~!#DV,5=!#DV%N!#DVUO!#DV+5Ef1O2S5P!#DY9Qf0Q4xfIfF!#DY~!#DY~!#DYN!weV!$'b+4@!wFCQ10Q4CQ4E!w0/f0fKfL!#QJ~!#QJ;6O6Q2U!#{3%f0O!t@%UQ3|g01;[f7O1O6Q3`f5!$5m&=GS5R!s5$!$$d/!|f3!$%#~!$%#15OQ!zc$12fHQ1dO2fHfEO3S5S!t[$!$'p~!$'p~!$'pC!#3W&!#L??2~O1O2!#IQ,s!#Id$TO3!#yD+!#HT+!#QueBQ5?!#d&J5C!#EG0!#4lG!#4i'f1Q5F!#}Q%M!$2S%Q1J!$2?:!#@L+H!y:'!t'$!}$~!}$65O6Q!$?O$g01?3f5!$2;~!$2;Q!xX:!#Kk,!#`BD!xE$GQ!#__0f0!w6$!#58~!#58:2O6Q3~g01@]Q3xQ3}f6O3O6Q3lQ3xf5f7!$CU'6g01BN!s<,!~%~!~%;!waU!#>;+5=!|MP5PQ4r!|75Q!#64~!#64:O5O6f3!#9u$012U!s2/i2^4Hpe!$I=$^!s+$X!s+$Wi2_2pe!s2$_Q!#Kn'3sQ3tQ3t!$5+&!xU&4f3!$K9-Pf5!$Pz%AO2S5UO3!#}n3!v7'X!s+$W!s+$_!#ok+B!%>j-B!#oh+!tF&2!#OD$_Q3`fHQ!$RZ-Q3bQ!$RP&Q1LfKfJO2S5V!$Lq%!$RZ$5W!#nz,5XQ!$RM$!$98%1MfL!$9#$5YQ!$R>+5ZQ3lQ5YQ5XfH!$R;$!$R98Q!$R4$5WO2Q!s[,W!$KF%HQ!$Qf/G!$QB'oQ3pQ3q!$Q<@Q3rf!uP%`Q1LQ5VfIO!$Q1%C!$&#$D!$Q1'f@!v]&C!vj%!$9d%!$KL,!vC'Q1MfJQ!%>n&IQ!%>S+H!#lX%fG!s6%F!$Ji/0O!%>''!#Qu-!tn,1LfNfMO2fL!tt&S5[!#G5$\!#tb$5\!$RT%!xF6L!xF@OfNO2S5]Q1`fM!xF+^!xF/_!xF13x!x</`!zz%Q5_f!y;$fI!x<A^O2Q!s[,^!x<&L!t>/aQ3nfK!$W#&5b!sJ&K!x`1J!sG+c!sG&J!sk/dQ3nfI!$WH,I!sD,!y2AS5e!}2$!y5-]fM!y5'2O2Q!}?%i2`3Hpe!}$$`i2a1!#T[$ai2b1k!~N$bS5f!y96I!y9+H!y9-G!y9'FO2S5gQ1MfE!y</!w6&h!y@DMfLO2fK!y@+i!s`&j!yA&j!yA'!{/%5[!{/,!up&f0!uY&!u<$VQ!$D\%L!sR$!sr$k!sT$G!sF%f0Q5[g01D@S5lQ5[O1S5mO6!tq25[!tN&[!tN'!s}%5h!|W9M!vD+L!vD$S5n!s5%K!#ZG%oO2fJ!|y+8Q1:!|W&!u,&f2Q1\Q5lQ1\O1!$G,'!t1/L!t1+K!wO-J!wO'I!wk'4T!w9$!#<Lv4SQ4UQ4VQ!$Ak0!$%;'!$%>3!#Gp4!$}l'y!#H&/32Q2zO3S5p!#mZh54!#khBqO1S5r!}5%s!$4=$5t!tK95q!}}$5TO3S5u!#oE~!#oEf!s%S!u{$!s$~O!w5$v!sKD2Q3!#no%!#nu%!#M\9!#o+1!#nt$f1Q4lO4S5w!$GF`O!s+4!$C37R!#pl$S5x!sG'N!sG1UO1O3S5y!u?%!$CS$^Q2IO3S5zO3Q4_!$DF%!sd%UQ4c!#l&'S5{!#o#|4_!t4+|Q4nO7S5}!t<~!#mC&S5~Q4qO7S60!#qS}!$|y&S61!$8V:9O6O7S62!tTZ!s|::O6!yoBU!#ou/S63O7S64!#U$H!$1h$!$aJ'S65!#nGb!#K|%B012\!s+$]i2c4__p!$zu$c!#7x>!#:840Q1TO2S66Q!$IW$WO2S67!#:-$!%Q5%68O2!$:`$Mf1!#:A%S69Q11Q5Hf6O2S6:!s3&8O2S6;!s3&:O2S6<Q11f<!#o]%!#nx$6=!s5%2j!#nd`!#N_$!s+$!$:E%!s+$c!#X&%Af!$W,$f_!%@V%Bf^!s0+]!$Kq$]f^f_f\f`fCfTfUfVfXO!#Nl$!#^d~!#^d41BfM!#ZM$!$o&'N!#Bq%3aO2S6>O2S6?!x1,!#HE&f!z4$!#H=6RfQO2S6@Q1`fP!#H=&6A!#F8,6B!#M]3S!#M]$6C!#HG,6DQ3lQ6CQ6BfOfNfMfL!#FU2S6E!#HJ/6AO2Q!s^,A!#G]%O!#G~0N!#G~&6F!sG&N!tl/GQ3nfM!sJ+H!sJ&M!sJ/IQ3nfL!sJ+JQ5a!tj5K!#NP4S!#FC%6@fP!#F=%Q1`fK!$b;&6L!$a%-2OQ3mQ1_Q6?O2S6M!ub$!wM,f0Q6EQ!t546LO3i2d1b!so$dg01DaS6NQ2OQ6Mg01E=S6O!}N'1Q17!t6%f!#yC$6PQ6OO3Q1Bf1f!uS$Q!{z%Q1Bf0f1O2!sX,2f!v'$R!sX$!sL%S6SQ6Q!sI,3!sj%T!sI-g01E]!t<%f0n20!u4'12!s-%0i2e1y!u3$ei2f1x!s1$fS6U!u'&6S!|~$!#K^$fS6Vf0Q1_Q1MfOQ!zo%W!$RH0f!{6,X!$ad+!s7%Y!$ag%6>!$a\16Z!$a\/3!%H^46[!$a\/!sh0!sF$\!$Skk!#Gk9Q1!#hE94iQ!#h$'S6]!#h'\65!#9eI!#A%7Y!#A%%6^!$%K0!#cAE!$s_$jO2S6_!#h#'6>O2!%g_2Cf0fdfF!#cZ&i2g!%1$$6!#6H$gi2h!s7&!#6S$hi2i!s7&!#6^$ii2j!s7&!#6i$ji2k!s7&!#6t$ki2l!s7&!#7#$li2m!s7%7!#{v$mi2n!s7&!uF%ni2o!s7&!tg%oi2p!s7&!#id$pi2q!s7&!tx%qi2r!s7&!tx%ri2s!s7&!tx%si2t!s7&!tx%ti2u!s7&!tx%ui2v!s7&!tx%vi2w!s7%8!tx%wi2x!s7&!tx%xi2y!s7&!tx%yi2z!s7&!tx%z!#kf%UO4!~7&6OQ6MO3Q4G!s4&!#4G3!#8i7SfRO2S6`Q1`fQ!#8i'a!#6W-b!#8i3T!#8i%c!#8i-dQ3lQ6cQ6bfP!#8k$!#Z2?6aO2Q!s[,a!#7y%P!tH/eQ3nfO!#7y'fQ6FQ6HQ6I!#_NDT!#7|&`fQ!#7|,L!#_G'!#70'F=!#:i&!$_rw!#Sr<!wb$!#iLS!~\-!#in:1!$6@B!$PiH!$5G1!#j^M6_Q11Q4}!%54$!$4d&!x2$gQ1B!$gc%!#Cx3!#t@/Bfb!#EI%hfbfDfYO!}I%!#3I%!s+$!%hr$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!%j3$!%=w$!%>0$s!s+$!%j<$u!s+$v!s+$w!s+$x!#Yt~!#Yt2Q4zQ50f0fafX!#rl/!ub~!ub~!ubI`fW!ub~!ub~!ubV_fV!ub~!ub<O8!}9$!$=s&6!#~T%6F!$Zf&6i!sG1H!sG&!#mU&S6j!sG1!%hx%6!#c:&!sD05!%e1%5a!sD+!#Pw2!tJ$!#d2$!t4$!#d3&!sx-!sl%M!#hV&!#QX&O!#dj'N!#dj,M!#dj&LO2O2O3!s+$!tf36f!u+&f!u+-!uq%!uV3!%|a%6I!u8>f!u8,F!u8/!vS'!sl&!u84P!u8+O!u8-N!w1+kfM!u;/!#OI0mQ3f!#=N%TfSO2S6lQ1`fR!#=N'mO2!#=<+U!#=<%n!#=<+Q3lQ6nQ6m!#<\%Q!#<\-oQ3nfP!#<\'pQ!#<_%G!#=^33rfU!#<N&lfRO!#<N+M!#to+!$b:+!t;&R!t;/qQ3nfQ!t;+r!w9&r!v#+s!w`$s!w`1p!sM&p!z876e!sD&e!w~=!tX%S!#Q30R!tU+t!xD,r!xD/!t>+!t2%!xD4S!xD+R!#Y,%u!s5%Q!#:b%vO2fP!xG1!u0/t!u0&t!zZ/!ur2o!sJ&o!uTCT!w-/wQ3nfS!uW+x!uW,t!uW/!w>'!t5&!uW4T!uW+S!uW&y!uf+!uW$zO2fQ!uW,!zv<Xf!sd${Q1`fV!zv+|!zv/Y!zv&}!zv2}Q6|!uY&U!uY/~Q3nfT!uY'70Q6xQ6tQ6q!zv7Y!zv'{fVO!zv,Q!zv87!%AE$Q7!$j1'7!wX$!s+%!wa,w!wa&w!waCW!z71V!u'+2!w^+!sO%V!uW-73Q3nfU!sR+4!x#-!th+!tS&!x#4W!x#+V!s]&S75!~|&!#63$T!w|/!uL-7!%[{$Q74!|{8~!uj&~!ujCX!uA/6Q3nfW!uA+7!um+72!uL/!tA+!t5%!uL4X!uL+W!#6D,V!uI'U!uI'!zE<\f[O2S78Q1`fZ!zE'79O2S7:!zH,]!zH%7;!#LV,7<Q3lQ7;Q79!uW&Y!uW/=Q3nfX!uW+>Q77Q72Q73!zK7]!zK&78fZO!#|$%7?Q1!{G$AO2S7@!zQ4!%>+%77!w\77!$U0$Q76!w\C[!u'/AQ3nfZ!u'+B!zK2Z!sR/CQ3nfY!sR+D!w}/>!tD'!tV%!w}4[!w}+Z!w}-Y!w}'X!w},!uJ/=!uJ&=!uJC\!tv/EQ3nf[!tv+!#?X+7B!u%/D!u%+=!u%8\!u%+[!u%-!&+k&fY!u%%!y~<`f!yW$GQ1`f^!y~+H!#5E-a!y{&I!#5E07IQ7!#cn&]!uO/JQ3nf\!uO+KQ7FQ7BQ7C!yx7a!yx'Gf^O!yx'LQ1!zt$!yx$M!yx4A!w6&A!w6C_!#4|0^!tb+N!yW2^!sO1]!sO+!#A:,Q7K!wQ+E!wQ8_!wQ+^!wQ-]!wQ'\!wQ&!tA%`!vQ/PQ3nf_!tD+QQ10Q!s+0!#x#$G!u]2fd!t@+c!t@-b!t@'aO!%[[,!s^/4!s^+!&DR$S7R!s5%!$Gi$S7SO2!#f5$M!$+o&!$+m&4Q1Mf`!%;/$7TfG!$+q7!&Fp$Q!#qR&!$}$$S7U!%Lc'Q1:Q7!$+n4!#L@-!#Ld;!#LX9!#LL/!$G$W!#c3H5y!#|@-2GQ4d!%R=RQ!#tz$W!y\,Mf0!#t[$!%R8-t!%R8/!#Q0~!#Q0-!tp+a!tp2a!tp+!#rW'!s@&b!s@&!z'96!z'+5!z'&V!s5%!#<3$S7WO2f3!y1$!y{'1!{,&!sT$Xf0!y{85!s~+!#?W$S7YO2Q68!$9E%7XO3g01GiS7Zf6!$D4$fc!z,l!#S_NI!#VC~!#VCI!ub~!ub0HfS!ub~!ub~!ubVGfO!ub~!ub~!ubVFfK!ub~!ub~!ubM!$kkr!$zCE!&+k+4B!$^v,!$l:K7[!%j?/1Af0!#=P%!$l>77\!#i0$vQ1EO2fvfr!$^E/!z~~!z~~!z~A1!$Cm?!%^c'5TO3S7]!#{C$7^!#{C1S7_!$=m14lf1Q!%]}d!$=]3!$=?'4aQ!$=+/3UQ2I!s6%N!#?g-4^!sN%!$6q%7`!y[+7`!$6tZS7a!vV3!#<m1!$6A$1!#EK&7S!#=Y$Q7Y!#K2'!#=A-1Q1TO2S7b!#DA$!$6c'7V!$Yp,!$5T=S7cf0fvfFfGfHfIfC!$nj%!#hv~!#hv4;!|t$7Q10f3!$[G%1Q!&4H&!#@{+!%[]%fc!#WZ+3[Q11Q!%Lb&!sQ&!#S#$f6O2fd!#Ub?lfkO2S7dQ1`fj!#Nb'e!#Nb-m!#Nb%f!#Nb1fQ7ef8f7f6f5!#N=6m!#N=&df!s^$!#\\%e!#\\-4e!$Z;/4|!u<-X!#JD%fi!xy%3!vA,;!vA$S7g!uk0!#S&$f<O2fjO3S7h!un>rfqO2S7iQ1`fp!un+jO2S7k!uq,s!uq&l!#XR-m!ut$lQ7jf>f=f<f!#X,7s!ut'ifp!ut-k!$5p&7n!z]'i2{2E2!zK${i2|2R4!s2$|i2}3ll!%zJ$}!#QY+!wF$2!t}$o!{u6;!#F8':!#Nu,9!#R,'!x{$Mfh!vr4:Q!$bV+!sr&<!vo%;O2fi!#WA&7gQ7h!vu07kQ!v24Q1!v357n!#Sr$!t<$=Q!$`$3!xk0!uE'!#Z,'fA!~o+U!u>-o!u>+!u--!&ZC$fBO2fp!#WF=xfwO2S7pQ1`fv!xr+!y-$r!xr,y!xr&s!{e2sQ7qfDfC!}f%!xp6y!xp'pfv!xp&S7tQ1`fq!$&g,!#4O'{i2~2R!#N`$~i303lh!xj$30Q!xW8A!v8+@!#VG,1!$EB%7u!vC-n!vC7!&^2$fAO2foO3Q!$<?$!v=/w!u,%`fu!v:&O2S7vQ6OQ6UQ6Vf0Q3fQ7q!#A|~!#A|91!#B&7!%s>-!tz$w!%d>%S7x!$yjZ!$LX85O6S7y!%=RA>Q!#<s2Q!%?K$7z!%s\$!%B[%!y,${O3S7|Q3JQ!%Bf+7}!%r0P7z!%q:+7{O3O3S7~Q2X!t7&3fO2S80!${XN!#=U-Y!$Lt01f!'$v$!$cI&!&37$8!&=&%bO2S8!&=,$S8!zC$B!sN&!$Bb$84Q1`f3!}&'85!tl$!#=D?!$|X0!tG+p+0!s'%KO2p+01J!tM&!s4&!s@$!sJ$flO!$9|$!#=n~!#=n4!$9`57v!$9`?!#4#'z!#4#$86!#4#086!vi&yfxO2S87Q1`fw!vi+8fEfD!#8v%!#4C5z!vX&87fw!wp+9Q1`fr!$8+1!#Gp~!#Gp<!~33!}q-!{i@7|Q2JQ7~!#^kG!{C/!{:-!wM$82!v=$1Q1`f!ya'S8:!#^y&!zV/f0!yz2!#L_~!#L_;!u,%7tQ7q!yn%10Q89!uG,!&Fd${!yc$f0fFfEQ!$zN,{!}y,zfyO2fxO!#@;+s!y%1Vf_Q89!yv$!y2~!y2X!#SCnVQ3JQ7|!y`'7}O7S8;!#70'8;!#6:N!yu-1!#4n-82O2Q8!#rM&!#5-284f3!}T+<O2Q12Q8<!$q<%!#5}:!zM%K!#5h'Mfm!$>5~!$>5G!#T0~!#T0M39O3S8=!$q,3z!s/&7]Q!&kj&!$k:'!%|t$!%}w&!&kN&!$qs+3>Q5T!sX&!%~5-!$Q^$6O2S8>!#U>-!$l+:!%\,/3Q!&j02!%\4'5<!%\40S8?!#Uvf!$RF'IO3S8@Q3L!#UX%!&ei'!$gKBM!$iC}!%[p$OO2S8!%[pH8!%[po!%}Y%!#Y4$BQ8!%[b5!$J&C!&%l,S8B!%XJq!#IF,!$/3$S8Cf4O2f2O3Q5JQ!%W}64!#Uo$!%3&'4f5O3S8D!$Jo1!$gcIf0fWfsp+01FftfXfEfbfvfwO!$T]$!#4$~!#4$~!#4$Y!#35'8=Q7^!~w04!s/&5:!#3X3z!$|h$8E!#4-,!#40=5T!#b$$8F!t/8!#bU+:O3!#4c22yQ4X!#5?/!#4Q9!#3cnL!&=]%Q!#3`Q!%}%,!$w;t!}J,G!#O/Aa!#3Xz!%hJ'8AO3Q4a!#3c4!#36{7Wf0!#3+%4~Q11Q4uQ!'U5$!$-t,!#3;-6O2S8Hf4O2O3Q!#32]Xft!#32$sfW!#32~!#32BO6Q88!%VV,7r!s3,i311WpB013!#_c${!s+$~f>f0fFf4O8!s6$U!$la$!$l_'1012!#N+%!sF%!sb-|f7f0f<!sbGi321apB213!xP%{!tb%!s2-}!sD$0i333hl!x{$33i343hh!s3%4!#^/;cfbO2S8IQ1`fa!#LJ'J!#fk-d!#Q'%K!#Q'1KQ8JQ7QQ7NQ7OQ7J!#Pj6d!#F<&I!$2<$!#Jd%\!#Jd'e!v10!uy'1!v]>~!sL'1!sL:i352R2!ws$5!sRE62R!#_:$6!sR?2132!$tW&W!%\l0_Q6?O1g01I[S8LQ6?!#9j/6XQ6ZQ6[Q6\!$Xg~!#9v6!#9|7!#8Y%;!s+$<!%7%&!%|<-57O1S8MO1S8N!$5H$!#9:0!sR%8MO2S8OO3Q5:O3O3Q4hQ5T!#9r+5T!#9U&!%|[$s!&FK%!s:-!%88'30O1O2S8P!tV08N!%4m$!s\+!#;m'!%:y+xO3!s4&8PQ2yO!%5=2!#;{,!th+8O!sv'8!sv339!tq25s!'5S-!%:B45vO!%6_+S8QO!%6b8!#I^:Df7!#x-&Z!#I@0!%~g-2!#cM/7O2f7!sQ/!#xbbU!&WI6!&T?&4]!wI&!&X0'!s8'!#=GI!%6r[5|!#<rA_!#<rQ!t6;~!t6B^!&=m28R!t9Z61!#>GD!uIg!t3A!$+7$!&La&S8SQ63!t9/!#Av[6!&$PH6!vo1S8TO7S8U!%6y+!%6{_[i374__x7pB013!#@j$!s%57Q!'pC$!#@Y&5!%}m%8V!$#647bQ7RO2Q7W!&Y6%4g!%N8+3!%~:,J!#<&$WQ!s%%5L!#wG,Mf6!%'>$8X!#iq$8X!sW&!#Am=!#AyI!s+$[pB1137f0fMfNf`fafbf_fcfQfFfWfXfYf[O!%5X$!#B2~!#B23!s+$y!s+$z!%ce$`fNQ3aO2Q5R!s0$!$mQ~!$mQ3!#ae2!%~h[3a!%~hD6Y!%~h&S8Y!s/$!$qD~!$qD~!$qD>52Q53!$7M$!$n`$S8ZfafX!$7P~!$7PG!#BX~!#BX1!%TW_!%TI'5tQ!#?$;!zp+!%NGD!#<`D!%K`D!%JlD!%I`D!%HT,8T!%H#t!s+$!%Gw?69Q6:Q6;Q6<Q6=Q!%5w$5!#7,%[!zj&\!#6xc!%Fd>_O2Q6hQ8ZQ1Bf`!$&<$!#7B+!#7@+!%FV-!#7@~!#7@:5O6i385Hhh6!}m$3!%6%$a!s+$`Q5kQ5m!%oK%`!s+$afDf0f<f8!#Qt'0!'e}'C!$[q'!$1C'!#o0%!%d7'!%c`7!$\N&O2!$3L'!%cb/5i!$\r,8!'eR%8]!%b#&7Z!%hH$fHfG!#5Xw!$K,6\!$PM1!%K[}!uJ~!uJ1[fR!uJ~!uJ~!uJ>ZfQ!uJ~!uJ~!uJ>YfP!uJ~!uJ~!uJ67[Q!$OS&X!$OS$XfTO!&-r~!&-r,!#m;w!uT0aQ7cf0fXfYfZf[f\fB!$J0/!uR~!$I|-H!$Bm%!s6'I!$Fq$8^!#La+5ofJO2fG!$J&+8^!sW,J!$CV4!'6#%KO2fH!$J44_Q3`fM!%yq?PfOO2S8_Q1`fN!#b_'!$n,-8a!%yq1u!$Ga,8bQ3lQ3uQ8afM!%ys$!%Fe?8`O2Q!s[,`Q6JQ5bQ5cQ5d!%FDDQ!u'$!#cX$_fN!#cX'!$qD+vO3!$Ei,K!$EiIQ!$BW'P!$H0,O!#P1%!$K{&M!$H/3P!x0&c!sz,6zfQO2fNO3S8d!wV8S!wV&S8e!wY9VfUO2S8fQ1`fT!wY+g!wY/h!wY&S8i!#gO+W!#gO%j!wf/kQ3lQ8jQ8hfSfRfQ!$LI5!wf0gO2S8lQ!s^,gQ6tQ6rQ3hQ!%5i$!+;n%8mO2Q3`f3!tf/n!x2EW!x2-ffT!x251`fO!$Mi&8o!$Gw/ai393HllpB1139i3:2llpB013:!$Gw/6k!#jD$5n!ws/O!|L26vfPO2fM!$Lu&8cQ8d!wv0!wg+8iQ!vg4!$<|6!sT&!v]?!zE$!v^$p!v^$!s6$!v_,!&/YB8o!{E-R!{ED75!$Mr,6y!#3C1!#XR$fWO2fTO!&3T6Y!%\p$8r!#3D479!u,/s!#3%&!%+}'8sfYfX!$M`8!$Ps%:Q!%,S-7>Q3hQ76Q!yo%hQ8nQ!vB$8!&2eE]!ta$?!y\-!%,A$!yR1;3Hlh!yR$;i3<2lh!yR$<!$NK8V!~r+U!$Q]'!$N@'6u!vi2W!vi%VO2fSO3!#=F~!$$yH!#RL1!#mT+zO3S8t!$5>+!$5$$!$6c19!#S'22zQ!'y^$!#jzM!'47-8u!'y014[!'yP-!$5]2v!$$xe8@Q4^!$5OR!$5,b;Q1F!{x%w!#ecG8w!#ec1x!$55qw!#m@K!#ju,!$$r{8Cf3!$4x+!#4s$4Q5KO3Q8W!$$R^SfhfefTfifAfVfWf_!$$O/!#F:~!u;%XfC!#7/+MfY!#X4%y!ut,!#6U&!%tD<]f\O2S8zQ1`f[!#>5'{!#6e-|!$UI%}O!%b\,^!#>5%~!#>5,90Q3lQ8~Q8|fZfY!$PK8S9!#>:1{O2Q!s`,{Q7DQ3hQ7=!#7-$3hQ8q!s1$S9!#7<6S93!#7?4^!#>+,zf[!#>+7V!#>+&94!$K]&!%sa/8yO2S95!tz$!vj,f0Q91Q!tB4!sj+d!$^>%95Q2P!zG'!%sR&6PQ2PO3Q12!%s$%96!z$%Q12!$#n$!sO'R!sO$!sC%S97Q96!s@'T!s@-g01KH!%s7?3=1mpB013=i3>1n!s1$>!te&97pB113=!s+$>!%s1'Z!y\%98!#M70!#99,!#e:;!#9Q\!#`W+!#9K'3!'FC68tQ3>O!$9i6!$G:=7w!$G-/!$G:0!#8|+99!#8N`!'aQ$!#78$GO2S9:!#6^&9;!#wzwWQ3JQ!t4+!$bB:4O6S9<!$E?J4`!#w{/!#74O!$`h-7!|:$f1O3S9=!#`d%2jf2!$w%%12!z+&2!z+&>!%hV;!#6y$!%h\%XQ2cO2fXfmfDfY!$_o/!&Tx~!&Tx-!#WE$T!$_o'2PQ95!$_o'2P!#374!#6v7^f]O2S9?!$5/%!#6v$9@!#6v,9A!#6v$9B!#6v-_!#6v$9!&+?-9DQ3lQ9CQ9Af[fZ!#6v&S9E!#N2=9@O2Q!s`,@Q7BQ3hQ7C!#6v$9!#G%H_!#6h+9?!&1V$!#6h/S9FQ1`fW!#6k'G!#6#18}!#6#53c!#5e%!#6,$B!#6,&H!#6,&B!#6,/3c!sG%!#63/IQ9H!sF,3!+Yx'!#69+h!#69>!#64$!#6/0I!#6/1!wh$!#HD~8!$niB!$]P[!$n4B!$lx%|Q3VO3S9J!$mh09K!$mhQ~!sn&LQ2XQ!$mRsLQ8!z10M!$mG$9NO!$mG&85!#ZM-!$m9R!&S$,ofnO2fm!{N4O2fmfnfofQ!#4C~!#4C-!#4768}!#47<Q3bf0!#3P-`!#3P%O!$C$09O!#4S+_f^O2S9PQ1`f]!#4S%!w//Qf\f[!$m:<`!~{-Pf]!~{6RQ1`fX!$mG>!#Q~~!$m;[9JQ2JQ9L!$+;A!{+5!z{-!w`$9M!z\$:!y_-!$m67!ys%!#j9~!#j9/!tk&FQ9A!$ly'9R!u,,3lQ7If0f]f\!$lr-aQ1LQ7!&_w,Q!%X#$!ur$VfEQ9R!yG$!xN~!xNL!#BgnVQ3JQ9J!x|'9KO7S9S!#5w'9S!$lWf9MO2Q!#5%$!#{j28<!|b/T!#B>$9T!$lUCfnfofpfR!$lL/!#sW~!#sW~!xg,!%@V37w!#I_-!xqC8B!#W9/!x$G!tG&9=!#Fw%1f!'ol-!w>+f0!#F8$O!#u9~!#u9:!#aG~!#aG/!$pD2!$PD&!+],%9UQ2z!$P/+>Q8F!#`o,!sh1!$5<'4XQ7^!#a>@!#`Ma!'HZ$!#_#+!#^M_!#^G$z!$c0T!#_LK!$a%+w!$a%A!#_3mf3f4O3S9VQ!#_B'7Wf1O2f!#oI'!'z;$8H!'z;%9V!#_=UXfmfifWflfDfE!'xZ~!'xZ0O6Q9Q!$ZB'T!#Ar1Q2PO1Q9DQ!#Mk39GO3eQ9B!sa-!#\0$98!$[:,TQ3_Q8yO1Q8LQ8y!$?[~!#J`5!'y4:!&LM5!$Xm$!s:2yO!&La$O!$zs23!$mP<9U!$Xi/yQ!$nV3!#l<BE!#kt/!'yj34!#Zs8!#80D!#Z-[4m!#DFA:Q2XQ!+]C'S9W!#ll[4nQ!#k]d!$ZD69:O3!#khN!tn:8SQ!'wh/!$T:-!#3yW!$C-0!$B}8!#\D%!$%D$f5!$n$$!+Z$%11f7Q5IO!$n2&4Q!$TF$!%[z&5O2f:!#At+3Q8[O2Q8\O!&c9^!'vR3BfhQ1E!#B`$13!&-\$2Q2jfWO2S9XfVfWfhflfC!$25%dO!#4V$!#]Z~!#]Z42O6Q8rQ5RfY!$SSz!#>e-!$R#%!#@x~!#@x~!$Qg1j!#|c$jfa!#CN~!#CN;!#8{~!#8{$Q!#8o74jQ6]!$Pq<!#j\D!#6t[9<Q!#6G/!$P#$!#heV9=!#[{%Bf2!#3>'BQ9!&/Y$!#hOC9XfW!}r%!#hH~!#hH;5!$sE&p!$yI+a!s2$;fSf0fJ!$yIQ!sb%9fLf0fCf5!sbG!$yD$!$O7@!s`-21100!$w>$i3?3FIN!si$?g004M!+j@$g01LHfIfH!,3Z/A!wa%!,3Z0B!wv'1!+^M0CO2O!,3WDDO2S9Y!,3WE9Y!#S<10!#WW~!#WW1!#Bs1z!#M=+!#B],S9Z!sP&9Z!#A|=8u!#RUN!#?0?7z!&\:/!~#C8G!sHC4p!sHD!'mYf7zO!$/7F!uU%!$pR,!#@XT!x2,1BQ81Q1_O2Q6gQ6gQ!+7V,Q1Lf4f5O2S9[!#4&%[!$lAD!#ZW4Tf[f\fIfJfKfRO!#3{$!#u]~!#u]5!&-,&g00G3Q!':[$_O2!$YA$g01N4S9\g01NTS9]Q9!$,{$0O2S9^!s-$Q10Q9\Q!s4$Q9\!sE%fFfEO4fDO4fCO4O5Q3rfJ!#gl+3^!'FD$b!,\2&`fB!%+C-212O!s+$Pi3@2QMpB213@i3A2M!u@$3Ai3B2D!s>%B!#4w$i3C4Hsu!$%]$Ci3D3HbE!s3$Di3E3Ha!s3%E!#61-!s+$;i3F3Hh!$CQ$Fi3G3Hh!$=2$Gi3H2HM!s2$Hi3I2Hk!s2$Ii3J2Hs!s2$J!sv$bi3K1!sO%K!s+$:!s+$<i3L2!t$&Li3M2!t#&Mi3N5scale!s5$Ni3O4bExp!s4$Oi3P4a!s4'Pi3Q1!t9%Qo").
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
  ltac2:(KReplay.run1z (kr_t_SoftFloatProps2 ()) [] "#'p|p%1p%2p%3p%4p%5p%6p%7p'2p'3g0000S10Q!s%7g01O4S11f7f6f5O3Q11f5f4f3O3g00JFS12g00JaS13g009mS14g00;0S15O1f8O2Q13f8Q!s<%US16g00:KS17Q!s%H5O1O1S18O1S19!s2%:O1S1;O1!s$/S1<!s,%=O2O2Q12Q13Q14!sf$f6!tS%6Q!sD%g00K=S1>g00E5S1?Q10f4g00BTS1@O3Q!s8&!se'O3O2S1A!sz%g00KWS1B!sC$6!tm+C!s6'!s%+8!tf'DO1S1EO1S1FO2S1Gf6!tP$L4S1Hf6Q1BQ!sd&7Q!sR%IO1S1JO2S1K!uB%?!wL$0LPS1Lg00>WS1MQ1Gf;O2Q!s0%8!sO%Lf7!sv'MQ1Ff6O2!s$$3!v-1Q1Mg00?4S1NQ1Mf=f:O2!sB$<O1S1OO2f7O2S1P!vT$Q1P!vU&Q11f?f>f=!t`'1P]S1Qg00m3S1Rf@f?f>O3Q1Rf=f<f;O3O2Q1Rg01RAS1Sf=f@!u#&!tE$?f<O2Q!t=$9O2Q1Nf:Q1GO2O3O3f7!u$'@fBO2S1TQ13fB!wX+!xQ'!s=-7!u5&UO1S1V!sH/HfB!t#%!u8$BfAf@!u8%Q1QQ1RfFfEfD!u-%CfBfA!u-&Q1SfCfF!u%/EfB!u%'?!u%%@!u%,<!u%,EO2S1WQ13fE!u%4!s='V!s8/HfE!tq&g01R_S1XfI!zt%!{1+@g00[bS1YfI!yJ-6!s%4!zO&ZO1S1[O1S1\!s7%]O1S1^O2S1_O2S1`O2Q1HQ1`!ss:!}0'!sc%aO1S1bO1S1cO2S1d!u2+!tj,\?S1efIQ!t,%f!t,&f!s6$O!{'&fI!vj$L!tE$_O2Q1f!v[$!st2Q1YfJ!so&g!so&gQ!tD5Q1e!sN+h!sN&h!t?1J!t?'g!t?&h!t?%!xo0MfLfK!xo%JfIfH!xo-JfMO!xo-LfIO!xo&!y/$NfG!xo,0!u70L!tg&i!tg&i!u7:M!sN&j!sN&j!u71M!u7'Y!sP&!s'&j!u>'!st1N!st&k!st&k!st1N!st,N!st/k!#3'$!v2-QfPfO!v2%NfMfL!v2-NfQ!v2/P!vA%OO2fJ!v2%K!v29efP!tl&l!tl&l!tl&S1m!to&Q!to,Q!to/e!s5&!tv%XfO!#3:$!yJ1O!t,&n!t,&n!w9:!sN'o!sN&o!vC1O!tR'n!tK&o!zc;!uF'p!so&p!t?/!uI'P!su'p!su&l!zA6VfUfT!w5%SfRfQ!w5-SfVO!w5-UfRO!w5&OO!w5$P!zA;R!tm&q!tm&q!v-:S!sN&r!sN&r!v-1S!wZ,S!wZ/r!zA9T!st&s!st&s!st1T!st,T!st/s!zA4ZfYfXO3S1tQ1RfWfVfU!v5-WfZ!v5/Y!vD%OO2fS!v5%T!zD;V!to&u!to&u!to1W!to,W!to/e!s5&O2O3g00lUS1v!t{$!}Y&f]!#6I,:O1S1wO2S1xO2Q1Lf\!wB+Yf[!tO&yO2S1z!sj$!#<?$00hS1{!s1%=\S1|g01TGS1}g00>:S1~g004MS20g009MS21g002lS22f0!#9^+!#;T&aO1O1S23O2S24!s;'6!s%L7!s%~!s%,U!#CL0!s$sS2!#:c%S26O2S27!#;-&7Q!s@,8O2g00DXS29Q20Q21Q22g01TdS2:Q1Rf[fZfYO3S2;O1S2<!w0-!v{%=Q26O2!s'$O2O1g00EOS2>Q22Q21Q1SQ2<f0O2Q1w!s'&S2?Q24Q2=g011dS2@f0g012BS2AO2S2Bg01VDS2CQ1Rf^f]f\O3O1S2DQ2@Q2<Q2AO2Q2CQ!t^%EQ1@O8Q!yM$!s+${g01WdS2FQ!t#&XAS2GO2S2Hg00A2S2IO2S2JQ1|Q2FQ2DQ1@O2O1S2KQ1|Q1~Q2HQ2I!s9%Ln010!s#$20000g00?QS2Mg0090S2N!t-$YcS2OO2S2PQ2DO2!tY/!t/$!u'%!tP$Q!t#$!tH'E!tH+R!tH'!sG%O1!tE1Q2MQ2N!sm$OO2Q2E!t4+2FQ2N!w&$!u&%S2S!tS&@!tX,!t<%NQ2EQ2Q!sB&S2TO1!s~'?!te&!s>$UQ2Mg01[G!s6&V!tZ2!tG3!uJ&!tc%!tD7DQ2H!t++WO1Q2UQ!s|;W!ta$?!sS&X!s='TQ2Xg01NTS2YQ2Y!#NW$O2S2Z!s1%!w1$YQ!s5$O2S2[!tJ$1Q2HQ1c!tf'!sG'Q2[g01\jS2\Q2B!vM%!sz'Q2[f1g01N4S2]!sU']!sB%f1f0O4S2^Q1N!{k$\O1S2_f2O2O4i201pi214naHii224naLon20011!uW$120121122S2`i231xi245naClz!sK&3!sK'0124Q!tK4!tx&4Q1@O4!vZ-100!u3,10f1!u],!v5&!v&+@Q!~-%_f^f]O3S2aO1S2b!zY$!vE9Q2\!s]$b!}&$S2c!},$!s]$d!vS3!u%-^!#:5$f6f2O2Q2_!v>%54nbHii264nb!v955126S2ei275nb!v497!v47cQ2dO4f2!v3C!#4=-!u|$cfbfa!#3_$f!#TT$!#4M&!#5X$f8!#5?3g!s@%Q2f!sA2f5f4f1f0f2O8i287bSigHi1i29!s1$Lo1!ue01128129i2:6scale2!uc01!uc$:i2;7a!sn'<!s1$!sn6;12<i2=!sn%1!sn6=!|v01!s4<1!s43i2>6bIsNaNn0112>!sZ'i2?6a!s>,?!sr9!#@3%[f^O!#@3,]!#@B$OO2fWO2Q1NfX!#@3%S2hO3i2@1zpB012@Q!#?B1ZQ!#?/&Y!#?/,X!#?/$2iO2S2j!sW$!#Av$!#40&1}Q1~!#:s'!su,^!su+]!su-\!su&kO2S2l!xm4m!#;-%8O2S2nQ29Q27!#;<'!yx/f0Q2l!yh/S2oQ2mQ24!|\$l!|\&pQ2D!~5$!#:a4!#9-&l!#9-%q!#8'%rQ!#:C+q!#:C's!xD1!#7|&lQ!#:5$t!#:55JQ2RQ!#:|2!s_$P!#9U8!tP'u!#9U@!#87+v!#9U+o!#9U-w!#8J01!#9H12S!#9@@q!so+xO1Q!st>x!tL$o!sS&y!s='vQ2y!#5y<q!#5^+S2z!#5a3p!#8{%`!#7ZJp!#7Z91!#7ZKf4!#7FCf4!yg&{Q!#7=$e!#6;J{!#6;Sf8!|S,f!|S+e!|S-d!|S&|O2S2}O!#6V3Q2}!|h4~Q2g!#6B-!#6+6!#5z6!#5d6!#5ZA1!#5L@!s44!#5P,!#5F,!sP4Q2hO3!#4i0e!#LV&3!vh%!#4H3!#3J%!#4K3[!vv+Z!vv-Y!#N;%S31!v^332!#HP+S33!~s$34!#;:/31!#4A235Q2mQ32Q2pf0Q2@!sI$AO2S36!#4@8r!}?%f0!zE$O1S37Q!#4%7t!#Id$!#4|331!#4|$38!#3R$39Q!#Fw'!s:&O1S3:!#4|731!#4|$3;!#4N42u!t@%!#4B838!~0'3<!#4B'35!#4B,3=!#4B@1S!tn'S3>!#4M;f0!#4L,3?O1Q!s~=3?Q2MQ35!sS&@!s='<Q3@!~k7!#495!ui$!#48Mf0!#47`!z^,_!z^+^!z^-]!{S&!yY$B!xX&C!#6N,3D!#E153B!z3&E!#4jQ!sW%!#4j41!#D#=!u8+c!u8+b!u8-a!u8&FO2S3GQ!#4k0S3HQ2~!}a&3G!}94I!#4nBS3J!#4q~!#4qE1!#4qU!#B@$!s3$!#4n,!#3c$!#3H,Q1e!#At&3KQ36!#3'$!#3G8Q3K!#3H%!#3E3S3L!#3H$Q3KO2S3M!sg039Q37Q!~~73;!#3y,!~r'!sj$!z9&N!}b5!~u-O!}b@!sv%3>!#3j;3K!~W/P!ss9S3Q!v['PQ!~O,O!~OM!uF%!#?bN3K!~Q8S3R!~TD!}c53Ef4!}WQf4!}V8!{n~!{nyf\Q1!#Jx;f0!#<e%SQ28O2Q!#<m$!|,%f0!|+&!{z$Q1e!#=[%S3T!|,/3LQ!{P5!|9&T!|9'!{]3S3U!{`%Q3TO2S3V!ss'!{Q3Q3T!{R/W!z];X!{U2!s~$!s[&YQ!z|9W!z|3!ypZQ1e!#96'ZO2S3[!#8WO3ZO4S3\!z&5S3]!#8]43Hf8Q!#7VD!zc~!zcx!u]%!zc:]!#Qq+Q29Q3S!#Qn/35f]f0!zg,!z]=3UQ!z$/!yK+!y8j!wu:ef8!wt~!wt~!wt<Q1eQ1Mf\!w]%!#<Q6!x+'f0!w|+20fZ!#k10!x'+Z!x'4S3^!x-~!x-Sb!x-~!x-xS3_!x1IY!x1E!sP&]!sP-!xA&!#93%!#8/$^Q!tBFMf\Q1NQ1_Q1VO2S3`O2S3aQ!yS=!sS&=O2S3b!y^%!t]%ZQ!sc%c!t`%3`!tVRY!sf&d!um=Mf]!sK&eQ3bO2S3f!uk%!t;Jg01DaS3g!t#$~Q3a!sl&hg01E=S3i!z%'!#zY${Q1~f1f0O2Q3iO3Q13f1f2O2S3jpB1000Q13f0f1O!sU-2!s5$3iO3!sI%S3kQ3j!sF,3f2!sF0g01^S!t3%f0!zK$!u1%!ze%000i2A1y!u5$A!s+$3!tr&3kpB1!s;$1123f0Q!v2$g00MNS3l!$9i+WO2S3mO!#}0$@Q1CO2S3n!#}S&!sI$XO2S3o!sI,!$:O,YO2S3pO2S3qO2!u$%!uq+!su,rg00N6S3sg00NRS3t!sg,ZO2S3uf1!wI$!uE$B2Ha!u@$BQ3rQ3s!sp'!tD$3uO2S3v!t:-!sN$!uF%cO2S3wQ!u4,c!u&,d!tm1S3x!t+&!t[&c!tQ,!tK%S3y!tN1d!tC1S3z!tF'JO2S3{!tF-J!tF,K!tF3|!tF1J!tF5}!tF1K!tF3~!tF'^O2S40!tF-^!tF,_!tF241!tF1^!tF442!tF1_!tF243!tF'FO2S44!tF-!s7$5!tI'G!tI36!tI1F!tI57!tI1G!tI38p-0!$'+$O6S49g00OVS4:O1g00PBS4;Q!s3&gYS4<Q1!}'$S4=g00Q@S4>Q10!sE$h7S4?g00RBS4@!s;'RmS4Ag00SLS4BQ4Bg00SlS4Cg00i=S4DQ!sQ&Q4AQ!sG$Q!sB$TLS4E!sB:U0S4F!u#%V>S4G!}J$!#To&S4Hg00iaS4Ig00jHS4J!sF$5O2S4KO4g00WfS4LO7g014kS4M!t47f3O6S4NO7S4Og00h[S4PQ4BO1Q!td9Q!t_&14HS4Q!tj%U[S4RQ10Q!tp&CO2S4Sg00VaS4TQ1]O1O3S4U!sF'=O2S4VO3Q!u0%kS4W!sd$KQ!sx$Q!sP,VO2S4XO3S4YO3S4ZO4Q4LO7O8g00XF!tn,!t@$[g00Xhf0f2g000NQ1{g00YZS4\!#68&g00Z:f0f2O2Q4\O3dg00Zf!t8$@f1O3O4S4]i2C4__ffpB212Ci2D8__varmap!s8$Di2E5__wit!s5$Ei2F4__x1!zB$Fi2G4__p!s4%G!z,%!$43&!$K[%0O2!ym%^Q13Q3bQ1Mf1!#9f$4!|;1F!s+$Gf0Q13fh!vV$fhf_O3i2H7__arith!tS$Hi2I6__sat0!s6$Ii2J!s6%1!s6$Ji2K!s6%2!s6$Ki2L!s6%3!s6$Li2M!s6%4!s6$Mi2N!s6%5!s6$Ni2O!s6%6!s6$Oi2P!s6%7!s6$Pi2Q!s6%8!s6$Qi2R!s6%9!s6$RO3i2S1H!s3$SO4!#:F%3iQ3hO3g015OS4`!s9&1{!#=,4f0Q29Q1Mf[!vG&a!s-&b!#tr2!#^k+\!#^k'[!#^k,Z!#Nm$4cO2S4dQ3BO!#^f%4e!s-&ff^f[!#N]$Q2@Q4d!$1/$1e!sb+g!#F$$4h!tq'!#gS&3C!$/N-3Z!#Rc&!#gR%C!$/K6!#fX'B!$/K$3ZO!#hS64d!#by$4i!t1/!tY%!t1,!sD&!t1:4d!t1%4gO!#v#3!u1'!tM%!#[t54gQ4i!sB&S4j!#h`'4f!#h`,4k!#h`C!u7'!tS%!#],6ZQ3C!sw+lO1Q!s|=4lQ2MQ4f!sS&m!s='jQ4m!#TrD3[!#],C3\Q!#hJg`!zK+_!zK-^!yg&nO2S4o!xO&p!#hJ,4qQ!#hJ44o!#hJ$4rQ1e!sj+sO2S4t!#V~L4rQ4sO4S4u!#hZXd!uH+c!uH-b!t\$O!#rt,g!sN+f!sN-e!u+&v!s7%!#h|&fffc!#N1~!#N1w4w!v\2!$+r$\f!uX$x!u~$NQ1Mf^f[O!$+u%XO2Q1NfY!$+u&4yO3i2T1bpB012TQ!#J[$29Q3c!#5@%zQ!#JV429!#JV/H!#JV%4{!#Gc&H!#JV/29!#JV44|Q4{!sF,!#JV5E]!#JV>!#JQ54|!#JQ14aQ3`!#C|%3oO2S4}!#C|+3!$M[&@Q!#H_/!tk$~!#Cy0MQ1Ff[O2S50!#D'351!#I^550O2S52!#D6153Q3wQ3xQ3yQ3zQ3{Q3|Q3}Q3~Q40Q41Q42Q43Q44Q46Q47Q!#Df&Q49Q4:O1Q!#DW%Q4=Q!#DC%Q4?!#Ad8OQ!#B-FQ4Yg00]FS54Q!#@t,Q4[Q4]!#?o$!#?c$!#?Z$!#?R$!#?J/4^Q1HQ3`Q!#?&>f!#?&$ff_O!#>7$!#=$$I!#>c$!#>Y$!#>O$!#>E$!#>;$!#>1$!#>#$!#=u$!#=k&!#=f44zO3Q!#=a?Q3if0!#=L4zQ4o!~h/S55f_f\!#4U$Q2@Q1z!#5L$56Q3!#q\6FQ4p!#;a/s!#;a1p!#;a?o!#;a%sO!#<l61z!#7C$57!#=w/0!t11!sD&!t1:1z!#=w%!#rQ21S!u1+!tM%!#;[60Q57!sB&S58!#<l'5!#~N-59!#<lC!u7'3!#rs:4sQ4p!sw+:O1Q!s|=5:Q2MQ5!#~L%5;!s='8Q5;!#;\5!#:k14t!#<lC4u!#<lha!#9z'`!#9z,_!#9z$5<O2S5=!$D=D5=!z@&>Q1e!sd+?!#scN5>Q5?!#~<Ze!u<+d!u<-!#^F$S5!$k&&!sQ$h!sQ+!$dn+Yf!$ek$S5A!#<c1gfd!#hv~!#hv~!#hv%!#<`$]f`O2S5B!#<`+_f\O!#<`%YO2Q1NfZ!#<`&5C!#`=%T!#aR&SQ21Q4d!#4,%DQ21Q3B!s4&EO!#dU,!wd$f0!v[%!#4S+!#4H,!t'+!#w15!xJ%!$Ad$1Q4o!sm$!wQ'!stI_!st6]!$Vj'!skCg01_3f_f\fLfFO4!$^b+4!yJ$3Q4x!#Vd+O2!v='LQ5B!ym$S5F!tN/f0f`f]!{A%!#l=%!#7D$!wZ$^faO2S5G!wZ,`f]!wZ'Z!wZ%[!wZ+H!u_1Q4n!u`01LQ5G!tR&If`f]f0!tC2!sh41y!sh0!s]%Q5<Q5?f0!s]<g00G3S5JQ5F!vl$1@g00H\S5KQ4nQ4sQ1yQ30O4S5LO5!t/+f0!so-g01`]!sT/fAf=f8f4O8Q2YQ2[Q10p-0Q5L!#3q'p-!#5#%!~e$!s4%!$e;,f1O2S5MQ1Hf1!#H5%S5N!sH00O2S5OQ1Hf0!sH+P!sH0!x?$Hf2!sE+Q!sE04!sE%4!sE+R!#=X&M!#3d+1!$sB3b!$_:%5SO2S5T!#4%$0!sM1]O1S5UO1S5VO2S5W!t-%XQ1L!t\&S5YO2f4O2S5ZQ1L!t>'GQ1LQ2|!#Jw'e!$BI%O2S5[!sN33F!sN-a!s2+!tV+9O1S5\O2S5]O2!$lM&O2O2i2U2p0i2V2hhi2W2hl!#4y%U!#4y&V12Wi2X2lh!#5O2U12Xi2Y2ll!#5U5YQ5K!z-%Q2k!$-Y$!xm'!#9\%[!zZ$!y%,f0!y$C!xd%!xH%!x/%!wn+!vY51Yf!$u[&!v8+g!s2+LQ5[Q!v'3!uq7!uk7!ue8!tV&J!tJ$SfafdO2S5!$Q0$fcf`!{0%5Q1RQ5^!~u,cf`!~u'!~~$Nf^!$l7'i2Z2NVpB112Zf!#=$$!#>4,!vKri!zK&_!vN-i!z0+`!sX35A!sN-!${='!vp[!v\3efhO2S5!#@O$fgfdQ1@Q2]!yB%f2f1O4!vi&a!vi,gfd!vi'a!vi%b!vi+!vc%!s+$@f0Q2Z!#?`-!vl&!v^+2!v^3!#3-'3!#3-$3!v6+b!v}'!#34,!~;%!sJ%S5cO2!#4+$!w84k!z]3!$z\+!sR4!$}~$S5d!sU-h!w<O!w$3iflO2S5!#B;$fkfh!w$/!#CI'f3f2O4!w5-e!w5,kfh!w5'e!w5%f!w58!w;+!w5/12Q!vZ,!w3/!#6t33Q!#6W&2Q!#6<$!#72%!v-$fO2!#>?$!vP4l!v|3l!v|-5`!vS4!|0'!tg5!ta44!ta+3!ta'5Y!#iU$!tW6m!tW3m!yT+g!sU6j!sU3j!xU9!x?3mfpO2S5!#G%$fofl!x?8!#Hb'f5f4O4f3!#Hd$!xL&h!xL,ofl!xL'i!xL%j!$yW6!%1+$Hf6!uJ+i!vU$i!|E05!sK%5!sK+jQ!#4>-!vz/7!vz+6!x]-!s`'!#=?$!vR4p!vR3p!xZ/g!vX4!ti-7!ti%7!sW+!u3'5j!tl68!tl+7!tl-!us'!u^%!tl4q!tl3q!u~+k!sU6n!sU3n!xo7!xm3qftO2S5l!xm%sfp!xmB9f8O4f7O4f6!xm+l!xm,sfpO!xm&mO!xm$n!xm89!v]%9!uH+m!vZ$m!w&08!sK%8!uJ+!vv4;!vv+:!vv-!s|'!sg%!vG4t!vG3t!xd/k!vM2!t^-:!t^%:!xb/m!td6<!td+;!td-!s]'!ur%!td4u!td3!%&N&S5n!sU6r!sU3r!x\5!xZ3ufxO2S5o!xZ%wft!xZB=f<O4f;O4f:!xZ+o!xZ,wftO!xZ&qO!xZ$r!xZ8<!vU%<!uF+p!vX$p!vX6?!vX+>!vX-=!vX'<!vX8x!v%3x!x>/n!v/0!x<-=!te%!t''!t\6@!t\+?!t\->!t\'=!t\8y!t\3y!un+q!sU6v!sU3v!x63!x43yf|O2S5r!x4%{fx!x4BAf@O4f?O4f>!x4+r!x4,{fxO!x4&uO!x4$v!x48?!vM%?!vM=C!vM+B!vM-!#Cv&!%El$!uv4|!uv3!#L$&S5s!x-$q!v#,!$5W-x!sV$!$5I1y!sk%!$5F3zO2S5tO2!$5C1!#jK4{O2S5u!#jK2!#jH6uO2!$4}7!#O9$v!th,5S!ta+5T!#kw15w!tR05S!#km4x!tK0!sh0!sF$y!tF'\O2S5z!tF-\!tF,]!tF3{!tF1\!tF5|!tF1]!tF3}!#m&0!tR%VO2S5~!tR-V!tR,W!tR26!wF15V!tR46!#na0!sh0!sF$2!#nJ0!#n>+!#nV/!#Dj+0g00`9S63Q4:g00`YS64g00aES65!sD%eSS66!s1%f<!s-&]!$2_&67g00anS68!s@%bWS69Q69g00c6S6:O1!sM%;O3S6<Q!sM$Q6:O2S6=O3g00dgS6>O2S6?Q!tR$Q6?!#p2&O3O3Q!$5g,;S6@Q10Q!$5m$2O2S6Af1Q!s;%!sA/4O2f4g00PbS6BQ10O1O4f3Q!s2+O4!#q&C!#pw?Kg00W?S6CQ4W!um%kNS6D!sB$!$5W$6!v>+EQ4UO3S6F!sA'7!sA+GO3!#q]%!#r?+?!$7,9l1S6H!tyV!tB+Z!tB%IQ6C!$50&@O2S6J!tQ+!sn?!s^&H!#s]&7!#tAI!$6S$!$7?$SQ4TQ1EO1O3S6KQ4KO3Q!va'!s+&6KQ6FO3Q!v9-O8!#trBi2[4__x2!s4$[i2\4__x!#_$$\i2]4__x4!s4$]S6LQ!{`-!#7U$f0Q1MQ5ff!#9O%A!#7l,G!#P|$!#7D&5c!#G\$O3!}l/!#uz,[!s+$\!s+$]S6Mf0p+01JQ1ep+01!%Ir$Q1Y!s3,!s0$flp+01EO6!#vN,!#v0;i2^7!$6U$!$6f$^i2_!s7&!$6g$_i2`!s7&!$6h$`i2a!s7&!#vl$ai2b!s7&!$6j$bi2c!s7&!$6k$ci2d!s7&!tc%di2e!s7&!$6m$ei2f!s7&!$6n$fi2g!s7&!$6o$gi2h!s7%2!tx%h!vw0}O2S6N!#;@2}!#;@2}!#;@&6OO3!%-X0!sZ'~!sZ3~!s2+0!#=$5F!#=$'E!#=$,D!#=$&C!s6%!#h{$s!#<V'!#eg$f1!u4&~O2S6Pf0O6!t06E!t0+D!t0-C!t0'B!s6$Q6P!#>85{!uB3{!s2'!#>/15t!#>$-5!%Jn&!#=y0|O2S6Q!#=yE!wS$R!#=yE6RO2S6S!#=|15vQ5wQ5xQ5yQ5zQ5{Q5|Q!#;T15~Q60Q61Q!#:@I6LQ!|N'L!|N&N!|N/N!|N+Nf!sD$G!|NI!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$!$Bg$g!s+$!{,1|O2Q5s!zY+6O!z39H!y%+G!y%-!#h7&fEO!#D5'Gp+01B!zC'5]O2S6T!z@06N!z6:G!t3+F!t3-E!t3'D!t32A!zF&N!yr36Q!yr/6R!yr8!{h$UO2S6V!yuCp+0!#9b$W!yxGWO2S6X!yxo!$0^8!#8U+!$0a2!#?7%Af1!#?6%3O2S6YO4S6Z!#>w+!#;>EQ!s2-!$J}&6EO3S6[Q6JO3!#<w&OO2S6\!#;>%S6]!#;],!si$6[Q6\O3S6^!sH&_!#=K'!$1SC[!#;O$Q!#;;0!w_$!#6|%!$7F$S6`!$'S%O!#e;&!sI$6`!s8+S6a!#bl%!#;4/!}[%Np+01Qp+01TO!$27-!}?~!}?-!uA&p+01C!z,+b!uG-|!uG,b!s8+!$3-%!si4D!|,&S6c!si-}O!#9H,!#Q0&!t@+FO2S6!$?w$p+01E!}}$Q!#Q<@JfIO4fHO4fG!#Q<&6df0Q!vk%!%lN+!#x\'bK!tA&B!t2$!t9%!t|%Q1@fIfHfGfFf~f}!~%'RO2S6e!~+-U!~++!|s0000S6f!}r9!v$$g!#KQ4h!}u7gO!$;126i!}u{!$;RUD!#GjT6JQ4IQ4K!}&&S6j!#J=B!sV$!#GR&S6kO7S6l!#GX'6l!#FPBS6m!y8$2Q5OQ13f!$Yh-6nO!#_K$MQ13f!%:-,!$<a0S6of0!yC&!s'$V!#mq$!t5$!}P~!}P&6eQ6fQ6hQ!xk}!#P<%4Q65!s5$!#Pk'9Q6:!vI%pO3Q!#Pk$q!sU'q!#Pk6!yOF!#N;WKQ6CQ!#MxI!sS%!#Mx,S6r!yI,r!yIC!yF$>!#L@+!&#2+!yS,3O2S6s!sM,1!sM/1!sM/!y`/!#8,$Op+01JO2S6!$\b$!yY~!yYs!#XQ<!#3F~!#3F,K!#3F/!xuD54!#S80I!wZ$!y,,u!y,,u!y,H!#c4$G!#x&$Hf0Q!&'c&!s?'1!s?%1!s?&!xl5Pp+01I!#3D~!#3D~!#3D6!xil!#8\E54Q4U!x/-v!x/,v!#8YDwQ10Q5PQ5N!#8-0xf0fZfS!w[~!w[~!w[66wQ!uJ$YfO!uJ~!uJ~!uJ>XfK!uJ~!uJ~!uJ>WfG!uJ~!uJ1!$D,'!#Qs'CO2S6y!s90@O2S6z!#R'%S6!$Pb$!#;I&L!#Gx%!#Qx'4Q1;O1S6|f~O2!sX%}!#H8&S6~!tA-LQ6yQ6zO2S7!#T?$Q!sE-f~Q6S!#J7-6TQ!so,!sl-!#GD$|O2S7!$@J%f}O2S7!#]>0L!tx+6V!#[;%!s8'f0O2S73!t%6GQ!sl473!sb0!s9$!tE'!uf&!so+!yG0!y;-!yS/!#<W^3lQ!#M9$N!#VU,p+01OO!#VW/p+01P!#]C>p+01Q!#VAD!sM$O2S74!#VC11!#UDB!#m7'!#U<H!#l`$!#lf%K!s5'!#U9$O3!#=[09O1O3S75!#ij$!sZ3!s`'!sF%!se$!#U8M!uO&!yY-!#cE$!#=p$!y],!s<&!yH$5]!$5z$!#iC%!#U%'f0Q74p+01R!~;~!~;0i2i!#gM%!#i6$ii2j!s7&!tP%jQ6Sg01d:S76Q1Ff}!#59~!z|%!y93!y-%!y+J!#P=$!#Zx$FO2!x7BQ45f!#j>$!#NT~!#NT~!#NT?6!s+$7Q!#NJ$=O3S77!#NR$78!sS&78!#NRZ!#M7,j!#G0F6sQ5M!#A|-Q!#L<~!#L<-S79O4O!&MH'MQ6|f}!}R$76!s2$!{:~!{:r6|!{:E!#\Z%|O2!{B~!{B1!w#&70fvO6Q6{g01ee!#=P$Q5]O3O6!#`n$!s%$LfI!#jJ'H!#jJ,G!#jJ&FO2f1O6!w\~!w\$!$r2\!#KS<N!#}3,!{}E!s+$GS7:!%2F+5Of1O2!|82!s+$GS7;f0Q13p+01UQ1V!#b_$Up+01B!#ft~!#ft/!|8~!|8$7:Q!u]-R!u]+Rf{!uZ~!uZ=!$7H%wO2S7<!$7D,!s7$=!#Ax&x!#fK17>!#fK0w!#f>37?!#Ar0x!#f617@!{Y~!s%%!#8|2;Q77!#`B&7A!#8n&A!#8n7!#C>-!s1%!#5$$f3Q6Y!$1ZG!#Zj9!%?J85O6!#rRF6^!$0B&8O2S7BO3Q4IQ4V!$/_5!#bGl7B!#bGM!sS%!$1AS6[!#]/3!wX$S7CO!$0xJ!#F,$!s+$\!#4#$!x|012f3Q13Q6a!%B>$7DO2!#c4+3!#c4-3!#c4-!{i$Mf2!$[X$!{o2!#t^4!#4y$!~?$!sl'!#r_'p+01Wp+01TO!#rT$!#Jk%!s/&!s@$!sJ+Ip+01L!$#]~!$#]-!s+$i!s+$j!#CP~!#CP&!#MD9Z!#dQv4HQ4IQ!#zu,!zH@_!|a<!tI]]!tII]!tI2!{XO!{O/!z:/6aO2Q!{R%2!zR7Q1M!%5k$!#z&,3O2S7EO!sV$7E!&i[%!{W;!#l0,R!#=F'GO!$7b$!zv~!zv%OF!#|g&c!#|6'f0!|D&Si2k1E!s1$k!s7%!s21012ki2l2R!$<p$l!%7m$n201100001012!s/$!#:s%Si2m2R!#X#$m!sREn2R!$>4$n!sREo2R!%M$$o!sRBZ!s+$Y!s+$X!s+$W!s+$V!s^+!$k8$!s^$12@12@!sF$0!sF90!sFFf1O!#SB$!#H;$ZQ2>!$y+&!$xK,Q1@O8g01fH!sC;O6Q56g01h:S7Ff]f\!sB$!%;:$pO2S7G!%;:,!$9%+5!#ZR1S7H!$8r5\O2S7I!#?l4J!$#+57I!{62BS7K!#5#/!#c0GmQ6of0fhf!#Ws0!%8zYQ7GQ7HQ7JQ!tZV!#n1~!#n154IQ4X!#n1+7L!#5z'7L!#n1C7M!#4S%!$#d'!&rO'!$#\'V!#3w2S7Nf0fgfQO2S7O!w4~!w4~!w4[!#AO2b!#wX07P!wD,P!wDEQ!wD-Hf0!%5S'!wD%Hf1!s8&!wD1Rf0Q5AfC!{PgO6O6Q4rQ7Ff`f_Q4n!wS`!}='kfX!}=~!}=I7MQ!zf$jfWO2S7S!t]~!t]HQQ!x#%_fL!x#l22Q5!%8B$g01=G!s3%!tu`!#d>lw!#\&D7=!#[z/!w]~!w]=!#UX'Q1SfhfkO2S7T!&>v,7Tf;O3!ttr7<Q7>Q7?Q7@!u$S!#M]+!#SX0g00cU!s-%d>!sH$4!&pME!s%~!s%N5!&pn~!s$;2Q6;!#hw%!#W+%U!#W+&U!#W+>!s+/Af2!#sP+!s20!#sh7!#WCf4O6S7VQ6k!#V^x!#Wx%[O2S7W!#ViNW!#ViX!#ut&7CO3!$/d0!#VaN!#V[-2f2Q!$A0$!#VM&2!#VM-2!#VM3Lf!#VI$!$U|$!#VN>!#VH&@Q1SfjfmO2S7XO2ffQ7Xf=faO5!#3-d!s+$!#ND%O5O6i2p2Hx!s6$pQ5Eg01ifS7Yf_f^Q3AQ4}Q4~Q51Q!%[lT!#=D$Q!#;`g!tU_!#=?&ifV!#>sg!tZ`!#=<&d!$1=1!#=<^5DQ7Yf\f[Q4c!wwg!#HAf!wwgffP!ww~!wwQ4vfB!#G6leg01kRQ4d!%SY%3!$_'+!%aQ/Q3iO2O1Q4hQ!%ju34yO3eQ4b!#XO+Q3f!s3-1eQ3!%>U$g01l7S7Z!s6%!$}=/VO2O2S7[!#T;,!&3|,BQ!%hq%!#TC2\!#TC/3p!#T94]!#T9/!&46/!sF$^!#?~U!#u9r4N!#R[G!#k7L!#O]<7V!#b:a!#Fy%Z!#;sG4Z!$Co1!#;3IGi2q4__p!#]`$qS7_!w<,12f1!#Tq%!'P&'5Mf3!#bJ+@Q1Mf!&?%$S7!'G?%7!'Ex$!#;>;G!s+$qS7af0Q13fdQ1VO!#cA-fdO2fdf]fN!#;Cf!|w%eQ3!%Rj$Q7Z!s1%Q7[Q7\Q7]Q!zWUQ7_Q!u5'g!u54gO2fgf^fT!u5l20!&ED%g01lZS7b!s5&!sA%!&Jj%7b!s0&O6!&p~&j!#K;,23!se$nDS7cfZfYQ2i!uy`!#TF&e!$GW1!u^ZS7d!wXa!#97%dfN!t]ie!t]a!#>3&@f@!#TIl!&s4$z!xD2Q7c!#eD&!x?ghfU!v`if!x?hgfT!t]ig!x?iAfI!x?mCQ1tO1g01ooS7h!'I-$g021\S7i!s4%Q7dQ!zJK!t}-!u=/!#cU~!#cU86K!#cE,j!#cE+!$2nCS7kQ!#cE1G!#cE3G!#cE4lf0fcfM!w_iS7mO4!wd&Rf]f\f[O3S7nO1Q7h!s6%Q7i!s/'fQ!ypK!we:7kQ!u6$f!$YD1!u6^o!u6%:!yt&23ES7p!yf'!uS&:Q!uH%p!u?'!s[%!#Ei%QQ7nQ1tO!'PB&Z!%bq$!%E8&\!%sS$OO2!'PK$NfW!$s5'ei2r3ET!&1>$ri2s4Htl!s4%s!#t3&1!#v#;t4Hth!sT%t!sT?!#xL$u3ET!&QZ$ui2v4Htl!s4%v!t7Ew4Hth!sT%w!t7Ex3H!uH&xi2y4HEb'!s4$yi2z3Hs!sA%zf2!sp$3i2{4pk_si2|4pk_Ei2}4pk_Tn30!&2^%1013112{12|12}i2~3H!u?&~i304HEa!t-$30i313Hs!sA$31!t-'!sn<323Hpe!sS$2i334PROD!s4$3i342HM!s2$4i352Hk!s2$5i363HE!u6$36i373HE!t;%7i382PB!s2$8i392PA!s2$9i3:1!sc%:i3;1!sz%;i3<2!v@%3<i3=2!sy&=i3>2!v=%3>i3?2!u\%3?i3@2!t8&@i3A2!uY&Ao").
Qed.



Theorem f128_mul_zero : forall sa Ea Ta sb Eb Tb,
  packed sa Ea Ta -> packed sb Eb Tb -> Ea <= 32766 -> Eb <= 32766 ->
  ((Ea = 0 /\ Ta = 0) \/ (Eb = 0 /\ Tb = 0)) ->
  (Ea = 0 -> Ta = 0) -> (Eb = 0 -> Tb = 0) ->
  f128_mul (f128_pack sa Ea Ta) (f128_pack sb Eb Tb) = f128_pack (Z.lxor sb sa) 0 0.
Proof.
  ltac2:(KReplay.run1z (kr_t_SoftFloatProps2 ()) [] "#,g4p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000S10Q!s%1g01O4S11f5f4f3O3Q11f3f2f1O3g00JaS12f6g009mS13g00;US14g00:KS15Q!s%Fg00;0S16O1O1S17O1!s/%8O1S19!s4%!s$'S1:!s,%;O2S1<Q12f4Q1;O2g00K=S1=g00JFS1>g00E5S1?Q10f8g00BTS1@O3S1AQ!s;%7Q!s6%BO2Q1>!s;&5!s;&C!s6&4!s6&DO2O2!s:&9!s:&EQ1EpB1000Q1BQ1B!s2'1f<f;f:!sT%g01P]S1Fg00m3S1Gf=f<f;O3Q1Gf:f9f8O3O2Q1Gg01RAS1Hf:f=O2Q1@!t3$O3f6!tk$2Q1@f?O2S1IQ12f?Q13Q!vN$2!u4&!s=-5Q1:O1S1JO1S1K!sH,g00L4S1Lf?g00KWS1M!sU$4Q!w?'N!s6'!s%+7!w=,OO1S1PO2S1Q!sy%1f?f>f=!u]%Q1FQ1GfCfBfA!uS%@f?f>!uS&Q1Hf@fC!uN0;!uN,BO2S1RQ12fB!uN4!s='K!s8/LfBQ!tU%g01R_S1SfFf6!sF&!s|&g00[bS1TfFQ1MQ!uR64!uq/UO1S1VO1S1W!s7%XO1S1YO2S1ZO2S1[O2Q1LQ1[!ss:5!sp+\!s,%]O1S1^O1S1_O2S1`!u5+!tm,\?S1afFQ!t0%b!t0&b!s6$!z'+Fg00>WS1cg00LPS1d!tR$ZO2Q1bO2O3!s~3Q1TfG!sy&e!sy&eQ!tN5Q1a!sN+f!sN&f!tI1GQ1cQ1d!sf$!t?$f!t?%!x`0JfIfH!x`%GfFfE!x`-GfJO!x`/0!ts0I!tK&g!tK&g!ts:J!sN&h!sN&h!ts1J!ts'T!sP&!s'&h!tz'!st1K!st&i!st&i!st1K!st,K!st/iO2O3!un0NfMfL!un%KfJfI!un-KfN!un<afM!tP&j!tP&j!tP&S1k!tS&N!tS,N!tS/a!s5&!tZ%SfLf9!uW3TfL!t,&l!t,&l!vu:!sN'm!sN&m!v#1L!tR'l!tK&m!z';!uF'n!so&n!t?/!uI'M!su'n!su&j!ya6SfRfQ!vq%PfOfN!vq-PfS!vq<TfO!tQ&o!tQ&o!uj:P!sN&p!sN&p!uj1P!w>,P!w>/p!ya9Q!st&q!st&q!st1Q!st,Q!st/q!ya4WfVfUO3S1rQ1GfTfSfR!uq-TfW!uq<afS!tS&s!tS&s!tS1T!tS,T!tS/a!s5&O2O3g00lUS1t!t_$c!sW%fZ!#5>,8O1S1uO2S1vO2Q1dfY!v~$S1wO2Q1TfX!tR&xO2S1y!sm$!#;@$00hS1z!s1%=\S1{g01TGS1|g00>:S1}g004MS1~g009MS20g002lS21f0!#8V+!#:q&]O1O1S22O2S23!s;'4!s%L5!s%~!s%,J!#@;0!s$sS24!s/'5O2S26!#9~&5Q!s@,7O2g00DXS28Q1~Q20Q21g01TdS29Q1GfXfWfVO3S2:O1S2;!w0-!v{%<Q25O2!s'$O2O1g00EOS2=Q21Q20Q1HQ2;f0O2Q1u!s'&S2>Q23Q2<g011dS2?f0g012BS2@O2S2Ag01VDS2BQ1Gf[fZfYO3O1S2CQ2?Q2;Q2@O2Q2BQ!t^%DQ1@O8Q!yM$!s+$zg01WdS2EQ!t#&XAS2FO2S2Gg00A2S2HO2S2IQ1{Q2EQ2CQ1@O2O1S2JQ1{Q1}Q2GQ2H!s9%Kn010!s#$20000g00?QS2Lg0090S2M!t-$YcS2NO2S2OQ2CO2!tY/!t/$!u'%!tP$P!t#$!tH'D!tH+Q!tH'!sG%O1!tE1Q2LQ2M!sm$NO2Q2D!t4+2EQ2M!w&$!u&%S2R!tS&@!tX,!t<%MQ2DQ2P!sB&S2SO1!s~'>!te&!s>$TQ2Lg01[G!s6&U!tZ2!tG3!uJ&!tc%!tD7CQ2G!t++VO1Q2TQ!s|;V!ta$>!sS&W!s='SQ2Wg01NTS2XQ2X!#K+$O2S2Y!s1%!w1$XQ!s5$O2S2Z!tJ$0Q2GQ1_!tf'!sG'Q2Zg01\jS2[Q2A!vM%!sz'Q2Zf1g01N4S2\!sU'\!sB%f1f0O4S2]g00?4S2^!{p$WO1S2_f2O2O4i201pi214naHii224naLon20011!u\$120121122S2`i231xi245naClz!sK&3!sK'0124Q!tP4!t}&4Q1@O4!v_-100!u8,10f1!ub,!v:&!v/+?Q!~3%\f[fZO3S2aO1S2b!z^$!vJ9Q2[!s]$b!}/$S2c!}2$!s]$d!vX3!u%-]Q1cQ2^f6f2O2Q2_!v>%54nbHii264nb!v955126S2ei275nb!v497!v47cQ2dO4f2!v3C!#4B-!u|$`f_f^!#3d$ff8!#4R-!#5]$f8!#5D3g!s@%Q2f!sA2f5f4f1f0f2O8i287bSigHi1i29!s1$Lo1!ue01128129i2:6scale2!uc01!uc$:i2;7a!sn'<!s1$!sn6;12<i2=!sn%1!sn6=!|{01!s4<1!s43i2>6bIsNaNn0112>!sZ'i2?6a!s>,?!sr9!#?w%Xf[O2S2h!#?z&S2iO3i2@1zpB012@Q!#?11WQ!#>v&V!#Bv'TfU!#>s$2jO2S2k!sW$!#AI$!#3t&1|Q1}!#:_'!su,[!su+Z!#?m$2l!sx%Y!sx&mO2S2n!xW4o!#:u%7O2S2pQ28Q26!#;''!yb/f0Q2n!yR/S2qQ2oQ23!|F$n!|F&rQ2C!}w$!#:P4!#8u&n!#8u%s!#7r%tQ!#:2+s!#:2'u!x-1!#7k&nQ!#9|$v!#9|5IQ2QQ!#:k2!s_$O!#9D8!tP'w!#9D@!#7~+x!#9D+q!#9D-y!#8901!#9712R!#9/@s!so+zO1Q!st>z!tL$q!sS&{!s='xQ2{!#5c<s!#5H+S2|!#5K3r!#8j%`!#7DJr!#7D91!#7DKf4!#70Cf4!yg&}Q!#7#$e!#5}J}!#5}Sf8!|V,c!|V+b!|V&~!|V%a!|V%30O2S31O!#6C3Q31!|k332Q2g!#6/-!#5q6!#5g6!#5Q6!#5GA1!#59@!s44!#5=,!#53,!sP4Q2iO3!#4o0a!#LH&33!s6$!#4N3!#3M$!#4Q4X!vy+W!vy%34!vy%V!sv&5O2S36!vd47!#HH+S38!~|$39!#;,/36!#4J23:Q2oQ37Q2rf0Q2?!sI$@O2S3;!#4I8t!}H%f0!zN$O1S3<Q!#427v!#I\$!#5,336!#5,$3=!#3[$3>Q!#Fo'!s:&O1S3?!#5,736!#5,$3@!#4W42w!t@%!#4K83=!~9'3A!#4K'3:!#4K,3B!#4K@1H!tn'S3C!#4V;f0!#4U,3DO1Q!s~=3DQ2LQ3:!sS&E!s='AQ3E!~t7!#4B5!ui$!#4AMf0!#4@`!zd,\!zd+[!zd&F!zd%Z!zd&GO2S3H!x[&I!#6Z,3J!#E#53H!z6&K!#4vQ!sW%!#4v41!#Cu=!u;+`!u;+_!u;&L!u;%^!u;&MO2S3NQ!#4w0S3OQ3!#4}'N!}?4P!#4zBS3Q!#4}~!#4}E1!#4}U!#BR$!s3$!#4z,!#3i$!#3N,Q1a!#B'&3RQ3;!#31$!#3M8Q3R!#3N'S!#3N3S3T!#3Q$Q3RO2S3U!sj03>Q3<Q!#3/63@!#4&,!~{'!sj$!z?&V!}k5!~~-W!}k@!sv%3C!#3s;3R!~`/XO1S3Y!sv7S3Z!va'XQ!~[,W!~[M!uI%!#?wN3R!~]8S3[!~`D!}l53Kf4!}`Qf4!}_8!{t~!{tyf!v9%!#K88f0!#<q%\Q27O2Q!#<y$!|3%f0!|2&!|$$Q1a!#=j']!|3/3TQ!{S5!|?&]!|?&!{`4S3^!{c%Q3]O2S3_!ss'!{T3Q3]!{U/`O1S3a!z`9b!{[2!t%$!s^&cQ!{#9`!{#3!ysZQ1a!#9B'dO2S3e!#8cO3dO4S3f!z,5S3g!#8i43Of8Q!#7_D!zf~!zfxVQ!zf>Z!#R1+Q28Q3\!#R-/3:fZf0!zj,!z`=3^Q!z'/!yK+!y8j!wu:bf8!wt~!wt~!wt<Q1aQ1cfY!w]%!#<Z6!x+'f0!w|+1~fW!#k80!x'+W!x'4S3h!x-~!x-S_!x-~!x-xS3i!x1IV!x1E!sP&Z!sP-!xA&!#96%!#82$hQ!tBF!yJ$^Q1ZQ1KO2S3jO2S3!#^S;f0!sS';O2S3l!y^&!t]$WQ!sc%!#}e$!s3$!tVPV!sf&n!um=cfZ!sK&oQ3lO2S3p!uk%!t;RHQ20Q2k!#H_%qQ20Q1y!s4&r!w>;!t:$Q3m!t;&S3sO1S3t!#J;$f0!se&u!|K8!|HE!s/&a!#Pl&u!#Pl-v!#oL:3c!s/'YQ!sL>XQ2LQ3u!st&w!}B-w!}Ba!#iN$uO2!}I@0!}I60!}I\!#hEO!#;G^WQ!xv2!x['!#f$%0Q2n!us$O!#OA&x!xkjx!xk/!#c0;!xk0!sL=!xk%x!st&z!xk-z!xkc!#`f$20Q31!v#/!#7F~!#7Fz!x{CZQ!x{>X!$#|'S3{!xrj{!xr/|!~_H|!~_B{!st&}!xr-}!xrg`!#uH'!~f~!~f~!~f:g01_3fZfWfJfDO4!$4l,HfWfZO2S3~O2Q12Q3~!$D+0!#9]$dQ2h!#[k%!#:p<[Q3jO2Q!#<:'cfX!s8&!#9]$40O1S41Q2=f0f[fX!#Kf$!#_5/Y!#\x'X!#\x$4!#u@%W!#Lq$43O2S4!#l[%45Q1a!s@+6Q!#sH63I!$,4-3d!#PE%S47Q!#eC%I!$,46!#dI'H!$,4$3dO2S4!#tN64!#n[$S49!t7/!t\%!t7$:!t7&!sG&!t73S4;!t:&44!t:%46O2S4<!t:&!#eL+!u@&3dO!#Yh846Q49!|v'4=O1S4>!t%%f0!}8-4?Q!$-=B!uB'46!s[+@!t<33dQ3I!sE+AO1Q!t#=4AQ2L!#jJ%S4B!s<'=Q4BQ!#RdC3e!#Zz9S4C!#RR+3fQ1@O4S4D!{j3!#fQS]!zB+\!zB&E!zB%!$Ii$S4!x]$G!$+LD4G!zf&HQ1a!sd+IO2S4J!#Ts9S4K!#Tv54HQ4IO4S4Lf2O4S4M!uZ1S4N!#4}3f8fcf`!#4n~!#4n~!#4n%!$%a$Yf\O2S4O!$%a'4P!#HA3Q2lQ2mO2S4Q!s7$!#4P,41Q2=Q1dQ4O!xG$S4R!#4',45!}b&8S4S!~=2!|E&S4TQ!#35&!s9&O1S4!{Q3!~|+4;Q!}t4!sq+V!}v4!}['Q4R!}\/W!|[<!}A6!#e\'S4XO1Q!sc>XQ2LQ4!#h=$S4Y!}A-Y!|';f0!{L-4CQ!|qN!zW6Q1dQ1HfafdO2S4Z!wY&[!zlGS4\!zo~!zog!zX734Q35O!#<#341Q!z/4!sU$FQ3GO2S4]!#7&%!#:G&!s7&!$@U3!#:414TQ4:Q!z\5!#9F3!t/'!#9F=!ym-^!ym@!sW&V!#9$+!zb5Q4!#dc'4_O1S4`!zf?_Q!z[,^!z[>Q4]!z\AS4a!#8RHf4!so/KQ!#6d2Q!z<~!z<{dQ1K!#:b%bQ!z?G4]!xb$!z3-f0!z2E!zx%42Q!#B}$c!sj%!#A/'c!sj9!zP6!s_$!#@o?c!yZ+dO1S4e!#6:'!zj-f!#@oD!tq&!zl24`Q!sc=!zQ0d!zQ3!y|K!vG$EQ!#?&$g!#~M,4h!z3~!z37S4i!z6v=Q1!$l4&ZQ!#=D$j!s6&Y!s6&kO2!sK,W!s;&l!s6&V!s6$O!$Y1$zQ40g00YZS4mO3fQ!s],[!s]&nQ4j!su/\!s>&oQ4n!si&!#Ke']!#Ke03o!#K^%Q4mO3S4pf!|-&f^!sk&q!|U'@!s+$!#MI%f0O2S4rQ12f0!$j0%S4sQ12f1!#b&$4t!sn&2!sn&u!s6&b!s6&v!$nb%4v!tq34!#aJ$4w!#M[-a!#M[-!t{$!sf%i2A3Ha0pB112Ai2B3HEa!s3$Bi2C4HEa'!s4$Ci2D2Ea!wg$D!#O_,!z3$x!s4'!u>&y!s6'!u?$z!#37&!#BW&{!u@&a!s6&|!u@'|g01DaS4!#T>$}Q1cQ1@!uC&~!#cg$50Q4m!{w'>!up'}f1!}A%mO3Q1Lf2f1O2S51!$q}&L!sF&!sU+!sG$!u|-S52Q51!sF,3f!vD1g01Kh!sk%f0!|2$!zy%!|L%!ve$E1m!v<$Ei2F1n!s1$FS5!$9e$0Q52!ve$E!s+$FS54f0Q!uJ$g00MNS55Q1N!}~$S56Q1L!vK$NO2S57!vj'!~B$!s?%`O2!te%!u3'8!sK'!sY$9g00N6S5:g00NRS5;!t&%f1!|o$!t{$G2H!x:%GS5<Q59Q5:!si'!t'/!sF$=Q!tl&YO2S5>Q!ta,Y!ta,ZO2S5?!td1@!t#&!tO&Y!tO,!tI'A!tI1Z!tI3B!tI'PO2S5C!tI-P!tI,QO2S5D!tI1E!tI1P!tI5F!tI1Q!tI3Gg00O6S5Hg00OVS5IO1g00PBS5JQ!s3'bS5KQ10!s3$Q@S5L!s3'TLS5Mg00RBS5N!s;'RmS5Og00SLS5PQ5Pg00SlS5Qg00U0S5R!$e3$jkS5S!s1%V>S5T!|H%O2S5Ug014HS5V!sD%U[S5W!yq$!sJ%!xi$Xg00VaS5YQ1XO1O3S5Z!sF'KO2S5[O3S5\O3S5]g00]FS5^Q!sw$Q!sO,;O2S5_O3S5`O4g00WfS5aO7g00XFQ!uE&Q5!w<$bg00Xhf0f2g000NQ1zQ4mO2S5c!|Y%g00Z:f0!|[+dg00Zf!uI%f1O3O4S5di2H4__ffpB212Hi2I8__varmap!s8$Ii2J5__wit!s5$JQ1L!|H%O2f0i2K7__arith!sD$Ki2L6__sat1!s6$Li2M!s6%2!s6$Mi2N!s6%3!s6$Ni2O!s6%4!s6$Oi2P!s6%5!s6$Pi2Q!s6%6!s6$QO3i2R1H!s3$RO4!#9W&mQ50O3g015OS5e!s9&1z!#7@'f0!#7,%b!#7,3i2S1b!zT$SQ5cQ50f0O!t;%Ri2T2_H!sB$T!s+$A!s+$B!s+$Cf_f0fOfXfUO9!s8$R!#4O$!#4M'1012!#4V%!sF&0O1!#;++X!#6}$5fQ4l!#;D$4kQ5fQ4pf0Q4n!#:U/4sQ4tQ!#9z'_!sa&g!#6_%5g!#9z2d!#;m+S5hQ28Q4w!#9s6U3Hb!}&%Ui2V3HEb!s3$Vi2W4HEb!#9s$Wi2X2E!vC%XQ4yQ4zQ4{Q4q!#9/&qQ!#9&$28!y1$jO2S5i!#8w528!#8w/2!#8w&j!#8w&2!#8w/28!#8w5kQ5j!sF,!#8w6H!#8w>!#8r$!#8m$!#8j&k!#8j-!#8g%jQ56Q58Q5<Q5=Q5>Q5@Q5AQ5BQ5CQ5EQ5FQ5GQ5HQ5IO1Q!#4C%Q!#4>%Q!#49%Q5M!}h,OQ5P!s%$QQ5R!tF$]g00iaS5lQ5\O4Q5aO7Q5bQ5d!}A%!}5%!}+'2!vy'f0!|y%!|o%!|e%!|[%!|Q%!|G%!|='!|86iO3Q!|37!yQ&e!yQ,!wr+!|-%g0252Q5hO1Q5i!|5,!|/-U!s+$V!s+$Wf\f0fIfWfT!|/O!sD-211000!s'$!ts&3s!yQ&t!u51!#IU&1{!|r$!#WG'Zf]O2S5m!#WG$5nf\fY!#_o$Q2?Q1y!$p@$33Q!#hD64gQ4bO2S5o!#g6&I!#8Y%pO1S5q!#M0&!sM'rO1S5s!#Hn0!#LH&G!#g<%IO2S5t!t831cQ1wQ1xO2S5u!st$!#ia&!th$2O1!t:&!sD&!#i^91y!#i^%3O!$]N3!tt+v!tS$!u?&!#|i&!#U8+3Q5u!sE+!$]Q+5n!te&!s>$!$]QA1H!tw'!tY&!#Om6IQ4g!sw+zO1S5{Q!t#=5zQ2LQ5n!sV&|!s='xQ5|!#Nd54h!#fH/4J!$DHC4LQ!$Oq[!#h@'`O2S5}Q1Tf\!#Bq%~O2S6!#_a,S61!#h25!#i+'^!#i+$5}O2Q!sb%2!#hL$63Q1a!s|'64O2S65!$>AL63Q64O4S66!$P%F!|I%bfeO2!t]$fdfa!#hR~!#hR~!#hR+5m!#Lp&!#4}&!#:S&EQ4]!|'%67g01E=S68!v1'!#:X'E!#:8%68O3g00]mS69!#<|%2f1O3O1S6:!#:e%!s@+1f0O3O1!sj,!#:m$68!#:m'6;Q6:!sF,!#:m$!sF,g025P!#Lf@Y1y!uE$Y!s+$3S6<!xc';pB1!s>$1!s>$=f0!~d%!#:xFp-0!s%2!y;+!s%%g00`9S6>Q5Ig017US6?g00aES6@!sD%anS6A!s1%bWS6BQ!s%1g00c6S6CO1O1S6DO1S6EO1S6FO1S6GO1S6HO2S6Ig00eSS6J!sp%f<S6K!s1&]S6L!#{%%S6MQ!t;$Q6CO2S6NO3!wl$`YS6OQ!t`$Q6N!sI'FO2S6P!sG$dgS6QO2S6RO2S6SQ!uF$Q!sZ,J!s+$!t'+!u2%HO1S6TO1S6UO2O3S6V!sU'!sL%TO2S6W!s:1GO2S6XQ!v;'cUS6Y!s1%d>S6!$'S$3!%0SN!s%~!s%~!s%~4!#N1$!s$tS6[!sGC\O1S6]!sLA!s$h2S6^!yh'EO2S6_O3S6`!zf'K!s+$LQ!tZ$2Q6NO3S6aO3!s$%Q!{P%b!{K4!z}+!zr+!zg&Q!zb$Q6^Q6PO3S6cQ!st4d!st'!s/+b!#G;&!sP'O3Q!#Tb+g;S6e!s{$!s+,g00gYS6fQ10f5O2S6gf3!#Gp&O4f2Q!sA%4O2S6hO4f!#H5'O4S6iQ!#UM+h7S6j!#H?6g0261S6k!sB4g00l1S6l!s?626US6m!#I876m!#I8&!#V$%jHS6!$Cm$6O2S6oQ5\O3S6pQ5^Q5`!#IQ'!sqDQ!sl&\O2S6q!sl$Q!#J<-S6rO7g0275!sp7O5S6sO6S6tg00h[S6uQ5PO1Q!v29!#Kb@!tW&UO2S6vg00W?S6w!uf+kNS6x!sM-4!#7-'yQ5ZO3S6z!sA'VO2S6{O3!u8+|Q!tfAg00i=S6}!u&U5UQ5lQ6{!t9&g014kS6~!sX7f7O6S70O7S71!t^BQ!tY:!t#:8O6S72!v{By!y/$!#\+$XQ5YQ1^O1O3S7!vE'O7S74!tgD!xFWoQ6wQ5U!wU'75!t4+!s^Av!s^26O8S77!tqDl!vqO75!vt;9O6S78O7Q!y-W6q!u229!t5;:O6S7:!wE%;Q!|N`o!}o$_!tB+<!y}Z!{XGq!t4+=!uP;;O6S7>O7S7?!tW~o!tW+@!tW;<O6S7AO7S7B!tW'g00Q^!tBV!#60$!#46$oQ73O3Q6yO3S7CQ6w!s?&5[!s?$S7D!|h'6S7EO8!s$3!#Yn:i2Z4__x1pB012Zi2[4__x2!s4$[i2\4__x!#Jl$\i2]4__x4!s4$]i2^4__x5!s4$^i2_4__p!sl%_i2`4__p!sl%`i2a4__p!sl%ai2b4__p!sl%bi2c4__p!sl%ci2d4__p6!s4$dS7F!#HsC!#Zy2!$VW$S7G!#tH-3!s;&H!s-&I!#vK&7J!#L5%3!#QT%!$Z:$f5O2S7KO3S7L!#vN+6O2S7Mf7O2S7NQ1>f9Q1Lf4!#Rr$7OO2S7PQ1D!%er'S7Q!#y^&Cf<!#d-$1Af=O2O2S7RQ1<!t&,:O2S7Sf@O2S7T!s=,8O2S7UfBO2S7V!#[M&!tw$9!tE&W!sa%XQ4bO3g00[!%gK%S7Y!#nn-!s+P12Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$!#wp$!#e%$c!s+$dS7Zf0Q12fc!#m%$7[Q12f`!s3&\Q5gQ4v!#o|&Tf!%ba$S7]O2S7^Q1LQ1a!s;+_!s-&`Q7_f`fbQ7]fcf8fCfDfHfYfZf\fMfSOD!#ag]68Q67!#ag'6!#^c$!#_X-zQ1zf!#Zw&64!#X4$7a!#]I'60!#Sb$7b!#]L962!#]L$64O2S7cQ!#_l2Q!sf&dQ3S!#_Y&Q!#^E8!$QB'!#\v'!tL+e!t-$!tl&fQ!#^52RQ4Q!sE+g!#^5'!#XY$[f^O2S7!$Lj$S7i!#^I,7j!#^IC!t{&!$|b+!tK364Q6!$-v'7kO1S7lQ!t#=7kQ2LQ7i!sV&m!s='gQ7m!#]95!#\_165!#^IC66!#^Ib^!}6&nQ1Tf]!zd&oO2S7p!#^I,7q!#^I>_!#^I$7nO2Q!sb%r!#^I$7sQ1a!s|+tO2S7u!#^IL7sQ7tO4S7v!#^ILcffO2S7w!xn&xfefb!#^O~!#^OvQ1GQ7h!#^A95rQ4mQ53Q54f0!|B%!#[kg!#Py3I!#Pg0!#XF&6[!#Qg$_O3Q!#Z[$!#Pm$7y!#QcN`!s}4!#Rf,7z!#Qp07{!t%OcQ!sf4|!sf&!s/,{!#RX<Q!#Q^+!#BU;t!#BwC!#MQBQ!#L;D!#JtD!#IKD!#GAD!#FlD!#E]D!#DN+!#D5@7CQ5^Q!#Cf'S7}!#CdL!#C\$!#CT$!#CL$!#CD$!#C<$!#C4$!#C+$!#B|$!#Bt$!#Bl$!#Bd$!{iE7JQ7LQ7NQ7PQ7QQ!#@i$7TQ7VQ1LQ!#@&$2S7~!#?w~!#?w>!#?t$d!#?g$8!s3$a!s3&!#i/$0f`Q1@O3S8!%o1&c!s6&3!#@6+c!#75$84O!$26$a!s8+5!s-$Q85fafcQ84fdf9fDfEfIfZf[f]fNfT!#@0_4mQ5r!#zq5!#xb2LQ2MQ7r!#?S$7tO!%Gw067!$M{/!w[$86!$`6387!$Fu+!#=x'7p!#=x$!s{%!$Dx/!#?,-\f_O2S88!#9=$89!#?,,8:!#?,D!tc%!$G?+S8;!#?027tQ7p!sE+<O1Q!t#=8<Q2LQ89!sS&=!u&'_Q8=!#=u5!#=C17u!#?,C7v!#?,_3LQ3MO2S8>!#>q,8?!#>q53N!#>W$8@Q1a!%ED&8AO2S8B!#>WL8@Q8AO4S8C!#>WLdfgO!#uz%ffc!#>Q~!#>Qz88!#>Q97dQ68Q6<Q!#s>$]!#>Q{!#h1'!#pq'UO1O2O3S8D!#=0?!#hY18E!t%&!s/+!#ia+!#hk'S!#=9>!#hf-fQ10f3O2S8Ff2!s;'gf5!#hI+O4f!sZ'!s:&f5Q6hO4O4S8G!#>+C!#hZ4!#^k7!#hPGQ6v!#gR%!#h=K6p!#h#/O7Q6sO6S8H!#^4`!#fr$7O2S8IQ!#gW&Q!#g4+!%~<$!&7R&O1O2S8J!#gC+8K!#]3|8J!v7'70O7S8L!#Aad!s_;!#e&I!vA&!#bv&O8S8M!tAD!#e#P6Q!#dd>75Q!#ct%8N!#CYd!t3;@Q7>O7S8O!xJ}6v!yX+PQ7AO7S8Q!t<+!#`}N!#D?dS8R!#5ZD!#_}1!$D~$S8S!#_}'7G!$W=/8T!#BX%4Q7KO3S8U!#E#%1DQ1A!#D8$S8V!#_7&Bf<O2S8W!#_D%!#_:$8X!#_:/!}Z$Yf@O2S8ZQ1>Q7SfBO2S8[Q!#^[~!#^[A8\!#Ee$e!#EX%]Q12fb!s3$Q4|!u{&d!#EU%^!#EU%30!#EK'!%jO%8!#^X$Q8_fafeQ30fbf:f<f=fAfZf\f]fOfU!#^Ub7d!#^U>{Q4m!%dJ+N!#EL$!#?{$`Q!#EO,f0Q5qQ!$>53!$=z'!#D-'8>!#Ek%a!sm$!#AF%!%E6&5{!#EA/]f`O2S8!%mo$S8d!#EA-e!$;j;!$=d38AQ8>!s_+fO1Q!sd=8fQ2LQ8!%&:$S8g!s{'zQ8g!#Cn5!#CP18B!#D~C8CQ!#],a`!#],$8hQ1Tf!#dk%8iO2S8j!#E:-k!#],>a!#],$8hO2Q!sb%l!#ET%mQ1a!s|+nO2S8o!#ETMmQ8nO4S8p!#ETLefh!#ET&gfd!#ET~!#ETZS8q!#EWCc!#EW&S8r!#EZ186!#],-!$9rl!#EZ2!#E?@!#[@28s!#E?&s!#[@+!#[R2y!#E?=!#DLD!#BeD!#A`D!#@of!#?vD!#>wf!#>XD!#=d-!#Z}~!#Z}U8TQ!#<|'8VQ!#<T$8ZQ8[Q!#Zr~!#ZrFf!#<3%tQ7[!$m}&0fe!|{&uQ7^Q!#sA$bff!#sA$;f=f>fBf[f]f^fPfV!#Z7b86!#Z7?!#;j-8l!#;j%n!#Z8+!#ZX$!#rr'!#;R+j!#;R%v!sU&!#Yj+7l!#;O/^faO2S8!#l%%8x!#;O-!$P;4S8!%J,&!#s%48nQ8j!sb+{O1Q!sg8!$Ph&8{Q2LQ8!%K,%8!%E9&7kQ8}!#;U6!#9k08o!#;UDp!#;Uba!#;U%~Q1Tf`!#:W$90O2S91!#;U,92!#;U>b!#;U%~O2Q90O!$P|%93Q1a!sy+4O2S9!$P|M93Q94O4S9!$P|Mffi!#;R&hfe!#;R~S97!#;ULS98!#;f3!#;U@w!#;U'99!#;U'1tQ1zg027YS9:Q2EQ8a!wc&;!s4$A!s4&<!{m&!|s,f0Q8zQ!tT3Q!t&3Q9:Q5pQ!$]K$1@!%I'$!}d1!tG&v!|{%2EQ8!$YC%9=O2S9>!}j1!|&79?!|k,!|6/!|''f0Q8}Q!v}O!uLF2EQ5!u&%S9@Q5p!uO6!u1,Q9:Q7aQ2EQ6!&0b%2S9A!uE;B!u,,!uD6Q9A!uE7S9C!uHb9<!wD$>!to+D!uH6!tk'!uy&7e!w}%7aO2S9EQ!wQ'!w9&!ta`!t[%4bO2S9F!tY4:f0Q9=O2!t`-E!w609=!sh$j!uE+G!w6;H!sg'G!u'7S9I!u-Q5o!t{5!tY&!uC%J!u/3:f0!v`$Q9HQ!t<M!#FJ$9F!#d~-!t2$!$m8G7FQ!$2P&g!#=f$9KQ80Q8!&bW%ff!#34%L!#qC+!&lk$S9M!#Rv'!s8'!&hS%9NfdffQ9Mfgf<fGfHfLf]f^f`fQfW!#Rvb9F!#Rv=!vb$2EQ9!$2G%9O!#>+,!zk't!sB&P!s4$p!y0+Q!$0f1_f!wn$R!#=s$9S!#=s,9T!yW6U!xV0!#ql%S9VQ9P!tT29O!ts$1!tI+WO1Q!sz8X!sz'WQ2LQ9S!tM&!%82&9QQ9!%?]6!#<D19!$0dD9!$0d`2~Q30O2S9Z!#=r-[!#=r531!#=[%\Q8_O2S9]!#=QM!sZ$4S9^!#=QLgfj!#=Q&iff!#Q}~!#Q}>S9_!~/@1GQ9R!#=2+`O!$g'3!$8y&9a!~H/!y|$!~HH8RQ!#^=&h!#^0$8]Q8^!~E&g!tG&b!~E,d!~3&c!~E+!s8'!s-%Q9dfdfhQ9cfef=f?f@fDf]f_f`fRfX!~Eda!~E@Q68Q2EQ8_!z$&e!|p0D!~$2`fcO2S9f!~$&g!~$/h!#\`:!#9R$<!}q3e!}q$Z!}q+iO1Q!sk>i!}n$!#A+$S9j!s='DQ9j!}n7!|@19]!}nE^Q!#Hvac!#Hv$9kQ7]O2S9l!}x/m!#Hl>d!#Hl$9kO2!sb$!~7&nQ7!~7$!#]6M!sZ%4S9!#]6MhfkO2S9q!~:%jfg!#]9~!#]9Z!~7$f!~7,r!#>d/!wI&Q9!&wC$!w:&s!s?$!}M$0Q!sX+@!%:K&uO2S9t!%:K,!s7$u!%:N&v!%=T19v!%:K0u!%:K39w!%:K0v!%:K19x!#3g<5!&xI&9O1S9yO2!tf,!s4$!tc&MQ1N!s7$S9z!tn1!tk09y!tk3!th0!sb0!sC$!#56,10!%-m3!#|U$1O2S9{!%-rI!$Tc-!$Ti&!$^H/8!#_Z$S9|Q5ZO3Q5UO3!#z%+!$UK1!s`09!s`%!$UP&U!sD1OO1O3S9}!#`Y$U!#zS'!#\k@!y@+!y_&1df0!}K%!yf+!}e,0!v_$!sM$!%?y$!sH&O3!#[Y$f0Q1HfjfmO2O1!#7dLi2e!%:b$7!s6$ei2f!s6%8!s6$fi2g!s6%9!s6$gi2h7!%<2$!%2H$h!u8&9sQ9`O3eQ9Yg015k!#@|$Q9tQ9vQ9wQ!zE?!#et;Q!#3@&!#ek&?Q6NQ!$vt/X!#eP%O2S9~!sM&!s/8!#eI1!$'`7!$'2&3Q8F!$'I$!zB$2O2O4S:0!$'>~!$'>5!$%L$!'9$%2S:1!$'N56r!$&|%!#|o\!$_295O6S:2O7S:3!$#^p!}y@:1!$d}0:4!tn;6O6S:5!$$N=9Q70O7O7S:!v;\=Q7!ux$7!$$+|:1!ua+8Q78O7S:9!t<+!sfF9|!$+P'!#ihY!#i\<!#iS;!$$001!%=&+Q28Q8S!$$,-!$#;+!{&$:f4O2!%Zb/3!#<J$:;f6O2S:!$#l$Df7!#57$!sc'5O2S:=!':g&:=f;O2!#;8&df5Q1vO2!#:90!#jYK!#jM;!#H=$j!#H=$9KQ9L!u%&i!u%&!tk$9q!&$\+fgfjQ9qf?f@fafTfZO=!#70L!#6~$!#6t$!%Cfg!zS]!}6+!sSE^Q5Z!$86+!%DO;>Q4xQ5?!%DOQ4O6!#9U&YQ9`O3!yP&4vQ4|!xy%5gQ4qO2!#ZI57!#J|$Q2EQ9l!#Ig%Q2LQ4[!#C0$:!#bP&9GQ:?!#IE6!#Ge09!#k=D9!#k=cd!#IE$:@Q!$L\$!%~:=!#>X'e!#>r$:@O2!s\%2!uU$AQ85O!&[<M!sW%4!#I9LiflO!#TJ%kfh!#I6~!#I6>Q1GQ4Z!#Hr&O3fYQ1>Q83Q4v!y8%8^!#^N'!y609d!y6+!vf+!wB$BQ9cO2S:C!yK-7!#qb%:D!#P%+:D!x;<:C!x%I!#R2$Q:BO2!tC$!x%&EQ9dO!&agM!sW%4!z;cf!uw&FQ1Tf!'O3$S:G!zEKg!uB&FO2Q!s\$!uB%HQ1a!ss+I!zOPHQ:I!zOOkfnO2S:J!#V#$:Kfmfj!zU~!zUD7!#qf'O3S:Lf0Q9L!%Y0>j!#9N%M!#Ms%!#<V-7H!$vU-h!%[p3!si&k!si$!{T61af!'Na$S:N!{1&O!{a,5!xh&PQ1T!sN+QO2S:R!{k-:K!s`&S!t%3i!#R`,:T!s~,j!s~$Q1T!sH&S:U!#K}&2Q:S!|N=R!z2In!xY&VQ:PO2Q:Q!z5+WQ:N!|QP!sW$!|Qd!'R4$S:XQ1Tf!&TK$S:YO2S:Z!uHIo!uH&[Q:XO2Q:Y!uH+\Q1a!sy+]!|WP\Q:]!|WOsfv!#8$%S:^f=fr!|T~!|TD:J!#Yw':_O!%aS'i4CAS!%^U$i!s+$A!s+$B!s+$CpB012D!%aE+:>!|b35!%eL&g!|Z5:M!%w>24rQ1Lf0!#T#%S:`Q4{Q4u!#ZD%:a!#F$'Q1T!%$Y%S:!'`9%:!'0G$O2S:c!sN-af3!sN&d!sN&!#ep$O2S:e!~,&4!y+%Q1Tf4!|q&!'TF%!s5%O2O3S:f!~N9!$dK$S:!#cE$!}K+!tK$!zc$hQ1T!sL+iO2S:!#vg':kQ2L!x|&pfsO2S:l!#WA%!zK$m!t;3n!~`,!~],o!~]+!sE%!~Z-m!~Z=j!|8Is!z_&nQ:hO2S:oQ:i!|;+pQ:g!~]P!sW$!~]ds!vx&qQ1Tfr!vx&rO!#<0It!uH&sQ:qO2Q!s_$!uE%tQ1a!sv+u!~ZPtQ:u!~ZOxf{!~Z+vQ1@fw!~[~!~[El!~[,wO3i2j3ET!#Nd$ji2k4Htl!s4%ki2l4Hth!s4%l!~p%i2m3H!sU&mi2n2T!#R?$n!#KW&DO2S:x!~&${!~&'y!~&/!s+$!w<$z!}[&z!~'+{!~'/!sO,|!sO&|!~++}!}V'@!}8&:z!|<%:|!}w%~f?!}y34m!%v+$;0!}?,ofrO2S;1!}?-;2!}?0:]!}8+:!#oK&Q;2!zt?:hQ!uR%!#mM';3!zc?r!y2%;4!},$!sb%!zc$;5!uF$!}&M!sW%!}&dr!}&%;6Q1Tf!'e3$S;7O2S;8!uK/9!uK<:nQ;6O2Q;7!uA+:Q1a!sr+;O2S;<!}%M;:Q;;O4S;=!}+Mwfz!}+';>Q1@fv!}+~!}+D;1!}++;?O3e!|C$j!s+$k!s+$l!s+$!%yh$mfkf0f[f2fQfMfLO;!s<$!%q/$i!sN-!%z8&gf0fWf`f]f<O:!sR%f!%z:I82Q5gO!%z,$|Q82Q:Lf!$-l$!#G{69b!#Gn51cfk!#]F,!%?7'!#<_%hQ!#Gf6!#GQ-m!z,&@Q:QO2S;A!#:q'!#G<,!#G&':PQ!#FqI;A!#8sE:VQ;@!#Fg/;B!#FgQ!sW%!}+a7W!#Eo$!u#F[Q7W!#FF/;CQ!#F<P!sW%!#:`G:^fuf=!|H~!|HA!#Eu+!#Em,U!s+$V!s+$W!{5$!&$4,9L!za9j!za-5i!za'9b!{O0:`Q:aQ:cQ:eQ!#D27;;!#8\';8!zA+!#CA&:k!#Bd8!#6$1;<!yrD;=!yd`!#E^$9!#6l%D!ynIs!#9u$!sU$!yn%EQ1a!sl+F!yxPEQ;F!yxJvfzQ1@!yy~!yyBwO3i2o3ET!#hs$oi2p4Htl!s4%pi2q4Hth!s4%q!z>%i2r3H!sU&ri2s2T!#lN$sQ:xQ:yQ:{Q:}Q:~!#IB+!'{6$S;GQ!#IE0q!#5Q%HQ1T!sK+IO2S;J!yt&S;K!yt$!$JE2!#@Q'qftO2S;L!#@Q-MQ;!&Jr-!{u$GQ;L!#Y3+f0f@f@n0112S01!sJ%pB212S!{\0;KQ!#AF';0!#A->;J!yzF;4Q;HO2Q;I!yz+NQ;G!#6kO!sW$!#6kW!#Bd::o!#BR-O!#BR%!{QL!sW$!{QH;>fy!{Q~!{QD!#?`+o!s+$p!s+$q!s+$!&1A$rfhf0fUf2fHfDfC!#?`5!&1i0df0fQf_f\!#?`P!sD-!&1k,i2t2M!#o,$t!#6z268Q9OO2Q!$DC-68!$D8$9XQ!$>LA!$%~%V!&43+Q9J!s3/@g0287S;P!&/_&O6Q9;Q;P!$MB&O6Q8fg029aS;Q!$pw$!$&\_!#sp2!$%AD!#~sD!#}+D!#|eD!#{q,7@!#{ErS;R!#{H<>Q4rf3O!#zi&4uf5O2Q:<O2S;S!#O~'f4O2S;Tf8O2S;UQ1>Q;Tf:O2S;VQ;T!#zFjS;Wf0Q!$e`'8uQ1LQ:!+;>$fcffQ:IfGf]fPfVO<!#v|LS;X!$owX!%6VE!%L&'!%xj1[O1O2S;YQ6P!%N+1;Z!$1z,!sk+NO3S;[Q!&%~5DO2!$28+;\!sc&!s/,Z!$2/<!%L|~!%L|'!$,I:0!%4sA{!#|a1S;]!$,s|6y!%4E'2O7S;^!$qFC!%N<D?!$qFM!$4:j=O6S;_O7S;`!$0&N7C!$0j&;a!$ru~!$ru0i2u4__p7!s4$u!|mH!%O,$1>f7Q1Lf6!#\g&;b!#3y%9O2S;c!$0E&Df;O2Q8WO2S;dQ1>Q7Uf>O2S;e!s3&@O2S;fQ1>Q8YfBO2S;g!#]~&cQ1df8Q1`O2f9!t3%h!#4v=!#56N!$t1M!s+$u!#5K$1LfeQ1QO2!#5U0G!#hI%!u,$:IO2Q:IfcfeQ:Gfff;fFfGfKf]fPfU!$t8Q4O6Q5wQ;QQ5vQ4I!wL'!'3u,1f0O2O2g02;JS;i!#8Z%2O2Q::O2S;!&Ox&;iQ::Q4r!tv+1H!&<3$!$48&S;kQ;j!sC,3f2!sC,g02;cf!&OtBSi2v1!y|%vS;l!t|&;!&O|$S!s+$vS;m!%_@`!#8@<!#7S'I!#7S%nQ6RO2S;o!#7/&!s/7!#7A:!%$k~!%$k+!#7AY8J!#7A3p!t9C!#6PD!%%:D!%EL]I!#8,'>O7S;q!#7cCB!t[Z8PQ!#6~$r!sg'g02<H!v29a!#7BGD!w--s!#7D~!#7D0!#7<M!%'D$;bQ!#6y+?Q10f6Q1@O3!$?h$>Q1Df<!#6G$tQ!#7$%M!#7$$u!#Dv+9O2!#7/$vQ;iQ;h!~q&4b!s`%w!#7%~!#7%A!$mH$1Lfc!#7+$83Q9LQ1LQ84!#7%-85!%_N$cfg!%_N$<f>f?fCf^fP!$m/Z!$@tG;RQ!#GF37`fcffQ7_f>!#G>Vx!#8R$zQ;Q!&UA$Q;x!#67t!#FV2_!#G1'yO2S;z!#6,&!s/7!#6?~!#6?D!#5N~!#5N+!#4]f!#4>+Q!#Ci~!#Ci2!#3KY!#3$$;uQ;vQ!#BU~!#BUF7[Q1Lfb!~R%!#BU'7]!~R/7_O2!%7i7]fO!%7gS4O6Q8bQ;QQ8aQ8AQ;lQ;m!${4N!}4O!%xb4JQ10Q;Y!$[w%!#QO-{!}i-nQ!}S%!%BI&!s/,{!#P~~!#P~E!#P5D!#OD~!#ODN!#Nb,!#=o~!#=o]!#N,$!}J&d!}J$fQ;gQ!#<v~!#<vF1Lff!#<s%0!#<v+9M!}J/9N!%'%9^fQfV!#<vY;X!$Sq,!#cx$!%Av&!%VO+!s7&5tQ!%N7A8rO3eQ5r!#cy,67!s3-7b!s3-5o!s3-!tO7!'>@'!%ut-1!&7#'c!$x\$!'=a,!#B4$!#h\2!'=b'!%u/'!'=0,!$yH,;}!%v'D!tB'!'=24!sd7!':coeQ4!&~B+iQ2Hg02<lO6Q3=g02>VS;~fXfWQ35!#B;G!#gB5!$p{,!#4[:!#Z];!#^9@!&K<$!'+v$!'`N'!#Z?%<0O7S<!&,8+<1!#32BS<!'Kw$!$Bz$2f!s{-S<!+q=%::!';;%!'ae+!}n/S<4f0f_fLO2!|CM!vv~!vv`[!#Mf+<!%m:+<5!vfE6!z{$s!vO0K!vJ57f0f^fKO2S<8!vMq!#7R8!#nsT!v_^^Q!&X,-<9!#=GC!$oYO:4Q:2!$ni?:5!%u~$!tDB!$nf<0!sd\:8Q72!sd-<9!#=CY!#=75S<:!#<w9!$Mi,!+`z%!#q?&4!}r&;f5!s?%>Q;Tf7O2Q;c!s3%Q7O!$lZ?!#q4IS<;f0Q81Q12f^!%A5$<<!#U:%]Q1@O3S<=Q82f^faQ7of=fXfKfQO;!{dMO6O6Q2sQ;~f[fZQ2m!#3DG<2Q<4f0fbfR!#4Hs<6Q!~$$afQO2S<>!t,s:Q!vt'<<Q!v],90fF!v][1Q2hQ1uO2g01=G!s3%!$p/g!$opF!#:M$u!#:H'!$oI;9u!$oAN!#XIP!vk,Q12Q9R!$sx,!v{$Rf7!v{&!#XVM!%&zr!&0C1!&Ff'\!&Ff$!#x_&!#N4$<?!s]&<?!#Mo-!#8;d:2Q<!#5bE!$$Lq!y`@9|!#h#0!#6\k!s+$!$}==>f3Q<3O2Q;SQ;UQ;VQ1LQ1df4!$6|%Z!#6Df!s+$cf0Q7[Q!&[i14ZO2f`fcQ4Zf9fZfMfS!z_O!s+$!${W%O5O6i2w2Hx!s6$wQ3rg01ifS<@fZfYQ1x!#6XLQ!#5LNS<A!#6VO`fP!#7ZNS<B!#6VO7\Q12f]!#:L%CQ4oQ5gf]f`Q8ifEfWfJfP!#6`NS<DO6O6Q3qQ<@fWfVQ2j!vhO!#D8MS<E!vhP]fJ!vhQF!vhS!v^05~f<!v^WG!#:C$!+@7$kQ1yO2!#:K&kR!s8%Q1uO3O6Q1aQ3!$d7$g01l7S<H!s6%!#6|IQ!#JtW!&5r^!$&m93O6!#6`-!$,u\p!%,=G!'$9%!#w?+!#6<I_S<I!#5g&2f!'V{$!#LS$f!%2z-Q8SO2Q1LQ8!%HV$!#5k3!#5_&_S<Jf0Q<Cf]fXfJO4!y=M!xm+k!$a/$<H!s1%!zpIIQ!tG$7\f`fYfP!tGU~!+Ko%g01lZS<K!s5&!sA%!+Q=%<K!s0&!{4%21!zz$!+ig/g01nDS<L!#3-&<EQ<FQ!{h,21!{S$!sZ0Q<L!#7G&<AQ<BQ!#3w%2BQ1rO1g01ooS<M!,Es$g021\S<N!s4%!t-&!vA0!#Cd-!vM-!#Sv~!#Sv6^Q9}!#P=,!&#J+<O!#SvDPQ!$Tk$!#Sv%Lf1!$s]%!#Sv0Qf0f\fI!#5ZNO6S<RO4!v}&GfZfYfXO3S<SO1Q<M!s6%Q<N!s/'!wW$!v~G<PQ!t^$_fO!t^ST!t^%9!x]&23ES<U!xO'!t{&9Q!tp%U!tg'T!#bn-FQ<SQ1rO2Q1GQ3~!$O}+!$J</!$I@&11!#^s%!$I@1!s+$q!sL?!'UE'!$cp%!sxHl!sxHr!s+$Wi2x3Hs!#C>$xf!'[V$3i2y4pk_si2z4pk_Ei2{4pk_Tn30!$22+3112y12z12{!sd$!'l}$Ci2|3Hs!#D=$|!sw'!s_@!$M$$Ai2}2H!,6G$}!s+$!$M:$Bi2~2P!$f$$~i302PApB013!uh%s!s+$Xi312!u;%3!&~s$!'nO$Di322!tZ%32o").
Qed.
