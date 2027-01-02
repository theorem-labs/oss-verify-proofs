(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Z_ukit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 2 of its 173 lines of code are new or changed and 1 line of the source is left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Z_bkit.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_trkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Z_bkit () := KReplay.lz_vm "##G1I47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib7ZBridge;Z_to_bv_eqmC56Stdlib6ZArith6BinInt1Z3add!sC<6moduloK!u5?2!sD=8positive!sKI3!vE,4Init5Logic2eq00!u5=mul!sC=divC!tG,Classes9MorphismsNtrans_sym_co_inv_impl_m!sF&!sa5?Relation!s6'Equivalence_PER!sXE>eq_e!s[,!u1=pow!u1?@reflexive_proper!sS?:respectfulC4!t?&;setoid_ring>Algebra_syntax8equality!sS86Ncring;eq_not!uR$!y6@1C5!sD+!s<&6PosDef3Pos!z=@7pos_sub!t-@3!vb=sub!sC=opp!v'9!uV%_initial4Zops!v{?I!wP,!wZ0xy!s\?J!sR,eq_dom!sc,!y[E<eq_R!sU=!{G-!sL+_partial_app!{G-!xN=>!u{$plus_com!vIH2Z!zD@?eq!zj&!v=&!xe<div_modK!~m19Datatypes4list01I!tb'9micromega:ZM!s1';!s|%Proof00I!srA0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula07!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op201K!uOA1!v6<8B!t\&C!y#@CZ!sT$Checker_soun!yy3!#9h+1!w,=bool00K!sFA1!tZA=!tZ0C!yu<4f!x`5!ts%5False!yD89SatDivModCZ_mod_nonneg!s,&!},<2le!ssCdiv!ssJ>pow_pos!tCEt!uU84True!#>6=:pow!t&&!wp<:comparison!sp>7!sL%e!~`@3!sD@2!{kE3!sIE!slF5!#A}F!}IF7!#<@=N02C!wX76eq_ind!sB88!sB%_r!w+=mod_add".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma land7_mod8 : forall a, a mod 8 = 0 -> Z.land a 7 = 0.
Proof. intros a H. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2 ^ 3) with 8. exact H. Qed.
Lemma land7_al16 : forall a, a mod 16 = 0 -> Z.land a 7 = 0.
Proof. intros a H. apply land7_mod8. Z.div_mod_to_equations. lia. Qed.
Lemma land3_mod4 : forall a, a mod 4 = 0 -> Z.land a 3 = 0.
Proof. intros a H. change 3 with (Z.ones 2). rewrite Z.land_ones by lia. change (2 ^ 2) with 4. exact H. Qed.
Lemma land1_mod2 : forall a, a mod 2 = 0 -> Z.land a 1 = 0.
Proof. intros a H. change 1 with (Z.ones 1). rewrite Z.land_ones by lia. change (2 ^ 1) with 2. exact H. Qed.

Ltac al8 X := first [ rewrite (land7_al16 X) by (Z.div_mod_to_equations; lia) | rewrite (land7_mod8 X) by (Z.div_mod_to_equations; lia) ].
Ltac al4 X := rewrite (land3_mod4 X) by (Z.div_mod_to_equations; lia).
Ltac al2 X := rewrite (land1_mod2 X) by (Z.div_mod_to_equations; lia).

Ltac gF := zstep; br_false.
Ltac gT := zstep; br_true.

Lemma ltu_neg_false : forall p a, 0 <= a -> a + Z.pos p <= 2^64 -> bv_ltu (Z_to_bv 64 (Zneg p)) (Z_to_bv 64 a) = false.
Proof.
  intros p a Ha Hp. unfold bv_ltu. rewrite (Z_to_bv_eqm (Zneg p) (2^64 - Z.pos p)).
  2:{ rewrite <- (Z.mod_add (Zneg p) 1 (2^64)) by lia. f_equal. }
  rewrite !unsigned_lit by lia. apply Z.ltb_ge. lia.
Qed.
Ltac gN := zstep; lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
  replace c with false; [cbv iota| symmetry; apply ltu_neg_false; lia] end.

Lemma b0h_w : forall X, 0 <= X < 2^16 -> bv_unsigned (Z_to_bv 64 X) mod 2^8 = wrap8 X mod 2^8.
Proof. intros X HX. rewrite unsigned_lit by lia. rewrite wrap8_mod, Z.mod_mod by lia. reflexivity. Qed.
Lemma b0h_land : forall X, 0 <= X < 2^16 -> bv_unsigned (Z_to_bv 64 X) mod 2^8 = wrap8 (Z.land X 255) mod 2^8.
Proof.
  intros X HX. rewrite unsigned_lit by lia. rewrite !wrap8_mod by lia. change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
  rewrite !Z.mod_mod by lia. reflexivity.
Qed.

Lemma xor_guard : forall a b, 0 < a -> 0 < b -> Z.lxor (Z.b2z (0 <? a)) (Z.b2z (b <? 1)) = 1.
Proof. intros a b Ha Hb. rewrite (proj2 (Z.ltb_lt 0 a) Ha). rewrite (proj2 (Z.ltb_ge b 1)) by lia. reflexivity. Qed.
Ltac gX := rewrite xor_guard by lia; gF.

Lemma shl_guard0 : forall v k, 0 <= v -> 0 <= k < 32 -> v < 2^(31 - k) ->
  bv_swrap 32 (Z.shiftr (bv_wrap 32 v) ((Z.lxor k 18446744073709551615) mod 32)) = 0.
Proof.
  intros v k Hv Hk Hs. rewrite zb_lxor_ones by lia.
  replace ((18446744073709551615 - k) mod 32) with (31 - k).
  2:{ replace (18446744073709551615 - k) with ((31 - k) + 576460752303423487 * 32) by lia. rewrite Z.mod_add by lia. symmetry. apply Z.mod_small. lia. }
  assert (R : 0 <= v < 2^31).
  { split; [lia|]. eapply Z.lt_le_trans; [exact Hs|]. apply Z.pow_le_mono_r; lia. }
  rewrite (bv_wrap_small 32 v) by (unfold bv_modulus; cbn; lia).
  rewrite Z.shiftr_div_pow2 by lia. rewrite Z.div_small by (split; [lia|]; exact Hs). reflexivity.
Qed.

Lemma land16_small : forall x, 0 <= x < 2^16 -> Z.land x 65535 = x.
Proof. intros x H. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. apply Z.mod_small. exact H. Qed.

Lemma xor_guard1 : forall b, 0 < b -> Z.lxor 1 (Z.b2z (b <? 1)) = 1.
Proof. intros b Hb. rewrite (proj2 (Z.ltb_ge b 1)) by lia. reflexivity. Qed.

Lemma shl_guard_ok : forall bv, 0 <= bv < 32 -> Z.land (Z.b2z (bv <? 32)) (Z.b2z (0 <? 1)) = 1.
Proof. intros bv H. rewrite (proj2 (Z.ltb_lt bv 32)) by lia. reflexivity. Qed.

Ltac shl_g0 := rewrite shl_guard0 by first [lia | apply (Z.lt_le_trans _ (2^15)); [lia| apply Z.pow_le_mono_r; lia]].
Ltac shl_g1 := rewrite shl_guard_ok by lia.

Lemma xor_guard_sub : forall a b, 0 < a -> 0 <= b -> a <> b -> Z.lxor (Z.b2z (0 <? a)) (Z.b2z (Z.lxor a b <? 1)) = 1.
Proof.
  intros a b Ha Hb Hne. rewrite (proj2 (Z.ltb_lt 0 a) Ha).
  assert (NZ : Z.lxor a b <> 0) by (intros E0; apply Hne; apply Z.lxor_eq; exact E0).
  pose proof (Z.lxor_nonneg a b) as NN.
  replace (Z.lxor a b <? 1) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.
Lemma xor_guard_sub0 : forall a, 0 < a -> Z.lxor (Z.b2z (0 <? a)) (Z.b2z (a <? 1)) = 1.
Proof. intros a Ha. rewrite (proj2 (Z.ltb_lt 0 a) Ha). replace (a <? 1) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity. Qed.
Ltac gXsub := first [ rewrite xor_guard_sub by lia | rewrite xor_guard_sub0 by lia ]; zs; br_false.

Lemma mod32_add_mod64 : forall x b, (x + b mod 18446744073709551616) mod 2^32 = (x + b) mod 2^32.
Proof.
  intros x b. rewrite (Z.div_mod b 18446744073709551616) at 2 by lia.
  replace (x + (18446744073709551616 * (b / 18446744073709551616) + b mod 18446744073709551616))
     with ((x + b mod 18446744073709551616) + (4294967296 * (b / 18446744073709551616)) * 2^32) by lia.
  rewrite Z.mod_add by lia. reflexivity.
Qed.
Lemma swrap32_add_mod64 : forall a b, bv_swrap 32 (a + b mod 18446744073709551616) = bv_swrap 32 (a + b).
Proof.
  intros a b. unfold bv_swrap, bv_wrap. change (bv_modulus 32) with (2^32). f_equal.
  rewrite <- (Z.add_assoc a), (Z.add_comm (b mod _)), Z.add_assoc. rewrite mod32_add_mod64. f_equal. lia.
Qed.
Lemma wz_add_mod64 : forall a b, Z_to_bv 64 (a + b mod 18446744073709551616) = Z_to_bv 64 (a + b).
Proof.
  ltac2:(KReplay.run1z (kr_t_Z_bkit ()) [] "##HBp%1p%2p'2g0000S10Q10g000Ng0022S11f1g002OS12f0g002oS13g003MS14Q!s%~!s%~!s%%g0042S15O1!s$,S16!s5/!s$~!s$2S17O2S18O2S19Q11f1f0O2g004WS1:Q10f0Q11g0051S1;Q17g005NS1<f0Q!sa%=O2Q!sf%>O3g005kQ10Q!sb$O1g006f!s617X!s0$O3Q12Q11f2Q12f1!ss&?O2S1@g008IQ13!vN$!vF$S1A!s6$6O1S1BO2S1CO2S1D!sj'f1O2S1EQ1CO2!s~,1Q!u%$Q1<!t/+FO2Q!t4%GO2S1H!sX$g008!tt%0Q10i201bpB1120i211a!s1$1S1Ig009SS1J!sP+!sK%g00::!z|%:g!s-%;OS1K!u#$5O1!sU+Q10f1f!s0,2Q!{8$;m!w;%S1L!v?$<NS1M!s9%i221yi232y'n0112200030010123!s'$!sr/Mf0f1!uC$<oQ1LO1!sY9i241xi252x!sz%4!sG,5!s'$pB0122!s+$4S1NQ1;g00=MS1Og00=jS1P!x<->GS1QO9O2S1RQ!v9,!sF%!s-'O4S1SO4S1Tg00?0Q1IQ!s1%fS1U!vl2Q1SQ!s;,!t6+@]!sp&O4!yP&EQ1Hg00AL!sg12Q!tW8RO4!{-%BG!s>$!wd-N!y<$OQ!uN,Q1Qg00C2O:f2g00CYS1VQ10f2O!zh$Gf0O;Q1C!s%$V!su$CO2O:O7i265lemma!v\$6g00DE!|7$g00DfS1Wg00EFS1X!uJ$F2S1YQ!s3'RS1Z!ud'G0S1[!s3+NS1\g00H2S1]!s;'H]S1^g00I<S1_Q1_g00I\S1`g00J<S1aQ!sQ&Q1^Q!sG$Q!sB%`S1b!zb%KKS1c!u3$!|#$dg00KnS1eQ!s<&KO2S1fO4g00LUS1gO7O6g00M5!t%,`O2S1hg00MWf0!vI$NIS1ig00NcS1jg00OCS1kO2!vw$!s6$cf!ve$Q1kO3dg00PO!t;%f1O3O4S1li274__ffpB2127i288__varmap!s8$8i295__wit!s5$9!wy%!~C$KO3g00PnS1mpB1000f0i2:7__arith!sU$:!sI$QK!#4k%g00R<S1nQ1Kf0O2Q!s0$!v-&o!s4'2f2!s9&pO2!t#%!s+%g00RX!#3_%!sS%f1O2Q!s`,<f3!sC$!s]4SIQ1AQ!#4v$qg00T1S1r!sY$AO2S1s!sg'BO2Q!s?&C!sk'S1t!s/'u!sN'!s\$vg00TMS1wg00Ti!t/%f1O3pB0000i2;2H!zU%;S1xQ1vQ1w!sf'C!tp-!sF$yf1Q!x6$UMg00V3!t4'O2Q1seO1S1zQ1t!}/+Q1W!{,$Q!{5,VT!y|%W2S1{!|J-!s2$3O2O4Q!{H&Q!zk9Q!zf'WPS1|!t3$|!s7%X3S1}!s7$5O2S1~Q!s4&!#8z%2S20!xU$XVS2!#6{$}!s_%Y9!sH+2g00Y^!sC$!{T%A!x|$ZAQ16O1O3S23O3O3Q1e!tE%Q1~!s/&!sy&dQ22O3Q20O3O3O4Q1gO7Q1hQ1l!zw%!zk%!zb%i2<4__x1!wD$<i2=4__x!#6_$=i2>4__x3!s4$>!vp-!{=%1Q11!#7}$Q1;f2!#3o$2!s;$!#:}'!vy%O2O2O3!x/$<!s+$=!s+$>f0Q1<f6!zd&2!s0&f7O3!{x%i2?6__sat1!s6$?i2@!s6%0!s6$@!s<'A!s<%2!s6$Ai2B!s6%!sl%B!t~-9!td$=!ty-1Q1>O2!wZ$Z_!sM'@!sM$F!sM&S24!ul-!s\$3Q1pO!uh%S25Q12f!#6f%3i2C1z!vO$Cg00[;!sZ$D!sf,25f0!{^$12CQ1i!sE%!#>V$24!#>/&[Y!tR$FQ1CQ1qQ1uQ1xQ1yQ!{@&!{71Q!#7A%!zr,\!zr9!{1>Q2!ye%f!yD&O6!yF;!u}'CQ1KO3Q!#4}+!wx%!wX%!wd/O4O6Q1Hf0O6i2D1H!s<$D!x~%0120!s+$1o").
Qed.

Lemma slti0_false : forall i, 0 <= i < 2^63 -> (Z.lxor i 9223372036854775808 <? 9223372036854775808) = false.
Proof.
  intros i Hi. change 9223372036854775808 with (2^63). rewrite zb_lxor_pow2_small by lia. apply Z.ltb_ge. lia.
Qed.
Lemma xor_guard_idx : forall q p i, p <= q -> 0 <= i < 2^63 ->
  Z.lxor (Z.lxor (Z.b2z (q <? p)) (Z.b2z (Z.lxor i 9223372036854775808 <? 9223372036854775808))) 1 = 1.
Proof. intros q p i Hq Hi. rewrite slti0_false by exact Hi. rewrite (proj2 (Z.ltb_ge q p)) by lia. reflexivity. Qed.

Lemma eqb_neg_false : forall p a, 0 <= a -> a + Z.pos p < 2^64 -> bv_eqb (Z_to_bv 64 a) (Z_to_bv 64 (Zneg p)) = false.
Proof.
  intros p a Ha Hp. unfold bv_eqb. rewrite (Z_to_bv_eqm (Zneg p) (2^64 - Z.pos p)).
  2:{ rewrite <- (Z.mod_add (Zneg p) 1 (2^64)) by lia. f_equal. }
  rewrite !unsigned_lit by lia. apply Z.eqb_neq. lia.
Qed.
Lemma eqb_neg_false' : forall p a, 0 <= a -> a + Z.pos p < 2^64 -> bv_eqb (Z_to_bv 64 (Zneg p)) (Z_to_bv 64 a) = false.
Proof.
  intros p a Ha Hp. unfold bv_eqb. rewrite (Z_to_bv_eqm (Zneg p) (2^64 - Z.pos p)).
  2:{ rewrite <- (Z.mod_add (Zneg p) 1 (2^64)) by lia. f_equal. }
  rewrite !unsigned_lit by lia. apply Z.eqb_neq. lia.
Qed.

Lemma slt_lxor : forall a b, 0 <= a < 2^63 -> 0 <= b < 2^63 ->
  (Z.lxor a 9223372036854775808 <? Z.lxor b 9223372036854775808) = (a <? b).
Proof.
  intros a b Ha Hb. change 9223372036854775808 with (2^63). rewrite !zb_lxor_pow2_small by lia.
  destruct (Z.ltb_spec a b); [apply Z.ltb_lt; lia| apply Z.ltb_ge; lia].
Qed.

Ltac lit_logic :=
  repeat match goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      match c with
      | context [Z.lxor ?a ?b] => is_Zlit a; is_Zlit b; let v := eval vm_compute in (Z.lxor a b) in change (Z.lxor a b) with v
      | context [Z.land ?a ?b] => is_Zlit a; is_Zlit b; let v := eval vm_compute in (Z.land a b) in change (Z.land a b) with v
      | context [Z.lor ?a ?b] => is_Zlit a; is_Zlit b; let v := eval vm_compute in (Z.lor a b) in change (Z.lor a b) with v
      end
  end.
Ltac guard_b2z :=
  repeat match goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      match c with
      | context [Z.b2z (?a <? ?b)] => first [ rewrite (proj2 (Z.ltb_lt a b)) by lia | rewrite (proj2 (Z.ltb_ge a b)) by lia ]
      | context [Z.b2z (?a =? ?b)] => first [ rewrite (proj2 (Z.eqb_eq a b)) by lia | rewrite (proj2 (Z.eqb_neq a b)) by lia ]
      end
  end; cbn [Z.b2z]; lit_logic.

Ltac guard_al c :=
  match c with
  | context [Z.land ?X 7] => al8 X
  | context [Z.land ?X 3] => al4 X
  | context [Z.land ?X 1] => al2 X
  | _ => idtac
  end.
Ltac guard_notb c :=
  match c with
  | context [Z.lxor ?X 18446744073709551615] => rewrite (zb_lxor_ones X) by lia
  | _ => idtac
  end.
Ltac gdecide_false :=
  lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
    try guard_al c; try guard_notb c; try (rewrite xor_guard by lia); try (rewrite xor_guard1 by lia); try (rewrite xor_guard_sub by lia);
    try (rewrite xor_guard_idx by lia); try (rewrite slti0_false by lia); try (rewrite !slt_lxor by lia); try guard_b2z;
    lazymatch goal with |- evt _ _ (MS _ _ (if ?c' then _ else _) _ _ _ _) =>
      first [ br_false
            | replace c' with false; [cbv iota| symmetry; apply ltu_neg_false; lia]
            | replace c' with false; [cbv iota| symmetry; apply eqb_neg_false; lia]
            | replace c' with false; [cbv iota| symmetry; apply eqb_neg_false'; lia] ] end
  end.
Ltac ustep T :=
  let t := eval cbv in T in
  zs2;
  try (lazymatch goal with
       | |- evt _ _ (MS _ _ (if _ then Z_to_bv 64 t else _) _ _ _ _) => gdecide_false
       | |- evt _ _ (MS _ _ (if _ then _ else Z_to_bv 64 t) _ _ _ _) => br_true
       end).
Ltac uwalk X T :=
  let x := eval cbv in X in
  repeat (lazymatch goal with
          | |- evt _ _ (MS _ _ (Z_to_bv 64 x) _ _ _ _) => fail
          | _ => ustep T
          end).

Ltac at_pc X :=
  let x := eval cbv in X in
  lazymatch goal with
  | |- evt _ _ (MS _ _ (Z_to_bv 64 x) _ _ _ _) => idtac
  | |- evt _ _ (MS _ _ ?p _ _ _ _) => fail 0 "not at pc" x "but" p
  end.
