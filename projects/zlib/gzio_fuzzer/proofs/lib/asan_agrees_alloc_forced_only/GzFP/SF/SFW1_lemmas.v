(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Common/SFW1_lemmas.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed. *)
(* Modified by Theorem Labs, 2026-12: 4 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.Lib Require Export SFModelF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_SFW1_lemmas () := KReplay.lz_vm "##X'I47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>t!s`@2!sD=8positive!sKI3C:9OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only4GzFP3Lib7ZBridge;Z_to_bv_eqmC45stdpp9bitvector;definitions8bv_swrap!uh>N02!vJ<6shiftr!ucG!w7=4land!sD<3subC!xo78eq_ind_r!tl=modulo!t%=pow!yr82eq!yq>3ad!t}>div!sC<7div_mod!uF83not!s}=mul!sC<=mod_pos_bou!vh>!sM$neg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!vc;1!v}29Datatypes:comparison!w1>7!sL%eK!sm;4list02I4!sg&9micr!ty$:ZM!s1';!s|%!|o$00K!sRM3!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N4!sR67EnvRing3Pol02!sGC3!sGC1!#5~?!v[L5!sOK7!sOK4!vFN2!sRN1!zFB!{U=!sF%!z:76VarMap1t!vO8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!v{C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!{L8!t|35!sJF4K!uHL1!{Q>5PExpr!sI8!st13Op2!|C@!sp&!~C=!v>%!t8J5!sm<6option!yI8!vC37!t;I!v?F!upF5!sIE4!yr<8B!u&&!sH6!}g-CZ!sT$Checker_sou!zO?bool00K!sFA1!t@A=!t@0!sR6!}?&4f!|&5!#;q$5False!#;N=?!#BF$_div_pow2!#DgrSFModel6land_1!t+n2SF;SFW1_lemmas:swrap32_eq!u9z8!u9$W64!t-n4Spec9SoftFloat<wrap64_range!t5}5add!u=~t5sub!t-~t5not64!#FP<lor!tK}6!wj%!#Eo73and!#KU=7!|s%s!#6;E3!sk<>pow_pos_nonneg!~T84Tru!~S?:pow!sf&!#66D7!sm<Bdiv_lt_upper!#Ir%!xc}mul!}2~t<clz64_mirro!#O_34Zdiv1Z>mod_mod_divide!#Kc9x01!#41y>land_even_mask".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.


Lemma zb_land_pow2_bit0 : forall x k, 0 <= k -> Z.testbit x k = false -> Z.land x (2^k) = 0.
Proof.
  intros x k Hk Hb. apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0, Z.pow2_bits_eqb by lia.
  destruct (Z.eqb_spec k i) as [<-|]; [rewrite Hb; reflexivity| apply Bool.andb_false_r].
Qed.

Lemma zb_lxor_pow2 : forall x k, 0 <= k ->
  Z.lxor x (2^k) = x + 2^k - 2 * 2^k * ((x / 2^k) mod 2).
Proof.
  intros x k Hk.
  destruct (Z.testbit x k) eqn:Hb.
  - pose proof (proj1 (Z.testbit_true x k Hk) Hb) as Hm. rewrite Hm.
    set (y := Z.lxor x (2^k)).
    assert (Hy : Z.testbit y k = false).
    { subst y. rewrite Z.lxor_spec, Hb, Z.pow2_bits_true by lia. reflexivity. }
    assert (E : Z.lxor y (2^k) = y + 2^k).
    { symmetry. apply Z.add_nocarry_lxor. apply zb_land_pow2_bit0; assumption. }
    subst y. rewrite Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_r in E. lia.
  - pose proof (proj1 (Z.testbit_false x k Hk) Hb) as Hm. rewrite Hm.
    rewrite <- Z.add_nocarry_lxor by (apply zb_land_pow2_bit0; assumption). lia.
Qed.

Lemma zb_lxor_b31 : forall x, Z.lxor x 2147483648 = x + 2147483648 - 4294967296 * ((x / 2147483648) mod 2).
Proof. intros x. change 2147483648 with (2^31). rewrite zb_lxor_pow2 by lia. lia. Qed.


Lemma bv_wrap32_eq : forall z, bv_wrap 32 z = z mod 4294967296.
Proof. reflexivity. Qed.

Lemma swrap32_eq : forall z, bv_swrap 32 z = (z + 2147483648) mod 4294967296 - 2147483648.
Proof. reflexivity. Qed.

Lemma swrap32_small : forall z, - 2147483648 <= z < 2147483648 -> bv_swrap 32 z = z.
Proof. intros z Hz. rewrite swrap32_eq. rewrite Z.mod_small by lia. lia. Qed.

Lemma sext32_eq : forall z, sext32 z = ((z + 2147483648) mod 4294967296 - 2147483648) mod 18446744073709551616.
Proof.
  intros z. unfold sext32, sub64, M32. rewrite wrap64_mod. change (2^64) with 18446744073709551616. f_equal.
  change 4294967295 with (2^32 - 1). rewrite zb_land_mask by lia. change 2147483648 with (2^31).
  rewrite zb_lxor_pow2 by lia. change 4294967296 with (2^32).
  Z.div_mod_to_equations. nia.
Qed.

Lemma land_swrap32_sext32 : forall z, Z.land (bv_swrap 32 z) 18446744073709551615 = sext32 z.
Proof. intros z. rewrite land_W64, sext32_eq, swrap32_eq. reflexivity. Qed.

Lemma mod_swrap32_sext32 : forall z, (bv_swrap 32 z) mod 18446744073709551616 = sext32 z.
Proof. intros z. rewrite sext32_eq, swrap32_eq. reflexivity. Qed.

Lemma Z_to_bv_swrap32 : forall z, Z_to_bv 64 (bv_swrap 32 z) = Z_to_bv 64 (sext32 z).
Proof. intros z. rewrite <- land_swrap32_sext32. symmetry. apply Z_to_bv_land64. Qed.

Lemma sext32_range : forall z, 0 <= sext32 z < 18446744073709551616.
Proof. intros z. rewrite sext32_eq. apply Z.mod_pos_bound. lia. Qed.

Lemma sext32_small : forall z, 0 <= z < 2147483648 -> sext32 z = z.
Proof. intros z Hz. rewrite sext32_eq. rewrite (Z.mod_small (z + _)) by lia. rewrite Z.mod_small by lia. lia. Qed.

Lemma sext32_mod32 : forall z, sext32 (z mod 4294967296) = sext32 z.
Proof.
  intros z. rewrite !sext32_eq. f_equal. f_equal.
  rewrite Z.add_mod_idemp_l by lia. reflexivity.
Qed.

Lemma sext32_land64 : forall z, sext32 (Z.land z 18446744073709551615) = sext32 z.
Proof.
  intros z. rewrite land_W64, <- (sext32_mod32 (z mod 2^64)), <- (sext32_mod32 z). f_equal.
  change (2^64) with (4294967296 * 4294967296). rewrite Z.rem_mul_r by lia.
  rewrite Z.mul_comm, Z.mod_add by lia. apply Z.mod_mod. lia.
Qed.

Lemma sext32_landM32 : forall z, sext32 (Z.land z 4294967295) = sext32 z.
Proof.
  intros z. change 4294967295 with (2^32 - 1). rewrite zb_land_mask by lia. apply sext32_mod32.
Qed.

Lemma sext32_low : forall z, (sext32 z) mod 4294967296 = z mod 4294967296.
Proof.
  intros z. rewrite sext32_eq. change 18446744073709551616 with (4294967296 * 4294967296).
  rewrite Z.rem_mul_r by lia. rewrite Z.mul_comm, Z.mod_add by lia.
  Z.div_mod_to_equations. lia.
Qed.

Lemma zext32_eq : forall z, zext32 z = z mod 4294967296.
Proof. intros z. unfold zext32, M32. change 4294967295 with (2^32 - 1). rewrite zb_land_mask by lia. reflexivity. Qed.

Lemma zext32_small : forall z, 0 <= z < 4294967296 -> zext32 z = z.
Proof. intros z Hz. rewrite zext32_eq. apply Z.mod_small. lia. Qed.

Lemma zext32_sext32 : forall z, zext32 (sext32 z) = z mod 4294967296.
Proof. intros z. rewrite zext32_eq. apply sext32_low. Qed.

Lemma srliw_pos : forall x k, 0 < k -> srliw x k = Z.shiftr (x mod 4294967296) k.
Proof.
  intros x k Hk. unfold srliw. unfold M32. change 4294967295 with (2^32 - 1). rewrite zb_land_mask by lia.
  change (2^32) with 4294967296.
  apply sext32_small. pose proof (Z.mod_pos_bound x 4294967296 ltac:(lia)) as Hr.
  rewrite Z.shiftr_div_pow2 by lia. split. { apply Z.div_pos; lia. }
  apply Z.div_lt_upper_bound; [lia|]. apply Z.lt_le_trans with 4294967296; [lia|].
  assert (2^1 <= 2^k) by (apply Z.pow_le_mono_r; lia). change (2^1) with 2 in *. lia.
Qed.

Lemma walk_srliw : forall x k, 0 < k -> 0 <= x ->
  bv_swrap 32 (Z.shiftr (bv_wrap 32 x) k) = Z.shiftr (x mod 4294967296) k.
Proof.
  intros x k Hk Hx. rewrite bv_wrap32_eq. apply swrap32_small.
  pose proof (Z.mod_pos_bound x 4294967296 ltac:(lia)) as Hr.
  rewrite Z.shiftr_div_pow2 by lia. split. { apply Z.le_trans with 0; [lia|]. apply Z.div_pos; lia. }
  apply Z.div_lt_upper_bound; [lia|]. apply Z.lt_le_trans with 4294967296; [lia|].
  assert (2^1 <= 2^k) by (apply Z.pow_le_mono_r; lia). change (2^1) with 2 in *. lia.
Qed.


Lemma land_mask_small : forall x k, 0 <= k -> 0 <= x < 2^k -> Z.land x (2^k - 1) = x.
Proof. intros x k Hk Hx. rewrite zb_land_mask by lia. apply Z.mod_small. lia. Qed.

Lemma land_W64_small : forall x, 0 <= x < 18446744073709551616 -> Z.land x 18446744073709551615 = x.
Proof. intros x Hx. change 18446744073709551615 with (2^64 - 1). apply land_mask_small; [lia|]. change (2^64) with 18446744073709551616. lia. Qed.

Lemma land_M32_small : forall x, 0 <= x < 4294967296 -> Z.land x 4294967295 = x.
Proof. intros x Hx. change 4294967295 with (2^32 - 1). apply land_mask_small; [lia|]. change (2^32) with 4294967296. lia. Qed.

Lemma land63_small : forall x, 0 <= x < 64 -> Z.land x 63 = x.
Proof. intros x Hx. change 63 with (2^6 - 1). apply land_mask_small; [lia|]. change (2^6) with 64. lia. Qed.

Lemma land63_64_128 : forall x, 64 <= x < 128 -> Z.land x 63 = x - 64.
Proof.
  intros x Hx. change 63 with (2^6 - 1). rewrite zb_land_mask by lia. change (2^6) with 64.
  rewrite <- (Z.mod_add _ (-1)) by lia. rewrite Z.mod_small by lia. lia.
Qed.

Lemma shiftr63_small : forall x, 0 <= x < 9223372036854775808 -> Z.shiftr x 63 = 0.
Proof. intros x Hx. rewrite Z.shiftr_div_pow2 by lia. apply Z.div_small. change (2^63) with 9223372036854775808. lia. Qed.

Lemma shiftr_bound : forall x k, 0 <= x < 18446744073709551616 -> 0 <= k <= 64 ->
  0 <= Z.shiftr x k < 2^(64 - k).
Proof.
  intros x k Hx Hk. rewrite Z.shiftr_div_pow2 by lia. split. { apply Z.div_pos; lia. }
  apply Z.div_lt_upper_bound; [lia|]. rewrite <- Z.pow_add_r by lia. replace (k + (64 - k)) with 64 by lia.
  change (2^64) with 18446744073709551616. lia.
Qed.

Lemma sext32_gcc : forall v, sext32 (Z.lxor v 2147483648 - 2147483648) = sext32 v.
Proof.
  intros v. rewrite <- (sext32_mod32 (Z.lxor v _ - _)), <- (sext32_mod32 v). f_equal.
  rewrite zb_lxor_b31. Z.div_mod_to_equations. lia.
Qed.

Lemma gcc_sext_low32 : forall v, (Z.lxor v 2147483648 - 2147483648) mod 4294967296 = v mod 4294967296.
Proof. intros v. rewrite zb_lxor_b31. Z.div_mod_to_equations. lia. Qed.

Lemma gcc_sext_low6 : forall v, Z.land (Z.lxor v 2147483648 - 2147483648) 63 = Z.land v 63.
Proof.
  intros v. change 63 with (2^6 - 1). rewrite !zb_land_mask by lia. rewrite zb_lxor_b31.
  change (2^6) with 64. Z.div_mod_to_equations. lia.
Qed.

Lemma gcc_sext_small : forall v, 0 <= v < 2147483648 ->
  Z.land (Z.lxor v 2147483648 - 2147483648) 18446744073709551615 = v.
Proof.
  intros v Hv. rewrite zb_lxor_b31, (Z.div_small v) by lia. change (0 mod 2) with 0.
  rewrite land_W64. rewrite Z.mod_small; lia.
Qed.

Lemma shiftr_mod32_bound : forall x k, 0 < k -> 0 <= Z.shiftr (x mod 4294967296) k < 2147483648.
Proof.
  intros x k Hk. pose proof (Z.mod_pos_bound x 4294967296 ltac:(lia)) as Hr.
  rewrite Z.shiftr_div_pow2 by lia. split. { apply Z.div_pos; lia. }
  apply Z.div_lt_upper_bound; [lia|]. apply Z.lt_le_trans with 4294967296; [lia|].
  assert (2^1 <= 2^k) by (apply Z.pow_le_mono_r; lia). change (2^1) with 2 in *. lia.
Qed.

Lemma lxor31_sub_small : forall v, 0 <= v < 2147483648 -> Z.lxor v 2147483648 - 2147483648 = v.
Proof. intros v Hv. rewrite zb_lxor_b31, (Z.div_small v) by lia. change (0 mod 2) with 0. lia. Qed.

Ltac fix32 :=
  repeat first
  [ rewrite walk_srliw by (first [lia | zrange_nonneg])
  | match goal with
    | |- context [Z.lxor (Z.shiftr (?x mod 4294967296) ?k) 2147483648 - 2147483648] =>
        rewrite (lxor31_sub_small (Z.shiftr (x mod 4294967296) k)) by (apply shiftr_mod32_bound; lia)
    | |- context [Z.land (Z.lxor (Z.shiftr (?x mod 4294967296) ?k) 2147483648 - 2147483648) 18446744073709551615] =>
        rewrite (gcc_sext_small (Z.shiftr (x mod 4294967296) k)) by (apply shiftr_mod32_bound; lia)
    end ].
Ltac wstep := zstep; fix32.


Lemma clz32_mirror_range : forall r, 0 <= clz32_mirror r < 18446744073709551616.
Proof. intros r. unfold clz32_mirror. cbv zeta. unfold srliw at 1. apply sext32_range. Qed.

Lemma land63_mod : forall x, Z.land x 63 = x mod 64.
Proof. intros. change 63 with (2^6 - 1). rewrite zb_land_mask by lia. reflexivity. Qed.

Lemma land63_congr32 : forall x y, x mod 4294967296 = y mod 4294967296 -> Z.land x 63 = Z.land y 63.
Proof.
  intros x y H. rewrite !land63_mod.
  rewrite <- (Z.mod_mod_divide x 4294967296 64), <- (Z.mod_mod_divide y 4294967296 64) by (exists 67108864; reflexivity).
  now rewrite H.
Qed.

Lemma land63_sext32 : forall x, Z.land (sext32 x) 63 = Z.land x 63.
Proof. intros. apply land63_congr32. apply sext32_low. Qed.

Lemma land63_zext32 : forall x, Z.land (zext32 x) 63 = Z.land x 63.
Proof. intros. apply land63_congr32. rewrite zext32_eq. apply Z.mod_mod. lia. Qed.

Lemma land63_gcc : forall x,
  Z.land (Z.land (Z.lxor x 2147483648 - 2147483648) 18446744073709551615) 63 = Z.land x 63.
Proof.
  intros. apply land63_congr32. rewrite land_W64. change (2^64) with 18446744073709551616.
  rewrite Z.mod_mod_divide by (exists 4294967296; reflexivity).
  apply gcc_sext_low32.
Qed.

Lemma landM32_gcc : forall x,
  Z.land (Z.land (Z.lxor x 2147483648 - 2147483648) 18446744073709551615) 4294967295 = zext32 (sext32 x).
Proof.
  intros. rewrite zext32_sext32. change 4294967295 with (2^32 - 1). rewrite zb_land_mask, land_W64 by lia.
  change (2^32) with 4294967296. change (2^64) with 18446744073709551616.
  rewrite Z.mod_mod_divide by (exists 4294967296; reflexivity).
  apply gcc_sext_low32.
Qed.

Lemma land63_not_congr : forall x y, 0 <= x < 18446744073709551616 -> 0 <= y < 18446744073709551616 ->
  x mod 4294967296 = y mod 4294967296 ->
  Z.land (Z.lxor x 18446744073709551615) 63 = Z.land (Z.lxor y 18446744073709551615) 63.
Proof.
  intros x y Hx Hy H. rewrite !zb_lxor_ones by lia. apply land63_congr32.
  Z.div_mod_to_equations. lia.
Qed.

Lemma shl48_congr : forall x y, x mod 4294967296 = y mod 4294967296 ->
  Z.land (Z.shiftl x 48) 18446744073709551615 = Z.land (Z.shiftl y 48) 18446744073709551615.
Proof.
  intros x y H. rewrite !land_W64, !Z.shiftl_mul_pow2 by lia.
  change (2^64) with (65536 * 2^48). rewrite !Z.mul_mod_distr_r by lia. f_equal.
  rewrite <- (Z.mod_mod_divide x 4294967296 65536), <- (Z.mod_mod_divide y 4294967296 65536) by (exists 65536; reflexivity).
  now rewrite H.
Qed.

Lemma shl48_sext32 : forall x,
  Z.land (Z.shiftl (sext32 x) 48) 18446744073709551615 = Z.land (Z.shiftl x 48) 18446744073709551615.
Proof. intros. apply shl48_congr. apply sext32_low. Qed.

Lemma srai63_word : forall x, 0 <= x < 18446744073709551616 ->
  Z_to_bv 64 (Z.shiftr (bv_signed (Z_to_bv 64 x)) 63) = Z_to_bv 64 (if 9223372036854775808 <=? x then 18446744073709551615 else 0).
Proof.
  intros x Hx. rewrite zb_signed, unsigned_lit by (change (2^64) with 18446744073709551616; lia).
  change (2^63) with 9223372036854775808. change (2^64) with 18446744073709551616.
  destruct (Z.ltb_spec0 x 9223372036854775808); destruct (Z.leb_spec0 9223372036854775808 x); try (exfalso; lia).
  - rewrite Z.shiftr_div_pow2, Z.div_small by lia. reflexivity.
  - apply Z_to_bv_eqm. rewrite Z.shiftr_div_pow2 by lia. change (2^63) with 9223372036854775808.
    Z.div_mod_to_equations. lia.
Qed.

Lemma half_land : forall x, 0 <= x -> Z.land (Z.shiftr x 1) 2147483647 = Z.shiftr (x mod 4294967296) 1.
Proof.
  intros x Hx. change 2147483647 with (2^31 - 1). rewrite zb_land_mask, !Z.shiftr_div_pow2 by lia.
  change (2^31) with 2147483648. change (2^1) with 2. Z.div_mod_to_equations. lia.
Qed.

Ltac name_as_by_tac X e tac :=
  set (X := e) in *;
  let RX := fresh "R" X in
  assert (RX : 0 <= X < 18446744073709551616) by (subst X; tac).
Tactic Notation "name_as_by" ident(X) constr(e) tactic3(tac) := name_as_by_tac X e tac.


Lemma sext32_cases : forall u, 0 <= sext32 u < 2147483648 \/ 18446744071562067968 <= sext32 u < 18446744073709551616.
Proof. intros u. rewrite sext32_eq. Z.div_mod_to_equations. lia. Qed.

Lemma shiftr_const : forall x k c, 0 <= k -> c * 2^k <= x < (c + 1) * 2^k -> Z.shiftr x k = c.
Proof.
  intros x k c Hk Hx. rewrite Z.shiftr_div_pow2 by lia.
  pose proof (Z.pow_pos_nonneg 2 k ltac:(lia) Hk).
  apply Z.le_antisymm.
  - apply Z.lt_succ_r. apply Z.div_lt_upper_bound; [lia|]. rewrite Z.mul_comm. lia.
  - apply Z.div_le_lower_bound; [lia|]. rewrite Z.mul_comm. lia.
Qed.

Lemma land_signmask_shl : forall x, 0 <= x < 18446744073709551616 ->
  Z.land x 18446744071562067968 = Z.shiftl (Z.shiftr x 31) 31.
Proof.
  intros x Hx. change 18446744071562067968 with (Z.shiftl (Z.ones 33) 31).
  apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec.
  destruct (Z.lt_ge_cases i 31).
  - rewrite !Z.shiftl_spec_low by lia. apply Bool.andb_false_r.
  - rewrite !Z.shiftl_spec_high, Z.shiftr_spec by lia. replace (i - 31 + 31) with i by lia.
    destruct (Z.lt_ge_cases i 64).
    + rewrite Z.ones_spec_low by lia. apply Bool.andb_true_r.
    + rewrite Z.ones_spec_high by lia. rewrite Bool.andb_false_r. symmetry.
      destruct (Z.eq_dec x 0) as [->|]; [apply Z.bits_0|].
      apply Z.bits_above_log2; [lia|]. apply Z.lt_le_trans with 64; [|lia].
      apply Z.log2_lt_pow2; [lia|]. change (2^64) with 18446744073709551616. lia.
Qed.

Lemma land_signmask : forall x, 0 <= x < 18446744073709551616 ->
  Z.land x 18446744071562067968 = x - x mod 2147483648.
Proof.
  intros x Hx. rewrite land_signmask_shl, zb_shr_shl by lia. reflexivity.
Qed.

Lemma srai63_var : forall a : bv 64,
  Z_to_bv 64 (Z.shiftr (bv_signed a) 63) = Z_to_bv 64 (if 9223372036854775808 <=? bv_unsigned a then 18446744073709551615 else 0).
Proof.
  intros a. rewrite <- srai63_word by (pose proof (zr_word a) as H; unfold inr64 in H; change (2^64) with 18446744073709551616 in H; lia).
  rewrite Z_to_bv_bv_unsigned. reflexivity.
Qed.

Lemma signhi_pos : forall x, 0 <= x < 2147483648 ->
  Z.land (Z.shiftl (Z.land x 18446744071562067968) 32) 18446744073709551615 = 0.
Proof.
  intros x Hx. rewrite land_signmask, Z.mod_small by lia. rewrite Z.sub_diag. reflexivity.
Qed.

Lemma signhi_neg : forall x, 18446744071562067968 <= x < 18446744073709551616 ->
  Z.land (Z.shiftl (Z.land x 18446744071562067968) 32) 18446744073709551615 = 9223372036854775808.
Proof.
  intros x Hx. rewrite land_signmask by lia.
  replace (x - x mod 2147483648) with 18446744071562067968 by (Z.div_mod_to_equations; lia).
  reflexivity.
Qed.

Lemma negabs_model : forall x, 0 <= x < 18446744073709551616 ->
  Z.land (Z.lxor x 18446744073709551615 - 18446744073709551615) 18446744073709551615 = (18446744073709551616 - x) mod 18446744073709551616.
Proof.
  intros x Hx. rewrite zb_lxor_ones, land_W64 by lia. change (2^64) with 18446744073709551616.
  Z.div_mod_to_equations. lia.
Qed.

Lemma negabs_code : forall x, 0 <= x < 18446744073709551616 ->
  Z.lxor 18446744073709551615 x + 1 = 18446744073709551616 - x.
Proof. intros x Hx. rewrite Z.lxor_comm, zb_lxor_ones by lia. lia. Qed.

Lemma sraiw31_word : forall x, 0 <= x < 18446744073709551616 ->
  Z_to_bv 64 (bv_swrap 32 (Z.shiftr (bv_swrap 32 x) 31)) =
  Z_to_bv 64 (Z.land (0 - Z.land (Z.shiftr x 31) 1) 18446744073709551615).
Proof.
  ltac2:(KReplay.run1z (kr_t_SFW1_lemmas ()) [] "#%+3p%1p%2p%3p%4p'2p'3g0000S10g000NS11g000iS12g001ES13f0O2S14g001cS15f0g002?S16g002]S17Q!s%~!s%~!s%%g003BS18O1O1S19O1S1:O1S1;O1S1<O1S1=O1!s$SS1>O1S1?!sPE!s$;S1@!s,%AO1S1BO1S1CO2O2g003gg005JS1Dg0061Q!tt%Eg006OS1FQ1DQ1Ef1O2S1GQ!wl$6oS1HQ!s%,!uc&IO1S1JO1S1KO1S1LO2S1MO2S1Ng007TS1Og0082S1PQ13Q1OQ1Ff1Q!sN%QQ16!so%2S1RO2S1S!s8$H!s%~!s%xKO1!s$SS1TO1S1UO1S1V!sUE!s$=S1WO1S1X!s4$2S1Yg008OS1ZQ!}D$8mS1[Q1Sg009MS1\!w#$7!x,+]!s6$=!sa%^O2!s[%9jS1_Q10Q1[!xx%Q!y%+2O2!x+$O2Q!sV%[f0!s0$S1`O3i201zpB0120Q!tP$Q1PQ1[g00:DS1aQ1M!t>$!{?$bO2!s3$?O1S1cO2Q!s8%0Q!tI&`!tL$[Q!yP/!tJ%S1d!yP,!tW+!tR$eO3!tM5Q1af1!t,&!t7'S1f!t:-[!sO+Q1Ff0!t4$!sW2!t4&!t/4[Q1QQ1]!u10!su0!tR,!sy3S1g!t8>!us,f0O!u[-!tO1g00:aS1hQ1fQ1\Q1]!v@&i!t_:f0!t<C!s/$d!uI$!tE=Q1hf1Q!t4<Q1hQ1g!sF&!t=Df0!t<<g00;>S1j!uU$bO2g00;_S1k!tA'bQ13O3S1lO1S1m!s<'gQ1ag00<8S1n!sJ$!t\%b!t2%[!s3,O3pB1000g00<US1o!s@'Q15!ti$!wk$pQ11Q12!v9'!vg'3!x<4q!s-&r!sg&r!t4&!t2+=<S1sQ!sN&!sI$!u6$2S1t!t2$!s7%!t2-4!sx&u!t5/v!s-&wO2!te$w!sj$!t5/cS1xQ!sN&Q1l!v5'h!t#,5!u34y!s8&3!v2->IS1zQ!sA+l!ye66!so4{!s8&{!so'!tG$!s<'!sd17!sd2!sK,jf8!s3&!xD&f9!yn$!x>&f9!sD$O2Q1[!s2+!t?,o!s:&Q!x'1f:!tr&|O!wE%|!s`&!s^'s!sH&Q!wW1f;!s^&}O!w9%}!w90Q1x!sH&!w3/f<!s9&!vp+Q1z!s;+!vj,f=!s9$f=!vN-!s:&!sG&>!v5-!vZ,!v>%S1~!v]/CO2Q!|+,C!|+%20O1S21!s<'!sg'!vA'!x%+22!w%'CQ1hQ2!sv%!w&$!s3,!w'-!s;'!|<'CO2S23!|<9:!t;44!sW&5!sg%25!t/&!wR+Q!sI&!t,$!uA$2S26!w^'C!t,0;!t,47!t,&8O!wy$28!wy3Q!sI&Q20!|/6<!sw49!t[&!x=/Q!s<'2!#6i6=!sj4:!sT&:!|&/!s<'!sd2>!sd2!sK,j!sN'!{:$8!#6;'C!s''!xZ,!sN-9!sN/S2;!xZ1;!wD&!xZ$!s3'!xZ0!s;%Q!xO3!t0-:!t01<!s-&=O!xO%=!s|&!xO-!sI%Q!xD3!sz-;!sz1>!s-&?O!xD%?!xD5>!wX3h!sw0<!sw1@!vU&!xD1@!sj3!tc1=!sj1A!sT&A!xD0!s<&!sd5>!ww5!~9,!sH$?!sH0!}p0!sF$@!sF&S2B!x41B!w%&!x4$!s3'!x40!s;%Q!}]6!t$$A!t$+C!uS&D!x+&D!st&!x+-!sI%Q!}J6!sr$B!sr+E!sr&F!w|&F!w|5E!w83h!so,C!so+G!wt8G!wt6!sb'D!sb+H!sL&H!wl0H!wl0!s\'E!wi10Q1jfF!s:$!#6\,]!#6\%IO!wg&fG!wT']Q1hfG!sk+[!s2+!#:A-!s:%!#6;&]O2S2J!#:L/H!s<&K!wI&K!sk&!wI+!sH&!si$!t\$2!wP']Q1[fI!sf&L!w=&L!#:T3!sH%Q2I!#:T+J!sy&!#:T/J!sN3[f!t[%fK!#:T-!s:%!sG&L!s3,jQ1afT!#4~-!vc+c!vc&MO1S2N!s<'afU!#60%O!vq'c!wu$O!sf$!vr$!s3,!{G0!s;%!vt'cO2S2P!{R1afV!t'&Q!sG&R!w#&R!sw&!{J-Q!su,c!#9y%S!w''c!su&W!su&T!su&U!w6&U!{M5!sI%Q2M!{M-afX!sg&V!t;&!{E1V!sZ3!tC$Y!sZ&W!sD&W!{=0!s<&!sT+Z!wC/!wX'b!s;-!wB/c!t%&X!wB1X!wB/X!wB7!s;%Q!w75d!sx&Y!v@&Z!w7&Z!w75!sI%Q!w+5e!sj&[!sj&\!w+&\!w+5[!w+8!#J`$S2]!w+8]!w+8!#J,$S2^!sD&^!w+0^!w+2h!w+0f5g00>oS2_g00?IS2`g00?oS2a!zY'!vJ$eS2bO1!ud$4Q15f0!sA&f=Q!s?+2Q13f8!vS$f8!sF'EQ2_Q2`Q!sv&!#3r$2Je!sZ/@O2S2cQ15!#9&,dfM!s`1!#9%$23eS2!sc0H!t?%!#5y$O2fUQ!sF1P!sF%P!sF']!sF2X!sF%X!sF'e!tE1!#I6%peS2f!s]/`!s]%`!sH&fmQ!sF1h!sF%h!sh+0!s%Sg00@PS2gg00A0S2hg00A\S2ig00BHS2j!sI%C1S2k!s1&ZS2lQ!s%Ug00D9S2mO1O1S2nO1S2oO1S2pO1S2qO1S2rO1S2sO1S2tO1S2uO1S2vO1S2wO1S2xO1S2yO1S2zO1S2{O1S2|O1S2}O1S2~O2S30Q!t~$Q!ty$Q2yO2S31!s:1wO2S32!s4'vO2S33O3S34O3O3Q2i!s@'mO2S35g00DXS36g00EDS37!vQ$Jg00EeS38!v-%FFS39!s?$6Q1AO1S3:O2S3;Q18Q!s?$g00FgS3<Q1WO1O2S3=O4!t:&!v|&GES3>!s1&nS3?!st$cO2S3@!t^'!vu;~O1S3!tD$BO1S3CO1S3DO1S3EO1S3FO1S3GO1S3HO2S3IO3!tB+HWS3JQ10!tr%Q3<!u3$O2S3K!tB&3DO2S3L!sZ'Q!tq$Q!ta,rO2S3MO3Q!sn3?!sn%N!sO'pO2S3OO3!s$%g00I@S3P!s|'5!t,:lQ!yB$2S3QO3S3R!td'GO2S3S!sp'lS3T!{`$36Q!wf'Q!wa$Q!wI-!#dy~!#dy$>O1!s$b2!y+0Q3L!s/'!v|2!#gJ$3U!vF'}O2S3VO3S3W!sX1!sH+zO2S3X!x6,1Q!wT,Q2iQ35!v\-:!v\'!vV%bO2!vd$!zr1!zT63HO1S3YO1S3ZO1S3[O1S3\O2S3]!sZ03[O2S3^!uS:>!uS%_!sS'EO2S3`!u10!uS'32!u:'!vU05Q3SO3Q!yv,!ym'35!{03?!uX'S3a!uH'nO2S3b!sP96!#orR!s%OB!y9F!s$?!#5&'oO2S3c!u88!#4H$d!sP'qO2S3e!sP3!v%+sO2S3f!sE,!yl2lQ3\O1S3gO2S3hO3S3i!sP1!x3+ZO2S3j!t653SO3S3k!s='X!xS,!y{0xO2S3l!xg-!xe+!s$3Q!~j%O2!x~-h!u533^!tX6`O3S3m!s='l!ys-!|/&!sw6!sc+j!vB3_!zB%!u<0{O2S3n!t[41O3S3oQ!#9v$O!{35!sV3`!wV;3BO2S3pO3S3q!sH'V!vJ-!~G4HQ19O1S3r!~O1C!~O&!#65'8!#4J'!|b3?!sW'S3s!|m0M!s/'LQ3q!wa-!#3F>2lQ3gO1S3tO1S3uO1O1S3vO1S3wO2S3x!s_03vO2S3y!w<4^!w<23AO2S3zQ3W!v{83h!uL0!#:$1dQ!~g/c!uS4!xn+lO3!x7$O!zE3O3!s-&!s2+!tM-I!s/'m!u=4p!tE,!}4;tO2S3{!w9/3e!tP,!ws6a!#5W5dQ3Q!s:,^!t993YO2S3|O3S3}!sH'k!t&3!sQ&!xz$~!u40!t}%uO2S40O3S41!tt1!vH%3!v<'gQ2h!vB-V!s/'nQ3o!x,50!}U6~!sb-!tJ%|O2S42O!{j7!#>i63<!|&$7!s%~1T!#7uC!s$E!#>n2!#;-'^!#3%2K!#4=-!sN+40!#CA+NQ3f!yP6!{w+RQ3j!wv-!tD-Q!xi'FO2S4!#6-6]!yB3!yb$44!tr1_Q!sc%!s:%X!sC1U!|r%!yR/!#5{6!#Ah'z!se342O3!ug$!sc,!tr0!#3P1!{a+!zu$!|E,!u'+42Q3n!st2!yl+!#6P2!#>u~17Q!$%i`!s$$2!#GO~!#GO17Q1U!taF!s$C!{d3!y?+x!{d3_Q45O3S46!zF4]!sQ,!yH+!#PQ&3V!sz-!xY+!x_9!#3M+!va%c!vo3U!}e>!#;P43wO1S47O1S48O1S49O1S4:O2S4;!~86x!~853p!~800!|B6!{W+!}]-!uf,jO3S4<O!~m3Q!t71!#>=$]O2S4=!#9S5@!#<,8!sC%sQ!#EO34=Q!#:o$!v/$47O2!w:0!#Ca4!sO&9O2!t&1a!v3/!xe,`!vY1UQ!#:G-z!vE-O!#5[;!s/&e!tI'8!tr'!#:f+!#ES9!#<$'I!#4C,!yg0!t<,!#4%$tO2S4>O!#4Z4OQ3y!s=6bQ32!s=6{!#;l-!#D'/7!s+$!$4j$4?O1S4@!#S?9X!z}5!#CF72lQ4:O1S4A!s{%!#LA&!wf4!v]&BO2O!}c5!{K-!#91&4<!v]-S!wnC!z\/6Q1@!tP$!#@w-b!s/'!#CQ1s!va&!s:/@Q3z!yc,5Q4>!tM/!#;X+!#BM2d!#BM8!#NV,e!sC4!#;G,1!sC1a!x4&!s:$!v\&A!vv+4>Q3h!te1!tg'!#EW-!#E_/!s69g00JXS4CQ2hO1O!#YY$K8S4D!s7$g00KXS4E!tB$!s+3g00L6S4FQ10f@O2f8g00LTS4GQ10O1O4f4Q!sC%<O2O4f2!sb'!s:$:O2f6!s2&>!z&$4f1!t25!sH&AO2f9Q!t$,5!s>&=!t$$3!sR0;O2f7!s2&?!t$%O4g00M2S4H!sg$g00MPS4Ig00N4S4J!s;'N_S4Kg00O>S4LQ4Lg00O^S4Mg00P>S4NQ!sQ&Q4KQ!sG$Q!sB%bS4O!sB:QFS4P!vJ%R1S4QQ10!#pV$4Rg00RTS4Sg00S;S4T!sA$9O2S4U!t~$S^S4VO7Q!t&9Q!s}$Q4Ug00T>S4WQ!t'&cO2S4XO4Q4VO7O7g00TeS4YQ4LO1Q4I!sr9I!u5:UGS4Z!sY9!td@Xg00UkS4[Q4R!tY'6S4\Q!tW+!se>g00VRS4]!sp$!v5%!#4e%2S4^!u^'bO2S4_O3Q4[Q!sR$g00W5S4`!tO%!s`-:O1O2O3Q4UO3!t['8Q!v1CN!umVRQ4S!tG&3rO2S4a!t>&!s^BaQ4WQ!w{-Q!wvXQ!v~JQ!vy3!$FO'4!vs$cQ!vv0Q!vq3;!vl%a!vl~!vl34@O2S4d!vlIdQ!{t,]O2S4e!vwd!{jWeQ!{e1!wbJ!w&%IO2S4f!wJ4e!sF'J!wJ%d!wJ~!wJ31HQ4b!};%g!wOIg!wO-CO2S4h!wO~!wO=h!wO2S4i!#46JWXS4j!v#'d!{{6h!v;'7Q1I!#3n&g!w\~!w\47!#5q'k!w\Ik!w\$!wQe!vcI!xt$!vS=4?!vS'k!vS~!vS48O2S4l!vNIl!vN~!vN7!z-%a!#7'8!vY/b!vY'l!vY~!vY4:O2S4m!vYIm!vY$_!~T~!~T=_!~T4n!wGJ^!w<4_Q4fO3Q4m!#;9~!#;92?O2S4o!w/Io!w/jn!zbPU!zb9_Q4cO3Q4o!vL8!|zC[Q!#4w'O8!s$Ag00X;!su,MO2S4pg00X]f0f2Q2_g00YOS4qg00YoS4rO2Q1_Q!s6$ZOf0f2O2Q4rO3dg00[;!{E$3f1O3O4S4si214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x!$Z4$6i274__x4!s4$7i284__x5!s4$8i294__x6!s4$9i2:4__x7!s4$:i2;4__x8!s4$;i2<4__x9!s4$<i2=5__x10!s5$=i2>!s5$!t\%>i2?!s5$!t]%?i2@!s5$!t^%@i2A!s5$!t_%Ai2B!s5$!t`%Bi2C!s5$!ta%Ci2D!s5$!tb%D!vR$!s%S!$49&3!$49$!$7t+Mg00[ZS4t!$8t$S4u!$9E&u!$<;'fBO2f5O!$<%,!su':O2S4vQ15f:!sx'!sg,~!sg,CO2f<!sg-2dQ2IQ!tC'!$Ec%<!$Ec'fDO2fB!t?1!$8c'!$8K%0!se+S4w!tA'PQ13fDO!$Um+fEO2S4x!ss3!u4%9!v'%9!sz'!sn'fDQ1aQ4xf;!s\1!u`+!sU1Q1PfD!$'K%!s]$<!t;7C!t;%C!$8S%S4yQ1l!u:-z!tJ&@!$[|'!u|$!u6$!$]0+4yQ!sP'Q1P!st&Q!sG-!sk&f!$OA'!s+~B1124!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$Df0f:fAfHfOfGfVfNf]f@fcfdfjfkf9frfUf\f8f?f7fFf6fMf5fTf4f[f3fbf2fif1fpOQi2E7__arithpB212Ei2F2H0!s2$Fi2G2H5!s2$Gi2H3H1!s?%Hi2I3H1!s@%Ii2J3H2!s@%Ji2K3H2!s@%Ki2L3H3!s@%Li2M3H3!s@%Mi2N2r6!s2$Ni2O2q!s2%Oi2P3H38!s3$Pi2Q3H37!s3$Qi2R3H3!sM%R!sk'S3H34!s3$Si2T2r!t+%Ti2U2q!s2%Ui2V3H33!s3$Vi2W3H32!s3$Wi2X3H31!s3$X!tr'Y3H29!s3$Yi2Z2r!t+%Zi2[2q!s2%[i2\3H2!tr%\i2]3H2!tr%]i2^3H2!tr%^!s+$Ki2_3H2!s`%_i2`2r!tY%`i2a2q!s2%ai2b3H2!s3%bi2c3H2!tr%ci2d3H2!tr%d!s+$Ji2e3H1!tr%ei2f2r!sR%fi2g2q!s2%gi2h3H1!tr%hi2i3H1!tr%ii2j3H1!tr%j!s+$Ii2k3H1!tr%ki2l2r!t?%li2m2q!s2%mi2n3H1!tr%ni2o3H1!t:%oi2p3H1!sM%!#:-$Hi2q2H!tq%qi2r2r!xr%ri2s2q!s2%si2t2H!tp%ti2u2H!to%ui2v2H!tn%v!s+$Gi2w2H!tm%wi2x1r!s1$xi2y1q!s1$yi2z2H!tj%zi2{2H!ti%{i2|2H!th%|!s+$Fi2}1H!s1$}Q1Qg00\7S4|f1Q1LQ!#bX%Q!#bO%!#`r&Q!#`9%!#AfG!#Pp$LO2!#Ac'pQ4s!t?$!tV%!th%3!$Mk&LO2f!v/%ES4}O3O6Q1FQ1f!$sU$4|!s1%Q!sA'Rg00\`Q1QO1O6Q1Gg00^>S4~f1!s7%NQ4~Q1M!s3%Yg00_cQ1SO1O6O3i2~2HxpB012~i301!s1$30o").
Qed.

Ltac model_reg_w_tac n X mexpr :=
  let w := getreg n in
  lazymatch w with
  | Z_to_bv 64 ?e =>
      replace (Z_to_bv 64 e) with (Z_to_bv 64 mexpr)
        by (rewrite ?srliw_pos by lia; first [ f_equal; zeq | rewrite Z_to_bv_land64; f_equal; zeq ]);
      set (X := mexpr) in *;
      let RX := fresh "R" X in
      assert (RX : 0 <= X < 18446744073709551616) by (subst X; rewrite ?srliw_pos by lia; zrange)
  | _ => fail "model_reg_w: register" n "holds" w
  end.
Tactic Notation "model_reg_w" constr(n) ident(X) constr(mexpr) := model_reg_w_tac n X mexpr.


Lemma clz64_mirror_range : forall x, 0 <= clz64_mirror x < 18446744073709551616.
Proof.
  ltac2:(KReplay.run1z (kr_t_SFW1_lemmas ()) [] "##ZYp%1p%2p'2g0000S10g00aCg00<8S11g007TS12g00bjS13Q13Q!s4$dJS14g00ejS15g00gJS16Q!s%1f0g006OS17!s0$2?S18g003BS19O1O2O2S1:Q17Q1:Q!s@$2]S1;Q!sC$1S1<!sH%=!sH$=Q18Q1;Q!sF->O1S1?!sK%@!sK$@!sK'!sA$AO1S1B!sF%C!sF$C!sF'!sA$DO1S1E!sF%F!sF$F!sF'!sA$GO1S1HO2O2O1S1IQ12!sK$I!sK$!u7$!u+%6oS1J!s]$!s+~!s+|!vk$!s$~!s$BS1K!wH%L!vu$J!te';!s2~!s2u!vc~!vcES1MO2!z\'LQ1<O2Q1M!vt%N!s;$NQ!|6%!w%-!u7/!uI/!s>~!s>[!~M&OO1!s$~!s$:S1PO2S1Q!vX';!s%7!s>~!s>IGO1S1RO1S1S!uIE!s$eS1TO2S1UO1g000NS1Vg000iS1Wg001ES1Xg00ggS1YQ1UO1S1ZO2g001cS1[Q1Zg009MS1\Q1<!vu$!u/$]O2S1^O2!sP$8OQ10g00:aQ1YQ11!{C$!#9r%Q14Q15Q!#9c41Q17f1!#7C+O2S1_!{e$_Q!#9B&`!s6$`!{u&S1a!s6$aQ!#8u&b!s6$bQ!#8e&c!s6$cQ!#8U+d!|w'd!#8U-!#4r%eQ!}A/e!}A1f!s;$f!}A+PO2Q1T!s|%gQ!v,,!xM+!{W&S1hO1S1iO2S1jO2S1kQ10Q1VQ1WQ1Xf0O2S1lQ1[f0!se1!s%~!s%j!zk~!zk,!s$3S1mO2S1nO2i201zpB0120g00iH!vo%Q1kO2Q1[Q1kQ1m!zM$icQ1gQ1jp-0!zV%JXS1og00A0S1p!{l$K8S1qQ!s3&L6Q10f1O2S1rg00M2S1sQ10!sB$MPS1tg00N4S1u!s;'N_S1vg00O>S1wQ1wg00O^S1xg00P>S1yQ!sQ&Q1vQ!sG$Q!sB%bS1z!sB:QFS1{!t|%R1S1|!yJ$XO2S1}g00RTS1~g00S;!s>$9O2S20O4g00S^S21O7S22g00jD!t+7f3O6S23O7g00TeS24Q1wO1Q22O8g00X;!sZ,xO2S25g00X]f0f2g00>oS26g00YOS27g00YoS28!w'$9jQ!s8$ZOf0f2O2Q28O3dg00[!tr%Xf1O3O4S29i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!xX$4i254__p!s4%5!x@%!|[$lf!~$$!|b$1O2pB1000pB1124!s+$5f0!y+$!#4>K2Q17f2!#4>/2:Q17Q2:!#4>&2;!s6$;!#4>&2<!s6$<!#4>&2=!s6$=!#4>&2>!s6$>!#4>+2?!#3t%2?!#4>42@!#4>-2@!#4>/2A!s;$A!#4>62B!{a$Q2Bf1O3i267__arith!vp$6g00jhS2CQ1<Q1iO2S2D!v9$X!t/$S2E!|X'!sB$F!sB'jO2S2G!vw%S2H!s/'I!sT'!sb$Jg00kPS2Kg00klS2L!t3%f1O3pB0000i272Ha!x,$7S2MQ2JQ2K!si'j!x#07S2Nf1Q!u#$?Ig00?o!t7'O2Q2EeO1S2OQ2HQ1o!}r$Q!}z-TS2P!{,&!}s%Q!|z9Q!|u$Q!|e$T>S2Qg00lP!s9$!}'%<!{E$61Q1hO1O3S2RO4Q21O7Q25Q29!{+%!zx%!zo%Q2Gf0!w0%i286__sat!sG%8i29!s6%!sF%!sc%8S2S!}r$m3!#4V$Q1mQ2SQ2DQ2IQ2MQ2NQ!u]$!{T'!uc1Q1r!uY,t!uY9!#407Q23!v2A20Q2Q!u}'mO2S2T!uq&O7Q!#3=&!shEg00W5!s4$RQ2TO3!sj'8!v_;!~H%!~@2f1Q1nO2Q1[f1!}y$j!tb$!~H;!yf%!~KL5Q17f5!~K1U!|o$U!~K+V!s6$V!~K+W!s6$W!~K+X!s6$X!~K+Y!s6$Y!~K-Z!~%'Z!~K6[!~K0[!~K1\!s;$\!~K8]O2Q2]f4O3!z3%!yk%!yw/O5O4Q17!yt$i!{5$\!s3&Q!~d&!sj$!~V+]!#<0%XQ1^!w#'S2^!s/%!}h&!~8&]!~8,!~2%!~/1^!~/1!{-$^!{$4!}`RQ1~!zT'iO2!}DDF!}D'!v763O6i2:2Hr!s6$:!#Bu'Q17g00m_Q1Q!w-$!#5b%_!v7%2_!z:&S2`eQ2`e!s^+g00o?S2af0!xJ%[Q!s2%!sV&ei2;1x!vG$;o").
Qed.

Lemma zb_land_pow2 : forall x k, 0 <= k -> Z.land x (2^k) = 2^k * ((x / 2^k) mod 2).
Proof.
  intros x k Hk. destruct (Z.testbit x k) eqn:Hb.
  - pose proof (proj1 (Z.testbit_true x k Hk) Hb) as Hm. rewrite Hm, Z.mul_1_r.
    apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.pow2_bits_eqb by lia.
    destruct (Z.eqb_spec k i) as [<-|]; [rewrite Hb; reflexivity | apply Bool.andb_false_r].
  - pose proof (proj1 (Z.testbit_false x k Hk) Hb) as Hm. rewrite Hm, Z.mul_0_r.
    apply zb_land_pow2_bit0; assumption.
Qed.

Lemma signbit63 : forall x, 0 <= x < 18446744073709551616 ->
  Z.land (Z.shiftl (Z.shiftr x 63) 63) 18446744073709551615 = Z.land 9223372036854775808 x.
Proof.
  intros x Hx. rewrite zb_shr_shl, land_W64 by lia. rewrite Z.land_comm.
  change 9223372036854775808 with (2^63). rewrite zb_land_pow2 by lia.
  change (2^63) with 9223372036854775808. change (2^64) with 18446744073709551616.
  Z.div_mod_to_equations. lia.
Qed.

Lemma lor_rot_asx : forall a s x, Z.lor (Z.lor a s) x = Z.lor (Z.lor x a) s.
Proof.
  intros. apply Z.bits_inj'. intros i Hi. rewrite !Z.lor_spec.
  destruct (Z.testbit a i), (Z.testbit s i), (Z.testbit x i); reflexivity.
Qed.
Lemma lor_rot_dsg : forall d s g, Z.lor (Z.lor d s) g = Z.lor (Z.lor d g) s.
Proof.
  intros. apply Z.bits_inj'. intros i Hi. rewrite !Z.lor_spec.
  destruct (Z.testbit d i), (Z.testbit s i), (Z.testbit g i); reflexivity.
Qed.

Ltac reg_rewrite n lem :=
  let w := getreg n in
  lazymatch w with
  | Z_to_bv 64 ?e =>
      let e' := fresh "e" in let E := fresh "E" in
      remember e as e' eqn:E in |- *;
      rewrite lem in E; subst e'
  end.

Lemma sra63_leb : forall x, 0 <= x < 18446744073709551616 ->
  (if negb (Z.shiftr x 63 =? 0) then 18446744073709551615 else 0) =
  (if 9223372036854775808 <=? x then 18446744073709551615 else 0).
Proof.
  intros x Hx. rewrite Z.shiftr_div_pow2 by lia. change (2^63) with 9223372036854775808.
  destruct (Z.leb_spec0 9223372036854775808 x).
  - rewrite (proj2 (Z.eqb_neq _ _)); [reflexivity|]. Z.div_mod_to_equations. lia.
  - rewrite Z.div_small by lia. reflexivity.
Qed.

Lemma ltb1_eqb0 : forall x, 0 <= x -> (x <? 1) = (x =? 0).
Proof. intros x Hx. destruct (Z.ltb_spec0 x 1); destruct (Z.eqb_spec x 0); try reflexivity; exfalso; lia. Qed.

Lemma sext32_congr : forall x y, x mod 4294967296 = y mod 4294967296 -> sext32 x = sext32 y.
Proof. intros x y H. rewrite <- (sext32_mod32 x), <- (sext32_mod32 y), H. reflexivity. Qed.

Lemma nez_sub_lxor : forall a b, 0 <= a < 18446744073709551616 -> 0 <= b < 18446744073709551616 ->
  (0 <? Z.land (a - b) 18446744073709551615) = (0 <? Z.lxor b a).
Proof.
  intros a b Ha Hb. rewrite land_W64. change (2^64) with 18446744073709551616.
  assert (Hn : 0 <= Z.lxor b a) by (apply Z.lxor_nonneg; split; intros; lia).
  destruct (Z.eq_dec a b) as [->|Hne].
  - rewrite Z.sub_diag, Z.lxor_nilpotent. reflexivity.
  - assert (Z.lxor b a <> 0) by (intros E; apply (proj1 (Z.lxor_eq_0_iff b a)) in E; lia).
    apply eq_true_iff_eq. rewrite !Z.ltb_lt. split; intros _; [lia|]. Z.div_mod_to_equations. lia.
Qed.

Lemma land63_lxor63 : forall x, Z.land (Z.lxor x 63) 63 = Z.land (Z.lxor x 18446744073709551615) 63.
Proof.
  intros x. change 63 with (Z.ones 6). change 18446744073709551615 with (Z.ones 64).
  apply Z.bits_inj'. intros i Hi. rewrite !Z.land_spec, !Z.lxor_spec.
  destruct (Z.lt_ge_cases i 6).
  - rewrite !Z.ones_spec_low by lia. reflexivity.
  - rewrite (Z.ones_spec_high 6) by lia. rewrite !Bool.andb_false_r. reflexivity.
Qed.

Lemma exp0_gcc : forall s, Z_to_bv 64 (s + -15360) =
  Z_to_bv 64 (Z.land (Z.land (s + 18446744073709536255) 18446744073709551615 + 1) 18446744073709551615).
Proof.
  ltac2:(KReplay.run1z (kr_t_SFW1_lemmas ()) [] "##n'p%1p%2p'2g0000S10g003gg00:DS11f0g00FgS12g002]S13Q!s%=g006oS14Q!s%$g003BS15O1O1S16O1S17O1!s$7S18O2S19g007TS1:Q11Q!s+$!tL$2?S1;Q!s|'!s%:!tV/4!s%~!s%Q!uf:!s$iS1<!sGC=O2S1>Q!v]E!s%/!s|D?O2S1@!s|$5O1O2S1AQ!s;%Bg008OS1CQ!y]$8mS1DQ1Ag009M!sV$3!sY%1!s3'!s%2!yB&EO1S1F!t='G!t2%HO2!s|%9jS1IQ10Q1DQ11f1Q!yT%JQ1HO2S1KQ1Df0!s3$O3i201zpB0120Q!td$!s[$>Q!st&Q!so&K!s=$!su$0!uN,!sL&!so$!sj%g00;>S1LQ19!u8:!s%~!s%dGO1!s$~!s$<S1MO2g00;_!w5'Mg001ES1NO3S1OO1S1P!sA'JQ11g00<8S1Q!sO%:aS1R!s?$MO2O2!wm$!s3'O3pB1000g00<US1S!s@'g001cS1TQ1N!s6$S1Ug000NS1Vg000iS1W!sA$!x`$2!yW&X!sQ&YO2Q1TQ1Y!t3&!t1+=<S1ZQ!sN&!sI$MQ1NO2S1[Q1V!s7'!sz$3!sz&\!sz&]O2Q1WQ1]!sW$!sz/cS1^Q!sN&Q1O!u~'RQ11f4!sl&_!sD&N!uf->IS1`Q!sA+!s_+!tM$5!s_&a!sD&a!s_'!t#$!s<'!sT'6!sT$!s;,L!s>%!sD&7Q1=!sD+!|%,M!s'+P!tI/!s[&8!s[<S1b!sM$Q!vK$RQ1b!w,&!s`$!s3'!t~,S!s;'Q1U!w+$!x$+!t=-9!t=>c!s-&dO!wz%d!t1&!t/'ZQ!sI&Q!x53!t/-:!t/>e!s-&fO!xR%f!xR0Q1^Q!sI&!xM1!t+-;!t+>g!s=&!xj+Q1`Q!s<+!xe/!sw-<!sw>h!s=&h!y&0!s<'!sq4=!xmC!yG%!sU'>!sU>!y?+!sS'?!sS7S1i!y71i!sG$O!y7%!s3'!y70!s;%!y74!t5'@!t59j!v/&kO!y/%k!t%&!y/-!sI%!y/4!t#'A!t#9l!t#&mO!y#%m!y#5!sI%!~N2!s|&B!s|9n!s8&!xw1n!so3!tm-C!so9o!s8&o!xo0!s<'!si1D!x=>!xg&fE!sJ/!xR,fF!s>$S1p!x=1p!w,&!t0$!s3'!x=0!s;%!x=5fG!sx&q!w#&rO!x$%r!sl&!x$-!sI%!x$5fH!sj&s!sj&tO!wk%t!wk5s!vz3RQ11fI!sg&u!wV8u!wV7fJ!sZ&v!sD&v!wA0v!wA1fK!vo/0f5g00>oS1wg00?Ig00?o!#:v&!vD$eS1xO1!vJ+f0!v4$f0!sH&f=Q!sF18!sF%8!sF'E!sF2@!sF%@!sF'M!sF2H!sF%H!tP+0!s%;g00@PS1yg00A0S1zg00A\S1{g00BHS1|!sI%HWS1}!s1%FF!s_$2!zj+~g00C1S2!st&CZS21Q!s%7g00D9S22O1O1S23O1S24O1S25O1S26O1S27O1S28O1S29O2S2:O3S2;Q!tS$Q!tN$Q1~Q!t7$Q28O2S2<O3!sE:5O2S2=!sE+!s<&1Q!tM$2S2>!s9'2O2S2?O3!s$%g00I@S2@Q!up'GE!s-&n!t-$MO2Q2?O3S2A!t$49!t$%B!s?':!sH17O2!s716O2S2C!s:'=!u943O2S2D!th'!tn,lS2E!xD%yQ1zQ1{!t?4<!s{-!v<2>O3Q!ue,Q!u`'Q!uF+!sQ,B!v\,;!t$3!sL,C!w&34O2Q!u,1Q!t~%g00JXQ1zO1!u@&K8!s4$g00KXS2!yn$!s+-g00L6S2GQ10f8O2f4g00LTS2HQ10O1O4f2Q!sC%6O2O4f1!sb/!s@&9O2f5Q!sX,3!s>&7O2O4O4g00M2!sB$g00MPS2Ig00N4S2J!s;'N_S2Kg00O>S2LQ2Lg00O^S2MQ2IQ!sL&Q2KQ!sB$Q2Mg00UG!s?:PbS2N!sB:QFS2O!ui%R1S2PQ!z%&S2Qg00UkS2RQ!s<&NO2S2S!u2$S^S2TO7O6S2Ug00TeS2VQ2LO1Q!t79Q!t2'VRS2W!s1%S;S2X!t#$4!~/'2Y!t:'=O2O3Q2RQ!sT'W5S2Z!v}$QQ!s],EO1!sO%!s8%!{=$[O3O4Q!tm$8Q!te+!vS8!s=<UQ!uFG!tk%Q2[!u+'!#;I&!u1-Q!u+3F!u#/!#WA$5O1!uu%\!u1Mg00P>S2]!tl9!u'@Sg00RTS2^!tT'3!wF+_!tM&!shB_g00T>S2`Q2Q!u#'7!w2~!w2$\!vr=3!yZ+!wC&_!xrO!vbXQ!v],5O2S2a!vXIaQ!vS~!vS6!vM%!|e+8!zZAE!sE%a!v\8!uNCRQ!yU+O8!s$,g00X;!sa,!#T,$X]f0f2Q1wg00YOS2bg00YoS2cO2Q1IQ!s6$ZOf0f2O2Q2cO3dg00[;!ts$Nf1O3O4i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x!#Zd$6i274__x4!s4$7i284__x5!s4$8i294__x6!s4$9i2:4__x7!s4$:i2;4__x8!s4$;i2<4__x9!s4$<!u/$!s%;Og00[Z!#Cx$S2d!#GI+3!#Cp%!#GF%f9O2S2ef7!#G7,!sU/8!#HR-1Q2ef6O2S2f!#D|+!#C&&3!#C&$3!#C&&!sl'f8!s_&5!#HB-!s\'4!s\%4!s\3!tJ&8O2Q!t;/!sw$6f7!s8'!s+D124!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<f0f6f=f5fDf<fKfQfCfJf;fBf2fIf1fPO?i2=7__arith!xw$=i2>2H0!s2$>i2?2H5!s2$?i2@3H1!s?%@i2A3H1!s@%Ai2B2r2!s2$Bi2C2q!s2%Ci2D3H18!s3$Di2E3H17!s3$Ei2F3H16!s3$F!sk'G3H14!s3$Gi2H2r1!s2$Hi2I2q!s2%Ii2J3H13!s3$Ji2K3H1!t:%Ki2L3H1!sM%L!tr'M2H9!s2$Mi2N2r!u2%Ni2O2q!s2%Oi2P2H!tp%Pi2Q2H!to%Qi2R2H!tn%R!s+$?i2S2H!tm%Si2T1r!s1$Ti2U1q!s1$Ui2V2H!tj%Vi2W2H!ti%Wi2X2H!th%X!s+$>i2Y1H!s1$YQ1@g00_cS2gQ1>O1O6Q1BQ2gQ1AO1O6O3i2Z1s!|3$Zo").
Qed.


Definition to_d_pack (dE dS a_hi : Z) : Z := Z.lor (Z.lor (shl64 dE 52) (shl64 (shr64 a_hi 63) 63)) dS.

Definition to_d_normD (sig1 exp0 : Z) : Z * Z :=
  let carry := shr64 sig1 52 in (add64 carry exp0, Z.land (sub64 carry 1) sig1).

Definition to_d_normal (a_lo sigHi candM1 : Z) : Z * Z :=
  let sig0 := Z.lor (shr64 a_lo 60) (shl64 sigHi 4) in
  let roundBits := shr64 (shl64 a_lo 4) 4 in
  let exp0 := add64 candM1 1 in
  let sig1 := trunc_round sig0 roundBits in
  to_d_normD sig1 exp0.

Definition to_d_subD (sig1 : Z) : Z * Z :=
  let carry := nez64 (shr64 sig1 52) in (carry, Z.lxor sig1 (shl64 carry 52)).

Definition to_d_subC (srLo sigHi1 shift mM64 sticky : Z) : Z * Z :=
  let srHi0 := shr64 sigHi1 (Z.land shift 63) in
  let srHi := Z.land (sra63 mM64) srHi0 in
  let sig0 := Z.lor (shr64 srLo 60) (shl64 srHi 4) in
  let roundBits := Z.lor (shr64 (shl64 srLo 4) 4) sticky in
  let sig1 := trunc_round sig0 roundBits in
  to_d_subD sig1.

Definition to_d_subB (a_lo sigHi1 shift shNZ slLo slHi : Z) : Z * Z :=
  let stickySrc := Z.lor slLo slHi in
  let m := zext32 shift in
  let sticky0 := nez64 stickySrc in
  let mM64 := sub64 m 64 in
  let sticky := Z.land shNZ sticky0 in
  let srLo := if negb (is_neg64 mM64) then shr64 sigHi1 (Z.land m 63)
              else Z.lor (shr64 a_lo (Z.land shift 63)) (shl64 (shl64 sigHi1 1) (Z.land (not64 m) 63)) in
  to_d_subC srLo sigHi1 shift mM64 sticky.

Definition to_d_subA (a_lo sigHi srcExp k shift : Z) : Z * Z :=
  let expNZ := nez64 srcExp in
  let shNZ0 := Z.lxor k srcExp in
  let negsh := sext32 (sub64 0 shift) in
  let implicit := shl64 expNZ 48 in
  let shNZ := nez64 shNZ0 in
  let nW := sext32 (sub64 128 shift) in
  let t0 := shl64 a_lo (Z.land negsh 63) in
  let sigHi1 := Z.lor sigHi implicit in
  let n := zext32 nW in
  let nM64 := sub64 n 64 in
  let slLo := Z.land (sra63 nM64) t0 in
  let slHi := if negb (is_neg64 nM64) then shl64 a_lo (Z.land n 63)
              else Z.lor (shl64 sigHi1 (Z.land negsh 63)) (shr64 (shr64 a_lo 1) (Z.land (not64 n) 63)) in
  to_d_subB a_lo sigHi1 shift shNZ slLo slHi.

Definition to_d_range (a_lo sigHi srcExp : Z) : Z * Z :=
  if negb (srcExp <=? 0x43fe) then (2047, 0)
  else
    let expZ := eqz64 srcExp in
    let k := Z.lxor expZ 0x3c01 in
    let shift := sub64 k srcExp in
    if lt_s64 112 shift then (0, 0)
    else to_d_subA a_lo sigHi srcExp k shift.

Definition to_d_core (a_lo a_hi : Z) : Z * Z :=
  let srcExp := shr64 (shl64 a_hi 1) 49 in
  let sigHi := shr64 (shl64 a_hi 16) 16 in
  let candM1 := add64 srcExp 0xffffffffffffc3ff in
  if negb (2045 <? candM1) then to_d_normal a_lo sigHi candM1
  else
    let isNaN := if Z.lor a_lo sigHi =? 0 then false else negb (negb (srcExp =? 0x7fff)) in
    if isNaN then (2047, Z.lor (Z.lor (shr64 a_lo 60) DQUIET) (shl64 sigHi 4))
    else to_d_range a_lo sigHi srcExp.

Lemma lo64_words : forall lo hi, (0 <= lo < 2^64)%Z -> lo64 (lo + 2^64 * hi) = lo.
Proof.
  intros lo hi H. unfold lo64. rewrite wrap64_mod.
  rewrite Z.mul_comm, Z.mod_add by lia. apply Z.mod_small. lia.
Qed.

Lemma hi64_words : forall lo hi, (0 <= lo < 2^64)%Z -> (0 <= hi < 2^64)%Z -> hi64 (lo + 2^64 * hi) = hi.
Proof.
  intros lo hi Hl Hh. unfold hi64. rewrite wrap64_mod, Z.shiftr_div_pow2 by lia.
  rewrite Z.mul_comm, Z.div_add, Z.div_small by lia. apply Z.mod_small. lia.
Qed.

Lemma f128_to_d_split : forall a_lo a_hi, (0 <= a_lo < 2^64)%Z -> (0 <= a_hi < 2^64)%Z ->
  f128_to_d (a_lo + 2^64 * a_hi) = (let '(dE, dS) := to_d_core a_lo a_hi in to_d_pack dE dS a_hi).
Proof. intros. unfold f128_to_d. rewrite lo64_words, hi64_words by lia. reflexivity. Qed.


Definition to_d_pack_g (dE dS sgn : Z) : Z := Z.lor (shl64 dE 52) (Z.lor dS sgn).

Lemma f128_to_d_split_g : forall a_lo a_hi, (0 <= a_lo < 2^64)%Z -> (0 <= a_hi < 2^64)%Z ->
  f128_to_d (a_lo + 2^64 * a_hi) =
  (let '(dE, dS) := to_d_core a_lo a_hi in to_d_pack_g dE dS (Z.land a_hi 9223372036854775808)).
Proof.
  intros a_lo a_hi Hl Hh. rewrite f128_to_d_split by assumption.
  destruct (to_d_core a_lo a_hi) as [dE dS]. unfold to_d_pack, to_d_pack_g.
  unfold shl64 at 2. rewrite wrap64_mod. change (2^64) with 18446744073709551616.
  rewrite <- land_W64, signbit63 by (change (2^64) with 18446744073709551616 in Hh; lia).
  rewrite (Z.land_comm 9223372036854775808 a_hi).
  apply Z.bits_inj'. intros i Hi. rewrite !Z.lor_spec.
  destruct (Z.testbit (shl64 dE 52) i), (Z.testbit dS i), (Z.testbit (Z.land a_hi 9223372036854775808) i); reflexivity.
Qed.

Lemma round_even_g : forall x, 0 <= x ->
  Z_to_bv 64 (Z.land (Z.land (x + 1) 18446744073709551615) 18446744073709551614) =
  Z_to_bv 64 (Z.land (Z.land x 1 + x) 18446744073709551615).
Proof.
  ltac2:(KReplay.run1z (kr_t_SFW1_lemmas ()) [] "#$Wcp%1p%2p%3p%4p'2g0000S10g000iS11g001ES12f0O2S13g003gg007TS14Q14g00:DS15f1g002?S16g003BS17O1O2S18Q!s8$6oS19Q!s%~!s%~!s%$7O1O1S1:O1S1;O1!s$~!s$<S1<!s,%=O2S1>!vw%2]S1?Q!s@%O2S1@Q14Q15Q14f1Q16Q!wN'Af!s,$BQ!sd%Cg008OS1DQ!xX$82S1E!s`$>!sG&F!s4'!si'O2!sQ%9jS1G!s\&mS1Hf!s;$M!sO$?!vF+I!s6'!s%2!sE&JO1S1K!uM'L!tq%MO2S1NQ1H!u9,2!tN,f2O2S1O!tm$Q!sR%PO3i201zpB0120Q!uC$!se$>!sG$!s4$G!s:'Ef0!s~$4Q15!s~/S1Q!sz&!u`/!se$PO3!t%48!tJ&R!t+2Q1NQ14f0!smJB!tp7!s+$HQ1Q!t2&S!s-&T!u+$S!t%6N!t%6RQ1I!t%6Tf0!s]+!t5%O!s4&MO2!sm4f1!sl:!s/$S!sC$!su25f0f!s:,!s{7!v\$IO2S1U!up=!yM8!s%~!s%dLO1!s$~!s$8S1VO1S1WO1S1XO2Q1XO2S1Y!xP%X!wY-Q1Hf2!w:$!wa%!sS'!wa'g00;>S1Z!wI-8!st&[!sT&U!sY&g00;_S1\!w}'XQ12O3S1]O1S1^!s<'EQ1Y!x8'!y9$S1_Q15g00<8S1`Q1Xg00:aS1aQ1_!tY%!t|%!s3'O3pB1000g00<US1b!s@'g001cS1cQ1!ue'dg000NS1eQ11!s<$!y_/5f3!~A/f!uq,!sE$f!tl+g!st&hO2Q1cQ1h!tV&!tT+=<S1iQ!sN&!sI$!up$2S1jQ1e!s7'!tJ14!tJ/k!tJ2k!tJ+l!tJ&mO2!u:$m!t#$!tJ/cS1nQ!sN&Q1]!w+'a!t<05!t</o!t<2o!t<+p!s;&!w%/>IS1qQ!sA+]!}J75f6!t//r!t/2r!t/+s!s;&s!t/'!tw$!s<'!s|47!s|/t!s|2t!#3h'!sc'Z!s]%Q1Hf!#3L$f8O!{8-Q!zB,!sM'9!sM%9!sH&S1u!s?$`!ww$aQ1u!s=$!t?&!s3'!u2,b!s;'Q1dQ!y|0!t/':!t/%:!t/+v!s-&wO!y@%w!s{&!sy'iQ!sI&Q!yS3!sy';!sy%;!sy+x!s-&yO!y:%y!y:0Q1nQ!sI&!y51!sv'<!sv%<!sv+z!sS&!u_-qQ!s<+!xo/!si'=!si%=!si+{!sS&{!xV0!s<'!sc1>!sc%>O!wq0!x=%!sG$?!sG%?O!x54!sE$@!sE%@O2S1|!x,1|!v{&!t;$!s3'!x,0!s;%!x,4!t#$A!t#%AO2S1}!uO&~O!w}%~!ss&!w}-!sI%!w}4!sq$B!sq%BO2S20!sq%21O!wu$21!wu4!sI&!wu1!sn$C!sn%CO2S22!wm7!s<+]!{Q3D!sa%DO2S23!sK%23!we/!s<'!s[/E!s[%E!w]0fF!s<$Q!#87+I!#87$24O1S25!s<%fG!wR'IQ1afG!}d+H!s2+!wP-!s:&Q!#7d%IO2S26!wZ/fH!s<&7!sL%27!sk&!wH+!sH&!si$!t_$2S28!wR'IQ1HfI!si&9!w@&9!w@3!sH&Q24!w?+fJ!s|&!w,/!s;'!sN,HfK!vI%K!vq-!s:&!sG&L!s3,!#4W%fM!#56+!{b/!#4U/fN!sK2S2:!{L02:!{L-!s3+!{L/!s;&!#4S7fO!t,4;!s-&<!w0&<!sy&!{R,!sI&!#4Q7fP!sw4=!s-&>!w>&>!{X5=!zu3!#4O%fQ!st4?!sQ&!{^1?!sg3!t]'R!sg4@!sQ%2@!{d0!s<&!sa/S!we9!#4I%fT!sE4!#4G+fU!#:Y,2A!ww1A!vo&!ww$!s3'!ww0!s;%!#4E4fV!s}/B!uG&CO!wo%C!sq&!wo-!sI%!#4C4fW!so/D!so&E!wg&E!wg5D!v~3aQ15fX!sl/F!w_8F!w_65fY!s_/G!wW&G!wW0G!wW05fZ!w54!wO'[!s@/!}N$5!wO,\!t8/H!#4B-Q2H!#4C+!s3,!wO0!#3Z%!#4:0Q15f]!s}/!#3_&J!wO&J!#4J2Q!sI&Q!#4@0Q15f^!so/!#37$S2L!wO&L!wO5K!#4Q3Q15f_!sl/M!#4a5Q!s<'!#4b,Q15f`!s_/N!sI&N!wO0N!#4t,Q15fa!w5310f5g00>oS2Og00?IS2Pg00?oS2Q!#7u&!vc$eS2RO1!ux$3Q1cf0!sA&f=Q2OQ2PQ!sV&!|+&deS2S!sV&1Q1!#CU%cf!#KF$O2fEQ!sF1@!sF%@!sF'MQ!t>+!sF$H!sF%!xX'fU!sf2P!sF%P!sf']!sF2!z4$cfX!sF'e!sF2`!sF%`!u8+0!s%Mg00@PS2Tg00A0S2Ug00A\S2Vg00BHS2W!sI%C1S2X!s1&ZS2YQ!s%^g00D9S2ZO1O1S2[O1S2\O1S2]O1S2^O1S2_O1S2`!#P_%2aO1S2bO1S2cO1S2dO1S2eO1S2fO1S2gO1S2hO1S2iO1S2jO1S2kO1S2lO2S2mQ!u8'HWS2n!s1%FFS2o!s1&gS2p!zF+qQ!u[$Q2jO2S2rO3S2s!sg+GES2t!s1&nS2u!v]$!|D$v!s]'gO2S2wO3!sZ%!s<'cO2S2xQ!tL$Q!t2,aO2S2yO3O3S2zO3O3O3Q2V!sD'ZO2S2{!s7$!sr%r!s/'!sm2iO2S2|O3S2}!tE1dO2S2~Q2xO3S30!t,+!sI%t!s+$vQ2{O3S31!s=4!si%YQ!wl$2S32!uK3YQ2lO1S33O2S34!sB's!ts4wO3S35!sb1_O2!u=4]O2S36!u}%!s$'!t~$!uz/!sZ%o!s+$pQ1!#`C&O2S37Q2m!tr3fO2S38Q!us%S39!sp-!u;+!s%'33O1S3:O1S3;O1S3<O1S3=O2S3>!sZ03<O2S3?!s:1;O2S3@!uJ,34!t@%A!w<132!s]'{!tP'^O2!u`=37Q3?!uK,!xp+w!u<1eO2S3BQ2~!vV0!x?/!zj%!#]U$W!vP'C!xk$!sO03CQ3>!s:,!w52W!s^%D!tF'kO2S3E!si2!t:&XO2S3FQ2rO3!uC'!s^+hO2S3G!xU2!t@/q!wf7=O1S3HO1S3IO1S3JO1S3KO2O3S3L!ud:!#j:&O2!wo'HO2S3M!u%+3@!tG4mO3S3N!s='}!sF338!uf,x!tu'bO2S3O!zx/O3g00I@S3P!v~1FQ3!u$$Q!tO'1!sF3!sy&\O2S3R!we3!sE+`!uo%S!xw1!vG%KO1S3T!ul%!sD-3TO2S3U!uG037!sC'IO!~@33:O2S3V!{2&!uQ3lS3WO2!s$;Q2TQ2U!{_-E!t%'!{&'!~q+38!wC-~O3S3X!y-0!{{-!w],|!sc-!s/%6Q3RO!yf5{!w6&Y!sr,!~e/!#5O434!y3,!tq+XQ!#7G&!}`6!vK%JO2S3Z!v{02qQ!z%-!t0,@!t0,EQ2}!ud<!st2!}=+!{<-!}c5qQ3V!t-0!s/%G!s/'B!sU4OO3Q!#9}$!s$,!vF$Y!t`4!yS'3M!tH$!w0/!sB,!}C'3?!ua$!sM$!{m+!{_E[!zG-!{F,!sK+y!vo6U!u{6?O3Q!#6}$!uL-!zq?!s$%g00JXQ2UO1O!{O%K8!s4$g00KXS3[!tU$!s+,g00L6S3\Q10f8O2f4Q!s2%<O2O4f2!sQ'!s:$:O2f6!s2&>O2O4O4f1!ss/!sB&9O2f5!s2&=!sn$3!sF0;O2f7!s2&?!sn%O4g00M2Q10!tx$MPS3]g00N4S3^!s;'N_S3_g00O>S3`Q3`g00O^S3ag00P>S3bQ!sQ&Q3_Q!sG$Q!sB%bS3c!sB:QFS3d!u|%R1S3eQ10!#XM$3fg00RTS3gg00S;S3h!sA$9!#=H+S3iO2S3j!u0$S^S3kO7Q!t79Q!t2$Q3jg00T>S3lQ!t8&IO2S3mO4Q3kO7O7g00TeS3nQ3`O1Q3]!sr9]!uB:UGS3o!sY9!td@mg00UkS3pQ3f!tY'6S3qQ!tW+!se>g00VRS3r!sp$!vB+!#Eb$3s!u^'!#Lb&O3S3tQ3pQ!sW$g00W5S3u!tT%!se';!|L$3jO3!t['8Q!v1Cb!umVfQ3g!tB'!#sq$!$#n'3v!u6%w!tP&!spBwQ!x@,XO2S3x!x@+Q!x;XQ!x6XxQ!x13y!x1HQ!wY-Q!wT&x!v8-:!x$%Q3w!wY~!wY4JO2S3z!wGIz!wG$!w<e!vNKw!vN=9Q!yS%O3Q3z!vN~!vN49Q1J!zt%{!vSI{!vS$m!vSd!#3-HQ3s!vS4m!vS-i!vS'{!vS~!vS4:O2S3|!vNI|!y{~!y{7r!wl'sO3!}V?!vY,|!#61~!#615!#84%}!v^I}!v^~!v^7|!vS=K!vN%}!vN~!vN47O2S3~!vII~!vI~!vI5g00W!#Ix$zQ3j!z'>3v!vV%~!vV8!uHCpQ!y@+O8!s$=g00X;!sq,aO2g00X]f0f2Q2Og00YOS40g00YoS41O2Q1GQ!s6$ZO!$58%41O3dg00[;!w?$2f1O3O4i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x!$1[$6i274__x4!s4$7i284__x5!s4$8i294__x6!s4$9i2:4__x7!s4$:i2;4__x8!s4$;i2<4__x9!s4$<i2=5__x10!s5$=i2>!s5$!t\%>i2?!s5$!t]%?i2@!s5$!t^%@i2A!s5$!t_%Ai2B!s5$!t`%B!v1$!s%M!#et&4!#et$4!#h^'4g00[ZS4!#j}%S43!#j9&k!#m>'f@O2f6!#m+-!su'=!su%=!#fk']Q!sp,!#k''r!#rY'fA!$$S$!sp5!#zq$f7!sp'!sd'f!#s>+fB!$,}$!sc5>O2S45Q1c!$&#%O2Q!u>'f!#xw'I!sf$@!sf1!s\+!tD1Q15fB!$+=$!tK'CO2S46!sf3!tN%;!u3%;!u34BQ15Q46f=!s\7!#yR$f<!tK5EfAfB!tK%46f>!sc/!s}$>f?!s8'!s+t124!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$Bf0f9f@fGf?fNfUfMf\fTfcf8fFfjf[fbf7f>f6fEf5fLf4fSf3fZf2faf1fhOMi2C7__arith!~5$Ci2D2H0!s2$Di2E2H5!s2$Ei2F3H1!s?%Fi2G3H1!s@%Gi2H3H2!s@%Hi2I3H2!s@%Ii2J3H3!s@%Ji2K2r!s?%Ki2L2q!s2%Li2M3H33!s3$Mi2N3H32!s3$Ni2O3H31!s3$O!sk'P3H29!s3$Pi2Q2r4!s2$Qi2R2q!s2%Ri2S3H28!s3$Si2T3H27!s3$Ti2U3H26!s3$U!tr'V3H2!s`%Vi2W2r!tY%Wi2X2q!s2%Xi2Y3H2!s3%Yi2Z3H2!tr%Zi2[3H2!tr%[!s+$Hi2\3H1!tr%\i2]2r!sR%]i2^2q!s2%^i2_3H1!tr%_i2`3H1!tr%`i2a3H1!tr%a!s+$Gi2b3H1!tr%bi2c2r!t?%ci2d2q!s2%di2e3H1!tr%ei2f3H1!t:%fi2g3H1!sM%g!s+$Fi2h2H!tq%hi2i2r!wk%ii2j2q!s2%ji2k2H!tp%ki2l2H!to%li2m2H!tn%m!s+$Ei2n2H!tm%ni2o1r!s1$oi2p1q!s1$pi2q2H!tj%qi2r2H!ti%ri2s2H!th%s!s+$Di2t1H!s1$tQ1HQ1[Q1IO2g010f!$Cb$Q1Ig011L!#7#&!~7%XQ1`!#x@&!$I,'6Q1VO1S47Q2O!sL$`Q4!$1P&O4O4O6Q1Ag00\`S48f1O1O6Q14Q1!$'\-48Q1R!s@%Cg00_cS49Q1B!s8%>Q49Q18!s3%F!s3$>!s3%@g011f!s5&O3i2u2Hx!tf$ui2v1!s1%vo").
Qed.

Lemma to_d_shift_facts : forall srcExp, 0 <= srcExp <= 15360 ->
  Z.lxor (Z.land (Z.lxor (Z.b2z (srcExp =? 0)) 15361 - srcExp) 18446744073709551615) 9223372036854775808
    <= 9223372036854775920 ->
  Z.b2z (srcExp =? 0) = 0 /\ Z.land (Z.lxor (Z.b2z (srcExp =? 0)) 15361 - srcExp) 18446744073709551615 = 15361 - srcExp
  /\ 1 <= 15361 - srcExp <= 112.
Proof.
  intros srcExp Hs. destruct (Z.eqb_spec srcExp 0) as [E|E].
  - subst srcExp. intros K. exfalso. apply K. vm_compute. reflexivity.
  - cbn [Z.b2z]. change (Z.lxor 0 15361) with 15361.
    rewrite land_W64_small by lia. change 9223372036854775808 with (2^63). rewrite zb_lxor_pow2 by lia.
    rewrite (Z.div_small (15361 - srcExp)) by lia. change (2^63) with 9223372036854775808. change (0 mod 2) with 0. lia.
Qed.

Lemma lxor1_b2z : forall b, Z.lxor (Z.b2z b) 1 = Z.b2z (negb b).
Proof. intros [|]; reflexivity. Qed.

Lemma landM32_swrap_land64 : forall x,
  Z.land (Z.land (bv_swrap 32 x) 18446744073709551615) 4294967295 = Z.land (Z.land x 18446744073709551615) 4294967295.
Proof.
  intros x. rewrite land_swrap32_sext32. change 4294967295 with (2^32 - 1). rewrite !zb_land_mask, land_W64 by lia.
  change (2^32) with 4294967296. rewrite sext32_low. change (2^64) with 18446744073709551616.
  rewrite Z.mod_mod_divide by (exists 4294967296; reflexivity). reflexivity.
Qed.


Lemma shl13_shr16 : forall x, 0 <= x < 18446744073709551616 ->
  Z.shiftr (Z.land (Z.shiftl x 13) 18446744073709551615) 16 = Z.land (Z.shiftr x 3) 281474976710655.
Proof.
  intros x Hx. rewrite land_W64, Z.shiftl_mul_pow2, !Z.shiftr_div_pow2 by lia.
  change 281474976710655 with (2^48 - 1). rewrite zb_land_mask by lia.
  change (2^64) with (2251799813685248 * 8192). change (2^13) with 8192. change (2^16) with (8192 * 8).
  change (2^3) with 8. change (2^48) with 281474976710656.
  rewrite Z.mul_mod_distr_r by lia.
  rewrite <- Z.div_div, Z.div_mul by lia.
  Z.div_mod_to_equations. lia.
Qed.

Lemma lor_rot_bsa : forall b s a, Z.lor (Z.lor b s) a = Z.lor (Z.lor a s) b.
Proof.
  intros. apply Z.bits_inj'. intros i Hi. rewrite !Z.lor_spec.
  destruct (Z.testbit b i), (Z.testbit s i), (Z.testbit a i); reflexivity.
Qed.

Lemma b2z_ltb1 : forall b, (Z.b2z b <? 1) = negb b.
Proof. intros [|]; reflexivity. Qed.

Lemma signbit63' : forall x, 0 <= x < 18446744073709551616 ->
  Z.land (Z.shiftl (Z.shiftr x 63) 63) 18446744073709551615 = Z.land x 9223372036854775808.
Proof. intros. rewrite signbit63 by assumption. apply Z.land_comm. Qed.
