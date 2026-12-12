(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/simdjson/fuzz_dump/proofs/lib/Spec/SoftFloatProps.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
From Stdlib Require Import ZArith Bool Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzFP.Spec Require Import SoftFloat.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_SoftFloatProps () := KReplay.lz_vm "##|2I47Corelib7Numbers7BinNums1Z00I:9OSSVerify6Proofs4zlib;gzio_fuzzer3libDplain_halts_any_exit4GzFP4Spec>SoftFloatProps6packed00K!tK?1!ti,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!s{@2!sD=8positive01!sKG3!sKG2!u:82eq00C!vyi9!vy+;f128_to_u32C!w~x9!t0$pack!wF<3div!sC=add!sC=pow!sC=sub!xb>t!ufy7T_split!tH<6modulo!u,=mulC!xp78eq_ind_r!sa<4land!y:t6sext3!zT39Datatypes4bool!zZv8is_neg64!vI=lt!xP=6shiftr!tet5shl64C!v+<neg!tc=3leb!t`uadd64!u_vub!s}v6z!ye$!vA>o!w{u;IMPLICIT_HI!t't4lo!wEwnot!s}v3M32!#3e76eq_symK!~EA!w~=6leb_g!#5N<>pow_pos_nonneg!#;'74True!#=@=:pow!sf&!tv=list02I4!sj&9micromega:ZM!s1';!t#%!vo$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol!#?@>1Z03!t6K2!vP<3nat!sEC1!t5K5!sOK7!w<N1!x\B1I!sFA!xP76VarMap1t!va8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!vOC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!xR8!t|34K!t|L1!{?>5PExpr!|\F3Op2!spG3!sIE5!sIE7!sIE!}D?N!|T>!wI%!{/=6option!v18!wK35!vUI3!sqF3!sqI5!z8<8B!sq&!sH6!~,-CZ!sT$Checker_soundK!#8Q62eq!~M?bool01!t:A=!t:0!sR6!}W&4find!#;R;in!#K><6ltb_ge!sF<9mod_small!ygE4!#<@@le!tp,7Classes9MorphismsMtrans_co_!u$$v_impl_m!sE&!s`5?Relation!s6&=eq_Tran!#Q1$!tX<7land_wd!tY?@reflexive_proper!sS?:respectf!#LZ-!sM5I!sz,!t+0xy!s\?J!sR,eq_dom!sc,!v0E<eq_R!sU5!y3-7f_equal!xl=!#K@$!vNBN!t4+_partial_app!x&,!y+=o!t%C?eq!wJ&!vK;!ul38symmetry!v?IS!sT%ic!#C0<mod_unique!#44E6!#XA8or!#[5-!s@-3and01!zm=div_pos!sG<Bdiv_lt_upper_bou!~J>=pow_le_mono_!{;@N!}C%sym_co!}DW?Equivalence_PER!sXE>eq_e!s[,!#5B';setoid_ring>Algebra_syntax8!z{$ity!sS86Ncring;eq_not!t9%5!tT+!#;/%6PosDef3Pos!#Z=?7pos_!#Y|>3opp!u&9!tU%_initial4Zops!t~?>!sT$plus_com!szH2Z!#Y?<:div!z|&!~a88eq_!x[$!v:6IntDef!#]l&!sE=!vW$!sE=mul!sE?pow!sE?!w;$!sE<!#\qB!|N$div!}pF7!}p85False!#[Zk!#_I1:pow2!#_LA;lt_ge_cases!tTy<!#^U$!#=}$!z/+!tV&4Zdiv?Z_mod!zT%full!v+z!tV&big!t/y8land_m!#gGz:!#;t%div!t/y6land63!xtz!#c'&_va!xOz;sub64!y~&!wIy!#_y$!u9}<lor_low_high!t1y>implicit_hi_eq!t3y=hiword_frac16!t2y9add!ye~s:!u:&exp!x[z!#rP'_loK!~1y!#x[%1!#dMs4hi!#eKk!v6=hi".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac dlia := Z.div_mod_to_equations; lia.
Local Ltac dnia := Z.div_mod_to_equations; nia.


Lemma ones64_eq : ONES64 = 2^64 - 1. Proof. reflexivity. Qed.
Lemma m32_eq : M32 = 2^32 - 1. Proof. reflexivity. Qed.
Lemma mask48_eq : MASK48 = 2^48 - 1. Proof. reflexivity. Qed.
Lemma abs_hi_eq : ABS_HI = 2^63 - 1. Proof. reflexivity. Qed.
Lemma sign64_eq : SIGN64 = 2^63. Proof. reflexivity. Qed.
Lemma inf_hi_eq : INF_HI = 32767 * 2^48. Proof. reflexivity. Qed.
Lemma implicit_hi_eq : IMPLICIT_HI = 2^48. Proof. reflexivity. Qed.
Lemma impl3_hi_eq : IMPL3_HI = 2^51. Proof. reflexivity. Qed.

Lemma land_ones_mod : forall x k, 0 <= k -> Z.land x (2^k - 1) = x mod 2^k.
Proof. intros. rewrite <- Z.land_ones by lia. f_equal. rewrite Z.ones_equiv. rewrite Z.sub_1_r. reflexivity. Qed.

Lemma wrap64_id : forall x, 0 <= x < 2^64 -> wrap64 x = x.
Proof. intros. rewrite wrap64_mod. apply Z.mod_small. lia. Qed.

Lemma shiftr_div : forall x k, 0 <= k -> Z.shiftr x k = x / 2^k.
Proof. intros. apply Z.shiftr_div_pow2. lia. Qed.
Lemma shiftl_mul : forall x k, 0 <= k -> Z.shiftl x k = x * 2^k.
Proof. intros. apply Z.shiftl_mul_pow2. lia. Qed.

Lemma lor_disjoint : forall a b, 0 <= a -> 0 <= b -> Z.land a b = 0 -> Z.lor a b = a + b.
Proof. intros a b Ha Hb H. rewrite <- Z.lxor_lor by exact H. symmetry. apply Z.add_nocarry_lxor. exact H. Qed.

Lemma land_high_low : forall x y k, 0 <= k -> 0 <= x -> 0 <= y < 2^k -> Z.land (x * 2^k) y = 0.
Proof.
  intros x y k Hk Hx Hy. apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.bits_0.
  destruct (Z.lt_ge_cases n k).
  - rewrite <- Z.shiftl_mul_pow2 by lia. rewrite Z.shiftl_spec_low by lia. reflexivity.
  - destruct (Z.eq_dec y 0) as [->|]. { rewrite Z.bits_0. apply Bool.andb_false_r. }
    rewrite (Z.bits_above_log2 y n); [apply Bool.andb_false_r| lia|].
    apply Z.log2_lt_pow2; [lia|]. eapply Z.lt_le_trans; [apply (proj2 Hy)|]. apply Z.pow_le_mono_r; lia.
Qed.

Lemma lor_high_low : forall x y k, 0 <= k -> 0 <= x -> 0 <= y < 2^k -> Z.lor (x * 2^k) y = x * 2^k + y.
Proof. intros. apply lor_disjoint; [nia| lia| apply land_high_low; lia]. Qed.

Lemma lor_low_high : forall x y k, 0 <= k -> 0 <= x -> 0 <= y < 2^k -> Z.lor y (x * 2^k) = x * 2^k + y.
Proof. intros. rewrite Z.lor_comm. apply lor_high_low; lia. Qed.

Lemma mk128_val : forall hi lo, 0 <= hi -> 0 <= lo < 2^64 -> mk128 hi lo = hi * 2^64 + lo.
Proof. intros. unfold mk128. rewrite shiftl_mul by lia. apply lor_high_low; lia. Qed.

Lemma lo64_val : forall hi lo, 0 <= lo < 2^64 -> lo64 (hi * 2^64 + lo) = lo.
Proof. intros. unfold lo64. rewrite wrap64_mod. rewrite Z.add_comm, Z_mod_plus_full. apply Z.mod_small. lia. Qed.

Lemma hi64_val : forall hi lo, 0 <= hi < 2^64 -> 0 <= lo < 2^64 -> hi64 (hi * 2^64 + lo) = hi.
Proof.
  intros. unfold hi64. rewrite wrap64_mod, shiftr_div by lia.
  rewrite Z.add_comm, Z.div_add by lia. rewrite Z.div_small by lia. apply Z.mod_small. lia.
Qed.

Lemma lo64_range : forall x, 0 <= lo64 x < 2^64. Proof. intros. unfold lo64. apply wrap64_range. Qed.
Lemma hi64_range : forall x, 0 <= hi64 x < 2^64. Proof. intros. unfold hi64. apply wrap64_range. Qed.


Definition bits_set (x lo s : Z) : Prop :=
  0 <= x /\ (forall n, lo <= n <= s -> Z.testbit x n = true) /\ (forall n, s < n -> Z.testbit x n = false).

Lemma bits_set_init : forall u s, 0 <= s -> 2^s <= u < 2^(s+1) -> bits_set u s s.
Proof.
  intros u s Hs Hu.
  assert (L : Z.log2 u = s).
  { apply (Z.log2_unique' u s (u - 2^s)); [lia| |lia]. rewrite Z.pow_add_r in Hu by lia. change (2^1) with 2 in Hu. lia. }
  split; [lia|]. split.
  - intros n Hn. replace n with s by lia. rewrite <- L. apply Z.bit_log2. lia.
  - intros n Hn. apply Z.bits_above_log2; lia.
Qed.

Lemma bits_set_step : forall x lo s k, bits_set x lo s -> 0 < k -> (lo = 0 \/ k <= s - lo + 1) -> 0 <= lo ->
  bits_set (Z.lor x (Z.shiftr x k)) (Z.max 0 (lo - k)) s.
Proof.
  intros x lo s k (Hx & H1 & H2) Hk Hkl Hlo. split; [|split].
  - apply Z.lor_nonneg. split; [lia|]. apply Z.shiftr_nonneg. lia.
  - intros n Hn. rewrite Z.lor_spec. rewrite Z.shiftr_spec by lia.
    destruct (Z.lt_ge_cases n lo).
    + rewrite (H1 (n + k)) by lia. apply Bool.orb_true_r.
    + rewrite (H1 n) by lia. reflexivity.
  - intros n Hn. destruct (Z.lt_ge_cases n 0). { apply Z.testbit_neg_r. lia. }
    rewrite Z.lor_spec. rewrite Z.shiftr_spec by lia. rewrite (H2 n) by lia. rewrite (H2 (n + k)) by lia. reflexivity.
Qed.

Lemma bits_set_full : forall x s, 0 <= s -> bits_set x 0 s -> x = 2^(s+1) - 1.
Proof.
  intros x s Hs (Hx & H1 & H2). transitivity (Z.ones (s+1)); [| rewrite Z.ones_equiv; lia].
  apply Z.bits_inj'. intros n Hn.
  destruct (Z.lt_ge_cases s n).
  - rewrite H2 by lia. rewrite Z.ones_spec_high by lia. reflexivity.
  - rewrite H1 by lia. rewrite Z.ones_spec_low by lia. reflexivity.
Qed.

Definition smear64 (x : Z) : Z :=
  let x1 := Z.lor x  (Z.shiftr x 1) in
  let x2 := Z.lor x1 (Z.shiftr x1 2) in
  let x3 := Z.lor x2 (Z.shiftr x2 4) in
  let x4 := Z.lor x3 (Z.shiftr x3 8) in
  let x5 := Z.lor x4 (Z.shiftr x4 16) in
  Z.lor x5 (Z.shiftr x5 32).

Lemma smear64_val : forall u s, 0 <= s <= 63 -> 2^s <= u < 2^(s+1) -> smear64 u = 2^(s+1) - 1.
Proof.
  intros u s Hs Hu. unfold smear64.
  pose proof (bits_set_init u s ltac:(lia) Hu) as B0.
  pose proof (bits_set_step _ _ _ 1 B0 ltac:(lia) ltac:(lia) ltac:(lia)) as B1.
  pose proof (bits_set_step _ _ _ 2 B1 ltac:(lia) ltac:(lia) ltac:(lia)) as B2.
  pose proof (bits_set_step _ _ _ 4 B2 ltac:(lia) ltac:(lia) ltac:(lia)) as B3.
  pose proof (bits_set_step _ _ _ 8 B3 ltac:(lia) ltac:(lia) ltac:(lia)) as B4.
  pose proof (bits_set_step _ _ _ 16 B4 ltac:(lia) ltac:(lia) ltac:(lia)) as B5.
  pose proof (bits_set_step _ _ _ 32 B5 ltac:(lia) ltac:(lia) ltac:(lia)) as B6.
  apply bits_set_full; [lia|].
  replace 0 with (Z.max 0 (Z.max 0 (Z.max 0 (Z.max 0 (Z.max 0 (Z.max 0 (s - 1) - 2) - 4) - 8) - 16) - 32)) at 1 by lia.
  exact B6.
Qed.

Definition smear32 (x : Z) : Z :=
  let x1 := Z.lor x  (Z.shiftr x 1) in
  let x2 := Z.lor x1 (Z.shiftr x1 2) in
  let x3 := Z.lor x2 (Z.shiftr x2 4) in
  let x4 := Z.lor x3 (Z.shiftr x3 8) in
  Z.lor x4 (Z.shiftr x4 16).

Lemma smear32_val : forall u s, 0 <= s <= 31 -> 2^s <= u < 2^(s+1) -> smear32 u = 2^(s+1) - 1.
Proof.
  intros u s Hs Hu. unfold smear32.
  pose proof (bits_set_init u s ltac:(lia) Hu) as B0.
  pose proof (bits_set_step _ _ _ 1 B0 ltac:(lia) ltac:(lia) ltac:(lia)) as B1.
  pose proof (bits_set_step _ _ _ 2 B1 ltac:(lia) ltac:(lia) ltac:(lia)) as B2.
  pose proof (bits_set_step _ _ _ 4 B2 ltac:(lia) ltac:(lia) ltac:(lia)) as B3.
  pose proof (bits_set_step _ _ _ 8 B3 ltac:(lia) ltac:(lia) ltac:(lia)) as B4.
  pose proof (bits_set_step _ _ _ 16 B4 ltac:(lia) ltac:(lia) ltac:(lia)) as B5.
  apply bits_set_full; [lia|].
  replace 0 with (Z.max 0 (Z.max 0 (Z.max 0 (Z.max 0 (Z.max 0 (s - 1) - 2) - 4) - 8) - 16)) at 1 by lia.
  exact B5.
Qed.


Definition pop64 (y : Z) : Z :=
  let c1 := sub64 y (Z.land (Z.shiftr y 1) 0x5555555555555555) in
  let c2 := add64 (Z.land c1 0x3333333333333333) (Z.land (Z.shiftr c1 2) 0x3333333333333333) in
  let c3 := Z.land (add64 c2 (Z.shiftr c2 4)) 0x0f0f0f0f0f0f0f0f in
  Z.shiftr (mul64 c3 0x0101010101010101) 56.

Lemma clz64_mirror_eq : forall x, clz64_mirror x = pop64 (not64 (smear64 x)).
Proof. intros. unfold clz64_mirror, pop64, smear64. cbv zeta. reflexivity. Qed.

Lemma pop64_cases : forall n : nat, (n < 64)%nat -> pop64 (not64 (2^(Z.of_nat n + 1) - 1)) = 63 - Z.of_nat n.
Proof.
  intros n H.
  do 64 (destruct n as [|n]; [vm_compute; reflexivity|]). lia.
Qed.

Lemma clz64_mirror_val : forall x s, 0 <= s <= 63 -> 2^s <= x < 2^(s+1) -> clz64_mirror x = 63 - s.
Proof.
  intros x s Hs Hx. rewrite clz64_mirror_eq, (smear64_val x s Hs Hx).
  rewrite <- (Z2Nat.id s) at 1 by lia. rewrite pop64_cases by lia. lia.
Qed.

Lemma clz64_mirror_0 : clz64_mirror 0 = 64.
Proof. vm_compute. reflexivity. Qed.

Definition pop32 (y : Z) : Z :=
  let c1 := sub64 y (Z.land (Z.shiftr y 1) 0x55555555) in
  let c2 := add64 (Z.land c1 0x33333333) (Z.land (Z.shiftr c1 2) 0x33333333) in
  let c3 := Z.land (add64 c2 (Z.shiftr c2 4)) 0x0f0f0f0f in
  srliw (mul64 c3 0x01010101) 24.

Lemma lxor_low_high : forall x y k, 0 <= k -> 0 <= x -> 0 <= y < 2^k -> Z.lxor y (x * 2^k) = x * 2^k + y.
Proof.
  intros. rewrite Z.lxor_comm. rewrite <- Z.add_nocarry_lxor; [lia|]. apply land_high_low; lia.
Qed.
Lemma sext32_small : forall v, 0 <= v < 2^31 -> sext32 v = v.
Proof.
  intros v Hv. unfold sext32, sub64. rewrite m32_eq, land_ones_mod, Z.mod_small by lia.
  change 0x80000000 with (1 * 2^31). rewrite lxor_low_high by lia.
  rewrite wrap64_mod. rewrite Z.mod_small; lia.
Qed.
Lemma sext32_big : forall v, 2^31 <= v < 2^32 -> sext32 v = 2^64 - 2^32 + v.
Proof.
  intros v Hv. unfold sext32, sub64. rewrite m32_eq, land_ones_mod, Z.mod_small by lia.
  change 0x80000000 with (2^31).
  replace (Z.lxor v (2^31)) with (v - 2^31).
  2:{ replace v with (Z.lxor (v - 2^31) (1 * 2^31)) at 2.
      - rewrite Z.lxor_assoc. change (Z.lxor (1 * 2^31) (2^31)) with 0. rewrite Z.lxor_0_r. reflexivity.
      - rewrite lxor_low_high; lia. }
  rewrite wrap64_mod. replace (v - 2^31 - 2^31) with ((2^64 - 2^32 + v) + (-1) * 2^64) by lia.
  rewrite Z_mod_plus_full. apply Z.mod_small. lia.
Qed.
Lemma zext32_sext32 : forall u, 0 <= u < 2^32 -> zext32 (sext32 u) = u.
Proof.
  intros u Hu. unfold zext32. rewrite m32_eq, land_ones_mod by lia.
  destruct (Z.lt_ge_cases u (2^31)).
  - rewrite sext32_small by lia. apply Z.mod_small. lia.
  - rewrite sext32_big by lia. replace (2^64 - 2^32 + u) with (u + (2^32 - 1) * 2^32) by lia.
    rewrite Z_mod_plus_full. apply Z.mod_small. lia.
Qed.
Lemma lor_bound : forall a b k, 0 <= k -> 0 <= a < 2^k -> 0 <= b < 2^k -> 0 <= Z.lor a b < 2^k.
Proof.
  intros a b k Hk Ha Hb.
  assert (0 <= Z.lor a b) by (apply Z.lor_nonneg; lia).
  split; [lia|].
  destruct (Z.eq_dec (Z.lor a b) 0) as [->|NZ]; [lia|].
  destruct (Z.eq_dec a 0) as [->|NA]. { rewrite Z.lor_0_l. lia. }
  destruct (Z.eq_dec b 0) as [->|NB]. { rewrite Z.lor_0_r. lia. }
  apply Z.log2_lt_pow2; [lia|]. rewrite Z.log2_lor by lia.
  apply Z.max_lub_lt; apply Z.log2_lt_pow2; lia.
Qed.
Lemma not64_val : forall x, 0 <= x < 2^64 -> not64 x = 2^64 - 1 - x.
Proof.
  intros x Hx. unfold not64. rewrite ones64_eq.
  change (2^64 - 1) with (Z.ones 64) at 1.
  rewrite <- Z.ldiff_ones_l_low; [|lia|].
  2:{ destruct (Z.eq_dec x 0) as [->|]; [cbn; lia|]. apply Z.log2_lt_pow2; lia. }
  rewrite Z.ldiff_land, Z.land_comm. change (Z.ones 64) with (2^64 - 1). rewrite land_ones_mod by lia.
  rewrite Z.lnot_eq_pred_opp. replace (- x - 1) with ((2^64 - 1 - x) + (-1) * 2^64) by lia.
  rewrite Z_mod_plus_full. apply Z.mod_small. lia.
Qed.

Definition smear32w (r : Z) : Z :=
  let x1 := Z.lor r  (srliw r 1) in
  let x2 := Z.lor x1 (srliw x1 2) in
  let x3 := Z.lor x2 (srliw x2 4) in
  let x4 := Z.lor x3 (srliw x3 8) in
  Z.lor x4 (srliw x4 16).

Lemma clz32_mirror_eq : forall r, clz32_mirror r = pop32 (not64 (smear32w r)).
Proof. intros. unfold clz32_mirror, pop32, smear32w. cbv zeta. reflexivity. Qed.

Lemma pow2_ge1 : forall k, 0 <= k -> 1 <= 2^k.
Proof. intros. change 1 with (2^0). apply Z.pow_le_mono_r; lia. Qed.
Lemma pow2_ge2 : forall k, 1 <= k -> 2 <= 2^k.
Proof. intros. change 2 with (2^1). apply Z.pow_le_mono_r; lia. Qed.

Lemma shiftr_bound : forall w k n, 0 <= w < 2^n -> 0 <= k -> 0 <= Z.shiftr w k < 2^n.
Proof.
  intros w k n Hw Hk. rewrite shiftr_div by lia. split; [apply Z.div_pos; lia|].
  apply Z.div_lt_upper_bound; [lia|]. pose proof (pow2_ge1 k Hk). nia.
Qed.

Lemma srliw_hw : forall h w k, 0 <= h -> 0 <= w < 2^32 -> 1 <= k -> srliw (h * 2^32 + w) k = Z.shiftr w k.
Proof.
  intros h w k Hh Hw Hk. unfold srliw. rewrite m32_eq, land_ones_mod by lia.
  rewrite Z.add_comm, Z_mod_plus_full, Z.mod_small by lia.
  apply sext32_small. rewrite shiftr_div by lia.
  split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|].
  pose proof (pow2_ge2 k Hk). nia.
Qed.

Lemma lor_hw : forall h w v, 0 <= h -> 0 <= w < 2^32 -> 0 <= v < 2^32 -> Z.lor (h * 2^32 + w) v = h * 2^32 + Z.lor w v.
Proof.
  intros h w v Hh Hw Hv. rewrite <- (lor_high_low h w 32) by lia. rewrite <- Z.lor_assoc.
  apply lor_high_low; [lia|lia|]. apply lor_bound; lia.
Qed.

Lemma smear32w_val : forall h u, 0 <= h -> 0 <= u < 2^32 -> smear32w (h * 2^32 + u) = h * 2^32 + smear32 u.
Proof.
  intros h u Hh Hu. unfold smear32w, smear32.
  assert (ST : forall w k, 0 <= w < 2^32 -> 1 <= k ->
    Z.lor (h * 2^32 + w) (srliw (h * 2^32 + w) k) = h * 2^32 + Z.lor w (Z.shiftr w k) /\ 0 <= Z.lor w (Z.shiftr w k) < 2^32).
  { intros w k Hw Hk. rewrite srliw_hw by lia. split; [apply lor_hw; try lia|]; [apply shiftr_bound; lia|]. apply lor_bound; [lia|lia|]. apply shiftr_bound; lia. }
  destruct (ST u 1 Hu ltac:(lia)) as [-> B1].
  destruct (ST _ 2 B1 ltac:(lia)) as [-> B2].
  destruct (ST _ 4 B2 ltac:(lia)) as [-> B3].
  destruct (ST _ 8 B3 ltac:(lia)) as [-> B4].
  destruct (ST _ 16 B4 ltac:(lia)) as [-> B5]. reflexivity.
Qed.

Lemma pop32_cases : forall n : nat, (n < 31)%nat -> pop32 (2^64 - 2^(Z.of_nat n + 1)) = 31 - Z.of_nat n.
Proof. intros n H. do 31 (destruct n as [|n]; [vm_compute; reflexivity|]). lia. Qed.
Lemma pop32_0 : pop32 0 = 0. Proof. vm_compute. reflexivity. Qed.

Lemma clz32_mirror_val : forall u s, 0 <= s <= 31 -> 2^s <= u < 2^(s+1) -> clz32_mirror (sext32 u) = 31 - s.
Proof.
  intros u s Hs Hu. rewrite clz32_mirror_eq.
  assert (U32 : u < 2^32). { eapply Z.lt_le_trans; [apply (proj2 Hu)|]. apply Z.pow_le_mono_r; lia. }
  destruct (Z.lt_ge_cases u (2^31)) as [SM|BG].
  - rewrite sext32_small by lia. rewrite <- (Z.add_0_l u) at 1. change 0 with (0 * 2^32) at 1.
    rewrite smear32w_val by lia. rewrite (smear32_val u s) by lia.
    assert (s <> 31). { intros ->. change (2^31) with (2^31) in Hu. lia. }
    assert (2^(s+1) <= 2^31) by (apply Z.pow_le_mono_r; lia).
    rewrite not64_val by lia.
    replace (2 ^ 64 - 1 - (0 * 2 ^ 32 + (2 ^ (s + 1) - 1))) with (2^64 - 2^(Z.of_nat (Z.to_nat s) + 1)) by (rewrite Z2Nat.id; lia).
    rewrite pop32_cases by lia. lia.
  - rewrite sext32_big by lia. replace (2 ^ 64 - 2 ^ 32 + u) with ((2^32 - 1) * 2^32 + u) by lia.
    rewrite smear32w_val by lia.
    assert (s = 31). { destruct (Z.eq_dec s 31); [lia|]. exfalso. assert (2^(s+1) <= 2^31) by (apply Z.pow_le_mono_r; lia). lia. }
    subst s. rewrite (smear32_val u 31) by lia. rewrite not64_val by lia.
    replace (2 ^ 64 - 1 - ((2 ^ 32 - 1) * 2 ^ 32 + (2 ^ (31 + 1) - 1))) with 0 by lia. rewrite pop32_0. reflexivity.
Qed.


Lemma shl64_val : forall x n, 0 <= n -> shl64 x n = (x * 2^n) mod 2^64.
Proof. intros. unfold shl64. rewrite wrap64_mod, shiftl_mul by lia. reflexivity. Qed.
Lemma shl64_small : forall x n, 0 <= n -> 0 <= x -> x * 2^n < 2^64 -> shl64 x n = x * 2^n.
Proof. intros. rewrite shl64_val by lia. apply Z.mod_small. nia. Qed.
Lemma add64_val : forall x y, add64 x y = (x + y) mod 2^64.
Proof. intros. unfold add64. apply wrap64_mod. Qed.
Lemma add64_small : forall x y, 0 <= x + y < 2^64 -> add64 x y = x + y.
Proof. intros. rewrite add64_val. apply Z.mod_small. lia. Qed.
Lemma sub64_val : forall x y, sub64 x y = (x - y) mod 2^64.
Proof. intros. unfold sub64. apply wrap64_mod. Qed.
Lemma sub64_small : forall x y, 0 <= x - y < 2^64 -> sub64 x y = x - y.
Proof. intros. rewrite sub64_val. apply Z.mod_small. lia. Qed.
Lemma sub64_neg : forall x y, - 2^64 <= x - y < 0 -> sub64 x y = x - y + 2^64.
Proof.
  intros. rewrite sub64_val. replace (x - y) with ((x - y + 2^64) + (-1) * 2^64) at 1 by lia.
  rewrite Z_mod_plus_full. apply Z.mod_small. lia.
Qed.
Lemma mul64_val : forall x y, mul64 x y = (x * y) mod 2^64.
Proof. intros. unfold mul64. apply wrap64_mod. Qed.
Lemma mul64_small : forall x y, 0 <= x -> 0 <= y -> x * y < 2^64 -> mul64 x y = x * y.
Proof. intros. rewrite mul64_val. apply Z.mod_small. nia. Qed.
Lemma is_neg64_val : forall x, 0 <= x < 2^64 -> is_neg64 x = (2^63 <=? x).
Proof.
  intros x Hx. unfold is_neg64. rewrite shiftr_div by lia.
  destruct (Z.leb_spec (2^63) x).
  - assert (E : x / 2^63 = 1) by (symmetry; apply Z.div_unique with (r := x - 2^63); lia). rewrite E. reflexivity.
  - rewrite Z.div_small by lia. reflexivity.
Qed.
Lemma land63 : forall x, Z.land x 63 = x mod 64.
Proof. intros. change 63 with (2^6 - 1). rewrite land_ones_mod by lia. reflexivity. Qed.
Lemma land_m32 : forall x, Z.land x M32 = x mod 2^32.
Proof. intros. rewrite m32_eq. apply land_ones_mod. lia. Qed.
Lemma land_mask48 : forall x, Z.land x MASK48 = x mod 2^48.
Proof. intros. rewrite mask48_eq. apply land_ones_mod. lia. Qed.
Lemma land_abs : forall x, Z.land x ABS_HI = x mod 2^63.
Proof. intros. rewrite abs_hi_eq. apply land_ones_mod. lia. Qed.
Lemma zext32_val : forall x, zext32 x = x mod 2^32.
Proof. intros. unfold zext32. apply land_m32. Qed.
Lemma b2z_val : forall b, b2z b = if b then 1 else 0. Proof. reflexivity. Qed.
Lemma smask64_val : forall x, 0 <= x < 2^64 -> sra63 x = if 2^63 <=? x then ONES64 else 0.
Proof. intros. unfold sra63. rewrite is_neg64_val by lia. reflexivity. Qed.

Lemma testbit_true_iff : forall x k, 0 <= k -> Z.testbit x k = true <-> (x / 2^k) mod 2 = 1.
Proof. intros. apply Z.testbit_true. lia. Qed.
Lemma testbit_false_iff : forall x k, 0 <= k -> Z.testbit x k = false <-> (x / 2^k) mod 2 = 0.
Proof. intros. apply Z.testbit_false. lia. Qed.

Lemma lxor_bit_clear : forall y k, 0 <= k -> 0 <= y -> (y / 2^k) mod 2 = 0 -> Z.lxor y (2^k) = y + 2^k.
Proof.
  intros y k Hk Hy Hb. rewrite <- Z.add_nocarry_lxor; [reflexivity|].
  apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.bits_0.
  destruct (Z.eq_dec n k) as [->|].
  - rewrite (proj2 (testbit_false_iff y k Hk) Hb). reflexivity.
  - rewrite Z.pow2_bits_false by lia. apply Bool.andb_false_r.
Qed.

Lemma lxor_bit_set : forall x k, 0 <= k -> 2^k <= x -> (x / 2^k) mod 2 = 1 -> Z.lxor x (2^k) = x - 2^k.
Proof.
  intros x k Hk Hx Hb.
  assert (E : Z.lxor (x - 2^k) (2^k) = x).
  { rewrite lxor_bit_clear; try lia.
    replace (x - 2^k) with (x + (-1) * 2^k) by lia. rewrite Z.div_add by lia.
    replace (x / 2^k + -1) with (x / 2^k - 1) by lia. rewrite Zminus_mod, Hb. reflexivity. }
  rewrite <- E at 1. rewrite Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_r. reflexivity.
Qed.


Definition f128_pack (s E T : Z) : Z := s * 2^127 + E * 2^112 + T.

Record packed (s E T : Z) : Prop :=
  { pk_s : 0 <= s <= 1; pk_E : 0 <= E <= 32767; pk_T : 0 <= T < 2^112 }.

Lemma f128_pack_range : forall s E T, packed s E T -> 0 <= f128_pack s E T < 2^128.
Proof. intros s E T [Hs HE HT]. unfold f128_pack. lia. Qed.

Lemma f128_pack_hi : forall s E T, packed s E T ->
  hi64 (f128_pack s E T) = s * 2^63 + E * 2^48 + T / 2^64.
Proof.
  intros s E T [Hs HE HT]. unfold f128_pack.
  replace (s * 2 ^ 127 + E * 2 ^ 112 + T) with ((s * 2^63 + E * 2^48 + T / 2^64) * 2^64 + T mod 2^64).
  2:{ pose proof (Z.div_mod T (2^64) ltac:(lia)). lia. }
  apply hi64_val; [| apply Z.mod_pos_bound; lia].
  pose proof (Z.div_lt_upper_bound T (2^64) (2^48) ltac:(lia) ltac:(lia)). pose proof (Z.div_pos T (2^64)). lia.
Qed.

Lemma f128_pack_lo : forall s E T, packed s E T -> lo64 (f128_pack s E T) = T mod 2^64.
Proof.
  intros s E T [Hs HE HT]. unfold f128_pack.
  replace (s * 2 ^ 127 + E * 2 ^ 112 + T) with ((s * 2^63 + E * 2^48 + T / 2^64) * 2^64 + T mod 2^64).
  2:{ pose proof (Z.div_mod T (2^64) ltac:(lia)). lia. }
  apply lo64_val. apply Z.mod_pos_bound; lia.
Qed.

Lemma hiword_exp : forall s E th, 0 <= s <= 1 -> 0 <= E <= 32767 -> 0 <= th < 2^48 ->
  Z.shiftr (shl64 (s * 2^63 + E * 2^48 + th) 1) 49 = E.
Proof.
  intros. rewrite shl64_val, shiftr_div by lia.
  replace ((s * 2 ^ 63 + E * 2 ^ 48 + th) * 2 ^ 1) with ((E * 2^49 + th * 2) + s * 2^64) by lia.
  rewrite Z_mod_plus_full, Z.mod_small by lia.
  symmetry. apply Z.div_unique with (r := th * 2); lia.
Qed.
Lemma hiword_frac : forall s E th, 0 <= s <= 1 -> 0 <= E <= 32767 -> 0 <= th < 2^48 ->
  Z.land (s * 2^63 + E * 2^48 + th) MASK48 = th.
Proof.
  intros. rewrite land_mask48. replace (s * 2 ^ 63 + E * 2 ^ 48 + th) with (th + (s * 2^15 + E) * 2^48) by lia.
  rewrite Z_mod_plus_full. apply Z.mod_small. lia.
Qed.
Lemma hiword_sign : forall s E th, 0 <= s <= 1 -> 0 <= E <= 32767 -> 0 <= th < 2^48 ->
  Z.shiftr (s * 2^63 + E * 2^48 + th) 63 = s.
Proof.
  intros. rewrite shiftr_div by lia. symmetry. apply Z.div_unique with (r := E * 2^48 + th); lia.
Qed.
Lemma hiword_abs : forall s E th, 0 <= s <= 1 -> 0 <= E <= 32767 -> 0 <= th < 2^48 ->
  Z.land (s * 2^63 + E * 2^48 + th) ABS_HI = E * 2^48 + th.
Proof.
  intros. rewrite land_abs. replace (s * 2 ^ 63 + E * 2 ^ 48 + th) with ((E * 2^48 + th) + s * 2^63) by lia.
  rewrite Z_mod_plus_full. apply Z.mod_small. lia.
Qed.
Lemma hiword_expfield : forall s E th, 0 <= s <= 1 -> 0 <= E <= 32767 -> 0 <= th < 2^48 ->
  Z.land (Z.shiftr (s * 2^63 + E * 2^48 + th) 48) 32767 = E.
Proof.
  intros. rewrite shiftr_div by lia. change 32767 with (2^15 - 1). rewrite land_ones_mod by lia.
  replace ((s * 2 ^ 63 + E * 2 ^ 48 + th) / 2^48) with (E + s * 2^15).
  2:{ apply Z.div_unique with (r := th); lia. }
  rewrite Z_mod_plus_full. apply Z.mod_small. lia.
Qed.

Lemma T_split : forall T, 0 <= T < 2^112 -> 0 <= T / 2^64 < 2^48 /\ 0 <= T mod 2^64 < 2^64 /\ T = (T / 2^64) * 2^64 + T mod 2^64.
Proof.
  intros T HT. split; [split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]|].
  split; [apply Z.mod_pos_bound; lia|]. pose proof (Z.div_mod T (2^64)); lia.
Qed.


Section Dword.
  Variables sd Ed Td : Z.
  Hypothesis Hsd : 0 <= sd <= 1.
  Hypothesis HEd : 0 <= Ed <= 2047.
  Hypothesis HTd : 0 <= Td < 2^52.
  Let D := sd * 2^63 + Ed * 2^52 + Td.

  Lemma dword_range : 0 <= D < 2^64. Proof. subst D. lia. Qed.
  Lemma dword_lo64 : lo64 D = D. Proof. unfold lo64. apply wrap64_id. apply dword_range. Qed.
  Lemma dword_exp : Z.shiftr (shl64 D 1) 53 = Ed.
  Proof.
    subst D. rewrite shl64_val, shiftr_div by lia.
    replace ((sd * 2 ^ 63 + Ed * 2 ^ 52 + Td) * 2 ^ 1) with ((Ed * 2^53 + Td * 2) + sd * 2^64) by lia.
    rewrite Z_mod_plus_full, Z.mod_small by lia. symmetry. apply Z.div_unique with (r := Td * 2); lia.
  Qed.
  Lemma dword_sig : Z.shiftr (shl64 D 12) 12 = Td.
  Proof.
    subst D. rewrite shl64_val, shiftr_div by lia.
    replace ((sd * 2 ^ 63 + Ed * 2 ^ 52 + Td) * 2 ^ 12) with (Td * 2^12 + (sd * 2^11 + Ed) * 2^64) by lia.
    rewrite Z_mod_plus_full, Z.mod_small by lia. symmetry. apply Z.div_unique with (r := 0); lia.
  Qed.
  Lemma dword_sign : shl64 (Z.shiftr D 63) 63 = sd * 2^63.
  Proof.
    subst D. rewrite shiftr_div by lia.
    replace ((sd * 2 ^ 63 + Ed * 2 ^ 52 + Td) / 2 ^ 63) with sd.
    2:{ apply Z.div_unique with (r := Ed * 2^52 + Td); lia. }
    apply shl64_small; lia.
  Qed.
End Dword.

Lemma f128_of_d_normal : forall sd Ed Td, 0 <= sd <= 1 -> 1 <= Ed <= 2046 -> 0 <= Td < 2^52 ->
  f128_of_d (sd * 2^63 + Ed * 2^52 + Td) = f128_pack sd (Ed + 15360) (Td * 2^60).
Proof.
  intros sd Ed Td Hsd HEd HTd. unfold f128_of_d.
  rewrite dword_lo64 by lia. rewrite dword_exp, dword_sig, dword_sign by lia. cbv zeta.
  replace (negb (Ed =? 0)) with true by (symmetry; apply Bool.negb_true_iff, Z.eqb_neq; lia).
  replace (negb (Ed =? 2047)) with true by (symmetry; apply Bool.negb_true_iff, Z.eqb_neq; lia).
  rewrite add64_small by lia. change 0x3c00 with 15360.
  rewrite (shl64_small (Ed + 15360) 48) by lia. rewrite shiftr_div by lia.
  rewrite (lor_high_low (Ed + 15360) (Td / 2^4) 48); [|lia|lia|].
  2:{ split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]. }
  rewrite lor_low_high; [|lia|lia|].
  2:{ pose proof (Z.div_lt_upper_bound Td (2^4) (2^48) ltac:(lia) ltac:(lia)). pose proof (Z.div_pos Td (2^4)). lia. }
  rewrite shl64_val by lia.
  rewrite mk128_val; [| pose proof (Z.div_pos Td (2^4)); lia | apply Z.mod_pos_bound; lia].
  unfold f128_pack.
  pose proof (Z.div_mod Td (2^4) ltac:(lia)).
  pose proof (Z.mod_pos_bound Td (2^4) ltac:(lia)).
  replace ((Td * 2^60) mod 2^64) with ((Td mod 2^4) * 2^60).
  2:{ rewrite H at 2. replace ((2 ^ 4 * (Td / 2 ^ 4) + Td mod 2 ^ 4) * 2 ^ 60) with ((Td mod 2^4) * 2^60 + (Td / 2^4) * 2^64) by lia.
      rewrite Z_mod_plus_full. symmetry. apply Z.mod_small. lia. }
  lia.
Qed.

Lemma f128_of_d_infnan : forall sd Td, 0 <= sd <= 1 -> 0 <= Td < 2^52 ->
  f128_of_d (sd * 2^63 + 2047 * 2^52 + Td) = f128_pack sd 32767 (Td * 2^60).
Proof.
  intros sd Td Hsd HTd. unfold f128_of_d.
  rewrite dword_lo64 by lia. rewrite dword_exp, dword_sig, dword_sign by lia. cbv zeta.
  change (negb (2047 =? 0)) with true. change (negb (2047 =? 2047)) with false. cbv iota.
  rewrite shiftr_div by lia. rewrite inf_hi_eq.
  rewrite (lor_high_low 32767 (Td / 2^4) 48); [|lia|lia|].
  2:{ split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]. }
  rewrite lor_low_high; [|lia|lia|].
  2:{ pose proof (Z.div_lt_upper_bound Td (2^4) (2^48) ltac:(lia) ltac:(lia)). pose proof (Z.div_pos Td (2^4)). lia. }
  rewrite shl64_val by lia.
  rewrite mk128_val; [| pose proof (Z.div_pos Td (2^4)); lia | apply Z.mod_pos_bound; lia].
  unfold f128_pack.
  pose proof (Z.div_mod Td (2^4) ltac:(lia)).
  pose proof (Z.mod_pos_bound Td (2^4) ltac:(lia)).
  replace ((Td * 2^60) mod 2^64) with ((Td mod 2^4) * 2^60).
  2:{ rewrite H at 2. replace ((2 ^ 4 * (Td / 2 ^ 4) + Td mod 2 ^ 4) * 2 ^ 60) with ((Td mod 2^4) * 2^60 + (Td / 2^4) * 2^64) by lia.
      rewrite Z_mod_plus_full. symmetry. apply Z.mod_small. lia. }
  lia.
Qed.

Lemma f128_of_d_zero : forall sd, 0 <= sd <= 1 -> f128_of_d (sd * 2^63) = f128_pack sd 0 0.
Proof.
  intros sd Hsd. unfold f128_of_d.
  replace (sd * 2^63) with (sd * 2^63 + 0 * 2^52 + 0) by lia.
  rewrite dword_lo64 by lia. rewrite dword_exp, dword_sig, dword_sign by lia. cbv zeta.
  cbn [Z.eqb negb]. rewrite (shl64_small 0 48) by lia. rewrite !Z.lor_0_l.
  rewrite mk128_val by lia. unfold f128_pack. lia.
Qed.

Lemma pow2_split : forall a b, 0 <= a -> 0 <= b -> 2^(a + b) = 2^a * 2^b.
Proof. intros. apply Z.pow_add_r; lia. Qed.

Lemma f128_of_d_subnormal : forall sd Td L, 0 <= sd <= 1 -> 0 <= L <= 51 -> 2^L <= Td < 2^(L+1) ->
  f128_of_d (sd * 2^63 + Td) = f128_pack sd (15309 + L) (Td * 2^(112 - L) - 2^112).
Proof.
  intros sd Td L Hsd HL HTd.
  assert (T52 : Td < 2^52). { eapply Z.lt_le_trans; [apply (proj2 HTd)|]. apply Z.pow_le_mono_r; lia. }
  assert (Tpos : 0 < Td). { pose proof (pow2_ge1 L ltac:(lia)). lia. }
  unfold f128_of_d.
  replace (sd * 2^63 + Td) with (sd * 2^63 + 0 * 2^52 + Td) by lia.
  rewrite dword_lo64 by lia. rewrite dword_exp, dword_sig, dword_sign by lia. cbv zeta.
  change (negb (0 =? 0)) with false. cbv iota.
  replace (Td =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  rewrite (clz64_mirror_val Td L) by lia.
  change 0x3c0c with 15372. rewrite (sub64_small 15372) by lia.
  replace (15372 - (63 - L)) with (15309 + L) by lia.
  rewrite (shl64_small (15309 + L) 48) by lia.
  rewrite implicit_hi_eq.
  destruct (Z.le_gt_cases L 48) as [LA|LB].
  -
    rewrite (sub64_small (63 - L) 15) by lia.
    rewrite is_neg64_val by lia.
    replace (2 ^ 63 <=? 63 - L - 15) with false by (symmetry; apply Z.leb_gt; lia). cbn [negb].
    rewrite land63. rewrite (Z.mod_small (63 - L - 15) 64) by lia.
    replace (63 - L - 15) with (48 - L) by lia.
    assert (P1 : 2^(48 - L) * 2^(L + 1) = 2^49) by (rewrite <- pow2_split by lia; f_equal; lia).
    assert (P0 : 2^(48 - L) * 2^L = 2^48) by (rewrite <- pow2_split by lia; f_equal; lia).
    assert (Ppos : 0 < 2^(48 - L)) by (apply Z.pow_pos_nonneg; lia).
    assert (HB : 2^48 <= Td * 2^(48 - L) < 2^49) by nia.
    rewrite (shl64_small Td (48 - L)) by lia.
    rewrite smask64_val by lia.
    replace (2 ^ 63 <=? 48 - L) with false by (symmetry; apply Z.leb_gt; lia). rewrite Z.land_0_l.
    rewrite lxor_bit_set; [|lia|lia|].
    2:{ replace (Td * 2 ^ (48 - L) / 2 ^ 48) with 1; [reflexivity|]. apply Z.div_unique with (r := Td * 2^(48-L) - 2^48); lia. }
    rewrite (lor_high_low (15309 + L) (Td * 2 ^ (48 - L) - 2 ^ 48) 48) by lia.
    rewrite lor_low_high by lia.
    rewrite mk128_val by lia. unfold f128_pack.
    assert (P2 : 2^(112 - L) = 2^(48 - L) * 2^64) by (rewrite <- pow2_split by lia; f_equal; lia).
    rewrite P2. nia.
  -
    rewrite (sub64_neg (63 - L) 15) by lia.
    rewrite is_neg64_val by lia.
    replace (2 ^ 63 <=? 63 - L - 15 + 2 ^ 64) with true by (symmetry; apply Z.leb_le; lia). cbn [negb].
    rewrite (sub64_small 14) by lia. rewrite sext32_small by lia. rewrite land63, (Z.mod_small (14 - (63 - L))) by lia.
    rewrite smask64_val by lia.
    replace (2 ^ 63 <=? 63 - L - 15 + 2 ^ 64) with true by (symmetry; apply Z.leb_le; lia).
    rewrite (add64_small (63 - L) 49) by lia. rewrite land63, (Z.mod_small (63 - L + 49)) by lia.
    rewrite ones64_eq, Z.land_comm, land_ones_mod by lia.
    rewrite !shiftr_div by lia. rewrite shl64_val by lia. rewrite Z.mod_mod by lia.
    replace (14 - (63 - L)) with (L - 49) by lia. replace (63 - L + 49) with (112 - L) by lia.
    assert (HL3 : L = 49 \/ L = 50 \/ L = 51) by lia.
    destruct HL3 as [-> | [-> | ->]].
    + change (2^(49-49)) with 1. change (2^(112-49)) with (2^63). change (2^(49+1)) with (2^50) in HTd. change (2^49) with 562949953421312 in *.
      rewrite Z.div_1_r. change (2^1) with 2.
      rewrite lxor_bit_set by dlia.
      rewrite (lor_high_low (15309 + 49) _ 48) by dlia. rewrite lor_low_high by dlia.
      rewrite mk128_val by dlia. unfold f128_pack. dlia.
    + change (2^(50-49)) with 2. change (2^(112-50)) with (2^62). change (2^(50+1)) with (2^51) in HTd. change (2^50) with 1125899906842624 in *.
      change (2^1) with 2.
      rewrite lxor_bit_set by dlia.
      rewrite (lor_high_low (15309 + 50) _ 48) by dlia. rewrite lor_low_high by dlia.
      rewrite mk128_val by dlia. unfold f128_pack. dlia.
    + change (2^(51-49)) with 4. change (2^(112-51)) with (2^61). change (2^(51+1)) with (2^52) in HTd. change (2^51) with 2251799813685248 in *.
      change (2^1) with 2.
      rewrite lxor_bit_set by dlia.
      rewrite (lor_high_low (15309 + 51) _ 48) by dlia. rewrite lor_low_high by dlia.
      rewrite mk128_val by dlia. unfold f128_pack. dlia.
Qed.


Lemma lor_eq0_iff : forall a b, 0 <= a -> 0 <= b -> Z.lor a b = 0 <-> a = 0 /\ b = 0.
Proof.
  intros a b Ha Hb. split.
  - intros H. apply Z.lor_eq_0_iff in H. exact H.
  - intros [-> ->]. reflexivity.
Qed.

Lemma lor_eqb0 : forall a b, 0 <= a -> 0 <= b -> (Z.lor a b =? 0) = ((a =? 0) && (b =? 0)).
Proof.
  intros a b Ha Hb. destruct (Z.eqb_spec (Z.lor a b) 0) as [E|NE].
  - apply (lor_eq0_iff a b Ha Hb) in E. destruct E as [-> ->]. reflexivity.
  - symmetry. apply Bool.andb_false_iff.
    destruct (Z.eqb_spec a 0) as [->|]; [|left; reflexivity]. right. apply Z.eqb_neq. intros ->. apply NE. reflexivity.
Qed.

Lemma lt_s64_val : forall a b, 0 <= a < 2^64 -> 0 <= b < 2^64 ->
  lt_s64 a b = ((if 2^63 <=? a then a - 2^64 else a) <? (if 2^63 <=? b then b - 2^64 else b)).
Proof.
  intros a b Ha Hb. unfold lt_s64. rewrite sign64_eq.
  assert (X : forall x, 0 <= x < 2^64 -> Z.lxor x (2^63) = if 2^63 <=? x then x - 2^63 else x + 2^63).
  { intros x Hx. destruct (Z.leb_spec (2^63) x).
    - apply lxor_bit_set; [lia|lia|]. replace (x / 2^63) with 1; [reflexivity|]. apply Z.div_unique with (r := x - 2^63); lia.
    - apply lxor_bit_clear; [lia|lia|]. rewrite Z.div_small by lia. reflexivity. }
  rewrite !X by lia.
  destruct (Z.leb_spec (2^63) a); destruct (Z.leb_spec (2^63) b);
    apply Bool.eq_true_iff_eq; rewrite !Z.ltb_lt; lia.
Qed.

Lemma f128_le_zero_zero : forall s, 0 <= s <= 1 -> f128_le (f128_pack s 0 0) 0 = 0.
Proof.
  intros s Hs. unfold f128_le.
  rewrite f128_pack_hi, f128_pack_lo by (constructor; lia).
  change (lo64 0) with 0. change (hi64 0) with 0.
  change (0 / 2^64) with 0. change (0 mod 2^64) with 0.
  rewrite (hiword_abs s 0 0) by lia. change (0 * 2^48 + 0) with 0.
  rewrite inf_hi_eq. cbn -[Z.add Z.mul Z.pow]. reflexivity.
Qed.

Lemma f128_le_pos_zero : forall E T, packed 0 E T -> E <= 32766 -> (E <> 0 \/ T <> 0) ->
  f128_le (f128_pack 0 E T) 0 = 1.
Proof.
  intros E T PK HE NZ. destruct PK as [_ HE' HT].
  pose proof (T_split T HT) as (Hth & Htl & ET).
  unfold f128_le.
  rewrite f128_pack_hi, f128_pack_lo by (constructor; lia).
  change (lo64 0) with 0. change (hi64 0) with 0.
  rewrite (hiword_abs 0 E (T / 2^64)) by lia.
  change (Z.land 0 ABS_HI) with 0.
  change (if 0 =? INF_HI then negb (0 =? 0) else INF_HI <? 0) with false.
  rewrite inf_hi_eq.
  replace (E * 2 ^ 48 + T / 2 ^ 64 =? 32767 * 2 ^ 48) with false by (symmetry; apply Z.eqb_neq; lia).
  replace (32767 * 2 ^ 48 <? E * 2 ^ 48 + T / 2 ^ 64) with false by (symmetry; apply Z.ltb_ge; lia).
  cbv iota.
  rewrite !Z.lor_0_l. rewrite lor_eqb0 by lia.
  replace ((T mod 2 ^ 64 =? 0) && (E * 2 ^ 48 + T / 2 ^ 64 =? 0)) with false.
  2:{ symmetry. apply Bool.andb_false_iff. destruct (Z.eq_dec (T mod 2^64) 0); [right| left]; apply Z.eqb_neq; lia. }
  rewrite Z.land_0_l. change (negb (is_neg64 0)) with true.
  rewrite !Z.lxor_0_r.
  destruct (Z.eqb_spec (0 * 2 ^ 63 + E * 2 ^ 48 + T / 2 ^ 64) 0) as [E0|E0].
  - replace (T mod 2^64 <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
    unfold nez64. rewrite b2z_val, lor_eqb0 by lia.
    replace (T mod 2^64 =? 0) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
  - rewrite lt_s64_val by lia.
    replace (2 ^ 63 <=? 0 * 2 ^ 63 + E * 2 ^ 48 + T / 2 ^ 64) with false by (symmetry; apply Z.leb_gt; lia).
    change (2^63 <=? 0) with false.
    cbv iota.
    replace (0 * 2 ^ 63 + E * 2 ^ 48 + T / 2 ^ 64 <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
    unfold nez64. rewrite b2z_val, lor_eqb0 by lia.
    replace (0 * 2 ^ 63 + E * 2 ^ 48 + T / 2 ^ 64 =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    rewrite Bool.andb_false_r. reflexivity.
Qed.

Lemma f128_le_neg_zero : forall E T, packed 1 E T -> E <= 32766 -> (E <> 0 \/ T <> 0) ->
  f128_le (f128_pack 1 E T) 0 = -1.
Proof.
  intros E T PK HE NZ. destruct PK as [_ HE' HT].
  pose proof (T_split T HT) as (Hth & Htl & ET).
  unfold f128_le.
  rewrite f128_pack_hi, f128_pack_lo by (constructor; lia).
  change (lo64 0) with 0. change (hi64 0) with 0.
  rewrite (hiword_abs 1 E (T / 2^64)) by lia.
  change (Z.land 0 ABS_HI) with 0.
  change (if 0 =? INF_HI then negb (0 =? 0) else INF_HI <? 0) with false.
  rewrite inf_hi_eq.
  replace (E * 2 ^ 48 + T / 2 ^ 64 =? 32767 * 2 ^ 48) with false by (symmetry; apply Z.eqb_neq; lia).
  replace (32767 * 2 ^ 48 <? E * 2 ^ 48 + T / 2 ^ 64) with false by (symmetry; apply Z.ltb_ge; lia).
  cbv iota.
  rewrite !Z.lor_0_l. rewrite lor_eqb0 by lia.
  replace ((T mod 2 ^ 64 =? 0) && (E * 2 ^ 48 + T / 2 ^ 64 =? 0)) with false.
  2:{ symmetry. apply Bool.andb_false_iff. destruct (Z.eq_dec (T mod 2^64) 0); [right| left]; apply Z.eqb_neq; lia. }
  rewrite Z.land_0_l. change (negb (is_neg64 0)) with true.
  replace (1 * 2 ^ 63 + E * 2 ^ 48 + T / 2 ^ 64 =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  cbv iota.
  rewrite lt_s64_val by lia.
  replace (2 ^ 63 <=? 1 * 2 ^ 63 + E * 2 ^ 48 + T / 2 ^ 64) with true by (symmetry; apply Z.leb_le; lia).
  change (2^63 <=? 0) with false. cbv iota.
  replace (1 * 2 ^ 63 + E * 2 ^ 48 + T / 2 ^ 64 - 2^64 <? 0) with true by (symmetry; apply Z.ltb_lt; lia).
  reflexivity.
Qed.


Lemma hiword_frac16 : forall s E th, 0 <= s <= 1 -> 0 <= E <= 32767 -> 0 <= th < 2^48 ->
  Z.shiftr (shl64 (s * 2^63 + E * 2^48 + th) 16) 16 = th.
Proof.
  intros. rewrite shl64_val, shiftr_div by lia.
  replace ((s * 2 ^ 63 + E * 2 ^ 48 + th) * 2 ^ 16) with (th * 2^16 + (s * 2^15 + E) * 2^64) by lia.
  rewrite Z_mod_plus_full, Z.mod_small by lia. symmetry. apply Z.div_unique with (r := 0); lia.
Qed.

Lemma f128_to_u32_small : forall s E T, packed s E T -> E < 16383 -> f128_to_u32 (f128_pack s E T) = 0.
Proof.
  intros s E T PK HE. destruct PK as [Hs HE' HT]. pose proof (T_split T HT) as (Hth & Htl & ET).
  unfold f128_to_u32, fixunstfsi_a0, fixunstfsi_a2.
  rewrite f128_pack_hi, f128_pack_lo by (constructor; lia).
  rewrite hiword_exp by lia.
  replace (E <? 0x3fff) with true by (symmetry; apply Z.ltb_lt; lia).
  destruct (is_neg64 _); reflexivity.
Qed.

Lemma f128_to_u32_val : forall E T, packed 0 E T -> 16383 <= E <= 16414 ->
  f128_to_u32 (f128_pack 0 E T) = (2^112 + T) / 2^(16495 - E).
Proof.
  ltac2:(KReplay.run1z (kr_t_SoftFloatProps ()) [] "#&yjp%1p%2p%3p%4p%5p%6p%7p'2g0000S10Q10g000NS11g001mS12f1f0O3g002KS1!s-$fS14g003BS15g003`S16Q!s%Fg004ES17O1O1S18!s,%9O1S1:O1!s$1S1;O1S1<f2O2Q14f2Q!t9$4jS1=!s|1=!s%=!t7&>O1S1?O1S1@O1S1AO1S1BO1S1C!sF%D!tC,E!s,%FO2S1GO2S1HQ11Q12f3f2g005OS1I!vA%5iS1Jg007FS1KQ12f4f3O3O1g008fS1Lg009CS1Mg009`S1NQ15!tb/O!s6'!s%+8!tT,PO1S1QO2S1Rf3O2Q1NQ1Og00:=S1S!s_$!uw2!s/%CO!vc4Tf4O2!s$$3f1Q13Q14Q12Q1!vt%!s1$5!tb%2S1UO2S1V!sL+f7O2S1WQ14f7!tC'!w[$XO1S1YO!sj$3Q1Wg00:ZS1Zf7Q1RO2S1[O2g00;6f8f0!sK&!tH+Lf8!uF%!sy$!wM$\O2S1]O2S1^O2Q1ZQ1^!sI-!vB/6!v^&!uS%_O1S1`O1S1aO2S1b!t`+!t;&g00<TS1cf8Q!t,%d!t,&d!s6$O2Q!x;$f8Q!wm$=4S1e!tJ$]O2Q1dO2O3!sy3Q1Lf9!st&f!st&fQ!tI5Q1c!sN+g!sN&g!tD19Q1MQ1e!sf$!t?$g!t?%!sE%Q1JQ!yn%;f:O3O1Q1L!sW$Rf:!y$'Q1SQ1Tf;!xP+0!tv0;!tN&h!tN&h!tv:<!sN&i!sN&i!tv1<!tv'L!sP&!s'&i!t}'!st1=!st&j!st&j!st1=!st,=!st/jO2O3!uq3?f>!uq1>!uq2?!uq8cf?!tS&k!tS&k!tS1@!tS,@!tS/c!s5&O2O3g00=QS1l!t_$M!sW'2!zW-:O1S1mO2S1nO2S1oQ1efB!w&+LfA!sr&S1p!sk$!#3?%=oS1qg00>MS1rg00?eS1s!sA%@ES1tf0O1!t7$!s;&A_S1ug00B<S1vg00B\S1wf0!}o,!}R'_!{|%xO2S1yQ1<O2!sm/D3S1zg00DQS1{!|g4!#6R1!s%~!s%@X!#4p2!s$WS1|!s=9}!s51~g00DnS20Q1y!vb'!v/J=Q!t29!t/021!y`$1!#7W36Q!tY22!wm&Q1zQ1tg00FES23g00G\S24Q1rQ23Q1TQ1yO2O1S25O1S26Q1\O2O1O1Q!y-$I4S27Q1vQ!y4+@O1S28O2Q28O2g00IQS29O2S2:Q1qQ26Q1m!zj$!s]$g00JnS2;!}1&CfB!}1%qQ25!sO'1wQ1wQ2:!z:/qg00LDS2<Q26O1!sP&O2n010!s#$20101!s4<0!s43O1g00M[S2=!|S$!~V&B!~V2C!t3%S2>O3i201zpB0120Q!}e&c!}2&!},+Q1qQ1r!w''t!~/'!}i$C!}i-B!#3>$2?O2S2@!}>-Q1u!vy%Q2@!ut/xO2S2A!|{$S2B!sU-zQ1{Q1~Q20Q2AQ!xy'S2CQ!x[1Q23Q!xQ/2A!sN%DO1S2E!xQ+S2FQ1vQ!xO'Q2@Q!xH+Q!xC%G!wr$E!wH&S2H!sT%f!us$2D!s>$S2I!x5,G!x50Q2<Q2E!x0+S2J!x3_Q!x-$2>O3!w`-s!v2$nQ1pO2S2K!s7$!wd3f0!vc,!vo/!vW/2FQ!uT'Q1c!w{&Q!uQ$!u+ki211b!u1$1g00O0S2LQ1sQ2Kg00OLS2M!u,$!#9k$I!uP%f1f0O2S2NQ2MO3Q1Zf1f!vg$OpB1000Q1Zf0f1!#9{%!sX$2f1O2S2P!sX$!sL%S2QQ2O!sI,3!sj%R!sI-g00Ol!t<%f0n20!u;'12!s-%0i221y!u3$2i231x!s1$3S2S!u'&2QpB1122!s+$3S2Tf0Q1nQ2@g00PLS2U!|w$!yE$VQ1Z!wK$OO2S2W!#<P&mO2!s?'nO2!te%!u6'X!sK'!sY$Yg00Q4S2Zg00QPS2[!t&%f1!y0$!t{$42Ha!tq$4S2\Q2YQ2Z!si'!t'/!sF$]Q!tl&aO2S2^Q!ta,!s7$_!td'b!td3`!t#&!tO&a!tO,!tI'a!tI1b!tI3b!tI'\O2S2c!tI-!s7$d!tI']!tI3e!tI1\!tI5f!tI1]!tI3g!tI'QO2S2h!tI-Q!wO,R!tF3i!tF1Q!tF5j!tF1R!tF3kp-0!s%%!{U'!#P-%R4S2lg00RTS2mg00S@S2ng00SlS2o!sI%TUS2p!s1%U>!s-&_S2q!#K4&2rg00V=S2!#@-%VfS2tQ!s%'g00WES2u!#5R$vO1S2wO1S2xO2S2yO3S2zQ!t8$Q!sf$Q2wO2S2{Q!tL'WdS2|!s1%XMS2}!u0$!#A&4!s%~!s%~!s%~!s%8DO1!s$~!s$4S2~!sKE!s$AS30!sKEO2S31!yV'vO2S32O3!yl1tQ!zA$2Q!yc$Q!y^+!tp$2!sL'uO2O3S33O3S34O3O3O3g00Y6S35O2g00YbS36Q2mO1!s?$ZBS37!s5$g00ZbS38Q10Q!s+$g00[@S39Q10f4O2f2g00[^S3:Q10O1O4S3;f1Q!sF%3O2O4S3<g00\<S3=!sI$g00\ZS3>g00]>S3?!s;']iS3@g00^HS3AQ3Ag00^hS3Bg00_HS3CQ!sQ&Q3@Q!sG$Q!sB%lS3D!tf%`WS3E!uu$!#T3%2S3Fg00a:S3Gg00aaS3H!sQ%bDS3I!uJ$!sW%=!sW+Jg00bgS3K!sO%cJS3L!sI$OO2S3Mg00cmS3NQ1BO1O3S3OO3!sk'>O2S3PO3O4g00dKS3QO7S3Rg00dkS3SQ3AO1Q3>!u?:eMS3T!sB7Q!ur9Q!um$Q!tl&2O2S3Ug00f1S3VQ3PO4Q!tN%Wg00fXS3X!sk7f6O6O7Q!tkAQ!tf;!sy97O6S3Y!u+B!vP%7O2S3ZQ3V!u='FO2S3[!u2+\!tjs8O6S3]!tjBFg00g<S3^Q!xt$Q3MQ3NQ1P!x_%_!tl+`!tl/!sx@H!s+-!z5%U!t&1:!t&%aO3!sG'Z!sG1`!sG%bO3O3Q3JO3S3cQ3^Q3a!t]&O8!s$%g00gc!tZ,BO2S3dg00hEf0!}c$i7S3eQ1sg00iQS3f!#Ct&g00j1f0f2O2Q3fO!s[$j]!ys%f1O3O4S3gi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128i294__x2!s4$9i2:4__x!#HL$:i2;4__x4!s4$;i2<4__p!s^%<i2=4__p!s^%=i2>4__p!s^%>!#>=7!#Y:%2!#Xa$f1!#MI$3hf3!#5]$i!#Z$'f4O2S3jf5O2Q13f7Q1G!s0%9Q1Zf5!#ac$3!#ZB&!#NQ,4!#NQ%f5O2S3l!#E;3!s+2128!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>f0!te&KO!#d'$<fL!tJ&cfK!u=&m!#Jk$3mfKQ1L!s=+nfLf:f;fIfCO;i2?7__arith!wP$?i2@6__sat0!s6$@i2A!s6%1!s6$Ai2B!s6%2!s6$Bi2C!s6%3!s6$Ci2D!s6%4!s6$Di2E!s6%5!s6$Ei2F!s6%6!s6$Fi2G!s6%7!s6$GO3i2H1H!s3$HO4!#J\%2MQ2KO3g00k<S3o!s9&!#N3B!#RG'!wW/D!#S&,C!#]m&3p!#Rh23q!#\e0!#Re/3q!#Re'!#RbA3qO2O1S3rO1S3s!#X5-!#R_+3p!#R_23tQ1qQ3s!#W|/Q1c!u#&S3u!sF$r!#Ws03t!u;,S3v!#Rg%3s!#WqgQ!#Wl0CO!#Wl0D!#Wl%3w!#S,%1!#Wg$fC!|u+!#W_0uf0!w#=f0!v~Jf0!v}%xO1S3y!v}0!vb&y!vb1!vX&x!vX-!vH,y!vHX!v:'!uq+0Q!#Sh$1ufC!#YE$3zQ!#Sm5u!#RW$!#Sj%4!#Sj%3{!~k%Q14!#Sj0u!#Sj$!#Sg-3|Q3{!sF,3f2!sF0g00kX!#Sd>!#S_$!#SZ$!tm&3|!#SW-f0fDQ1<Q2^Q2`Q2aQ2bQ2cQ2eQ2fQ2gQ2hQ2iQ2jQ2k!#6Y%!#DL%Q!#DE%!#Cg%!zP$}Q!#C`%!#=9R!#@eE<O2Q3VQ3Z!#<c'~!#=q:3O6S40O7S41!#=++~O8Q3dQ3g!#:O$!#:C$!#::$!#:2$!#9X$!#96&!#8d$<f0O2S4!#XI$4!s:'1!#Q1/!#7u$<f!x>$KQ1FO2fKfHO!#6,$?!#6c$!#6Y$!#6O$!#6E$!#6;$!#61$!sR&!#5d/3zO3Q!#5_L!|i-E!|iKE!|i$44O1S45!#4h8!#6V-E!#6V,D!#nb&!#5-146Q1qQ45!#5-3!sW%!sC$4!#5'046!#`i345!}^<S47!}aG!#4u'D!#4u1E!#4u%48!#4u0Q1cQ1MfD!vZ$!#ef>!w/&!#4F%49Q22Q!tb3!tT'!t3+!#37$!t3,1SQ1]!#k1&!#}]$4:O2S4;O2S4!#u:%4=Q4<g00l8S4>Q!s<$!}]J!}`;!}V[40Q3\O7S4?!#HRZ!~?@U!~714@!~7;4O6O7S4A!tT,!t=]!#HQ$Zg00l[S4B!s4$O!#3s%4:O2O3O3S4C!tc&!syA4CQ3^Q3O!#HO&7O8!#3tIB012=!#F5,3f1Q14f!#Ln%4DO2S4E!#Ez+1O2S4Ff3O2S4G!#y;,Mf2Q!yR%HO2Q1ZQ4H!}W&!#ET9!#EB%!#4c'YO!#E<&K!#4m$fCO5!#4oN!#4i%0Q4<Q4=!#4i%0Q1MfE!th&I!|_9!|P%!#4T=F!|w%JO1S4K!#4TDF!#4T,E!|W&L!#4W-S4M!#4Z%NQ1qQ4K!#4Z3E!#4Z+J!#4Z1N!#4Z4K!#4Z=O!~v9!#4L'E!#4L1F!#4L&P!#?P2{Q1~Q4IO2S4QQ3f!vL$!#?Q,2NQ3f!#?K$!y<&R!#?K+!#?k$!sO&P!sO$!#?E%4SQ4R!s@'R!s@-g00m>!#k}@I1m!tq$Ii2J1n!s1$J!te&4S!yu$I!s+$Jf0Q1~Q1MfF!xx&T!#?T^!#4rC!#>3-!#?>E~!#?>$!~H+!#>eO!#>Q%!uT$1!uT$!#>Y<M!#>Y$MfJ!#>Y_3fQ4Q!#>Y'3f!#>Y7Q1zf0!#>>CGO2S4UO1S4VO1S4W!#wg+4X!|n<G!|n-F!|n&Y!#>G5Z!|N$W!#qQ$4[!|n/F!|n,V!#wh&4\!|q'Z!|q5W!|q&S4]O!#I0A!|q4F!|q2!uk$^!tB%_!#>B14L!#4R9!v,&f0!uS&`Q!uH'!u-,`!u--!tv4!#@%,!tD+!#~@'b!tDAQ4Y!#E]$a!tD6a!tD?1!tD8!}3F!},5!#fS$!}2,!|h@I!|n-!#Qf'4bQ3bO3S4cQ3GQ3b!#<H'!||9!v/'e!si'!z6$S4dQ1!sl$ef0!|TMQ4eQ4eg00m^!w2+O1g00nX!u;%!#Ci2!|:4H!#9|$fO1S4g!|7-h!|7'LfG!{t&i!tx&j!{H$g!zx&kO2S4l!{k,!sT'm!sL$f!#9^1j!vW/n!{n'g!#9a,S4o!#9d2pO1S4q!{f&!y_/!ts'4iQ4dO2S4rQ!t^%sQ!sl5tO1S4u!sl$g00oHQ4qQ4ug00oiS4v!v?$!#54$3g010VS4w!s:%!vt'!s-'O4S4xg011=S4y!s]/Q!s=$23S4z!s`1g012j!sb+{O3Q1rQ4pQ4tg013YS4|!sV'0!wq?I!wq%}O1S4~!wq+f0!wB,!#AS$S5!|~$4}!wB1!x;%!sI'!z5%!wT-5!#4D'~!#>78001!#zW$Q4lQ4sg0146Q4jQ4rg014YS5!#T7&!v-&!vO+Q4xQ27g015TQ4ig0164S54!x/$iO2Q1bQ4dg016`S55!vT17KS56!sj&dQ1bf0O6O;Q4kQ4kQ!si&kO2O!#lQ$2=Q2=!s=&2=O2O6!#6++G!#6+1HO2S57!z-$58Q58!s]&58O2O9i2K5lemm!$%G$Kf!#5#'MQ4dQ4YO!#MZ9!zN$f!tb%!z?1!#5},58!#5}14^!st9!xr1f0!}N$59!#DX/!t`&iO2S5:Q1qQ59!#C|0!}=%!se%!x}-!}1+59!#Cl;!u#_!t=%!tw-!tl%!s?'!tp4f0!#3T$5;!tn2!sX%!trU1c!tu$!$Cm'AO1S5<O2S5=O2S5>!u8Af0!u33!tg$!vq/57!u$&?O2S5@!u'/!uZ-!t~ES5A!vu,!s2+1S!u5$\O2S5B!tz>!v;'!tr%!tY$CQ27Q!t_1Q57!#6_-5D!vcH!$87&5BO2S5E!#Bn?5CQ!s|D1!#Ii%5EQ2MQ2SQ!$4a&1S!vl$!uc$FQ2VQ2XQ2\Q2]!#Gu~!#Ui;@Q40O7S5G!#H<H!#Sh$!#Sn%!#>X$TO2Q3ZO3S5H!s9'!uR$IO3S5J!#u%1!#`JT2f0O2S5Kf1O2S5LQ1ZQ1S!#5,%1O!$4x%5M!$6v2!#I&/QQ1YO2fQfI!#I&N!s+$F!s+$GO!#`i55E!#`iB!yF'!#4i'5!u;$N!sJ$S!#;'%S5!$:W%5P!}'+50Q!s4$1wQ!#:G'5O!|vD!#8N'H!#8N'5O!{k%QO!#^f3!zD+R!}%4vQ5N!#^Y$!{<&!se'0g018:!sa%!#CX'5F!zy~!zy<3~!#]d$5S!zy'g018^S5T!#]iq5J!#]i&5U!sVA!{U%5I!#\/'!|k$!{\S42Q4DO2g019BS5!$]r+Q5MO2S5WQ1ZQ5M!#7Y$2f!#Qa;3!|9$\!|<,O!|<+XO2Q14Q5XQ1!yd$fOfL!|$O!#KBG!xZB!vf@HQ3G!$&=/5IQ4bO3Q5JO3!#K8A!vs%!{9-S!#t-%S5Y!|,$e!zz-O2Q1SQ5Y!v7&ZO2O3!vg%f0fOO1!v2MO6!t>&5FQ5R!#^x+SQ5!$B^%5[!|v6!~v%1LfI!#F$%!sP$]!}3/!~4+I!#C\1JO2S5!#Rb$5!#QD3LQ5N!~b'[O2S5`!#CN3!#VZ$!~>$!#Pe,U!sY%!#Pn~!#Pn%UQ3^Q3M!#PPB2W!#P2NS5a!#]-~Q!#j[,5U!~9IS5b!#\W&EQ5W!}e5S5c!$+W%<fPO2S5dfPfM!}HOS5eO4!$G|%5`!#3C$\!#g}&LQ5]!yO,5!#BH&fO2S5gO2S5hO2S5iQ1ZQ5hQ!#Da$jg01:7Q5]Q5!$I@&!sW%k!$I@,!#3`&KO2S5l!s}&!$M~,!zj+!sL$LO2S5n!sL&oO2S5p!$Iu15q!$Iu0!s`'MO2S5r!s`&s!$J235t!$J20!{[%sO2S5u!$J=15v!y3~BQ!#A}J!#n{-4c!#Au%w!#A\V5L!#mS'Q4df1O!#8^;ZQ1LfR!#3l%x!#Rn$5xfF!#AIZQ5kQ5qQ5tQ!vsI!vpY!#3HF!#sy'5y!}R,y!veCS5!#W^$Z!#E:%!s0&!#~T1S5{f0!{03SO2S5|!zN&}O2S5~f9O2!vfYS60O4g01:X!||&5=Q60g01;D!#O5&6Q1?O1S61O1S62Q5f!wB05a!w]_!#5_f!#kgE62!#kg$!#B''!#kgPEQ14Q6!#A9$!#I\9Q1<fSO2fSfP!#I\[5!sn$!x[$62O2S63Q5gO2!#5W&mO2S64!#5W+5o!#5B'!#3p/000S65!#4z8N!#Bd&66!#4w367!#4w566O2S68!#4w169!xK1!to%<O2S6:!to-<!to,=!to3;!to05<!t]5<!t]0!sh0!sF$=!tF&!xK$!tC+!s4$!tC%63!tC1!t@062!t@3!t=0!sb0!sC$!$%_>!#Ge&!s%-2lQ2mQ2n!$R}&!$Rm030!$Rm-tQ2xO1S6>O2S6?!$SY+!$ZP'{Q!$S,&Q35O2!|>'O3!|@,!$Rq$;f!s1+9Q10f5O2f3!#AO&O4O4!#5H`!$Iy,61!tN%VQ3!|c'!$'^C!t&@P!#HD23ZQ3OO3S6@Q!$SN+!%+>&O2S6A!#H\,!$,$z6A!t1+Y!t6]!$OIC!vf$[!#Nx+!$Pto9O6!wBE^Q!$PY'!$PVJ5w!s]$!ws%J!$P/0AO1O3S6B!wi+!$Ow&!#6xG9!s+$:!s+$;i2L4__x5!s4$L!#7@%B012=!s+$!$N2:0Q14Q63!$@j'0f4Q1MQ3hf5!%%p$!#[$&6O2f7O!$M}&4f5Q1FO2!s7%;Q1[!#3V%MQ4d!$NW$ef6Q5=O!$/?4!s+5!#8s&!$N#4L!#93$!s+$!$N,2WO!$/o&X!tK&cfW!#Ar$6!$Hj$Q6CfWfX!#>Y2X!#8,%O2Q1L!sY+Df=fFfGfUfOO=!#::Xi2M!$MV$8!s6$Mi2N!s6%9!s6$Ni2O7!$N~$!#MC$Oi2P!s7&!#Q|$P!s+$HO5O4Q13Q5iQ5jO2!$;=,r!#Px%!#QF$J!u1&!$-Z+5!#}y$6FO1S6G!wF$Q!#P_&f0!#Q]+KO2S6H!s['nO2S6IO2S6J!#QY+!sY$J!#T<%6!$0w&c!tC+K!%-L$1;kS6!#}c+O1g01<f!s61=!#xI$O3S6M!u7,3nO2Q5pO2S6NQ6J!tk+!tA&3n!tA%3mO2S6OO2S6PQ6IO2Q!#uq&!#r5'i2Q1a!s1$QS6QQ!#u}+!sF&g01>IQ10g01?6!s?$!#sm'!{q/f1f!s0,!%=o$1?^!$v~%6R!uA$@?S6S!s9%i2R2y'n011220003001012R!s'$!sm-6S!$JY%2qQ6RO1!sW9i2S2x!ss%3!sB,S!s'$!wX$!$J8%S6TQ1eQ1Sg01@`S6U!w,-A=S6VO9O2S6WQ4xO4S6XQ4yQ6QQ6XQ!#xQ+!v4&Q4xQ4{O4S6YO3Q1LQ6HQ6PQ!#v322Q6WQ!#yp36WO4Q1Mg01Af!vp2!tp'Q!tk,Q6Vg01BQO:Q1R!#u/%1RO2fKQ6Of0O;Q6IQ6I!s@&6IO2O:O!#5A$Kf9Q64Q65Q67Q!#B016:Q6;Q6<Q6=!#]yv!#<U$5IQ5JO3Q3GQ5H!#]nRMQ1\Q5ZO2Q5Y!#]L,V!#]LN!s+$!#3h%!s+$M!s+$N!t21mO2Q5l!%:J+!s<%oO2S6ZQ5nO3Q!}\0Q!}@/1LfL!~4&[O2S6\Q5uO2S6]!}J36[!~e+!sW'!#]r$6_!#3R&rO2S6`O2!yg$!s<'!t\&sO2S6aO2S6bO2Q!#}4?1L!~E5!#G;&c!~@5!sa-O4S6d!{]$cQ6dQ!{C&O4Q6_!yv'_O2Q6`Q6b!{S6!tR/N!tR4!#:j%S6e!tR42!tR2f!tR$eQ6f!}142!}1'O3Q1NO4!vW$!{{%OO2Q5rQ6aQ!$#`/Q!$#[&6aQ5r!$#[$O;!|1+!#b0'eQ1]!#6R%g!se+Q!x7%6_f0!#dj$0120!#d&&L!sA$P!xF%5p!#8~,Q6]f0!sU,eQ10!sG&!sD$5pQ5pO3g01C8!xX$]Q6\Q6^!#LV&!x[$!%#:,66O!#\c05XO2S6i!#La2j!#NR8P!#=K%S6k!#Ls4l!#NR6kO2S6m!#L~2n!#3HR!#wuu!#3|@Z!$Kh1S6o!#Y%+!sz96o!#o+W5KQ1Zf0!xj$O2Q!#o-$4FQ1Z!$kE%!#nzD]Q6C!#Bf$6C!#nh%Q6CfG!#U5Z!#57/6hQ6jQ6lQ!w|?!#8:,!x0/1!w|9!#O\,2O2f!#j,'!#OZ-!#8bD3_!s/&6@Q3J!#Q$$!#NU1OQ5w!$rT%!#9'G!s+$9!u,&!#7j+!#6x%!wk&!#ar$!#73%1]!#7e$!~4$!sA%3!wk-9f0Q6CQ6D!#^3Z!wQ/!#pH'6\!#8#&]!%M0-!#9=&M!#8d%pO2S6q!#953p!#95'!sO%!uD%!sp/6iQ6i!#3\$\S6r!#C;$D:S6sg01DYS6tg01E8S6u!#?V&g01EWS6vQ1!%6}$O2S6wQ6sfOQ!s;&\O2S6xO2S6yO2S6z!s>%g01F6S6{Q6{!#3f-O2S6|O2Q6s!s%$t!sk'QO2!s4$uQ6yQ6xO2g01FUfO!s2$!{]%!t1$}Q6|O2S6~Q6~Q!$;M&!#:C&!#:R/f0!t&&!tR+Q!tR+O1i2T1f!y'$T!tW$zO1S70!s1$}O1S71Q!v<$!t',70!s%$1Q4|Q6Q!sA06Qf0!u3$!v6$P!u%'1!t,-sQ3eQ6QQ6sO2O6Q!$=V,!sj'sQ6zQ6}f1O6O6!sI/71Q6|Q6|!#8q%6|!$:]$i2U2H!#7H$U!s+$Hf0!#A,%!s0-!#9t%6g!vo$G7!#:%$Q5p!#9=&oO2S7!#]P,5s!#9='!#_W/000S73!#^m0X!#8x37!#]V1i!#8m175!#E7S!#v^Ag01GX!#YNUOQ3GQ3U!#8T&6!$HKB]Q1!#NN$H<!uH%!#w7N!~U;Q72Q73Q74Q!v7V5zQ!#k_6W!{K+f=!#4Ig5O6!#>1&Z!y\$HY!#Fz$!u4`!#{}cV!$,;+!#{}<d!wl~!wlJbQ!#zx,WO2fWfT!#=TfO4O6!xN&H!#Dc'6F!#W&+JO!#D8'lO2O2!$&n'6NQ!#;J+cQ1rQ6]O1Q5=O2!#Eg+g01J:!sQ$!yu%5Q19O1S76O2S77!#@\%ZQ6NQ!s4$14Q77Q6N!#@w'ZQ6]!sA0]!ts+!#Y_'6qQ68O2S78!tM&Q78!%`b$ZQ78!sd&!$'Q&!#;J'N!#B-&6iO2S79!uC/f0!#}R$7:!sY0O!sY+mO2S7;!u['S7<Q4>Q79Q5!#l6&5XO2S7=!#G~,kO!#}c9QO2S7>!#;F$7?O2S7@!#6/2A!#H;8RO2S7B!s`&C!#6D4D!#H>57CO2S7E!#6O2F!u-&7>O2S7G!u-,7B!u-25|O!#ac1S7H!tn4TfTO2S7I!tc5J!tc7IO2S7K!tc3L!|5I!u/%!yh$M!u/-!#L7+77!u#3N!u#07!#sF47O!tu0!sh0!sF$P!#}#e!#K@^6B!#}A&7!s'$R!#KC'7R!#}FC7!%Tz$!#Jy+!#g$$!#Jv-!{f%T!#Ju0S7Uf!|T1]!{y'!{;2^!#AZ+2S7VfC!#9:f!s+$O!s+$Pi2V!#ej%!t#%Vi2W!s7&!#5l$W!$X<$79O1S7Wg01J_S7XQ79Q7=Q7AQ7DQ7FQ7GQ7HQ7JQ!z'J7MQ7NQ7OQ!xo1!#Q4\!#PrE!#nI-9O1O3S7Y!xk+Z!#pmB!$/o-!z/<7Z!$vaM!#QO%Zf0!#6Z%3Q4F!%|X$!#nE&!#zV$f!|G%O!#mq2!$/s17V!#7\%Vf?fCO!%:d$!y?l!s+$V!s+$WO2O6!#Fc+!#9I%78!#8n+M!z}$]!{d&[Q79O2S7\Q7<!yLw!yIC!#R@EZ!#R#%!$On$6B!$Bz$6B!#RK0!$||'6BO3Q3Z!$C@TMf!#]M$SQ5=!$`J,7!vI'!~N$MQ7[!#]S&!#dq$Q7!#drg!s+$!x>6!#R6+79Q!tR$7\!${p,Q7;!s<$S7_!uA,!#=j1P!#4o&7@O2S7`O!$CC1cQ7;!#qW3!sM-4>!sG%!$'F&k!$'F-7?!#9z+E!{m1!#Lq0}!$'F?5~!#9t0!#;9&B!t:/5|!t:,K!t:>!#7F$UO2S7a!tD@!#=1%a!}w0!sK$!{X^7SQ!#9:3^!#9:9_!#9:,fD!#97r!y^/O3!xW$_!xW$g01LB!yQ$!{C$3O6!{@%Q7;O2f0O!|1%UQ7Wg01Lg!#9HV!v<0!#cVr!#3<>7Y!%2807b!$&|Y40Q7!$-&/!sM97b!sM$!#9QR4Q77!$>G$3f2Q7T!#9Q'77!#9Q+!$$D7!$:#22Q7V!#9Q~!#9Q9n21110000102!s/$!s'$i2X1o!sU$XQ6Jf0O6i2Y2EQ!s9$YQ1qQ6G!$s,%1NHQ6GO1O6i2Z1R!sH$Zi2[2P!tD%[!$[`$Q5[!sT$Og!s3%Q5e!zo%c!$RJ&!zo+HQ5?g01QHQ57O1!#a`'!$fX12M!$e'De!$ev&F!t,01tQ5BO1g01ReS7cQ5B!$A'I!$A-g!sH:!%:8C!$\7H!%9@e4EQ!%8p/!#5<&2O2S7d!#O'%e!#7j$7e!#5i%!{D;!s+$!%8{%N!%8{-NO2fNfKfFO5S7!%[Q$!{UHS7gO2O6Q23!$ln&g01THS7h!s6%Q7g!yo$5>Q4>Q4^Q5=!#qXU!xX~!xXE!#[QF!#~x&S7i!y,BH!#NC/!y,l7dO2S7j!xs$d!#59A!xs/P!xs%!$WU$fHO5S7k!xlM!s+$!$HH&3O6Q24Q4^!~&$Uj!s0$O6Q1r!s0$Q7XQ4^!xk0!#:mH!xk~!xkE!x>I!#Mn'!x>f!x3+!#Lq@!x3%Q!wt\2O6Q4UQ7hQ1TfG!#6p~!#6pj!wQI!#6pn!wQ+!#6SFQ!#65N!|;%7Q4YQ4dO2g01WK!$5x'4YQ1!$d0G!#i<f!$x>%aO2!#iDC_!%7OO!u6~!u6/4!%9u&S7l!#pS<U!u1t1!$+b~!$+b8b!$+b+7m!#`E+m!#`EDnQ!#`E0!&Mh+!$+='b!#Nm18S7of0Q6pfA!#MXNO6!#m,+Q29g01XnO6Q4Mg01ZSQ12fFQ4L!y3i!#=E[!#vv'Q7l!%@F>V!$ntO7p!yO~!yO]!~A+Y!~A+O7S7q!yW,q!yWEr!yW-4f!ss&!yW+4f1!s8&!yW1sf0fMfE!yVO!vaH7nQ!z[%[f@!z[S!#L,83f!%Mz$!%U>:4P!#L,&~Q4T!#L,0cQ4!$xH$!s;-20!%b_%g01\7!s2&O6Q1ufDQ1<!sR1Ag01]WQ12fCQ2?Q!y^J7rQ!w#$JfB!w#|5\!#}[P!w#%{!&Bu$!#OK21pO1Q7cQ1p!%5IR!wk$!s%'!$aJ2!$a4'tQ6>O1S7t!#b@$u!sG&6?!$at/31Q2y!$aT'32Q33!$aK$!$aM&!t-3p!s+$rQ7u!&6e17tO2!t%4{O3!$bE:!$bG-<!~ODR!#YWY3W!~qBP!#A\1!#lvCS!tX[!#7/EF!#?['`!#[[D!swGc!sw+!sS@c!#DY5!$_=VQ!zX/!&,Z$3jQ1Zf4!#bz'H!#oD+!x}$k!#]''12Q3l!#Tg$3l!#E:8!#EF6!$^E/f0Q6KfJQ6EfKf9f:fHfBO8!}hM!s+$!#J2-!&YA'BfAO3S7vO1g01_8!s9&g01`[!s2&!#4XRI!#?1P!t&1!sv-!t6/!#Be~!#Be9!$f`+S7w!#<4+w!yTCQ!#Bb1R!#Bb3R!#<12f0fH!#;%RS7xO4O6g01b:Q!x,&cP!wy+!sC$!#;K&J!sG$!$1&+A!#jk/TfB!#jc$O3ei2\2ET!u?$\i2]3Htl!s3$]!$^'$!#c>,12!#</%!sF$Hi2^3Hth!s3$^!sS?2!sS$_2H!t4%_i2`3HE'!s3$`i2a2_H!s2$af!&x%%i2b4pk_si2c4pk_Ei2d4pk_Tn30!%i\%1013112b12c12di2e2HE!sj$ei2f2PK!s2$fi2g1!tB%gi2h1!sH%ho").
Qed.


Lemma lxor_31 : forall c, 0 <= c <= 31 -> Z.lxor c 31 = 31 - c.
Proof.
  intros c Hc. rewrite <- (Z2Nat.id c) by lia.
  assert (L : (Z.to_nat c < 32)%nat) by lia. revert L. generalize (Z.to_nat c) as n. intros n L.
  do 32 (destruct n as [|n]; [reflexivity|]). lia.
Qed.

Lemma sext32_u_nonzero : forall u, 0 < u < 2^32 -> (sext32 u =? 0) = false.
Proof.
  intros u Hu. apply Z.eqb_neq. destruct (Z.lt_ge_cases u (2^31)).
  - rewrite sext32_small; lia. - rewrite sext32_big; lia.
Qed.

Lemma sext32_hw : forall u, 0 <= u < 2^32 -> exists h, 0 <= h /\ sext32 u = h * 2^32 + u.
Proof.
  intros u Hu. destruct (Z.lt_ge_cases u (2^31)).
  - exists 0. rewrite sext32_small; lia.
  - exists (2^32 - 1). rewrite sext32_big; lia.
Qed.

Lemma f128_of_u32_zero : f128_of_u32 0 = f128_pack 0 0 0.
Proof. reflexivity. Qed.

Lemma f128_of_u32_val : forall u L, 0 <= L <= 31 -> 2^L <= u < 2^(L+1) ->
  f128_of_u32 u = f128_pack 0 (16383 + L) (u * 2^(112 - L) - 2^112).
Proof.
  intros u L HL Hu.
  assert (U32 : u < 2^32). { eapply Z.lt_le_trans; [apply (proj2 Hu)|]. apply Z.pow_le_mono_r; lia. }
  assert (Upos : 0 < u). { pose proof (pow2_ge1 L ltac:(lia)). lia. }
  unfold f128_of_u32.
  rewrite sext32_u_nonzero by lia.
  rewrite (clz32_mirror_val u L) by lia.
  rewrite (zext32_sext32 u) by lia.
  rewrite lxor_31 by lia. replace (31 - (31 - L)) with L by lia.
  rewrite (sub64_small 112 L) by lia. rewrite (sext32_small (112 - L)) by lia.
  rewrite zext32_val, (Z.mod_small (112 - L)) by lia.
  rewrite (sub64_small (112 - L) 64) by lia.
  rewrite is_neg64_val by lia.
  replace (2 ^ 63 <=? 112 - L - 64) with false by (symmetry; apply Z.leb_gt; lia). cbn [negb].
  rewrite land63. replace ((112 - L) mod 64) with (48 - L) by (apply Z.mod_unique with (q := 1); lia).
  assert (P1 : 2^(48 - L) * 2^(L + 1) = 2^49) by (rewrite <- pow2_split by lia; f_equal; lia).
  assert (P0 : 2^(48 - L) * 2^L = 2^48) by (rewrite <- pow2_split by lia; f_equal; lia).
  assert (Ppos : 0 < 2^(48 - L)) by (apply Z.pow_pos_nonneg; lia).
  assert (HB : 2^48 <= u * 2^(48 - L) < 2^49) by nia.
  rewrite (shl64_small u (48 - L)) by lia.
  rewrite smask64_val by lia.
  replace (2 ^ 63 <=? 112 - L - 64) with false by (symmetry; apply Z.leb_gt; lia). rewrite Z.land_0_l.
  rewrite implicit_hi_eq. rewrite lxor_bit_set; [|lia|lia|].
  2:{ replace (u * 2 ^ (48 - L) / 2 ^ 48) with 1; [reflexivity|]. apply Z.div_unique with (r := u * 2^(48-L) - 2^48); lia. }
  rewrite (sub64_small 16414) by lia. rewrite sext32_small by lia.
  replace (16414 - (31 - L)) with (16383 + L) by lia.
  rewrite (shl64_small (16383 + L) 48) by lia.
  rewrite add64_small by lia.
  rewrite mk128_val by lia. unfold f128_pack.
  assert (P2 : 2^(112 - L) = 2^(48 - L) * 2^64) by (rewrite <- pow2_split by lia; f_equal; lia).
  rewrite P2. nia.
Qed.

Lemma lxor_eqb0 : forall a b, (Z.lxor a b =? 0) = (a =? b).
Proof.
  intros a b. destruct (Z.eqb_spec a b) as [->|NE].
  - rewrite Z.lxor_nilpotent. reflexivity.
  - apply Z.eqb_neq. intros H. apply Z.lxor_eq in H. exact (NE H).
Qed.
