(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/simdjson/fuzz_dump/proofs/lib/Spec/SoftFloatProps.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)
From Stdlib Require Import ZArith Bool Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzFP.Spec Require Import SoftFloat.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_SoftFloatProps () := KReplay.lz_vm "#$ITI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!sD@2!sD=8positive03!sKG1!sKG2!u=<3pow!uZ>t!s_=add!sC<;lt_le_transC!v{75proj!td==pow_le_mono_r!sM<>pow_pos_nonneg!x584True!x6>:pow!sf&K!sf19Datatypes4list01I4!sj&9micromega:ZM!s1';!t#%Proof!yi4!sr30K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_soundK!z=72eq01!va=bool00K!sFA1I!t$;0!ttA=!tt0C!yk<4find!zP@2!z2F8!sJF5!sJF3!xuE2!xuI3!vw<6option!so8!t:23C:9OSSVerify6!~=$s4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only4GzFP4Spec>SoftFloatProps8pow2_ge1!#4-A!tz7!#4-:!v?E5Psatz06!sOK2!tl<3nat!sEC1!u2N1!zH@!y4F5!sIE7!#=4=N!yuK1!#;c<mul!#;>76eq_indC!xX<negb!s}=eq!sC=6shiftr!zlt9!zl+5shl64!t/~4lo!t-~at5mk128!v}=lo!v]~t5add!uU~at6INF_HI!xp~5sub!u9~at<clz64_mirro!#C~<4lx!wp~at8is_neg64!tP>and!x9~6sext32!t0~;IMPLICIT!yH~!yH$ra6!#<1~Props9f128_pack!~;=sub!#7978!#79$_r!#7W;sym!#C$A2!sb83no!#MV<7eqb_neq!#AGE7!#D-75False!#HN7!#;31!{,=;le_gt_cases!#E;8or!#MR=3le!#:-=leb_g!uw=6modulo!wZ<!#PK$5!#=='!#=5%6IntDef!#Qp&!sE=add!sE?!x};7f_equal!zq~!zq$:pow2_split!#ARM3!#C5J5!sOK7!sOK4!z#>3Pol!#X@A3!{OF1!#6P~ONES!#:Zu!#482mk128_v!yW~!yW&<lor_low_high!t;~!t;,high_low!t;~!t;&xor_bit_se!#3F<:div_unique!yqF6!#4s<div!sC<8land_0_!x<~!x<%;smask64!yP~!yP+;shl64_small!up<9mod!sI&!t]~rops6land!#>b~!#>b$<!#C[&!w%~!w%-ub!w%D6leb_le!#>a<div_mo!#e=<=mod_pos_boun!sMBneg!sM25!|7$8PreOmega1Z;div_0_r_ext!sL>mod!sL4!u181!#f9=7mod!uR$!#76~ops9!{R%!xa~!xa':!#T-$_div!t9~!t9$=land_ones!y5@9!sM$comm!w+~!w+%ones64_eq!|g~!|g%add!|g+!#38~ops<!#NC$!t;~!t;-9!#38$neg!#IGD!#:k=opp!tx~!tx$>implicit_hi!x`~!x`'@!#Ui-!~#~!~#,dword_sign!xc~!xc%!t9+!t8~!t8/exp!v]~!v]/!#`Y~oat!#UH$of_dI!uF~rops6packed00!uD~;!uD$to_u!#[:u!uF27T!#Q+$!#3J<ltb!ub~6z!#]q~loat5not!z;~at3M3!$$J<6ltb_ge!#V[+7Classes9MorphismsMtrans_co_eq_inv_impl_m!sE&!s`5?Relation!s6&=eq_Tran!$'d$!#BB<land_wd!tY?@reflexive_proper!sS?:respectf!#oD-!sM5I!sz,!t+0xy!s\?J!sR,eq_dom!sc,!v0E<eq_R!sU+!#AG;!#C%%!v1AN!so+_partial_app!we,!xg=o!t%C?eq!w,&!v-;!uO38symmetry!uzIS!sT%ic!tt<:mod!#S='!#^>53and!#u0=7div_pos!sG<Bdiv_lt_upper!#K8%!w3?!{q%sym_co!{rW?Equivalence_PER!sXE>eq_e!s[,!$%M';setoid_ring>Algebra_syntax8equality!sS86Ncring;eq_not!t9%!#bX4PosDef3Pos!$5Q?7pos_sub!te9!t8%_initial4Zops!ta?>!sT$plus_comp!szG2Zr!#de>div!sE?mul!sE>!#fq&!ys@!#Z,>;lt_ge!#h~$!uC+!sK&4Zdiv?Z_mod!uh%fu!#I+~!#I+$:!#JA%b!#CH~!#CH$!#\y$m!#>_~!#>_$:!#=7$!#H9~!#H9&=hiword_frac16!#G&~rops9!#PJ$!#Ja~!#Ja&!uN&!#H=~!#H=%<!#uQ'_loK!#G2~!#G2,!#ko~4hi!#km~!#km$!vT-hi".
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
  ltac2:(KReplay.run1z (kr_t_SoftFloatProps ()) [] "#1|`p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap'2p'3g0000S10Q!s%$g000NS11g000iS12g001ES13f2O2S14Q12f!s:$cS15g002AS16O1O2O2Q11Q12Q13f1O2S17Q12f1Q!sL%fS18Q18g003KS19Q19Q18Q!s`$1S1:O1S1;O1S1<O1S1=O1S1>O2S1?!s|'g0040S1@Q15!sb$!s_&Af2O2f3O!sF$MS1Bf3Q1@Q1Ag004iS1Cf2!sX$!tp&O2!sP$5Ff4!sM%Q1Cf3!sH,S1DO2S1E!sC'!t:%!ty%:!t@%FO1S1GO1S1HO2S1Ig005k!um$@Q1Af3O2f4O2Q1Bf4Q1EO2f0O3g006F!sw$DQ1Hg006mS1J!s7%O2S1KQ1BQ13Q1AO2S1L!vc%Q1Cf4!u3/!sK'!u-'5!u-/MO2O2pB1000!s+%S1N!sn'!s|$Og007US1Pg0081S1Q!sl&6!sl/Rf1O3pB0000i202HapB0120S1SQ1OQ1P!sx'!tQ%R!tB0!sN$TQ!uN$f5O2S1UQ!uB'f6O2S1V!u8/f7!u$5W!t4'QQ1Af8!t[,!tU'X!tU5f8!tT5Yg008US1Zg0095S1[O1g009aS1\Q!s3&:AS1]Q10!s3%_S1^!s3';=S1_g00;aS1`!s;'<LS1ag00<kS1bQ1bg00=KS1cg00=kS1d!|F%>VS1e!|T$3O2S1fg00?9S1gQ!s<&!wO$hO4g00?`S1iO7S1jg00@@Q!t9&Q1cO2S1kg00@bf0!|x$ATS1lg00AnS1mg00BNS1n!{-$BnS1oQ!s;$CHf0f!y;$nO3dg00D4!tW%f1O3O4S1pi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3Q1Lf0i247__arith!s<$4S1qi256__sat0!s9$5i26!s6%1!s6$6i27!s6%2!s6$7i28!s6%3!s6$8Q1KQ1NQ1SQ1TQ1UQ1WQ1XQ1Yp-!#4/$Z!wi$Q!wq,DSS1rQ10!#3\$sQ!wq,E1S1t!vY,aQ!wb$Q!w]$EUS1u!sB:F9S1v!sB7f3O6S1wQ1_!sD7Q!xV'F]S1x!t{$!{>$yg00G@S1z!xV'>O2S1{O4Q!xQ%|O7S1}g00GgS1~Q1bO1!t0CHIS2!v,%y!s{'!}\+21O3S22Q!t>,HO2!t;&O8Q1kQ1!xA%!wW%!wM%3i294__x1!|Y$9i2:4__p!s4%:!wA'1f1Q12f!u8&23O2S24!|{$Cf1!tP/5!tB$!}'-9!s+$:f0!~N&8O2S26f8f6O!xe%4!yC%!y9%!y/%!x}%O5O5!#6+%I!{;$Hlf4!#3L$!t3$S27!#3M'!s7$!#3K&I!#3D128!#3D-Q1H!#3E329!#3E0!sh+S2:!#3A%2;!tI'RO2!tF-Cf7!uv/<!#7448!sF/=!#522!ti1Cf9!sT/>!tx3!#6k52!wX$?!#5@0!#6k%8!ty-f9O2S2@!#6h/:!t\?f;!tLEf;O2S2A!tK1!}f9Q!}W,Q!}R9Q!}M9!{x@Q1f!{U$y!|b'2BQ1wO7S2CQ!|`'2B!{c=!{[%!{S%S2D!{V+!vR&0O2S2Ef!wS$FQ17!{?5S2G!{B$f;!|&$f;f9!{?'i2;7__sat5!s7%;i2<!s7&!{[%<i2=!s7&!{f%=i2>!s7&!{q%>i2?!s7&!{|%?i2@!s7&8!s7$@O2!tz$!yK%!w\&4O2O2Q27Q28Q29Q!zz+!z]%!zz'2=!zk+!yV0!zT6:!zT/H!zTG!}W$I!zT89!zT/:O2S2J!tU'A!zM><!zMF<O2S2K!zM4!xE'!#FD%JUS2LQ1[g00K5S2Mg00KaS2N!sD%LJS2O!s1%M3S2PQ!s%$g00MRS2QO1O1S2RO1S2SO2S2TQ!s^$Q!sY$Q2RO2S2U!s4'QO2S2VO3O3g00N1S2WO2!{~'O3!#:h,N]S2X!sY$!s+$!#:t$3O2S2Yf3Q!#?v%O4f1!sA&2O2S2ZO4S2[!|cD!s=:j!|-+!sH;!},F!#;2$8!y1+\!}=+]Q!#:oF!sn$g!sn'9!#I7,2^O2S2_!#:\'O8!t~D!#3DU2_!#3D/Q!#>;95O6S2`O7!tQZ2]!t#;6O6S2a!t#/!vKF!#5B+bO8!v8%!#53>i2A4__x2!s4$Ai2B4__x!sB%B!#5O$i2C4__p!sH%C!|>2!}a$4!}W%f4!}V31Q12f3f1!#LK&!#67&!zz$cf6!#3h&f3!s`1!#6G3A!s+$B!#6S$!s+$C!#6V$<Q1>!#MM$=!#<B+<!#4>-dO2S2eO2Q2Kf<f=f2f9f:O!#5u$!#6g$;!#6m$!#6b$!#6W$!#6L$!#6A$i2D1H!s1$D!t|&5!#6=715!{R$!s%/!zk&fO1S2gO1S2hO1S2iO1S2jO2S2k!#6m,!s7$l!#>]/!s:%m!#@?2n!#6~/2j!#@?4o!#5S/!sh0!sF$p!#8@&>O2S2q!tT-H!#@04;!vl/rO2S2s!t`3t!t`1d!t`5u!t`1e!t`3v!#8L%;O2S2w!#8O+<O2S2x!#?}/=O2S2y!tQ3z!#8\/!#AQ3S2{!#8_5!uu$|!tZ3}!{A'!#@11!#7&%Zf1!#6r+S2~!#6a+!#3R?0!s++g00O;S3!#Hv%g00O^S31!s4$hg00PAS32Q2iO1O3S33O3S34Q!sT&fQ!sO'Q32Q1G!sJ%5O3O3!#5},!wr%36O3g00P_S37!tM&34Q36O3!#4~'!#A+CA!v%'o!s+$CQ1Cg00QFS38f0!yo$S39Q38Q!#G>%S3:O2f1O2Q1CQ39f1O2O3!}~/f0f?f@O2!}5OE!#@a%9!s7$Ei2F!s7%6!#PX$F!tl/Q38f7!tg&;Q!t\$6!t\&;f6O2S3<!v4$QcS3=!s\08!s\&>!s\%7O2S3?!ur-m!x$%R?S3@g00R]S3Ag00S:S3Bg00SZS3Cg00U;S3Df!xr$!|D'!~x'F!~l$3EO2S3FQ13O2O1!s~%Q3@Q3AQ3F!#3K52iO1S3GO1!s$%S3HO1S3IO2O1g00V[S3Jg00X<S3KQ3KQ!tS$XYS3L!su'9!s%?2gO1S3MO1S3N!t1,O!s1'O1S3P!u8&!sY%;O1S3QO1S3RO1S3SO2Q3B!s%$CQ!uo-!sM$TO2Q3TO2S3UQ15Q2^O1S3VO2S3WO2!sW$B!sZ'2jO2!#5F$3X!sB&!sZ$3NO1S3YO2S3ZO2Q3J!uZ$Kg00Z:S3[Q!sp%!sY$ZO2n010!s#$2010!vz+A!sr$3!se-Q3CQ13Q!u4$13O2S3\!sk&U!sL1g00[\S3]!uw-!w[$!v@1^g00]=S3_Q3UO1S3`O2!t&$g00^eS3a!xS+g00_CS3bQ3]Q3`!v2$!wF$cO2S3dO1O1!up%g00`gS3eQ3d!v3$!w',U!ym-3eg00aES3fQ!tp+2fO1S3!s{$hQ3`!yy$!sh%!v:1g00bgS3i!t&%X!st'dNS3jQ3d!tW'Q3eQ3L!tz&18Q!xh%kO1S3l!ww&!s$%!t+1!t:4eoS3mf9!||$!{H%!vh'!vt/!vz&g!vz,!s$/S3n!}L%og00gYS3p!}m%!#:G$3p!{S0!sk'S3qO1S3r!#am$O!#eE%Q3rO2S3sO2O3S3tO3i2G1zpB012Gg00h6S3u!wx$!~_3!}_'BQ3Cf!#YS,Q!~4%v!~48vQ!}e%!z=03L!s?$P!yA&!|S+f0Q!|F-wQ!|>%x!{z&Bf0!|9/y!s=&wQ!|1%z!z|0[Q!s^%!sL$z!|+>w!|+0\!sX&w!ss0C!zr$^Q3_Q3wO1S3{!u0+!{F,Q!{A&{Q!{9%|!{9+w!y`$|!{42w!{40Q!{/%3hQ3{!zw<Q!zr'y!sZ&jQ3|!t30L!tN$!z]MQ3tO!#;:$GQ!xe%13!xe8f!#ew%3}!xP1f0!xO9f0!xN6!#9g+9Q2mO2!#9d$8O2S3~!xh-40!xh%4!v9$!#6$$~!xi-4!uz$CQ40!xi%4!#550[Q!s_$!sL$43!xi=40!xi242O2S44Q40!xl;40O1S45!xl=45!xl%46!xl'40Q3eQ46!xl140!xl:45!xlD!uu%!xl$46!t3/3L!tN$!xl^f7!~R913!~;&S47!s?3!xm%S48!~A313!xq,S49!}w%!xG%:!u=+!~R$!x3$;!x33!sK+4;!x3;}Q3JQ44f!ww;f0!w#%!}a:!sF$!ww&<!ww&f!wv%<!wv0f!wu;!t1'!wy7000!wy7<!t5-3L!tS+!}j_3>!w}3!wm+!w]/!wJ%8!wJ&=O2!vV%Cf8!wI&>!wI3!sJ'4>!ta2!y5+Af8!~w%4?!|W+f0!~4%!wY98!wYB8!wY+@!wY'8!wY$@!wY18!wY=8!wYE!uq%!wX%@!t4-!wX%8!wX@0!wX>g00hTS4AQ1mQ3Af7!v;&Bg00i0S4CQ1!#du'o!sJ&1!w%%CO3g00iPS4D!x9%f2f1O3O1S4E!#VR%!s@+1f0O3O!sj-!#K>$4CO3!#Oz%4FQ4E!sF,3f2!sF0g00ii!tH%f0n20!uE'1!vB$000i2H1y!uI$Hi2I1x!s1$I!u4&4FpB112H!s+$If0!xr$!#Ul/2qQ2tQ2uQ2vQ2wQ2zQ2{Q!#Pk%!#isS2b!#[K&g00jJS4G!#_|UyQ37Q1f!#^t&6!#[bB!s[$B!#i`&4H!w@'Q1!#c:$jnS4I!#ZP4f0f?f9!#OJN!#j2%DO4!wu&4CQ4BO3Q3=!s4&1m!~:/f0!#@;,8f:!#Ny$4JO2f9!}&;9!}&B9!}&+K!}&'9!}&$K!}&1!#q9-4L!},39!#5`FJ!}-,K!t8-!}-%9!}-CQ3mf:Q1CQ3nf8O2S4MQ!#G1$9!#G1+3r!$$n$O2Q!#Fd%4NO3i2J1b!xI$J!#64&pQ2jf7O2S4O!#6>+!v^4!#30$!vY8f0!vT&P!vT1P!vT-!vE1f0!v@PP!v@0f0!v;3Q4N!#8Y2pQ3^Q4OO2S4Q!uL8f0!#=$%R!xz7!v2$!vx$S!uR&T!uR1T!uR<Q4S!uSPT!xm14S!uT?!#3ce!#]8D!#~Y$3nO2S4UQ1yO3S4VQ37g00kKS4W!sJ-^O2Q!s7/2jO2S4X!s[&YO3S4Z!#\YG!wj,!{<%!z+$!x3$!wR%0O2S4[!#\9+f0f>O1!#3eL!xo'oQ4Q!#3[%0Q4M!y16!y#>9O2S4\!y#&]!y#':!y#$]!#3%0:!#FW:\!y3<S4^!y6$S4_O2Q38f;!#5&%`!yC,]!tA-3LQ4\!yC1S4aO2Q3mf;!ve&!u$$b!~{&:!~{09O!~{1c!|Q38!v>$!sX%!|8$dO2!vN5f0Q!t~$!tt$!tM$!sp44d!w,638Q4bQ!sz$3aQ4^!~q$!sm9g00knf8!#YF&lSS4eQ12!s8&S4fQ1BQ3S!#5E$Q!sB%9!#Zx%!s?$9O2!tM6!v@%:O2S4g!tW+!xf8!sJ$h!xf&i!xf';!xf$i!xf1;!xf;h!~s=4d!sg%8f<!x`$!x],i!t8-3LQ4h!~z43mf<Q4g!xP&;!xP0:!xP0O3!#p=$:!#7l%!#5~'!uY$;O2S4j!uY&k!wv9!vO%<O2S4l!u'$S4m!vR2f0!v<'=Q3e!#WP%S4n!v>+=!#F,:!tT$!t&$oO2S4p!vK+S4q!vN<>!|0&r!vQ'!#Jc$!tL%!vP$o!vP/S4s!vS'>Q4l!vS&=!vS0<!vS0S4!#FQ'S4u!vS$mg00lmS4vQ2mQ4kO2S4w!#@&+!#3M+!v90!tf1p!tf$!w1$x!v@&yO2S4zQ!ub;!uX,Q4xO1Q4sO2S4{O2Q!to+JQ!#H=$4wQ!#H-44v!#Fd$S4|Q4CO3Q1Bf1f!v1$}!#G|%1Bf0!#k}$!sX'2f1O2S4~!#Gw-50Q4}!sI,!$Hi$51!#Gz0mJ!#Gz>!#Gu$!#Gp$S5!#3Y$0Q50!#Gs-S53f0!w#$x!#;:0kQ2nQ2oQ!#tn'1Cf@!#Bm,54O2S55!$6>/A!sF/6!#u44B!sF/7O2S58!#sa159!$-n2C!sZ/:!#sq35;!$-q55:O2S5<!#sr15=!#uN%BO2S5>!#uN+CO2S5?!#uN/DO2S5@!tk3A!#uN/E!t[5B!#uN5EO2S5C!tZ3D!$6Y[!$5e,!#?I?!#>l$4Y!#?$&c!|u$5EQ1gQ33!$?2C!#>l$!s+$!$>z&2FQ1B!#4x+!wX$F!|m%5G!#{@2!$>l-fE!$6P$EfCO3!#?1L!s+$E!s+$F!#K|7w!#K|7!#6H4=O2S5H!#6H$5I!#356>!#35%!uP%!sV$J!uP&!#KY1>!zN/!#Ef05J!#9q,S5M!#6L;?!#6L$5N!#3r'5K!tV/LQ5JQ3lO2S5O!su+PO2S5Q!#6S$?Q5H!#6S%>!#6S/=!#6S05R!#4b'3u!#vR$mjS5SQ4x!#l0/19!#s7$5T!#l8%5UO1S5VO2S5W!#:B5!vc%3Cf>!#VJ$!uP%!uF$!tq$!tF+GS5X!#@'&xQ5X!$'Q6C!vr1YO2S5Z!#3^/?!sF/[!#3^154O!$Ps25\!#3L/56!}`5]!#3=66O2S5^!}a3_!#3=%@O2S5`!#3=+A!tW1fB!tV5a!#37/C!tU5b!#375CO2S5c!tT3dQ!#K5]!#Ji/SO2S5e!#JX$5fQ37Q5E!#JYQ3pQ3Sf0O2S5gQ3pQ4[!#3f%!#JR'C!#JRV!s|$<O2Q4x!#JY'!s;%!}H$hQ!#Ad=>O2S5i!~B&j!z]&?!tr%k!}2-@!}2&l!#@X2?!}1&!~a%!su$m!#@b/5n!#@b&@Q5i!}5&?!}50!s\$o!}80p!#Hr+!$%:$!#;S%Q5hQ1C!#C,-S5qO2S5r!#Is,f!sV'!~k%sO!#QU6!|U%5[O2S5t!|F,54!z^+!{:0!zW$u!|/17!zX5v!zX0!#=?/!sF$w!{|&AO2S5x!{|,B!tD,c!tD3y!{u0D!tC5z!tC1@!tC3{!{k_!#Sz$5fQ22O3Q37!{v'!vy$|!#SCT5gQ1!#z7/O2Q3l!{j-D!{jV5r!sj$Q1l!t4$!v|$}!tB'AQ1AO3S5~Q5~!tV,!|0%@O2S60!xd%3lO3g00nJS61!#8D$nhS62!$da$oGS63g00ofS64Q3SfAO2Q63!#CC-O2S65O2S66Q66Q!s_$!vE$g010ES6!#qk$!#Du%!s2%!s5+f0Q63Q!t#%BO2S68Q63!#D#-O2O1i2K1f!vp$K!t+%O1S69Q69!um'!t&'69O2S6:O6Q!tC'Q69Q65Q3lf0O6O6i2L2H!yU%L!s+$Df0!w<&!s0-Q3!$$H&5h!$#}'!||$6;O2S6<g010bS6=Q5hQ5q!|l05tQ5uQ5vQ5wQ5xQ5yQ5zQ!zGE!$HWVyQ1zQ5e!$DB&6>!$DzLzQ5!#h9&S6?!#C\BS6@!s_$2!#`&&6A!}%&!yb%1O2S6B!#CU0S6Cf0fDf!wX$D!{>N!vkF!#G2~!vA-22!#FtZ!v:$25!#F_<D!$_5$6EfDfB!#FbNO4O6!~%&6<Q5s!#;>'!#8v'!wY%!t+$F!s,%G!#8p04d!#8e'!#8Y$3lO2S6H!#8Y+!s7%I!#7>&!$DA26J!#8\/3l!#7?36K!#7?0s!#7?16L!#:05!u/%!~c$MO2S6N!t_-!sA$CO2S6O!#CU1!sA%D!#43$P!tx3Q!tx1!sR$EO2S6R!u&5!$o666!$o646T!#E_+D!#<|,6UO2S6V!#E_/E!sF/W!#R?4F!sF/XO2S6Y!u83Z!#R?2G!sZ/[!u=5\!u=7[!u=5]!#=#%FO2S6^!#=#+GO2S6_!#F$/HO2S6`!th3!#F'0I!tX5!#F'6I!tW5c!~&C!#=;G1y!#=;$!#5f'!#=0O!#pS&!#<{+I!#<{N!s+$!#Q0%i2M!$FA%!sg%Mi2N!s7&!tP%N!}v'G!t@$Q5}Q!#=87AO2S6dfA!th&Q61!s\$2!x?$3Q68!|:%eO2S6fQ6f!#<g&SO2Q!#<bKCO2fCO2O1!#<M&9!s%$!#<13e!#I7$6O6!#<'L6FO2Q2|O2S6gQ6=Q6Ff>Q6HQ6JQ6KQ!~b26NQ6QQ6SQ6TQ6VQ6ZQ6\Q6]Q6^Q6aQ6bQ6cQ6@Q6Cf0fIf>O2!wdY!wY%!wN&!tZ_2DQ!$f~&I!#WT$IfGO3!tde!#80-gQ4dO3!#5v/?O2S6h!u1<!sQ&SO2S6i!#6?,!s7$j!~4&4dO2S6k!~,1l!#6%0S!~-5m!~-04d!~#3n!tL&6RO2S6o!#7e2FO2S6p!#7e7GO2S6q!#Rn36r!#7e5HO2S6s!tl5t!#5N6sO2S6u!tw3!$W7%Q6[O2S6w!#7Y/H!#6]-x!#7Y4I!sF/y!u%5z!#7V2J!sW/{!u-5|!u-7{O2S6}!u-3~!#7Y%IO2S70!#7Y+J!#VX1K!te471!#7S/L!tU472!#7S5LO2S73!tT274Q1q!{G_i2O!#5f%!|<%Oi2P!s7&!|G%P!}O=iQ6lQ6mQ6nQ6oQ6rQ6tQ6vQ6wQ6zQ6|Q6~Q70Q71Q72Q74!#37'LfA!#37f!t}%!tr%O4!y006hO2O2!u/H!z:&!{p$!z7'6q!x1+!zm0!$qG2!{i%!xn$5!x23!y^675O2S76!x01!tO'x!tO0y!tO,}!tO>1CfK!{7-77!tTG7O2S78!tT7!zy%!{-'K!tR+73!tR=fM!tBEfMO2S79!tA1!$iR0!#H{$!$rk$12MS7:!$r-$g0139S7;!sE$NQ10Q!s2&V!$r:&P!s%7SO1S7<O1S7=O1S7>O1S7?O1S7@O1S7AO1S7BO2S7CO3!s}/g013bS7D!t^$!$ZoB!s%~!s%'5UO!$TK47E!s;5!s$SS7FO1S7GO1S7HO2S7IQ!v&%VO3O3!vy&7@O2S7J!vA'g014KS7K!s1%54S7L!s1&US7M!zB+N!wh'!sj%?O2S7O!x&<7BO1S7PO2S7Q!wR1Q7IQ!s:%!tb$!tf%!sE2JO3Q!t_$Q!tZ$Q7MQ7G!tU%RQ7O!s^+!yd'!ti1=O2S7S!s4'AO2S7TO3S7U!sS7<O2S7V!tA$S7W!sH1TQ!s_%X!$yz&V!td319!$bK2!s%~!s%13H!x}E!s$QS7Y!s/$2!um$!wc,M!wf1!|T~!|TQ!s%>!{h%ZO1S7[O1S7\!ud7]O1S7^O1S7_O1S7`O1S7aO1S7b!sT5!s$WS7c!zr%d!z10!#4|'7PO1S7eO1S7fO1S7gO2S7hQ7V!{z5!w:~!w:l18Q7YO1S7i!v9E!s$iS7j!w#%k!~21eO2S7lQ2U!vg=!ts$2!s<'Q!sR8!w}17>O2S7m!weC7jO1S7n!tf%oQ7U!s|;7S!sq8o!s/'VQ7C!sE5k!y[-Q!t3%p!sJ,!#4K4!s%~!s%T!v4$!s$~!s$$2Q2VO3!vl-C!#4y+!#5'-WO!#}&$2LQ1[!#9?,!va%NQ7W!wA3VQ7O!s:22T!s:6UQ!#<J+!z54\!z5%!#;#6!zP&O!tv1!#6{1CQ7l!t'<F!y#%q!sS-!yx6CQ!yI/!si2[O1S7rO2S7s!sB'm!sV$!sX3s!{A0!uA2[!tW%t!vd0!sJ%tQ7X!sr6!s/%pQ2T!t972VO3S7u!{G97c!xi+!#:V-O!x[3!%8#+!%8%+Q!%7|-2Yf2!%7f%5O2S7vO4f1!%8@/4O2S7wf5!%$L+O4!%8-Z!%7dEh!#mS&7x!%50Ag0163!s?7O5S7y!#kUN!%9%+!%89'7zO2S7!%M+'7|!%8<G!%:u}!%9m'S7}!%7@N!u:+!u7~!u7I!#M,$_Q21!%+z,!%<~S:O2S7~!uJe!yuDQ!yZQ35!tbO!sv?!%1'$36Q7{!#hG$!%13-3RO1O3S80!v`4!t8`~!t86k!t8%1!t8g!%@b$!#j`,!srA!$c>+!z/YyQ1g!wX,S82!suD!%C-U7{!%C-1!taE!zw,!%C=Z7}!%C=:7O6S83!t#/!uJV80!{2$!#Wk$yQ36O3S84!vf+5!sdB4Q1gQ!yH+S86O7S8!{x$!s$5!%8VF!s+$Bi2Q4__x4!s4$Qi2R4__x5!s4$R!s+$:!#Yv5!#ZW,f5O2S88!#[<0!#[`&!$3b'f6!#[_2!#f:'M!sJ+8!#\'42:!s2'!$7v$8f5f7!$?1$3!s:,6f9O2!#|D$!$V{$13!sL$1Bf8Q1IO!%E}%f<!$Vx$Bf9!$A8$Q11Q2xf!%mp'Q4dQ38f;f<O2S8!sR%Q89Q5s!#ep2!s+\!%F|6Q!s+$R!s+$!$#O%M!%G&%!#i5&M!#`K,8:O2S8;Q79fM!#kU/MO2S8!u1$=fNf1f2f4f9f>f?fBfHfIfJfKOA!#d}p!vV0A!#e'&0O2O2S8!%I<$Q8>!v_&!$]_'fB!sP'!$<^$1!$=F<BO2S8?!#oa$8@Q3a!$%@$2S8A!$=?$D!$=?$8B!$GK'6M!$=@$C!$=@/!sF$!$==,8C!ta%mfDQ8?!v`$8fC!vn-r!tJ%DO2S8E!$=@+8F!$&e'!%,p%!$zo$vQ2m!uF$S8Gg016WS8HQ13!$IS1!u`5!uK$!tJ/6!x5$IO2S8J!ua&KO2Q!uW&f0Q!u0&!tW-!$Vg$8GQ4CQ52Q!$TZ&6M!#iO;!$Tf-!#i[4!ye%JO2S8LO2S8M!#rr2KO2S8NO!#rr6!sW$OO2S8!$'\28!$'\08!%Z}3S8R!#g9/8=!#o&18S!$'J+L!{x/TO2S8!%sj+Q8:O!#r`3N!sW/VO2S8W!to3X!#jR2O!sZ/Y!t~5Z!#jU58Y!$%b38[!#jU%NO2S8\!#5v+!$/<1fPO2S8]!te3^!#je/Q!tU5_!#jh5Q!tT5`!$6?~dQ!$'W%!$V5`6B!$Ux?Q!$6?$8afQfO!#}Mf!#4{-i2S!#u#%!%es$Si2T!s7&!%es$TO!$V]58G!$V]ICO2S8!$k%$S8c!~T&D!~T'!|A$!sA$e!$KM,E!#54%fO2S8gQ3eQ!$|[&!#3d5S8hQ3CfD!#5N/C!#5N0!#5K&EQ8!$nE&D!#5K/C!#5t$iO2S8j!#5K'k!#3r%J!%<=53JQ8!$0X$!sM+!$xE,!#4s'l!#5S6c!s^%fO2!%:S$!sh41CQ8@Q8lO2S8m!sh2f0!s`CBQ8!v]$n!s`/!%>2%!sX838Q8n!v-&5VO2S8o!t/&S8p!sk+f0!sc0!$<w06M!s`&q!#:x-8if0!sX+!#yeMsO2S8r!#50+75!#501!#7H$!$=B28!%Z]08N!#3;4u!#4j6NO2S8v!#3?2!$O'%!$$n$8!$O++Q77!t\3TO2S8!%Zh28!$&<08!$ev48!%Zi08;!tQ3|!#6@%!ud$}!#6@+M!#6@1!u7$~!tN29!#z#0O!tM491!#6@5OO2S9!#6C29!{_%!$YWfrO2!$YT$94Q!%Zm'5f!sE&!yZ$95!%ZxI!{F-!}|$0O2S96!$Q5%5V!$Yj/O!$;%Z!s+$!#D37!{I%DQ8q!$:w4!t_%EO2!|'$R!t\&!$:u04Q3rfFO2S97O2S98Q98!$;8,4!$3M%!v2&9!$;/F!sx$G!$;$D97Q99!$;$L8IQ8oO2S9:Q6=!~I%!~+H8rQ8tQ8uQ8wQ8xQ8zQ8{Q8|Q8}Q90Q91Q93!$-t'OfDO!$-tq!trl!{_4!#c=$!{dI!#Zj$95!{8B!};&!x[%;f!%aH$4S9<!v+k!$<Y,8EQ9:O3!%&A+8d!xO$!|^,!#8c$!%OE$F!#<|$9=!s<-nfDO2S9>Q4dO!%/I$8fEQ6P!$if'O2Q!#9;'Q!%P8'F!#9#&5Q3GO1S9?O2S9@O2Q38Q9>!#<g$!sv+!$E~$!s9$!#9;C!#IQ@!vt%AQ1LQ9;!#68%!{8%B!#610C!#7Y/5V!#624D!#7Y0o!#6$2E!tA&!uQ%F!#9++9?!#7['9!$v;29G!tF09?!tF5H!tF09!$a429I!#L4&rO2S9J!#L&,r!tF+3!#;w29K!tF03r!tF5L!tF03!$R;29M!#MT/QO2S9NO2!#MQ2R!#RP$!#MN3S!yB%!tc/!t`1!sL$TO2S9O!$6{E9O!#Iv2!#MQ+S!#LD+O!&4H0T!s@1!#MW0!%c-,O!&4BAV!#MN,9P!t}GP!t}:!#94$U!tx1!s;%V!vh8rfW!vhFrfXO2S9Q!tiGQ!ti9fW!ta-fX!#?n1Y!tQ?fZ!$:iEZ!tE5!s%/!%tw8!s+$7wf2!%t},9Rf1Q2YO4S9S!$SdN!#c/$!s2&4!s;64U!#cJ$9TQ80O3!#@l%!sH&\Q2_O3S9U!sB$O3O3S9V!#iz/5UO1O3S9WO3Q1f!#jB$20!tN31y!#jW0G!#vn$S9X!sG&9T!sG1q!s|%YO3!ta5!s/&_Q9W!sE$!sL%!#B@G!s+$!#db%!s+$!%E]$!s%+!#8{19!#8q/!{n$Z!#Lw$9[!#7|%2f3O2S9\!#8v?0Q!#8c'Z!#8c02Q38f!#6v$!#8k/!#bA8!$s%+pQ3S!ys%f[fZf\O!#?L$!#?Rk!s+$S!s+$Ti2U!#SG%!&:'$Ui2V!s7&!&'4$Vi2W!s7&!%xY$Wi2X!s7%7!#>7$Xi2Y!s7&!w\%Yi2Z!s7&!wg%Zi2[!s7&!#TM$[i2\!s7&!uL%\!#N=$6i2]2P!s[%]!#>?&pQ8FO3eQ3JQ8n!wC$g0189S9]!s6%!#<VS8MQ8QQ8RQ8SQ8UQ8XQ8ZQ8[Q8\Q8^Q8_Q8`!&0?$!#jv2!$+g2V!$$4$9^!$':+2V!s/'T!$&G3E!$-&$U!$$19!#30'!~c/!#qfl!#oB$9U!|Z'!&4R0!#v=V6!#u'O!&D8\36!t1'!#r?0!t6P2B!#s@:8O6S9_O7S9`!#{8N9V!#_&'!#r0R!#4L$!s+$:!s+$Ci2^4__p!sR%^!z<9!#l7'9\!&7A&2f!%Ux%11Q2c!#p`$!s0$9O2S9a!#>u'Q38f4!#GA%b!#5N/5O2S9c!#GA-6!#qu&2!#=<4!s+2!#p9<!&8=%!s+$^!#aO$!#@b,Q8aQ1BQ38fR!#=Y&NO2S9d!#s&$2Q9dfRfQfSf@fFfOfPO!#5L$!#5Xw!#N8G9AQ9CQ9DQ9E!#3EF!#NDD!&M,\!$xm'9e!sVEgQ9W!sV+f!#O8>!&=|%!#_0$9gQ9BO2!#O@&!s+$!w=rO4O6Q3KQ8mQ8BO2g019cS9hfDQ8mQ2j!#Rn~!#RnR4X!#RnB2l!#Rc+i!s/$!#Ui~!#UiR!$j0,Q!};,fQfNO!#kfq!u%H!#=,-!#<yHQ!#<p1!#<\+T!$>50qQ2UO!$Wa+W!$C3'!$AJ+V!sX3!$@h$VO3S9j!s['!$>5=Z!#Hy'k!#=<|!$3`'2\O3S9l!$02G9l!$,U/!#;pD!%,n-!#<:R!&MQ0!#4|[!#Jf-4VQ80O3S9m!#J3%9l!#K`%S9n!uxIn!#u307!#=/W!$/u1!$%u,!%Tn$9oO2S9pQ1BQ9o!$%o&12f1!#<y'14f5O!&MP+!#<_/3O2S9q!#K/%r!#<b%!sV%!#<b$S9s!#Q`$9s!%]2%!#<jK:f0Q8a!#<+&@fFfOO7!~@q!s+$!#7i&6!#7i%!#r]$g01;PS9tQ8?Q8lQ3S!#7j~!#7jR!%#dCQ6j!#7j+u!s/$!vMfS9v!u|k!%5r~!%5r,4!#FU+!#~YFS9w!%5u29Z!#Xd/!&e'&9x!#9y$O!$}'$OfM!#9t~!#9t;!z-H!w08!&PC-!w098!#5if!#5R$84!#5c%!$AVH9yQ1gQ!$FU'O7S9z!#5OH!#5=5!&v{$9{O2S9|Q1BQ9{Q5sO2S9}O2S9~!#5/+3pQ9o!#4z$:0!#4d$:!%X-&S:1!#4[4!#X31O!sO%2fPf>!x|sO6O6Q8Kg01==S:3Q8JQ3SQ!}Fu!y?W!y4:85!#QZ:4O6S:4!#<a,85!#:vM!#:p-1Q9|f2O2Q9p!#9B9:f0!#N\%PQ:!wf$5!#NT$!wn&!#\|qg01>j!$,[$!#Es&Q8l!wl~!wlL!~,,g01?NS:6!sM89zQ:4!#6-I!wV49~Q4eQ:1!&d{/!wV61Q1B!}U$pQ:5!}$&7O2Q12Q:!&7R$!wg|!#6U~!#6U1!#G@?!$&b,!#D_$80Q21O3Q9y!&^\\9{!#B|%!z<,!#XX$9{!#XR&!&^I1!w+$O!#~=q!#{5'!tR&g01@2S:8!$6[&!%J++!|0&!u7+5Sf!%Uu$!u5+!uc%G!%SI&!uK+:8Q!$9p%f0O!$;5$DO5O6Q3eQ13Q8CO2g01@OQ8CO1O6!$Fo&M!sV/Q3jQ6d!tn$A1S:9Q6d!#Y6S!#s=$75O2S::!$CX,L!#qW'!$4N/000S:;!#r~/8!$2>4:<!#{20P!#xJ1:!%rR%!%-r$:!%rS+Q8T!tF,;!tF3?!tF1!#|R4:@!tF1W!tF3A!#t:%MO2S:B!#t=+!$H&+9!%7z2:!#}p/f!#wD3S:!#}o1]!tC3E!#D[[!#OzD!#D}-!#:e86?!~$A5!#]/0!$a&&!$DvK6AQ11Q17f2O2S:F!#?u/3S!s<%G!#?t%G!#q5%!#MT9!$EK%P!#Ej$PfEfN!#p|~O2O6Q3CfBQ6d!||$B]S:H!s5$!$>qNqO2S:I!{%,6s!yc+7!$Y}1S:!%U&08!%>`4:!%U&08!$%m2:L!tF'yO2S:!$P9,6{!tF,!%}W2:N!tF1T!tF5O!tF1y!tF3P!|I&KO2S:Q!|I,!#3/+!%8W/!tD$R!|I0!$AK4:!%Uc0!$?//!sF$T!$7L'NfC!#85r!xSH:IQ:JQ:KQ:LQ:MQ:NQ:OQ:PQ:QQ:RQ:SQ:T!~:Y!$g=,!'5VDQ10Q4H!'561f0fOfI!v4~!v4=!#98-::Q:;Q:<Q:=Q:>Q:?Q:@Q:AQ:BQ:CQ:DQ!#5W+!#Hlm:4Q86O!$q'I!$fJ$!#5:+!#H{Yf2Q9}!#[U%o!$7$2!#DS3!#O#&Q!#M{/P!#M{$!$0p$:UfQf?!#5:~O5O6i2_2HB!s6$_i2`4Ppos!s4$`i2a2P!#Y^$ai2b2P!v'%bQ5K!#?L,5Wg01DIS:VQ4xQ5V!y+05ZQ5\Q5]Q5_Q5`Q5aQ5bQ5d!#;9~!#;9C!#\pF!%|J&S:W!#;fAE!yR$5!#;f]!#;\2pQ2j!#;_$X!&-L$:YO2S:ZQ1BQ:Y!$I$$!#;jAC!#;j$Cf8fA!yVOO3O6Q4yg01DlS:[Q4xO1!#Fm'!&<k9Q4CO1Q!&<LB!&<<'e!#F&%4x!#F&0bQ4kO1g01FSS:\Q4k!y^0!#3X-!%nNr!yjg!y=JW!y=d!xu+!#AaC6EfDf9fB!#3FZS:]!#A9$]Q!&F9&:^g01H@S:_!s9%Q:]O3O6i2c2L!#5g$cf!uv$BQ3Sf:O2!$Zi+4k!$FW$:`Q!&Cp&!xw&:`O2S:aQ!&CkO1CQ4x!sx&b!$m[&:c!zB11!&Ch7:bO1S:d!&Ck$:e!&Ck6:aQ1n!#7~'!te$mQ4|Q1nO3Q12!&CA%:f!w>%Q12!&e5%!sO&~!sO$!#@t&gQ:f!s@&51!s@-g01Il!&dL@d1m!tf$di2e1n!s1$eS:!&/x$0Q:g!xZ$d!s+$eS:i!$m~$:b!|H0!#wh-!#O@457O!$CP,5!$ko26UO2S:j!y~1!#DZ/6W!$C;E6WO2S:k!#CE0!#D_%D!tO-fEO2S:!'<Q/fFO2S:m!tP=fG!$CDEGO2S:n!tN1!#36[1!%3[I33!#v4+5EQ9WO3S:o!#kxP:p!#kx&4Q12Q2mQ1CQ5!#M?3!~V+S:qf0Q6_fGfE!#e{fO!$k%21nQ:a!$k%'1n!}m6!&BK=1CQ5K!}m&r!&BA&!&Aj/!}j-!&A`,:rO1Q5PO2S:s!&?P-!&e<,3hQ4!s~$tQ10!ta93BQ!&CC&!td$!tN&!t=/!t,1!$hY&!szD4n!snH5SQ:t!$UK$:u!syA!&BA3!sx2S:v!tk,!s2+!${D-:bO2S:wQ!${?H!v@0p!&FW&S:xO2S:y!wY2f0!wS$!uY1!#69%w!y9$hQ!#4='r!#4=N:!#4=-6U!#4='!#3C/!#423X!~a@!%}e/!#4#+E!#4#-FO2S:z!t;'n!#3u=!'Y4@!%}7/120Q:pQ!}I$!t5%HO2fHfF!}P|w!}PB!&AY$BQ3B!&H,-!x_'mO2S:{!z6-lO2S:|Q3eQ8hQ!&A@%!&@j'!$t''C!&L#':}!yp0!sa&H!&BG$4!sf$!sh/!{}/}!{}&~!sh95k!sa2S;0!{f'}Q!s2+3pQ8o!$X<,;1!su5f0!t^%1CQ!&Cr%S;2O2S;3!tl93e!#4m$:}O2S;4Q;!t#$5!t#2!}f$!tm/6!uS,;4!$PZ$!s:+:8Q5L!#;b%:x!tE$!}H6jQ8A!wL&!sl$!$aQ%;7!tt7:!&O{+!uu-8!t$;3aQ:8!#x/':{O2S;9!xh1Q!t795SQ!&Q7,:}O!vZ$:!tj&;!t=>Q:8f?Q!tb$!t:3S;<!#j;$!$SF%!tD4!t#2;<!w62!#Q'0!&=TX!#=b>!$s1%yQ5|!$Xi$!$sB/hO2Q4YO3S;=!#oBG!uB-p!&vn&!#:a%!&q;0!&D{V3pf=!sy%:!&Mg-f>!s;%!wf5!$4]'?O2S;!$jY&!wx'@!wx%!#A~$0O2S;?!x&,38fA!&js&!y/%@!zC'C!#R#%?O!%%$$S;@!sM$!$Xp&mfAQ;>!$5j%@!#XS,r!tV%A!sM%!&j{%!xT75Q59Q5;Q5=Q5>Q5AQ5BQ5D!xT_!$xI-4Y!xZ$S;B!xAR!$x7$4[!ul$!x:-E!&J7VoQ;!#sV+;A!x+?@O2S;C!x+2A!x+-Q3pf@!td%2!x10B!x11AQ!xQ$!wo,BQ;!&4}$!%>S+!wo%@!sq&!wl>!#=n%6O2S;D!#K0,!%$9+!&f1/000S;E!#=t0U!#g?3;F!#<c/!#Kg/!sF$!&AK%fCO2S;!&AJ+fDO2S;!&AI'C!tG3!#kE/fF!tF5!#kD0:!'`E2;L!#Js\!#V<?e!'g_0;M!$CSC!#Kj+!$%@9!#^D@yQ37Q!&R~+!sj]!+$r+9Q1<O1S;NO1S;OO2S;P!$5EG!sn&!%Z:'!#Y3T!#W5$0O2S;Q!#e~$1?O2S;RQ4e!|]%f!&SE$!s6/;O!%KZ&f2Q1>O3O!#Ye@:zfFf;fD!#YeN!t>,?!tN2?!tN/?!tN+!sG,@!sW2@!sW/@!sW&!#32;AO2S;S!#321B!#321A!#326C!#320B!~n0A!sU%S;T!#3D,CQ;SQ3pQ;T!&{q/!tw$!t1$!$~-'!$%:$1Q2EQ23O2S;U!#dG&@Q1Af1O2S;V!#I-$Bf!+<y&25O2S;!$e5%B!#yJ&;X!ur39r!u`,G!u`2!&MC$O2S;Y!uc0H!$_,$;Z!uf+G!uf0!wZ$S;[O2S;\!ui-HQ9q!ui$\!ui+i2f2L!$I0$fi2g3HT!#ZV$gi2h2HL!s2$hi2i1!%-q$iQ11Q6IQ12!v5$>!uU%!v'$5s!#Y&$B!%>%'1C!sK$!$x]-!v''!#?B%!#DQ&F!uo$S;]!#9?=!#=D%^!u~$S;_!#E\$!uz0!v4%`!#Cz%!'/;%HQ;^!uk$`!%?N&;b!#Gq2p!tS%1!z>$!$bh$S;d!t[6;_f0!tD'!t/$!sr41CQ;_Q;!sh$e!sh2f0!s`C`Q;eO2S;f!s`/f0!sX=38Q;f!#I=$5SQ9=!ur&gO2S;!&hq+f0!sc-g01JLS;i!ug+j!'GB'!w|$3O3S;kO1S;l!sd&G!t8&1A!zd%!s]%m!tB$!s5&!#?9%000S;ng01JmS;o!sQ+pQ1L!#mc+5SfH!s?&!&:8%;q!sk&!si'rg01KTS;s!sP+tQ1B!tm&2S;u!$:+%1AQ5SfI!sJ&vO2Q12Q;!'_4%!st+wg01L;S;x!sP+yQ;k!ui&:8fJ!s<&z!us$!s\'{g01LaS;|!sF+}!s\,5SfK!s<$fK!sX,~Q:8!s=&S<!#_F$SfL!s6&1Q10Q;iQ38fM!zh$!w|%!wA+8o!wA%<2O1S<!%\f,N!{>%<4!wL&8oQ:8Q<4!#K['S!s3,!tZ'Q;o!s;'Q9B!wA/Q38fO!sx&5!yD%<!'%T%<6!sl&!sj'sQ!sI&Q1B!tn&2S<7!wB&8o!su&P!su&8!su&9!wM%<9!wM0Q;xQ!sI&Q<!#8Q&:8Q38fQ!sg&!#Nl$!wK-Q;|Q!s<'!sZ+!tC%R!sZ&;!sD&;!sZ+:8Q!s<'!sT+S!w8-10!#[@;!$/N4;OO2S<<!#DP+!s7%=!#h]/!s:%>!#C=1<!$7_0;!$9#4<!$7_0!sh0!sF$A!#\z/9FQ9GQ9HQ9IQ9JQ9KQ9LQ9!'?t$!s%1!$xs'!$xe-!$xY2`O1O2S<B!$bW$<C!sM'O!%{@0NQ7SO3S<D!sm:_!sm%EQ2T!&$O'<E!$yY'O3S<F!$y`+!$z]2S!$dB+!%||2!t#$!%}[%O3S<G!s],2VQ7V!&;O/!tz+mO3S<H!$eZ%!uq+p!&&=$2WO2S<I!#:$&!$e8<!%/H,rQ10f6O2S<JO4S<K!%|J'7v!+5Z-O4S<L!#GtC!s=99f!#wnB2]!#Ec@2\!#wn3S<!#H\D!s=9!'UyV9W!'Uy1S<N!#nMI!zp%_Q3!xT$O!$H029W!%u2$2\O!%[8-!uPX!%{L-!%qS9|!t|A7{Q1g!&$q,<P!w2%Q!w2~!w231h!w24R!w2I2_!v|31h!%6\$<SQ7{!w#-S<T!syJ!ss-!s2&!%7l95|O3S<!%7P$S<V!%64&6!s7&W!~D%XQ9W!x\&!%7Q2!%73'<UQ!%6x/<O!%6b0!%%D_Ri2j4__x!%Nh$jQ!#6\4!#<?$2cQ1B!%5q'!#9r%<2Q!']o&S<Y!#=Z+5!#9v$!#=W&f7!%%t$!#:R'!#AU,f7O2S<ZQ1Bf7!#>y%[!#@Y'<\Q;k!t1-!%3g%f7!#C$'f5O2S<^f8!#Bp,<_!#Ce&!$ls&!%&`$;_Q3pf!$Ty%<`O2O2S<a!uH$!+-{&1!%'>%!%8n&;^!%8n-;!%8`-!#Q8-!#QD6!%t;:jf0f@fFfcf?fGfdfDfEfKfLO:!#QgL!s+$!$8nMi2k2r!$8P$ki2l2q!s2%li2m2H!%9&$mi2n2H!$nx$ni2o2H!$21$oi2p2H!%f9$pi2q2H!tp%qi2r1r!s1$ri2s!&]\%si2t2H!#oy$ti2u2H!zA%ui2v2H!zS%v!s+$L!s+$!#D;&;hQ3mfG!#L%%9=!#Nn'eQ3JQ;fQ;gO2Q9]!s1%Q;jQ;nQ;pQ;rQ;tQ;wQ;yQ;{Q;}Q;~Q!#Ea$!#EW$!#A0F<<Q<?Q<@Q<A!%9:>!$zn4!+K<+!&Q&0<B!${$$!#>y/!{@$b!#?c%cO!&:S-!#=0+!#=-'!%9FE!#8AZ2a!#63C!#8A0d!#9x]!#7PK\!#5T+<SQ2_!#;CN!$>^Ve!wa$HO2Q1zQ!+MG+<e!%:OG!%9mP<X!#7Of!%9m%!s+$!%9e:LQ11f!+`=&!#Pp,Q!#68'4!#68+3O2f5!#7;-1Q12Q7Hf4!+=,$Q!%:+'<a!#_Z3!#5HH!%9J5W!#{7,1BfVQ<>O2Q2@f9fVf:fWf>f?fAfT!%96_!#4G$!$F~$!+jN$!$yU$!#4&0;i!#V@&Q!#Q7';`!#Q,/!#YT%!#Wk%!#P}-!s@&!#P}2;Z!#O|%f!#Ps%f!#Ps3!sI&Q!#Ph4I!#OK%g!sj&h!#Ph%h!#Ph4g!#Ph7J!sg&i!#Ph7i!#Ph7K!sZ&j!sD&j!#Ph/j!#Ph1L!#PhH!#6R,!$,60!#k[W!#Je[B!#iJC!#Je0S<k!#3v,!s3%!}a?S<lQ!#AX'17Q1Bf1!x^&S<m!}2'm!|8/S<nf0f9!&|d8S<o!s/$!{Jl!%=I&;eQ;`O2Q9hfGQ;eQ2j!x%0!wu0!%;T;!sY<!%:L,!&+p,fLfIO!$01%S<p!s|<!#=dX!%:=:!tf/!#=X;S!#SN22T!&QE+pQ<cO3S<qO!%:0C!#>@-!#=k&!%:,3S<r!#Sv+[!#=n{7}Q!#=A$S<s!#=D~!#=D1!#Mn'1yO3S<t!#=R0S<u!#=UY<e!#UYF!%];-;NO!&M~+O7S<v!vQC!#=RE!#?y%V!$,Q+!#N}$wO3S<x!#v8G<x!%;%aQ!#=w0!#NI'!#E&$!$fB'S<z!#=~+!%:`'!,0P$!#N;,S<{!#>%+3O2S<|!su%<>!#4f$}!#:o+!#MK'!'-f%<~O2S=!%,M%=!+W?$!#>Y9!#>S1f0!#=w%>f?fA!$V-%!#=s}!%;/&!#n[%Q9tQ;^Q;dQ3S!#5P<!%9:;S=1!s\<!#:n3!%;0T<!%[$'!y&:!#ec&^!%OGD!#6Me!#6A7!#4sO!#40D!~vE!}uh<w!}YIw!%722=2!}\]<zQ<{Q!|V/<~!#D<%~!#zu%!|AJ7fTf8f<f=f?!|AT!|5NaQ!#xT%Q:3Q;cQ3SQ=1!y_q!#Kt2!%O|:2UQ!#<g-!#Rx4!#<0}2`Q!#RKH!#:s^!+snL!%Pf$!$35+=3!%M2YB!+sV:1f4Q!#96+Q!#8g$<|!#^K$2Q4d!+s6ZBfT!#O>$<Z!{&0!+rlM!s+$!#O-K!z~'!#yU'4d!#yU$=4O1S=5!#OD&m!#;]%4dQ:8Q;m!$F<'S!s3,!#OL/!s;%Q6k!#OL/:8!#}?&=6!#;`$=!$;P%=7!~@0Q;sQ!sI&Q!%8\$13O2S=8!#Oa%4d!su&!#}@%=9!su&:!wI%=:!#Oa3!sI&Q=4!#Oa+;z!t1&!#OW/!s<'!sP+5SQ<!$Z6$Q<0!#OM/!s<&!$O+%8!#}\&=;!s>+;if1!s;&<Q!$%a'2!$%a/2!#Vs%Q5S!s2+!#?]'==Q;o!s=&S=>!$%Y2!#@]%=!&-E%=?!#Wg/S=@Q;s!sK+AQ!$%I1!#X=$S=B!vU&B!$%I0=CQ;x!sK+D!$%D/5!s<$!$%A-=EQ;|!s>&S=F!$%</6!s<$!,;=$!sS%GQ:8!s=&S=H!sM&!#iA%=I!vY&T!t3%!vV+U!vV0U!vV-!s2%S=J!zG0!s=&!vS3V!sS&!'=C%=K!vS0Q;s!sH&!vM3W!s^&L!vM&L!y|3!sH&!vG0X!s[&M!y}1!s>&!vD0Y!sQ&NfY!y}-!s=+O!sM&Z!uK&!#?qQ1!#9>3!#{_+!#}m'!%bE0<bQ2TO3S=P!%ws+7:Q2V!#|S,!'+-$fO2S=Q!#P-2!':=-!&z<46!&z7$S=RQ7SO3!&z}%!#}G-2!'92$!s70!u$+!&}U%!t^%!$$N2I!#}a%!#Q/0!%d9+h!tg;!&~f$!'#/$!'%U+!'%I'!s$'!#<Q6!&{t-!&{^,7O2S=S!#~D-S=Tf7Q!&|1%<KO4!#=2{!#CrE!&v,$5TO2S=U!#C}G=U!#ia/O7O8S=V!#SC~!#SC:2_O3S=WQ=U!#~4~!#~4&!#^VH!v62X!v6~!zq${!#VS6!xB$2!}K$YO3Q1y!#V[-=Z!vA[!ydC!#J',!zXf!&u['S=[!u{B~!#KO1O8S=\!u\Z!$&KV80!$&K1!{;J_!%OP57{O3Q7~!wx0]!#H&Cv!t@I!$P^$2!&vx'=^O!&vkY!s+$!$%C%!s+$ji2w4__x7!s4$wQ!#9o7<\!#Yc74O2S=_!$#u-Q!#Z5-!$$G,9!$%J1!#E9$2@Q1Bf9!#Ds0=4!$%:+=`!sq&8!#FI'!sq$:!#r$6!&vn%7!#Zz%!tS,!%Q-+1!#r4:!#IkH!$$h/!s+$wf0f7f?fEfFf8fbf>f<f=fCfDfJfKfMO!#I\$!#IzGi2x2r!x+%xi2y2q!s2%yi2z3H1!#h%$zi2{3H1!xL%{i2|3H1!sM%|i2}3H1!#X~$}i2~2H!&:m$~!s+$k!s+$l!s+$m!s+$n!s+$!#kH$!yP%!$$d$!#SPH5O6Q:8Q;]!#ix+g01MGQ;]O1!&Wo%!+%o$g!s+$hfBf0f@f?f7O!zN%!,0p$!$Ub'A!$Ub-A!$Ub&!sE+B!sE/B!sE$!#B_%!$N='!&iG$!$S3$D!$S31C!$Um38f!#Lw$8j!#uJ&8k!$U;,C!t>%!$l7%O!s+$!$U0&;Vf!%N|$fGQ!$Ts%!$Ti@I!$mW%!$TW,<i!$QQ'IQ;[O2S=a!tW'3mfJ!$T;%=a!$c-,1!vq$1!vq$112h!ve$iS=bQ11Q<=!ti$O!$S~0<>fF!ty%!&UD'C!sK$!$S~7;OO!+Tt,:8Q=!#I`&!$RU%=!#4;$!u`1!$T2';OO2S=!%Z`$S=ff0!u^3!tP&!,2q$hO1S=gO1S=hO2S=iO2S=!wR%S=k!u|'=e!u|$!&lt'=lO!$RD3=fQ=!t@$!&kc5<!s}$nQ!sx$!sc7<gQ=mO2S=o!sc/f0!sX=38Q=!%Fh$!uN&HQ!u3%p!u3&qO2S=r!su+f0!sm/;i!vs,s!#M8'Q=9!#M9-!s5$!sI$t!t4%!s6&!#Pn-uQ;o!sN,v!#MB1Q;z!s@&w!#MC%w!#MC/S=xQ;s!sL,y!#MJ1Q<!$1;%=z!#MK%z!#Pr1{Q;x!sL,|!#MR-Q=;!s=&}!#Pw/~Q;|!sB+>0!#MZ-Q:8fM!s?&!#T#$Q>!#7W'S>2Q:8Q!s?&S>3!sZ,N!s9&!#RK%>5Q!$SN'O!w]$!#}}%!$S8,P!wu%>6!$%1/>!$R=&Q5S!s3,!#QJ,!s;'!$S85Q!sx&7!xo%>8!w9%>!$R-$!#Xk-!sI&!$%C5R!sj&9!sj&!#X`%>!#X`4!sI&!$%C2S!sg&!$R;&!#Xj/!s<'!$%C1T!sZ&<!sD%><!#Qu,Q!s<'!sT+U!vo-!#U>$!#T?%>=!#UA+W!#UA/!#T$%>>O2Q=L!z}->?Q;o!sE+@!#U@2!#T'%>!+K?%>A!z{1>BQ;s!sK+C!zz0=N!zo&N!zo1>DQ;x!#TB&>E!#UB/!#TH$S>F!zm/>GQ;|!sA+H!#UH/[!s<$f[!sS,IQ:8!s=&S>J!sM&\!s6&KQ1!$VUN1>O2S>L!$VU+!s7%MQ!$VU-!s:%N!#c80S>O!$VU/1!,Q$4>P!$VU/!sh0!sF$Q!tT&=hO2S>R!tT,=h!wT%13!xw$!tF1S!tF0=h!tF5T!tF0!sh0!sF$U!$WuY!s%%!$W{7!$W]+!$W=1^O1O2S>VQ7!$%@,!sJ$>!#Wa%<F!#V@/!'Xa9!#V|'!sw&W!'XI$<G!#X\2C!s73S!$WG8O!#YF%Q!$W-&S>XO!'TTE!#W^,8O2f4!,eU,2Q<JO4S>Y!$WB0=SO4O4S>Z!#WkB!#Uy~!#Uy$!$Q-67{O3!#Uv0S>[!#MdC!$W{Z!$W5T!$&h,=g!$-x%>\!$WE5=Y!$Qg%S>]!#X:~!#X:$!#SxH!$F,+>^!vy%_!#X=~!#X=1<S!#S,0!y<J!vu-!$VI@;PO3S>`!$-9$>aQ!$V;%>b!$V;E>`!$V;0>\!$V;8!#Szb!s+$wi304__x8pB01!{`&!s%8!$/-$6!'J'%!#;P/c!#St+5!#St+6O2S>df9!#<`-e!#@H%88Q1Bf5!#@&/S>fQ!$W8-7!#>%$!#AW&f!,]G%S>g!#>`'!tc&JQ1Bf:!tc2h!tc,:!tc,7O2f;!#Tf-!#HA$C!#J_&8f6!$B;$>i!#IM%3pf!#sg$S>!%X;$>!%YG$!,~b$!$V~&6Q9@O2S>lQ38Q=e!&hq09!u@%!$W0E!#URUpB1130f0fAfIfOfBfnfHfPfofFfGfMfNfTfU!#UXN!s+$!$WPM!s+$U!s+$V!s+$x!s+$y!s+$z!s+${!s+$|!s+$}!s+$!#Ufw!#L5&rQ3mfI!#Nu&p!$W@0=oQ=q!$W@$!s1$Q=sQ=uQ=vQ=xQ=yQ={Q=|Q=~Q>0Q>2Q!#I^$!#II&fO!#B'%m!#EC+P!#EC/P!zD&Q5S!s2+!{e,nQ;o!s=&S>o!#EG2Q!s?&!+={%>p!{82qQ;s!sK+r!#sg2R!s?&s!#I'%s!#EQ1tQ;x!sK+u!#EQ/S!s<$!#EN/vQ;|!s>&S>w!#EN/!#vW$fT!sS,xQ:8!s=&S>y!wJ$JQ!#EDI>LQ>OQ>PQ>Q!$S$'!$S'3!#5|$!$CX1m!s/'S!#As/<bQ7VO3S>z!s=&=P!#A%&U!#Bh9a!$q~'!sA03VO2S>{!$[G$>|!#r-&O!$/Q=!$po[!#<DD9_Q!#;o&}!#AC~1!#p>0=W!#gv1>~!#>w{!&Bu99O6S?0Q!$o/$!#B]CT!tmD!$\k[15Q7ZO1S?1O!$\s1?2!u3;:O6S?!&p_v;O6S?4O7S?5!xDI!#p#$>b!#?+v!$^$/i314__p4pB0131!~4B!$5'$7Q1B!$'X&?!&0k'S?7!$^E1<^f7!#6O,?8!sf&:Q!$nA+Q<_!#6U%?1f6O2f<O2!#?Z$f>O2S?9!#Q+&!%]p1!#<yc!$^y/pB1131!$Sh$`!$_#0_Q>!#Uv%13f@!$_1&@f:f_fAf`f>!#l9%Hf]O!#<}$!#=OX!#<Mr;iQ!#b>%!#]b+=j!#]X/=!#i?'=k!#]P0!s@&!#]P5J!#[G$?!%Wp%?;!#;E$?;!#]P3!sI&!#]P5K!sj&!#[u$S?=!v~%?=!#]P3!sI&!#]P2L!sg&>!#]P6!s<'!#]P1M!sZ&?!sD%??!#]P-!s<'!sT+N!#]P0!#;b-!#;J,Q>RQ>SQ>TQ>UQ!$\Iz=mQ<g!$\I$IQ=m!$\I2!t]/!$\II!sY/!$\I,!'ab,fN!%9>$!$Lw?!#BjL>mQ>nQ>oQ>qQ>rQ>tQ>uQ>vQ>wQ>xQ!#?k:!$\p:!u5/!#?\AJ!#Zu&H!#?\3SO3S?@!#YE/=R!$4s$?A!s='pQ>|O3S?B!#?10!t53O!#@t2!#@]7!#?{-!#?y1S?C!#ZF:Yf5!$2_&9RO4S?D!#@CB!#TID!#>TD!%,W[!#ZaV<t!%+[1?E!#<oY?2!#AbC!$]k11=!$]k0?F!#A-C!#=MD!uM%>aQ<wO3S?G!$/P'!sa??G!$]]7!#>0\Q!#=S6!#T{'!#=T$!-W+'S?I!$'61=_f6!#=T-J!#Lp&VQ!#>3-K!s],6!s]&!#>3/L!#=u+5O2S?M!tM%>NO2O2S?N!#9W+!#Tp$<`O2S?!'m:%?O!$^A>!#>3If0!#=G,!#=E'!%+>_!$%Rr!$_3%!#z6%Q9tQ=eQ=!$_33!#8:/!$_3<?P!s\<!$_3e>`!{5+!$_3?=e!$_3E!#9:~!#9:2!#9-C!#j|+!#9-3?A!%D$'!#k\0mO3!'@80U!#lp'S?QO2Q!#8$/!#7c~!#7cN!#6_D!#5^,!$`9&!#48l?IQ?JQ?KQ?LQ!~`/<`!~U%<`!$7F/!~U\7f>f8f]f?!$5y'F!~UT!~IxaQ=!$aG+=cQ3SQ?P!{s~!{s@!#OW;!$w|;V!#@l2!$Ok+UO3S?RQ!#Ah2!#Ys4!{qE!#W@[83!#Ys&?S!|\e!tU\9_!#XTI!#@}^?0!#WT,!$cH&!#U|a!%4xF!#Ub&6Q!#?&-TQ!#>e&f9!#>d,Q!#>D$?Mf;O!$d$&5O2S?U!~?_!s+$!%4p3Bf]!#T`->O2S?V!$dV$!~k5!~S%!~k~!~kAQ;i!~g+!$dr'=t!#TS%!$dr$=t!$=W&5S!s3,!#T[/!s;%!$dr4!$6k'?W!#oz$?!'`?%?X!$F~0;sQ!sI&Q!$dh3!$6p'?Y!sk&Z!#T]%Z!#T]4!sI%!$di/=}!s:%!#TS0!s<'!$di->!${K$Q>3!#TI-!s<'!$7#&Q!$6x%!s<+=<Q==Q=>Q=@Q=AQ=CQ=DQ=EQ=FQ=GQ!$ah$!$a^&Q:8!$3I&?!$0I$!$;W+>>!#m2-!s5$!#m3&!s3,!w>/!s;&!$;N2=!$9L%?\!w3&!$1J$!w3/!sI&!$;H2=!#no%?]!w$&]!w$4!sI&!$;B/>!%jW$!$7#2F!sP25SQ>!%g`$Q>J!w$0!s<&!$;%'!$3K%?^!s>+;if]!s;&_!#p[+^!#p[/^!vN,!s2+!#I}+`Q;o!s=&S?a!#p[2_!s?&b!vQ&b!vQ0S?cQ;s!sK+d!#p[2`!s?&e!vU&e!#p[0?fQ;x!sK+g!#p[/a!vY3S?hQ;|!s>&S?i!#p[/!te%fb!sS,jQ:8!s=&S?k!sM&c!s6&lQ!#EdX!#<r4!#EI'!$dh+l!#<i27TO3S?m!s=0>{!%68%!%d+'!$el8!+op%gO1S?nO1S?oO2S?p!sr'!$33'hO3S?q!s=0=RQ7QO3S?r!sT1!$4W&2^!#qf$!$f6-!#Gk2!s}$s!s:1!uD$t!$fO6Q!ss$O3S?u!$fR9DQ10Q?1O2S?v!$f]/S!ul3?oO!sM$w!sg1I!sH&?nO2S?x!$g%2RQ=Q!%h'+b!uw$O!#Zz0!s$1!$g'A=Tf9!$6P/9O2!+ce0f1Q>YO4S?y!$g$~!$g$H19Q7z!vU%z!#X$Hz!$cu4?{!#BVY!$g,_=UO3Q?z!#\Z/|!#D/{!vpM8!|5&S?}!#tS'~!vsB}!vs4!vp~!zd$U!#y_/?}!$jiM!$iTD!$h:D!$e~D!$d+D!#R5-!$cW1O!$6_gpB0130i324__x!sX$3!&D;$!s%;!$5'$!$bt%!#;</@0!$d078!$bk0S@1Q!$5U3>d!$5N/!#`j-!$UM+f;!$6b$!sp,!#Dr/f;O2S@3Q1Bf;!#D]/S@4Q!$dT'!$6l&4!t@$f<!su/5!#a1+!+\1&!#a-%!tZ,!$dWW!#J?N!$67/!s+$2!#Up'FfLfMf?fkfE!$ds/QfRfTO!&wS$!$dwH332r!yB$33i342q!s2%4i353H18!s3$5i363H17!s3$6i373H16!s3$7i383H15!s3$8i393H1!tE$3!$d~$!$6b~!$6b?O5!$e-7Df0fBfAf9!$e-/!xA%C!$dW$!$]R%>Q!$aa$>M!yj$>!$aa0>N!$aa51>!$aa91>!$aa43VO2S@!%2A%@!-]G,!$aa41>O2S@8!sQ&9!$aa>8Q3MO1S@:O1S@!{l$<O2S@!&4;%@>!$aa&@8Q3pQ@!%j+&S@?O!$`J3@9Q@7O2S@@!tk0=nQ!sn$!sY7<gQ@@O2S@!&KN/f0!sX=38Q@A!#zK$!$aW&!u%%B!u%&CO2S@D!su+f0!sm/!$aW$!vi%E!%7H+3VQ13O3S@FO1S@G!s<&!$am'3V!wJ$9!s_&H!$am'3VO!#Ip-@I!$am%!sN%!/9z&!s4%K!#MP/;z!s=&!'4<%@L!ss&!sq'M!$ax%!sL%N!y/$!tt$2S@O!#J1%3VQ!$b'$!sK%P!#J2$@P!#J20@Q!$b'%!sL%RQ@!-|+&!$b'$!s=%S!#J7-@T!$b'%!sB%U!sY,5SQ>1!s=$!$ay-@!v?$!s?&S@W!sP'4!s7&XQ!$ao,@<!$ao8!x5%YQ!$'=-@!&z4&Q5S!s3,O!#QP,!s;&!$ao7!sx%!%d4%@!-'w%@[!sl&!sj'sQ@!%d4;R!sj&!&Bi$S@!#Qd%@!#Qd4!sI&!$ao4!sg%^!$&>%!#Qn/!s<'!$ao3!sZ%_!sD%@_O!#Qx,!s<'!$ao,!vo,10Q>=Q>?Q>@Q>BQ>CQ>DQ>EQ>GQ>HQ>IQ!$^{$!$^q$!$\w$!~S%!-,e+!s7$!zw&@!&SN2@!,fZ/Q@!/IF3S@!,f[0@!-;C2@c!$AsG!$]C~!$]C0]O1O2S@d!$]C4@d!,5m/!$%/&!&6L1>V!&6<->V!#Q6,!#M9/!$]zB!tV$!,7B/!&6^3>W!#qO'O3Q!$]Q;!$\cf!$[T~!$[T^@:!$[T%@eQ37Q!$[;e!#K~B!/_7&!#4w$!+%t'@g!#M$B!$[sH!sx+!u:^!%0jV@f!%0j1S@h!w^I!%5r4@f!&47$@i!$\i~UQ1{O3S@j!$\i$@k!$\i&@l!$\iE@j!$\i0@e!$\i~p!$\a@>cQ>eQ!$[\3@<O2Q!$[K,!#>q$!$[K&!#>]0mQ@F!%1?+@n!#Ki13V!$[WB!$[M$@9Q!$[C%@!$|d$!$[C,!$[9$@8!$[92!tu$!$[9~f0f?fGfMf@flfFfNfm!&3_&fRfS!$[9~!s+$!$[,~!$[,F@D!$[,$!#HA%B!$[,0@AQ@C!$[,$!s1$Q@EQ@IQ@JQ@MQ@NQ@QQ@RQ@TQ@UQ@VQ!#Bj$!#B_$!#|8X!#=99!$Wzb!$WlMb!$Wl815Q5T!#=T$!&JB$S@q!#<g3!$WqW!$W-D!#|9[!#9-D?0!#6~C!#9--S@r!#91]!#8CJ!$?i-@i!$?i0!tID!$W=[7rO!$W51@sQ!$VrF!$V8P@l!#8Sv!$#@0!$V0F?7Q?8!#8D$f:!%Ab$!#8C-Q!#84'7!#84+5!#7Y$!#84+1Q12Q7rf6O2S@tf<O2Q!$Uo'@o!#IF0!#7Wc!$Uo;^!$Uo0]!/OO$@uQ!$$-2^!$$0+f[!$UkS!$$2u!#VF%!#QR+@=!#QH0=!#QH&@>!#Q@1=!#Q@:J!#O7%v!#PT%!%8D%@w!#Q@4v!#Q@:K!sj&!'K%%@y!#Q@%y!#Q@4x!#Q@7L!sg&z!#Q@7z!#Q@7M!sZ&{!#Q@%{!#Q@/{!#Q@1N!#Q@0@`Q@aQ@bQ!#OZ1!#OB-<lQ<nf0f7f<O!|o%!%s[r!$Up%@@!$Up,@@!$Up2!$Ud0!sA0!&2L0!#<]~!$Tx>!$9iE!$S`E7pQ@qO3S@|!#;k/S@}!$UeD!$UW'!$UI'2UQ!#<`-!&333!$CQ~!$CQ5!#<`[7|Q!#<3$S@~!#<6~!#<61!#MS'1yO3!$U+1A0!tWD!#x_A!,SI/A1!#=;Y@sQ83O7SA2!vcC!#<VE!#>}%k!$UA$A!ue'!saAA3!$UA;!$=Oa!|`5!$H:$!#f$%V!$l$$3VO2SA!/nd'SA5!#<v+6!#<v+!&K-%!#d@'A6!$V9%IO2SA7Q11Q@tf:O2SA8!#8m+!#N@$3pf!#lE%A9O2SA!'XA%A:!$U#J!#=IH:f0Q@u!$=r5XfFO!#6i$!$Ia~!$IaEK!#mY&Q9tQ@8Q@7!$U+2!$Tx0SA;!sD0!$T`e@j!zT+!$T`?@8!$T`8!#8n~!#8n2!#8b;!#7u'!$TT@!%t+'?Q!#7_~!#7_C!#6tD!#5eD!#58D!#4q,!$TT-!#3KyA5QA6QA7Q!~M/A!,[8%A!%e&0!~8h1Bf[!#3t%<f5f<f6f[f=f:f;fAfBfVfD!~BH!$Tqy!#zV%Q:3Q@6Q3SQA;!|8~!|87!$Teb?RQ!#Al1!$TWW!$Sl}!#@wD9_Q!#V+H!#?eE!#>n;!$Sl~!$Sl@!$SY$!#SF$9Q!#=J+QA6!#Rv+5!#dE$Q!$SVuA<Q2xQ88!}56D!$SEG!#R,v!}/&!$S9'@HQ!$S9-@!/,e$!#|O%!s3'!#R5/!s;%!$S98!#AT$=!#@L%!,ef%A>!#55/Q;sQ!sI&!$S98!sk%!,eZ%A!0>}%A@!#R73!sI&!$S9/@!'Da%!#R,1S!sP25SQ@!$Td%@W!#Q{/!s<&!$S9-3V!$S9Z?[!sc%!$+q'!$S/'!$+q$>>!#Zp%Q!$S/$3VO!$S/4!sh%!$+]0=M!vD&!%_Z%AA!#[a0!$S/$!s`%!$+L0=O!s`&!&9E%AB!$S/6!s`%!$+F,>F!s:%!$S/3!sP1!$S/$!s:$!$S/3!sf%!sJ$?^!s4+?_Q?`Q?aQ?cQ?dQ?fQ?gQ?hQ?iQ?jQ!$O~$!$Ot?!%6+9!#7x0!$Ok=!$O]1@!-18$!#|H-!$O]1!$OB'!$O4'!$N~:!#h]$!%\,%V!sv/!$Np$!$Nb$!$NI5u!#9v2!$M{1?vQ!$Mp4!#~y'Z!tD$!$M},>{!$M}W!$MGD!$KPD!$JA[!#j7E!$I\G!#|?f!#T|J!$I\-!#T|'2_O3!$Ig~!$Ig|!#U|^?!+aT-!$JM6!#|El!s+$!0DH$:!~kB@0Q@1Q@mQ!#{g66!#{g1?IQ@2Q@4Q@5!$K$%!,}o'Q7rf:O2!/2s$!sn'!$H]c!#?LH!$Hc5p!#Ik,i!tu$!#?Y%!$Ha$=fifC!#?a'HfIfOfPfdfRO!/%fE33!s+$!$Gz$!$H5$!$HH%!s+$!$Hn$!$H:~!$H:q!+45'10211000!s'$!sFCi3:3HL!v%%:Q;@!+=m,:{!+DX-SQ;!%Bm$g01MhQ;:Q8o!#id;;DQ;EQ;FQ;GQ;HQ;JQ;KQ;L!#W^C<N!#W4;<Y!,5<ZO3O6Q;4g01NIf>Q:}!u,0!+?xr1!-@EMzQ!'oH'SAC!#3?G!,x2'4!#_@+5F!'[~$ADO2SAE!}#4:f0Q;I!//OS3O6Q5Lg01P3SAF!/Ij+!v]G!#]8f!&>e'!#]8A!%E7+0!uTR:yQAFQ5LQ:x!uKI!y#W!'mG-!y#F!'zd&SAG!y#CQ10Q;Q!u|&!++v%F!#Yd/129Q!/8JN!|9%5g01Q^Q;4!+Ox3!v6:!,gwH!t'$3eQ;1Q;4O2g01SL!s3'O6Q8Hg01SoO6Q:~Q:V!+,m$!}a~!w`1!~'E!#>P8AC!xDA;BQ!+Pr_;QQ;R!#jf/:X!~L&!0VL%AH!+PeD!~\$9fBO4SAI!x}R3eQ:}Q2jO2Q:[Q:}O1O6Q5Og01UY!+3D$!#8UT!#6WW!wG92BQ1|O7SAJ!wqj!'V^-!}6FUQ11QAE!wP$D!$$u/!wJ%f0fF!,t5\!+U'$!+>R$r!+S{/:dQ:9!+JO2!+Sq/!+'&8!|<~!|<E!#5WE!+H4'!sSA:oQ!+TCXSAK!|i=!$Xq$SA!$\Z%AL!x?3!|i2SAMf0Q:lfEf:fCO4SAN!xVZ2O6Q:uQ:V!+E<$!#5N0!+_oq!#5NgG!|[B=!#5No!#:|$:XO2SAOO2SAP!wf$O!#5QD5?!+_1Y3eQ:t!#5N+tO1O6Q3f!s0$g01WE!sE$!#w;-!&;<$5!&J2$AQO!+G5,!s4%!&;>,AQO2SAR!u11!$[z/A!,pa@!sb0120!~N~!~N]!y<I!$W^-2h!%Y1/!yL[!y6+AR!y6?Q!}f`4pQ:_!+Qs$!#7+~!#7+s!}rJW!wLm!#6D@!wL]3!+iWC1nO1Q!+b;B!+b$'eQ:w!+iO0:`O1Q:\Q:`!xQ=!#G<9AKQAMQ!#BNN!uR02O6Q:^g01Y2!+f0%!tOR!#>$~!#>$_g01Z\Q10Q9WO2Q!+qi-!zVA!+kO$1f!#9Jeg01[?Q8oO1Q:Y!#7A$:Y!#mF/!ze7!x9[3!#Zd&!#Y~>;1opB213;Q3ig01[\O6Q3CQ4M!,WU$:H!s1%!#9i52HO2SAS!#9d+2!-0m+!0x[/000SAT!#9\/5q!$nX3AU!+Xe0!-D02AV!+C$%<O2SAW!tE+f!14B,|!tD3!-U#/f!-3R4AY!tC0!+9+$?O2SAZ!tM3[Q!,UNH!vH0ASQATQAUQAVQAWQAXQAYQA[Q9wQ!,RO&?!+vw$?f=!#XuN!#qt:!}X1!#CH8Q!$&w-9j!$&K:!}hE!#Lk-!|P?9mQ!,%dNQ!#LO%BQ9!$xZ$!{{/f0fC!/ILh!,@k$!0Jv$S!+yP0]!0K3&Q:_!s1%!#5\;!{r&r!#BU-2d!zQ+6;!#BJ=5Y!+opE5YO2SA\!#BU1!{q%!{a$LQ?!1Rl&!zt0!t<2f@!+o\E@!#PV1!#7qY!#RtD!#NQE!0K/,!sS?4Z!#SF[!#I[+^Q5FO2SA]!#N@%]!#SY8@!/\o\!#IS$_f8O1g01]Kf8f7!yk0!0\Io!wGE!''^F!,u2,!vuP!1`<%!+p;$!va2>!$VHP!vAL!zh8!,q;x!v9%!-,M+!sS@36Q1g!$dP+O7SA^!wb+A^!#w]N!u^-1Q12!0Cd%4}!#vD&!,n?$Q1B!-9P$!wA1!s+$!'OT'QA\f?Q2|f;!#QWO4O6Q4?!#6$,!$tc%!+sJ$C!s/'!0kb3!$dW$SA_O2Q3>O2Q3Cf7!0kc$A`O!0kc0!sK,A`!0kd2SA!#H2&4B!s['\!sS$f7O!0aZ97O1O!0aZ>7O!0aZ%AbO!0LY%7Q3eQAb!0=#0!1Tc,Q3!0aW0!t1$O!0[h@!um%eQ3jQAb!t5-!0aW$!tS$!0aW>SAc!v%01Q3m!'']%nf6!$xL'7!+P{/6!sp%!%=j&AdO3e!wy17QAaQ!t%4!sO%!0z@%?!#W3$2jO2g01_<f8Q13!#4j1!#;K%=O2SAe!#;N,>!#By+!1YY2Af!#;Q/2!-N-4Ag!#:?/2!,K?2Ah!#;L%:O2SAiQ1LQ@3!t='K!t=3j!#;R/=!t<5k!t<1!,K52AlQ1!#gfq!#3jD!#t:'O7SAm!#3=+m!#73F!+Xe$!1_j$!%E\+!#7G-!s=-!#7L1?!#7LPSAn!#Fu0eQAfQAgQAhQAiQAjQAkQAl!#wED!$G>9!-49E!1cG&3I!1cG+!-4>?9g!#>>&IO2!#wlPSAo!ueI!yGW!/6\D82!#=sE82!#Q_FQ!,O,%Bf1!$0]+4Q1Bf2!s6$!|T1!#=[,8!1]K+!vPIp!$Py$!1>R$?!1/<+g01`g!#3Z&Ap!$l~$!sL'!#6p,E!sQ$bQ!sQ+oQAp!#I9$DQ3?O1g01d;!sD+n!sG&6O!$a;$>f7!#IY/1o!#Uh$efQ3<O1Q3mf7Q9c!#6E%6!#6E/5!#6E/O3ei3<4T!,Kz%3<i3=3T5!vu$3=!vu$!$/W%i3>3HsdpB013>!s9$ii3?2T!s8%?i3@2!sD&@o").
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
  ltac2:(KReplay.run1z (kr_t_SoftFloatProps ()) [] "#&yjp%1p%2p%3p%4p%5p%6p%7p'2g0000S10Q10g01gKS11g001ES12f1f0O3g000NS1!s-$iS14g001cS15g002fS16Q!s%Fg002AS17O1O1S18!s,%9O1S1:O1!s$1S1;O1S1<f2O2Q14f2Q!t9$3KS1=!s|1=!s%=!t7&>O1S1?O1S1@O1S1AO1S1BO1S1C!sF%D!tC,E!s,%FO2S1GO2S1HQ11Q12f3f2g00BnS1I!vA%i4S1Jg00eoS1KQ12f4f3O3O1g01@2S1Lg004iS1Mg0040S1NQ15!tb/O!s6'!s%+8!tT,PO1S1QO2S1Rf3O2Q1NQ1Og00gYS1S!s_$!uw2!s/%CO!vc4Tf4O2!s$$3f1Q13Q14Q12Q1!vt%!s1$5!tb%2S1UO2S1V!sL+f7O2S1WQ14f7!tC'!w[$XO1S1YO!sj$3Q1Wg004MS1Zf7Q1RO2S1[O2g01j[f8f0!sK&!tH+Lf8!uF%!sy$!wM$\O2S1]O2S1^O2Q1ZQ1^!sI-!vB/6!v^&!uS%_O1S1`O1S1aO2S1b!t`+!t;&g00mjS1cf8Q!t,%d!t,&d!s6$O2Q!x;$f8Q!wm$QFS1e!tJ$]O2Q1dO2O3!sy3Q1Lf9!st&f!st&fQ!tI5Q1c!sN+g!sN&g!tD19Q1MQ1e!sf$!t?$g!t?%!sE%Q1JQ!yn%;f:O3O1Q1L!sW$Rf:!y$'Q1SQ1Tf;!xP+0!tv0;!tN&h!tN&h!tv:<!sN&i!sN&i!tv1<!tv'L!sP&!s'&i!t}'!st1=!st&j!st&j!st1=!st,=!st/jO2O3!uq3?f>!uq1>!uq2?!uq8cf?!tS&k!tS&k!tS1@!tS,@!tS/c!s5&O2O3g00h6S1l!t_$M!sW'2!zW-:O1S1mO2S1nO2S1oQ1efB!w&+LfA!sr&S1p!sk$!#3?$0`gS1qg00aES1rg00AnS1s!sA%_CS1tf0O1!t7$!s;%1lCS1ug00S:S1vg00SZS1wf0!}o,!}R'_!{|%xO2S1yQ1<O2!sm-0R?S1zg00lmS1{!|g4!#6R1!s%~!s%@X!#4p2!s$WS1|!s=9}!s51~g00XYS20Q1y!vb'!v/J=Q!t29!t/021!y`$1!#7W36Q!tY22!wm&Q1zQ1tg00[\S23g01l`S24Q1rQ23Q1TQ1yO2O1S25O1S26Q1\O2O1O1Q!y-$X<S27Q1vQ!y4+@O1S28O2Q28O2g00bgS29O2S2:Q1qQ26Q1m!zj$!s]$g00U;S2;!}1&CfB!}1%qQ25!sO'1wQ1wQ2:!z:/qg01nBS2<Q26O1!sP&O2n010!s#$20101!s4<0!s43O1g01ocS2=!|S$!~V&B!~V2C!t3%S2>O3i201zpB0120Q!}e&c!}2&!},+Q1qQ1r!w''t!~/'!}i$C!}i-B!#3>$2?O2S2@!}>-Q1u!vy%Q2@!ut/xO2S2A!|{$S2B!sU-zQ1{Q1~Q20Q2AQ!xy'S2CQ!x[1Q23Q!xQ/2A!sN%DO1S2E!xQ+S2FQ1vQ!xO'Q2@Q!xH+Q!xC%G!wr$E!wH&S2H!sT%f!us$2D!s>$S2I!x5,G!x50Q2<Q2E!x0+S2J!x3_Q!x-$2>O3!w`-s!v2$nQ1pO2S2K!s7$!wd3f0!vc,!vo/!vW/2FQ!uT'Q1c!w{&Q!uQ$!u+ki211b!u1$1g00hTS2LQ1sQ2Kg00i0S2M!u,$!#9k$I!uP%f1f0O2S2NQ2MO3Q1Zf1f!vg$OpB1000Q1Zf0f1!#9{%!sX$2f1O2S2P!sX$!sL%S2QQ2O!sI,3!sj%R!sI-g00mJ!t<%f0n20!u;'12!s-%0i221y!u3$2i231x!s1$3S2S!u'&2QpB1122!s+$3S2Tf0Q1nQ2@g006mS2U!|w$!yE$VQ1Z!wK$OO2S2W!#<P&mO2!s?'nO2!te%!u6'X!sK'!sY$Yg007US2Zg0081S2[!t&%f1!y0$!t{$42Ha!tq$4S2\Q2YQ2Z!si'!t'/!sF$]Q!tl&aO2S2^Q!ta,!s7$_!td'b!td3`!t#&!tO&a!tO,!tI'a!tI1b!tI3b!tI'\O2S2c!tI-!s7$d!tI']!tI3e!tI1\!tI5f!tI1]!tI3g!tI'QO2S2h!tI-Q!wO,R!tF3i!tF1Q!tF5j!tF1R!tF3kp-0!s%%!{U'!#P-$0JUS2lg0095S2mg00K5S2ng00KaS2o!#@E$4KS2p!s1%54!s-&US2q!#K4&2rg00LJS2!#@-%M3S2tQ!s%'g00MRS2u!#5R$vO1S2wO1S2xO2S2yO3S2zQ!t8$Q!sf$Q2wO2S2{Q!tL'39S2|!s1&bS2}!u0$!#A&4!s%~!s%~!s%~!s%8DO1!s$~!s$4S2~!sKE!s$AS30!sKEO2S31!yV'vO2S32O3!yl1tQ!zA$2Q!yc$Q!y^+!tp$2!sL'uO2O3S33O3S34O3O3O3g00N1S35O2g008US36Q2mO1!s?$9aS37!s5$g00N]S38Q10Q!s+$g00DSS39Q10f4O2f2g00:AS3:Q10O1O4S3;f1Q!sF%3O2O4S3<g00:_S3=!sI$g00E1S3>g00;aS3?!s;'<LS3@g00<kS3AQ3Ag00=KS3Bg00;=S3CQ!sQ&Q3@Q!sG$Q!sB$=kS3D!tf%F]S3E!uu$!#T3%2S3Fg00P_S3Gg00HIS3H!sQ%O;S3I!uJ$!sW%=!sW+Jg00O^S3K!sO%>VS3L!sI$OO2S3Mg00PAS3NQ1BO1O3S3OO3!sk'>O2S3PO3O4g00?`S3QO7S3Rg00GgS3SQ3AO1Q3>!u?:EUS3T!sB7Q!ur9Q!um$Q!tl&2O2S3Ug00G@S3VQ3PO4Q!tN%Wg00F9S3X!sk7f6O6O7Q!tkAQ!tf;!sy97O6S3Y!u+B!vP%7O2S3ZQ3V!u='FO2S3[!u2+\!tjs8O6S3]!tjBFg00?9S3^Q!xt$Q3MQ3NQ1P!x_%_!tl+`!tl/!sx@H!s+-!z5%U!t&1:!t&%aO3!sG'Z!sG1`!sG%bO3O3Q3JO3S3cQ3^Q3a!t]&O8!s$%g00@@!tZ,BO2S3dg00@bf0!}c$ATS3eQ1sg00BNS3f!#Ct&g00CHf0f2O2Q3fO!s[$D4!ys%f1O3O4S3gi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128i294__x2!s4$9i2:4__x!#HL$:i2;4__x4!s4$;i2<4__p!s^%<i2=4__p!s^%=i2>4__p!s^%>!#>=7!#Y:%2!#Xa$f1!#MI$3hf3!#5]$i!#Z$'f4O2S3jf5O2Q13f7Q1G!s0%9Q1Zf5!#ac$3!#ZB&!#NQ,4!#NQ%f5O2S3l!#E;3!s+2128!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>f0!te&KO!#d'$<fL!tJ&cfK!u=&m!#Jk$3mfKQ1L!s=+nfLf:f;fIfCO;i2?7__arith!wP$?i2@6__sat0!s6$@i2A!s6%1!s6$Ai2B!s6%2!s6$Bi2C!s6%3!s6$Ci2D!s6%4!s6$Di2E!s6%5!s6$Ei2F!s6%6!s6$Fi2G!s6%7!s6$GO3i2H1H!s3$HO4!#J\%2MQ2KO3g00QcS3o!s9&!#N3B!#RG'!wW/D!#S&,C!#]m&3p!#Rh23q!#\e0!#Re/3q!#Re'!#RbA3qO2O1S3rO1S3s!#X5-!#R_+3p!#R_23tQ1qQ3s!#W|/Q1c!u#&S3u!sF$r!#Ws03t!u;,S3v!#Rg%3s!#WqgQ!#Wl0CO!#Wl0D!#Wl%3w!#S,%1!#Wg$fC!|u+!#W_0uf0!w#=f0!v~Jf0!v}%xO1S3y!v}0!vb&y!vb1!vX&x!vX-!vH,y!vHX!v:'!uq+0Q!#Sh$1ufC!#YE$3zQ!#Sm5u!#RW$!#Sj%4!#Sj%3{!~k%Q14!#Sj0u!#Sj$!#Sg-3|Q3{!sF,3f2!sF0g021B!#Sd>!#S_$!#SZ$!tm&3|!#SW-f0fDQ1<Q2^Q2`Q2aQ2bQ2cQ2eQ2fQ2gQ2hQ2iQ2jQ2k!#6Y%!#DL%Q!#DE%!#Cg%!zP$}Q!#C`%!#=9R!#@eE<O2Q3VQ3Z!#<c'~!#=q:3O6S40O7S41!#=++~O8Q3dQ3g!#:O$!#:C$!#::$!#:2$!#9X$!#96&!#8d$<f0O2S4!#XI$4!s:'1!#Q1/!#7u$<f!x>$KQ1FO2fKfHO!#6,$?!#6c$!#6Y$!#6O$!#6E$!#6;$!#61$!sR&!#5d/3zO3Q!#5_L!|i-E!|iKE!|i$44O1S45!#4h8!#6V-E!#6V,D!#nb&!#5-146Q1qQ45!#5-3!sW%!sC$4!#5'046!#`i345!}^<S47!}aG!#4u'D!#4u1E!#4u%48!#4u0Q1cQ1MfD!vZ$!#ef>!w/&!#4F%49Q22Q!tb3!tT'!t3+!#37$!t3,1SQ1]!#k1&!#}]$4:O2S4;O2S4!#u:%4=Q4<g01DIS4>Q!s<$!}]J!}`;!}V[40Q3\O7S4?!#HRZ!~?@U!~714@!~7;4O6O7S4A!tT,!t=]!#HQ$Zg00kKS4B!s4$O!#3s%4:O2O3O3S4C!tc&!syA4CQ3^Q3O!#HO&7O8!#3tIB012=!#F5,3f1Q14f!#Ln%4DO2S4E!#Ez+1O2S4Ff3O2S4G!#y;,Mf2Q!yR%HO2Q1ZQ4H!}W&!#ET9!#EB%!#4c'YO!#E<&K!#4m$fCO5!#4oN!#4i%0Q4<Q4=!#4i%0Q1MfE!th&I!|_9!|P%!#4T=F!|w%JO1S4K!#4TDF!#4T,E!|W&L!#4W-S4M!#4Z%NQ1qQ4K!#4Z3E!#4Z+J!#4Z1N!#4Z4K!#4Z=O!~v9!#4L'E!#4L1F!#4L&P!#?P2{Q1~Q4IO2S4QQ3f!vL$!#?Q,2NQ3f!#?K$!y<&R!#?K+!#?k$!sO&P!sO$!#?E%4SQ4R!s@'R!s@-g01Il!#k}@I1m!tq$Ii2J1n!s1$J!te&4S!yu$I!s+$Jf0Q1~Q1MfF!xx&T!#?T^!#4rC!#>3-!#?>E~!#?>$!~H+!#>eO!#>Q%!uT$1!uT$!#>Y<M!#>Y$MfJ!#>Y_3fQ4Q!#>Y'3f!#>Y7Q1zf0!#>>CGO2S4UO1S4VO1S4W!#wg+4X!|n<G!|n-F!|n&Y!#>G5Z!|N$W!#qQ$4[!|n/F!|n,V!#wh&4\!|q'Z!|q5W!|q&S4]O!#I0A!|q4F!|q2!uk$^!tB%_!#>B14L!#4R9!v,&f0!uS&`Q!uH'!u-,`!u--!tv4!#@%,!tD+!#~@'b!tDAQ4Y!#E]$a!tD6a!tD?1!tD8!}3F!},5!#fS$!}2,!|h@I!|n-!#Qf'4bQ3bO3S4cQ3GQ3b!#<H'!||9!v/'e!si'!z6$S4dQ1!sl$ef0!|TMQ4eQ4eg02!w2-O1g022\!u;%!#Ci2!|:4H!#9|$fO1S4g!|7-h!|7'LfG!{t&i!tx&j!{H$g!zx&kO2S4l!{k,!sT'm!sL$f!#9^1j!vW/n!{n'g!#9a,S4o!#9d2pO1S4q!{f&!y_/!ts'4iQ4dO2S4rQ!t^%sQ!sl5tO1S4u!sl$g023LQ4qQ4ug023mS4v!v?$!#54$3g024ZS4w!s:%!vt'!s-'O4S4xg025AS4y!s]/Q!s=$67S4z!s`1g026n!sb+{O3Q1rQ4pQ4tg010ES4|!sV'0!wq?I!wq%}O1S4~!wq+f0!wB,!#AS$S5!|~$4}!wB1!x;%!sI'!z5%!wT-5!#4D'~!#>78001!#zW$Q4lQ4sg027]Q4jQ4rg028@S5!#T7&!v-&!vO+Q4xQ27g029;Q4ig029[S54!x/$iO2Q1bQ4dg02:GS55!vT1;2S56!sj&dQ1bf0O6O;Q4kQ4kQ!si&kO2O!#lQ$2=Q2=!s=&2=O2O6!#6++G!#6+1HO2S57!z-$58Q58!s]&58O2O9i2K5lemm!$%G$Kf!#5#'MQ4dQ4YO!#MZ9!zN$f!tb%!z?1!#5},58!#5}14^!st9!xr1f0!}N$59!#DX/!t`&iO2S5:Q1qQ59!#C|0!}=%!se%!x}-!}1+59!#Cl;!u#_!t=%!tw-!tl%!s?'!tp4f0!#3T$5;!tn2!sX%!trU1c!tu$!$Cm'AO1S5<O2S5=O2S5>!u8Af0!u33!tg$!vq/57!u$&?O2S5@!u'/!uZ-!t~ES5A!vu,!s2+1S!u5$\O2S5B!tz>!v;'!tr%!tY$CQ27Q!t_1Q57!#6_-5D!vcH!$87&5BO2S5E!#Bn?5CQ!s|D1!#Ii%5EQ2MQ2SQ!$4a&1S!vl$!uc$FQ2VQ2XQ2\Q2]!#Gu~!#Ui;@Q40O7S5G!#H<H!#Sh$!#Sn%!#>X$TO2Q3ZO3S5H!s9'!uR$IO3S5J!#u%1!#`JT2f0O2S5Kf1O2S5LQ1ZQ1S!#5,%1O!$4x%5M!$6v2!#I&/QQ1YO2fQfI!#I&N!s+$F!s+$GO!#`i55E!#`iB!yF'!#4i'5!u;$N!sJ$S!#;'%S5!$:W%5P!}'+50Q!s4$1wQ!#:G'5O!|vD!#8N'H!#8N'5O!{k%QO!#^f3!zD+R!}%4vQ5N!#^Y$!{<&!se'0g02;a!sa%!#CX'5F!zy~!zy<3~!#]d$5S!zy'g01?NS5T!#]iq5J!#]i&5U!sVA!{U%5I!#\/'!|k$!{\S42Q4DO2g00lSS5!$]r+Q5MO2S5WQ1ZQ5M!#7Y$2f!#Qa;3!|9$\!|<,O!|<+XO2Q14Q5XQ1!yd$fOfL!|$O!#KBG!xZB!vf@HQ3G!$&=/5IQ4bO3Q5JO3!#K8A!vs%!{9-S!#t-%S5Y!|,$e!zz-O2Q1SQ5Y!v7&ZO2O3!vg%f0fOO1!v2MO6!t>&5FQ5R!#^x+SQ5!$B^%5[!|v6!~v%1LfI!#F$%!sP$]!}3/!~4+I!#C\1JO2S5!#Rb$5!#QD3LQ5N!~b'[O2S5`!#CN3!#VZ$!~>$!#Pe,U!sY%!#Pn~!#Pn%UQ3^Q3M!#PPB2W!#P2NS5a!#]-~Q!#j[,5U!~9IS5b!#\W&EQ5W!}e5S5c!$+W%<fPO2S5dfPfM!}HOS5eO4!$G|%5`O2g02<E!#g}&LQ5]!yO,5!#BH&fO2S5gO2S5hO2S5iQ1ZQ5hQ!#Da$jg02<`Q5]Q5!$I@&!sW%k!$I@,!#3`&KO2S5l!s}&!$M~,!zj+!sL$LO2S5n!sL&oO2S5p!$Iu15q!$Iu0!s`'MO2S5r!s`&s!$J235t!$J20!{[%sO2S5u!$J=15v!y3~BQ!#A}J!#n{-4c!#Au%w!#A\V5L!#mS'Q4df1O!#8^;ZQ1LfR!#3l%x!#Rn$5xfF!#AIZQ5kQ5qQ5tQ!vsI!vpY!#3HF!#sy'5y!}R,y!veCS5!#W^$Z!#E:%!s0&!#~T1S5{f0!{03SO2S5|!zN&}O2S5~f9O2!vfYS60O4g02=A!||&5=Q60g006F!#O5&6Q1?O1S61O1S62Q5f!wB05a!w]_!#5_f!#kgE62!#kg$!#B''!#kgPEQ14Q6!#A9$!#I\9Q1<fSO2fSfP!#I\[5!sn$!x[$62O2S63Q5gO2!#5W&mO2S64!#5W+5o!#5B'!#3p/000S65!#4z8N!#Bd&66!#4w367!#4w566O2S68!#4w169!xK1!to%<O2S6:!to-<!to,=!to3;!to05<!t]5<!t]0!sh0!sF$=!tF&!xK$!tC+!s4$!tC%63!tC1!t@062!t@3!t=0!sb0!sC$!$%_>!#Ge&!s%-2lQ2mQ2n!$R}&!$Rm030!$Rm-tQ2xO1S6>O2S6?!$SY+!$ZP'{Q!$S,&Q35O2!|>'O3!|@,!$Rq$;f!s1+9Q10f5O2f3!#AO&O4O4!#5H`!$Iy,61!tN%VQ3!|c'!$'^C!t&@P!#HD23ZQ3OO3S6@Q!$SN+!%+>&O2S6A!#H\,!$,$z6A!t1+Y!t6]!$OIC!vf$[!#Nx+!$Pto9O6!wBE^Q!$PY'!$PVJ5w!s]$!ws%J!$P/0AO1O3S6B!wi+!$Ow&!#6xG9!s+$:!s+$;i2L4__x5!s4$L!#7@%B012=!s+$!$N2:0Q14Q63!$@j'0f4Q1MQ3hf5!%%p$!#[$&6O2f7O!$M}&4f5Q1FO2!s7%;Q1[!#3V%MQ4d!$NW$ef6Q5=O!$/?4!s+5!#8s&!$N#4L!#93$!s+$!$N,2WO!$/o&X!tK&cfW!#Ar$6!$Hj$Q6CfWfX!#>Y2X!#8,%O2Q1L!sY+Df=fFfGfUfOO=!#::Xi2M!$MV$8!s6$Mi2N!s6%9!s6$Ni2O7!$N~$!#MC$Oi2P!s7&!#Q|$P!s+$HO5O4Q13Q5iQ5jO2!$;=,r!#Px%!#QF$J!u1&!$-Z+5!#}y$6FO1S6G!wF$Q!#P_&f0!#Q]+KO2S6H!s['nO2S6IO2S6J!#QY+!sY$J!#T<%6!$0w&c!tC+K!%-L$2=mS6!#}c+O1g02>h!s61?Z!s0$O3S6M!u7,3nO2Q5pO2S6NQ6J!tk+!tA&3n!tA%3mO2S6OO2S6PQ6IO2Q!#uq&!#r5'i2Q1a!s1$QS6QQ!#u}+!sF&g02@!$aQ$2A!#Vt$!#sm'!{q/f1f!s0,!%=o$2A`!$v~%6R!uA$BAS6S!s9%i2R2y'n011220003001012R!s'$!sm-6S!$JY%2qQ6RO1!sW9i2S2x!ss%3!sB,S!s'$!wX$!$J8%S6TQ1eQ1Sg01[?S6U!w,-BbS6VO9O2S6WQ4xO4S6XQ4yQ6QQ6XQ!#xQ+!v4&Q4xQ4{O4S6YO3Q1LQ6HQ6PQ!#v322Q6WQ!#yp36WO4Q1Mg02CK!vp2!tp'Q!tk,Q6Vg02D6O:Q1R!#u/%1RO2fKQ6Of0O;Q6IQ6I!s@&6IO2O:O!#5A$Kf9Q64Q65Q67Q!#B016:Q6;Q6<Q6=!#]yv!#<U$5IQ5JO3Q3GQ5H!#]nRMQ1\Q5ZO2Q5Y!#]L,V!#]LN!s+$!#3h%!s+$M!s+$N!t21mO2Q5l!%:J+!s<%oO2S6ZQ5nO3Q!}\0Q!}@/1LfL!~4&[O2S6\Q5uO2S6]!}J36[!~e+!sW'!#]r$6_!#3R&rO2S6`O2!yg$!s<'!t\&sO2S6aO2S6bO2Q!#}4?1L!~E5!#G;&c!~@5!sa-O4S6d!{]$cQ6dQ!{C&O4Q6_!yv'_O2Q6`Q6b!{S6!tR/N!tR4!#:j%S6e!tR42!tR2f!tR$eQ6f!}142!}1'O3Q1NO4!vW$!{{%OO2Q5rQ6aQ!$#`/Q!$#[&6aQ5r!$#[$O;!|1+!#b0'eQ1]!#6R%g!se+Q!x7%6_f0!#dj$0120!#d&&L!sA$P!xF%5p!#8~,Q6]f0!sU,eQ10!sG&!sD$5pQ5pO3g01>j!xX$]Q6\Q6^!#LV&!x[$!%#:,66O!#\c05XO2S6i!#La2j!#NR8P!#=K%S6k!#Ls4l!#NR6kO2S6m!#L~2n!#3HR!#wuu!#3|@Z!$Kh1S6o!#Y%+!sz96o!#o+W5KQ1Zf0!xj$O2Q!#o-$4FQ1Z!$kE%!#nzD]Q6C!#Bf$6C!#nh%Q6CfG!#U5Z!#57/6hQ6jQ6lQ!w|?!#8:,!x0/1!w|9!#O\,2O2f!#j,'!#OZ-!#8bD3_!s/&6@Q3J!#Q$$!#NU1OQ5w!$rT%!#9'G!s+$9!u,&!#7j+!#6x%!wk&!#ar$!#73%1]!#7e$!~4$!sA%3!wk-9f0Q6CQ6D!#^3Z!wQ/!#pH'6\!#8#&]!%M0-!#9=&M!#8d%pO2S6q!#953p!#95'!sO%!uD%!sp/6iQ6iO3g00nJS6r!#C;$D]S6sg00oGS6tg02E<S6u!#?V&g00nhS6vQ1!%6}$O2S6wQ6sfOQ!s;&\O2S6xO2S6yO2S6z!s>%g00ofS6{Q6{!#3f-O2S6|O2Q6s!s%$t!sk'QO2!s4$uQ6yQ6xO2g02E[fO!s2$!{]%!t1$}Q6|O2S6~Q6~Q!$;M&!#:C&!#:R/f0!t&&!tR+Q!tR+O1i2T1f!y'$T!tW$zO1S70!s1$}O1S71Q!v<$!t',70!s%$1Q4|Q6Q!sA06Qf0!u3$!v6$P!u%'1!t,-sQ3eQ6QQ6sO2O6Q!$=V,!sj'sQ6zQ6}f1O6O6!sI/71Q6|Q6|!#8q%6|!$:]$i2U2H!#7H$U!s+$Hf0!#A,%!s0-!#9t%6g!vo$F=!#:%$Q5p!#9=&oO2S7!#]P,5s!#9='!#_W/000S73!#^m0X!#8x37!#]V1i!#8m175!#E7S!#v^Ag00jJ!#YNUOQ3GQ3U!#8T&6!$HKB]Q1!%Ut$jn!uH%!#w7N!~U;Q72Q73Q74Q!v7V5zQ!#k_6W!{K+f=!#4Ig5O6!#>1&ZO2g010b!#Fz$!u4`!#{}cV!$,;+!#{}<d!wl~!wlJbQ!#zx,WO2fWfT!#=TfO4O6!xN&H!#Dc'6F!#W&+JO!#D8'lO2O2!$&n'6NQ!#;J+cQ1rQ6]O1Q5=O2!#Eg+g02F^!sQ$!yu%5Q19O1S76O2S77!#@\%ZQ6NQ!s4$14Q77Q6N!#@w'ZQ6]!sA0]!ts+!#Y_'6qQ68O2S78!tM&Q78!%`b$ZQ78!sd&!$'Q&!#;J'N!#B-&6iO2S79!uC/f0!#}R$7:!sY0O!sY+mO2S7;!u['S7<Q4>Q79Q5!#l6&5XO2S7=!#G~,kO!#}c9QO2S7>!#;F$7?O2S7@!#6/2A!#H;8RO2S7B!s`&C!#6D4D!#H>57CO2S7E!#6O2F!u-&7>O2S7G!u-,7B!u-25|O!#ac1S7H!tn4TfTO2S7I!tc5J!tc7IO2S7K!tc3L!|5I!u/%!yh$M!u/-!#L7+77!u#3N!u#07!#sF47O!tu0!sh0!sF$P!#}#e!#K@^6B!#}A&7!s'$R!#KC'7R!#}FC7!%Tz$!#Jy+!#g$$!#Jv-!{f%T!#Ju0S7Uf!|T1]!{y'!{;2^!#AZ+2S7VfC!#9:f!s+$O!s+$Pi2V!#ej%!t#%Vi2W!s7&!#5l$W!$X<$79O1S7Wg01WES7XQ79Q7=Q7AQ7DQ7FQ7GQ7HQ7JQ!z'J7MQ7NQ7OQ!xo1!#Q4\!#PrE!#nI-9O1O3S7Y!xk+Z!#pmB!$/o-!z/<7Z!$vaM!#QO%Zf0!#6Z%3Q4F!%|X$!#nE&!#zV$f!|G%O!#mq2!$/s17V!#7\%Vf?fCO!%:d$!y?l!s+$V!s+$WO2O6!#Fc+!#9I%78!#8n+M!z}$]!{d&[Q79O2S7\Q7<!yLw!yIC!#R@EZ!#R#%!$On$6B!$Bz$6B!#RK0!$||'6BO3Q3Z!$C@TMf!#]M$SQ5=!$`J,7!vI'!~N$MQ7[!#]S&!#dq$Q7!#drg!s+$!x>6!#R6+79Q!tR$7\!${p,Q7;!s<$S7_!uA,!#=j1P!#4o&7@O2S7`O!$CC1cQ7;!#qW3!sM-4>!sG%!$'F&k!$'F-7?!#9z+E!{m1!#Lq0}!$'F?5~!#9t0!#;9&B!t:/5|!t:,K!t:>!#7F$UO2S7a!tD@!#=1%a!}w0!sK$!{X^7SQ!#9:3^!#9:9_!#9:,fD!#97r!y^/O3!xW$_!xW$g02GC!yQ$!{C$3O6!{@%Q7;O2f0O!|1%UQ7Wg02Gh!#9HV!v<0!#cVr!#3<>7Y!%2807b!$&|Y40Q7!$-&/!sM97b!sM$!#9QR4Q77!$>G$3f2Q7T!#9Q'77!#9Q+!$$D7!$:#22Q7V!#9Q~!#9Q9n21110000102!s/$!s'$i2X1o!sU$XQ6Jf0O6i2Y2EQ!s9$YQ1qQ6G!$s,&ISQ6GO1O6i2Z1R!sH$Zi2[2P!tD%[!$[`$Q5!&5C$P3!s3%Q5e!zo%c!$RJ&!zo+HQ5?g01DlQ57O1!#a`'!$fX12M!$e'De!$ev&F!t,01tQ5BO1g01FSS7cQ5B!$A'I!$A-g!sH:!%:8C!$\7H!%9@e4EQ!%8p/!#5<&2O2S7d!#O'%e!#7j$7e!#5i%!{D;!s+$!%8{%N!%8{-NO2fNfKfFO5S7!%[Q$!{UHS7gO2O6Q23!$ln&g01H@S7h!s6%Q7g!yo$5>Q4>Q4^Q5=!#qXU!xX~!xXE!#[QF!#~x&S7i!y,BH!#NC/!y,l7dO2S7j!xs$d!#59A!xs/P!xs%!$WU$fHO5S7k!xlM!s+$!$HH&3O6Q24Q4^O1g02K<!s0$O6Q1r!s0$Q7XQ4^!xk0!#:mH!xk~!xkE!x>I!#Mn'!x>f!x3+!#Lq@!x3%Q!wt\2O6Q4UQ7hQ1TfG!#6p~!#6pj!wQI!#6pn!wQ+!#6SFQ!#65N!|;%7Q4YQ4dO2g019c!$5x'4YQ1!$d0G!#i<f!$x>%aO2!#iDC_!%7OO!u6~!u6/4!%9u&S7l!#pS<U!u1t1!$+b~!$+b8b!$+b+7m!#`E+m!#`EDnQ!#`E0!&Mh+!$+='b!#Nm18S7of0Q6pfA!#MXNO6!#m,+Q29g01[\O6Q4Mg02LgQ12fFQ4L!y3i!#=E[!#vv'Q7l!%@F>V!$ntO7p!yO~!yO]!~A+Y!~A+O7S7q!yW,q!yWEr!yW-4f!ss&!yW+4f1!s8&!yW1sf0fMfE!yVO!vaH7nQ!z[%[f@!z[S!#L,83f!%Mz$!%U>:4P!#L,&~Q4T!#L,0cQ4!$xH$!s;-20!%b_%g02NU!s2&O6Q1ufDQ1<!sR1Ag02P?Q12fCQ2?Q!y^J7rQ!w#$JfB!w#|5\!#}[P!w#%{!&Bu$!#OK21pO1Q7cQ1p!%5IR!wk$!s%'!$aJ2!$a4'tQ6>O1S7t!#b@$u!sG&6?!$at/31Q2y!$aT'32Q33!$aK$!$aM&!t-3p!s+$rQ7u!&6e17tO2!t%4{O3!$bE:!$bG-<!~ODR!#YWY3W!~qBP!#A\1!#lvCS!tX[!#7/EF!#?['`!#[[D!swGc!sw+!sS@c!#DY5!$_=VQ!zX/!&,Z$3jQ1Zf4!#bz'H!#oD+!x}$k!#]''12Q3l!#Tg$3l!#E:8!#EF6!$^E/f0Q6KfJQ6EfKf9f:fHfBO8!}hM!s+$!#J2-!&YA'BfAO3S7vO1g02Qj!s9&g02SW!s2&!#4XRI!#?1P!t&1!sv-!t6/!#Be~!#Be9!$f`+S7w!#<4+w!yTCQ!#Bb1R!#Bb3R!#<12f0fH!#;%RS7xO4O6g02U@Q!x,&V`!wy+!sC$!#;K&J!sG$!$1&+A!#jk/TfB!#jc$O3ei2\2ET!u?$\i2]3Htl!s3$]!$^'$!#c>,12!#</%!sF$Hi2^3Hth!s3$^!sS?2!sS$_2H!t4%_i2`3HE'!s3$`i2a2_H!s2$af!&x%%i2b4pk_si2c4pk_Ei2d4pk_Tn30!%i\%1013112b12c12di2e2HE!sj$ei2f2PK!s2$fi2g1!tB%gi2h1!sH%ho").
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
