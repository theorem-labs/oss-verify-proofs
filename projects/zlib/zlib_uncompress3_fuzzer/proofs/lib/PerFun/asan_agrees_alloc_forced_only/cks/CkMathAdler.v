(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires). *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/cks/CkMathAdler.v, SHA-256
   d912908e0e8a446cd638d6396c5a380d2aea476a2c4daf3e588727e50fae8fce; only the target's name and the library's path. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/cks/CkMathAdler.v, SHA-256
   3346629f4a9505d3b95d544d58df3667d2096d2fba4ee2d0ea1e8fabd0683bf8; with the module paths of this target. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.cks Require CkTables CkModel
  ChecksumModel CkMathCrc.
Import CkTables CkModel ChecksumModel.CkXt CkMathCrc.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).


From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).

Lemma BASE_pos : 0 < BASE. Proof. unfold BASE. lia. Qed.

Lemma lo16_range : forall x, 0 <= lo16 x < 65536.
Proof.
  intros x. unfold lo16. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia.
  change (2 ^ 16) with 65536. apply Z.mod_pos_bound. lia.
Qed.

Lemma hi16_range : forall x, 0 <= hi16 x < 65536.
Proof.
  intros x. unfold hi16. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia.
  change (2 ^ 16) with 65536. apply Z.mod_pos_bound. lia.
Qed.

Lemma lo16_mod : forall x, lo16 x = x mod 65536.
Proof. intros x. unfold lo16. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. reflexivity. Qed.

Lemma hi16_div_mod : forall x, hi16 x = (x / 65536) mod 65536.
Proof.
  intros x. unfold hi16. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia.
  rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Lemma adler_comb_add : forall a b, 0 <= a < 65536 -> 0 <= b -> adler_comb a b = a + 65536 * b.
Proof.
  intros a b Ha Hb. unfold adler_comb.
  rewrite <- Z.lxor_lor by (apply land_shiftl_disj; [change (2 ^ 16) with 65536; lia | lia | lia]).
  rewrite (lxor_shiftl_add a b 16) by (change (2 ^ 16) with 65536; lia).
  change (2 ^ 16) with 65536. reflexivity.
Qed.

Lemma adler_comb_range : forall a b, 0 <= a < 65536 -> 0 <= b < 65536 -> 0 <= adler_comb a b < 2 ^ 32.
Proof. intros a b Ha Hb. rewrite adler_comb_add by lia. lia. Qed.

Lemma mod_BASE_sub : forall x, x - x / BASE * BASE = x mod BASE.
Proof. intros x. rewrite (Z.mod_eq x BASE) by (unfold BASE; lia). lia. Qed.

Lemma mod_BASE_range : forall x, 0 <= x mod BASE < BASE.
Proof. intros. apply Z.mod_pos_bound. apply BASE_pos. Qed.

Lemma adler_fold_fst_bound : forall bs a b, 0 <= a -> bytes bs ->
  a <= fst (adler_fold (a, b) bs) <= a + 255 * Zlen bs.
Proof.
  unfold Zlen. induction bs as [|x r IH]; intros a b Ha Hbs.
  - cbn. lia.
  - inversion Hbs as [|x' r' Hx Hr]; subst. rewrite adler_fold_cons.
    specialize (IH (a + x) (b + (a + x)) ltac:(lia) Hr). cbn [length]. lia.
Qed.

Lemma adler_fold_snd_bound : forall bs a b, 0 <= a -> 0 <= b -> bytes bs ->
  b <= snd (adler_fold (a, b) bs) /\
  2 * snd (adler_fold (a, b) bs) <= 2 * b + 2 * Zlen bs * a + 255 * Zlen bs * (Zlen bs + 1).
Proof.
  unfold Zlen. induction bs as [|x r IH]; intros a b Ha Hb Hbs.
  - cbn. lia.
  - inversion Hbs as [|x' r' Hx Hr]; subst. rewrite adler_fold_cons.
    specialize (IH (a + x) (b + (a + x)) ltac:(lia) ltac:(lia) Hr). cbn [length].
    rewrite Nat2Z.inj_succ. nia.
Qed.

Theorem adler_fold_bound_nmax : forall bs a b,
  0 <= a <= 2 ^ 17 -> 0 <= b <= 2 ^ 17 -> bytes bs -> Zlen bs <= NMAX ->
  0 <= fst (adler_fold (a, b) bs) < 2 ^ 21 /\ 0 <= snd (adler_fold (a, b) bs) < 2 ^ 34.
Proof.
  intros bs a b Ha Hb Hbs Hlen. unfold NMAX in Hlen.
  pose proof (adler_fold_fst_bound bs a b ltac:(lia) Hbs) as H1.
  pose proof (adler_fold_snd_bound bs a b ltac:(lia) ltac:(lia) Hbs) as H2.
  assert (0 <= Zlen bs) by (unfold Zlen; lia).
  set (n := Zlen bs) in *. set (a' := fst (adler_fold (a, b) bs)) in *.
  set (b' := snd (adler_fold (a, b) bs)) in *. clearbody n a' b'. clear Hbs bs.
  nia.
Qed.

Lemma adler_fold_snoc : forall bs ab x,
  adler_fold ab (bs ++ [x])
  = (fst (adler_fold ab bs) + x, snd (adler_fold ab bs) + (fst (adler_fold ab bs) + x)).
Proof. intros. rewrite adler_fold_app. destruct (adler_fold ab bs) as [a b]. reflexivity. Qed.


Lemma adler_blocks_0 : forall ab bs, adler_blocks 0 ab bs = ab.
Proof. reflexivity. Qed.

Lemma adler_blocks_S_front : forall n ab bs,
  adler_blocks (S n) ab bs
  = adler_blocks n (let ab1 := adler_fold ab (firstn (Z.to_nat NMAX) bs) in
                    (fst ab1 mod BASE, snd ab1 mod BASE)) (skipn (Z.to_nat NMAX) bs).
Proof. reflexivity. Qed.

Lemma adler_blocks_S : forall n ab bs,
  adler_blocks (S n) ab bs
  = let ab1 := adler_blocks n ab bs in
    let ab2 := adler_fold ab1 (firstn (Z.to_nat NMAX) (skipn (n * Z.to_nat NMAX) bs)) in
    (fst ab2 mod BASE, snd ab2 mod BASE).
Proof.
  induction n as [|n IH]; intros ab bs.
  - reflexivity.
  - rewrite adler_blocks_S_front. rewrite (IH _ (skipn (Z.to_nat NMAX) bs)).
    rewrite <- adler_blocks_S_front. cbv zeta.
    rewrite skipn_skipn. replace (n * Z.to_nat NMAX + Z.to_nat NMAX)%nat with (S n * Z.to_nat NMAX)%nat by lia.
    reflexivity.
Qed.


Lemma bytes_hd : forall bs, bytes bs -> 0 <= hd 0 bs < 256.
Proof. intros [|x r] H; [cbn; lia|]. inversion H; subst. cbn. assumption. Qed.

Theorem adler32_z_model_range : forall adler bs, bytes bs ->
  0 <= adler32_z_model adler bs < 2 ^ 32.
Proof.
  intros adler bs Hbs. unfold adler32_z_model.
  pose proof (lo16_range adler) as Ha0. pose proof (hi16_range adler) as Hb0.
  set (a := lo16 adler) in *. set (b := hi16 adler) in *.
  pose proof BASE_pos as HB.
  destruct (Z.eqb_spec (Zlen bs) 1) as [H1|H1].
  - destruct bs as [|x [|y r]]; unfold Zlen in H1; cbn [length] in H1; try lia.
    cbn [hd]. pose proof (bytes_hd [x] Hbs) as Hx. cbn [hd] in Hx.
    apply adler_comb_range; unfold csub, BASE in *;
      repeat match goal with |- context [if ?c then _ else _] => destruct c eqn:? end;
      repeat match goal with H : (_ <=? _) = true |- _ => apply Z.leb_le in H
                            | H : (_ <=? _) = false |- _ => apply Z.leb_gt in H end; lia.
  - destruct (Z.ltb_spec (Zlen bs) 16) as [H16|H16].
    + pose proof (adler_fold_fst_bound bs a b ltac:(lia) Hbs) as Hf.
      pose proof (mod_BASE_range (snd (adler_fold (a, b) bs))).
      apply adler_comb_range; unfold csub, BASE in *;
        repeat match goal with |- context [if ?c then _ else _] => destruct c eqn:? end;
        repeat match goal with H : (_ <=? _) = true |- _ => apply Z.leb_le in H
                              | H : (_ <=? _) = false |- _ => apply Z.leb_gt in H end; lia.
    + set (n := Z.to_nat (Zlen bs / NMAX)).
      destruct (skipn (Z.to_nat (NMAX * (Zlen bs / NMAX))) bs) as [|y r] eqn:Hrest.
      * assert (Hn : (0 < n)%nat).
        { apply (f_equal (@length Z)) in Hrest. rewrite length_skipn in Hrest. cbn [length] in Hrest.
          unfold Zlen, NMAX in *. subst n.
          assert (0 <= Z.of_nat (length bs) / 5552) by (apply Z.div_pos; lia). nia. }
        destruct n as [|m] eqn:En; [lia|].
        rewrite adler_blocks_S. cbv zeta.
        pose proof (mod_BASE_range (fst (adler_fold (adler_blocks m (a, b) bs)
                      (firstn (Z.to_nat NMAX) (skipn (m * Z.to_nat NMAX) bs))))).
        pose proof (mod_BASE_range (snd (adler_fold (adler_blocks m (a, b) bs)
                      (firstn (Z.to_nat NMAX) (skipn (m * Z.to_nat NMAX) bs))))).
        cbn [fst snd]. apply adler_comb_range; unfold BASE in *; lia.
      * cbv zeta.
        pose proof (mod_BASE_range (fst (adler_fold (adler_blocks n (a, b) bs) (y :: r)))).
        pose proof (mod_BASE_range (snd (adler_fold (adler_blocks n (a, b) bs) (y :: r)))).
        apply adler_comb_range; unfold BASE in *; lia.
Qed.



Lemma AMAGIC_val : AMAGIC = 4223091239536077.
Proof. reflexivity. Qed.

Lemma adler_magic_t_le : forall x, 0 <= x -> 0 <= x * AMAGIC / 2 ^ 64 <= x.
Proof.
  intros x Hx. rewrite AMAGIC_val. split; [apply Z.div_pos; lia|].
  apply Z.div_le_upper_bound; lia.
Qed.

Lemma half_sum_trick : forall x t, 0 <= t <= x -> (x - t) / 2 + t = (x + t) / 2.
Proof. intros x t Ht. rewrite <- (Z.div_add (x - t) t 2) by lia. f_equal. lia. Qed.

Theorem adler_magic_div_Z : forall x, 0 <= x < 2 ^ 64 ->
  ((x - x * AMAGIC / 2 ^ 64) / 2 + x * AMAGIC / 2 ^ 64) / 2 ^ 15 = x / BASE.
Proof.
  intros x Hx. pose proof (adler_magic_t_le x ltac:(lia)) as Ht.
  rewrite half_sum_trick by exact Ht.
  rewrite AMAGIC_val in *. unfold BASE.
  replace (x + x * 4223091239536077 / 2 ^ 64) with ((x * (2 ^ 64 + 4223091239536077)) / 2 ^ 64).
  2:{ rewrite Z.mul_add_distr_l, Z.div_add_l by lia. reflexivity. }
  rewrite !Z.div_div by lia.
  change (2 ^ 64 * 2 * 2 ^ 15) with (2 ^ 80).
  set (K := 2 ^ 64 + 4223091239536077).
  assert (HK : K * 65521 = 2 ^ 80 + 26877) by reflexivity.
  pose proof (Z.div_mod x 65521 ltac:(lia)) as Hx1.
  pose proof (Z.mod_pos_bound x 65521 ltac:(lia)) as Hx2.
  set (q := x / 65521) in *. set (r := x mod 65521) in *.
  symmetry. apply (Z.div_unique_pos (x * K) (2 ^ 80) q (q * 26877 + r * K)); subst K; lia.
Qed.

Theorem adler_magic_div : forall x, 0 <= x < 2 ^ 64 ->
  Z.shiftr (Z.shiftr (x - x * AMAGIC / 2 ^ 64) 1 + x * AMAGIC / 2 ^ 64) 15 = x / BASE.
Proof.
  intros x Hx. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2.
  apply adler_magic_div_Z. exact Hx.
Qed.


