(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia Bool SpecFloat.
From Flocq.Core Require Import Zaux Raux Digits.
From LinuxProcessSemantics.Riscv Require Import Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Spec Require Import FpWiden.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
Open Scope Z_scope.

(** FpWiden's [round_exact_widen], with its mantissa. *)
Lemma round_exact_widen_eq : forall md s m e, Z.pos m < 2^24 -> -149 <= e <= 104 ->
  fst (round_exact fmt_double md s m e)
  = S754_finite s (shift_pos (53 - digits2_pos m) m) (Z.pos (digits2_pos m) + e - 53).
Proof.
  intros md s m e Hm He.
  pose proof (digits2_bound m 24 ltac:(lia) Hm) as D24. assert (D1 : 1 <= Z.pos (digits2_pos m)) by lia.
  unfold round_exact. change (fp_prec fmt_double) with 53. change (fp_emax fmt_double) with 1024.
  set (dg := Z.pos (digits2_pos m)) in *.
  assert (FE : fexp 53 1024 (dg + e) = dg + e - 53).
  { unfold fexp, SpecFloat.emin. lia. }
  rewrite FE.
  assert (SA : shl_align m e (dg + e - 53) = (shift_pos (53 - digits2_pos m) m, dg + e - 53)).
  { unfold shl_align. replace (dg + e - 53 - e) with (Z.neg (53 - digits2_pos m)); [reflexivity|].
    subst dg. rewrite <- Pos2Z.opp_pos. rewrite Pos2Z.inj_sub by lia. lia. }
  rewrite SA.
  set (mz := shift_pos (53 - digits2_pos m) m).
  assert (DZ : digits2_pos mz = 53%positive).
  { subst mz. rewrite digits2_shift. lia. }
  unfold round_aux. change (fp_prec fmt_double) with 53. change (fp_emax fmt_double) with 1024.
  assert (ZD : Zdigits2 (Z.pos mz) = 53) by (cbn [Zdigits2]; rewrite DZ; reflexivity).
  assert (SHR : forall l, shr_fexp 53 1024 (Z.pos mz) (dg + e - 53) l = (shr_record_of_loc (Z.pos mz) l, dg + e - 53)).
  { intros l. unfold shr_fexp. rewrite ZD.
    replace (fexp 53 1024 (53 + (dg + e - 53)) - (dg + e - 53)) with 0 by (unfold fexp, SpecFloat.emin; lia).
    reflexivity. }
  rewrite SHR. cbn [shr_record_of_loc loc_of_shr_record shr_m shr_r shr_s].
  assert (CH : BinarySingleNaN.choice_mode (flocq_mode md) s (Z.pos mz) loc_Exact = Z.pos mz) by (destruct md; reflexivity).
  rewrite CH. rewrite SHR. cbn [shr_record_of_loc shr_m].
  replace (dg + e - 53 <=? 1024 - 53) with true by (symmetry; apply Z.leb_le; lia).
  reflexivity.
Qed.

(** The digit count of a positive between two powers of 2. *)
Lemma digits2_between : forall p n, 0 <= n -> 2 ^ n <= Z.pos p < 2 ^ (n + 1) -> Z.pos (digits2_pos p) = n + 1.
Proof.
  intros p n Hn H. rewrite Zpos_digits2_pos. apply Zdigits_unique. rewrite Z.abs_eq by lia.
  change (Zpower radix2 (n + 1 - 1)) with (2 ^ (n + 1 - 1)). change (Zpower radix2 (n + 1)) with (2 ^ (n + 1)).
  replace (n + 1 - 1) with n by lia. exact H.
Qed.

Lemma digits2_range : forall p, 2 ^ (Z.pos (digits2_pos p) - 1) <= Z.pos p < 2 ^ Z.pos (digits2_pos p).
Proof.
  intros p. pose proof (Zdigits_correct radix2 (Z.pos p)) as C. rewrite <- Zpos_digits2_pos in C.
  rewrite Z.abs_eq in C by lia. exact C.
Qed.

(** A double's encoding from a 53-digit mantissa. *)
Lemma encode_double_53 : forall s mz ez, digits2_pos mz = 53%positive ->
  fp_encode fmt_double (S754_finite s mz ez)
  = (if s then 2 ^ 63 else 0) + (ez + 1075) * 2 ^ 52 + (Z.pos mz - 2 ^ 52).
Proof.
  intros s mz ez DZ. unfold fp_encode.
  rewrite size_digits2, DZ. change (fp_prec fmt_double) with 53. change (Z.pos 53 <? 53) with false. cbv iota.
  change (fp_emin fmt_double) with (-1074). change (fp_mw fmt_double) with 52. change (fp_ew fmt_double) with 11.
  rewrite !Z.shiftl_mul_pow2 by lia. change (52 + 11) with 63.
  destruct s; lia.
Qed.

Lemma shift_pos_mul : forall d p, Z.pos (shift_pos d p) = Z.pos p * 2 ^ Z.pos d.
Proof.
  intros d p. rewrite shift_pos_correct, Zpower_pos_nat, Zpower_nat_Z, positive_nat_Z. lia.
Qed.

(** RISC-V fcvt.d.s on a single's bits (any rounding mode: widening is exact) is GzioHarness's [f32_to_f64]. *)
Lemma convert_f32_to_f64 : forall md b, 0 <= b < 2 ^ 32 ->
  fst (fp_convert fmt_single fmt_double md b) = f32_to_f64 b.
Proof.
  intros md b Hb.
  assert (HE : fp_exp_field fmt_single b = Z.shiftr b 23 mod 256).
  { unfold fp_exp_field. change (fp_mw fmt_single) with 23. change (fp_ew fmt_single) with 8.
    rewrite Z.land_ones by lia. reflexivity. }
  assert (HM : fp_man_field fmt_single b = b mod 8388608).
  { unfold fp_man_field. change (fp_mw fmt_single) with 23. rewrite Z.land_ones by lia. reflexivity. }
  assert (HS : fp_sign_bit fmt_single b = (Z.shiftr b 31 mod 2 =? 1)).
  { unfold fp_sign_bit. change (fp_mw fmt_single + fp_ew fmt_single) with 31.
    rewrite Z.shiftr_div_pow2 by lia. rewrite <- Z.testbit_spec' by lia. destruct (Z.testbit b 31); reflexivity. }
  assert (SR : 0 <= Z.shiftr b 31 mod 2 < 2) by (apply Z.mod_pos_bound; lia).
  assert (ER : 0 <= Z.shiftr b 23 mod 256 < 256) by (apply Z.mod_pos_bound; lia).
  assert (MR : 0 <= b mod 8388608 < 8388608) by (apply Z.mod_pos_bound; lia).
  assert (SGN : forall t : bool, t = (Z.shiftr b 31 mod 2 =? 1) ->
                  (if t then 2 ^ 63 else 0) = Z.shiftl (Z.shiftr b 31 mod 2) 63).
  { intros t ->. rewrite Z.shiftl_mul_pow2 by lia.
    destruct (Z.eqb_spec (Z.shiftr b 31 mod 2) 1) as [E1|E1]; [rewrite E1; reflexivity|].
    replace (Z.shiftr b 31 mod 2) with 0 by lia. reflexivity. }
  assert (INF : forall t, fp_encode fmt_double (S754_infinity t) = (if t then 2 ^ 63 else 0) + 2047 * 2 ^ 52)
    by (intros [|]; vm_compute; reflexivity).
  assert (ZER : forall t, fp_encode fmt_double (S754_zero t) = if t then 2 ^ 63 else 0)
    by (intros [|]; vm_compute; reflexivity).
  unfold fp_convert, f32_to_f64. cbv zeta.
  unfold fp_is_nan, fp_is_snan, fp_decode. cbv zeta.
  rewrite HE, HM, HS. clear HE HM HS.
  change (Z.ones (fp_ew fmt_single)) with 255. change (fp_emin fmt_single) with (-149).
  change (fp_mw fmt_single) with 23. change (Z.shiftl 1 23) with 8388608.
  set (s := Z.shiftr b 31 mod 2) in *. set (e := Z.shiftr b 23 mod 256) in *. set (m := b mod 8388608) in *.
  clearbody s e m.
  destruct (Z.eqb_spec e 255) as [E255|E255].
  - (* infinities and NaNs *)
    subst e.
    destruct (Z.eqb_spec m 0) as [M0|M0].
    + subst m. replace (255 =? 0) with false by reflexivity. cbn [andb negb]. cbv beta iota. cbn [fst].
      rewrite INF, (SGN _ eq_refl). rewrite !Z.shiftl_mul_pow2 by lia. lia.
    + cbn [andb negb]. cbv beta iota. cbn [fst]. vm_compute. reflexivity.
  - cbn [andb]. cbv beta iota.
    destruct (Z.eqb_spec e 0) as [E0|E0].
    + subst e. destruct m as [|p|p]; [| | lia].
      * (* zeros *)
        replace (0 =? 0) with true by reflexivity. cbv beta iota. cbn [fst].
        rewrite ZER, (SGN _ eq_refl). reflexivity.
      * (* subnormal singles, normal doubles *)
        replace (Z.pos p =? 0) with false by reflexivity. cbv beta iota.
        unfold enc. cbn [fst]. rewrite round_exact_widen_eq by lia.
        pose proof (digits2_bound p 24 ltac:(lia) ltac:(lia)) as D24.
        rewrite encode_double_53 by (rewrite digits2_shift; lia).
        rewrite (SGN _ eq_refl). rewrite shift_pos_mul.
        rewrite Pos2Z.inj_sub by lia.
        set (d := Z.pos (digits2_pos p)) in *.
        pose proof (digits2_range p) as DR. fold d in DR.
        assert (LG : Z.log2 (Z.pos p) = d - 1)
          by (apply Z.log2_unique; [lia | replace (Z.succ (d - 1)) with d by lia; exact DR]).
        rewrite LG. rewrite !Z.shiftl_mul_pow2 by lia.
        replace (Z.pos 53 - d) with (52 - (d - 1)) by lia.
        assert (P2 : 2 ^ 52 = 2 ^ (d - 1) * 2 ^ (52 - (d - 1))) by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
        rewrite P2. nia.
    + (* normal singles *)
      assert (PM : 8388608 + m = Z.pos (Z.to_pos (8388608 + m))) by (rewrite Z2Pos.id by lia; reflexivity).
      rewrite PM. cbv beta iota.
      unfold enc. cbn [fst]. rewrite round_exact_widen_eq by (try rewrite <- PM; lia).
      assert (D24 : Z.pos (digits2_pos (Z.to_pos (8388608 + m))) = 24)
        by (apply (digits2_between _ 23); [lia | rewrite <- PM; lia]).
      rewrite encode_double_53 by (rewrite digits2_shift; lia).
      rewrite (SGN _ eq_refl). rewrite shift_pos_mul. rewrite <- PM.
      rewrite Pos2Z.inj_sub by lia. rewrite D24.
      rewrite !Z.shiftl_mul_pow2 by lia.
      replace (Z.pos 53 - 24) with 29 by reflexivity.
      replace (2 ^ 29) with 536870912 by reflexivity. replace (2 ^ 52) with 4503599627370496 by reflexivity.
      lia.
Qed.

Lemma f32_one_bits : f32_to_f64 F32_ONE = 4607182418800017408.
Proof. vm_compute. reflexivity. Qed.
