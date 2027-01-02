(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/cjson/cjson_read_fuzzer/proofs/lib/AS/SymStepR.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 118 of its 139 lines of code are new or changed and 2249 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from lib/asan_halts_any_exit/GzFP/Spec/FpWiden.v of this fuzz target; 1 of its 139 lines of code is new or changed and 1 line of the source is left out. *)
From Stdlib Require Import ZArith Lia Bool SpecFloat.
From Flocq.Core Require Import Zaux Raux Digits.
From Flocq.IEEE754 Require BinarySingleNaN.
From LinuxProcessSemantics.Riscv Require Import Fpu.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Lemma size_digits2 : forall p, Pos.size p = digits2_pos p.
Proof. induction p as [p IH|p IH|]; cbn; [rewrite IH| rewrite IH|]; reflexivity. Qed.

Lemma digits2_bound : forall m n, 0 <= n -> Z.pos m < 2^n -> Z.pos (digits2_pos m) <= n.
Proof.
  intros m n Hn H. rewrite Zpos_digits2_pos. apply Zdigits_le_Zpower. rewrite Z.abs_eq by lia.
  change (Zpower radix2 n) with (2 ^ n). exact H.
Qed.

Lemma digits2_pos_pos : forall m, 1 <= Z.pos (digits2_pos m).
Proof. intros. lia. Qed.

Lemma digits2_shift : forall d m, digits2_pos (shift_pos d m) = (digits2_pos m + d)%positive.
Proof.
  intros d m. apply Pos2Z.inj. rewrite Pos2Z.inj_add. rewrite !Zpos_digits2_pos. rewrite shift_pos_correct.
  rewrite Zpower_pos_nat, Zpower_nat_Z, positive_nat_Z. rewrite Z.mul_comm.
  change (2 ^ Z.pos d) with (radix_val radix2 ^ Z.pos d). rewrite Zdigits_mult_Zpower by lia. reflexivity.
Qed.


Lemma decode_single_finite : forall a s m e, fp_decode fmt_single a = S754_finite s m e -> Z.pos m < 2^24 /\ -149 <= e <= 104.
Proof.
  intros a s m e. unfold fp_decode.
  set (E := fp_exp_field fmt_single a). set (M := fp_man_field fmt_single a).
  assert (HE : 0 <= E < 256).
  { subst E. unfold fp_exp_field. change (fp_ew fmt_single) with 8. rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. }
  assert (HM : 0 <= M < 2^23).
  { subst M. unfold fp_man_field. change (fp_mw fmt_single) with 23. rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. }
  clearbody E M.
  change (fp_emin fmt_single) with (-149). change (fp_mw fmt_single) with 23. change (Z.ones (fp_ew fmt_single)) with 255. change (Z.shiftl 1 23) with 8388608.
  destruct (Z.eqb_spec E 0) as [E0|E0].
  - destruct M as [|pm|pm] eqn:EM; intros H; inversion H; subst. lia.
  - destruct (Z.eqb_spec E 255) as [E1|E1].
    + destruct (M =? 0); intros H; discriminate H.
    + destruct (8388608 + M) as [|pm|pm] eqn:EM; intros H; inversion H; subst. lia.
Qed.


Lemma round_exact_widen : forall md s m e, Z.pos m < 2^24 -> -149 <= e <= 104 ->
  exists mz, fst (round_exact fmt_double md s m e) = S754_finite s mz (Z.pos (digits2_pos m) + e - 53)
             /\ digits2_pos mz = 53%positive.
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
  exists mz. split; [| exact DZ].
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


Definition d_exp' (d : Z) : Z := ((d mod 2^64) / 2^52) mod 2^11.

Lemma digits53_range : forall mz, digits2_pos mz = 53%positive -> 2^52 <= Z.pos mz < 2^53.
Proof.
  intros mz H. pose proof (Zdigits_correct radix2 (Z.pos mz)) as C. rewrite <- Zpos_digits2_pos, H in C.
  rewrite Z.abs_eq in C by lia. exact C.
Qed.

Lemma exp_of : forall sbit E r, (sbit = 0 \/ sbit = 1) -> 0 <= E <= 2047 -> 0 <= r < 2^52 ->
  let d := sbit * 2^63 + E * 2^52 + r in 0 <= d < 2^64 /\ d_exp' d = E.
Proof.
  intros sbit E r Hs HE Hr. cbv zeta. split; [destruct Hs as [-> | ->]; lia|].
  unfold d_exp'. rewrite (Z.mod_small (sbit * 2 ^ 63 + E * 2 ^ 52 + r) (2^64)) by (destruct Hs as [-> | ->]; lia).
  replace ((sbit * 2 ^ 63 + E * 2 ^ 52 + r) / 2 ^ 52) with (sbit * 2048 + E)
    by (apply Z.div_unique with r; [left; lia| destruct Hs as [-> | ->]; lia]).
  symmetry. apply Z.mod_unique with sbit; [left; lia| lia].
Qed.

Lemma encode_double_normal : forall s mz ez, digits2_pos mz = 53%positive -> -1074 <= ez <= 971 ->
  let d := fp_encode fmt_double (S754_finite s mz ez) in 0 <= d < 2^64 /\ d_exp' d = ez + 1075.
Proof.
  intros s mz ez DZ Hez. pose proof (digits53_range mz DZ) as R. cbv zeta. unfold fp_encode.
  rewrite size_digits2, DZ. change (fp_prec fmt_double) with 53. change (Z.pos 53 <? 53) with false. cbv iota.
  change (fp_emin fmt_double) with (-1074). change (fp_mw fmt_double) with 52. change (fp_ew fmt_double) with 11.
  rewrite !Z.shiftl_mul_pow2 by lia. change (52 + 11) with 63.
  replace ((if s then 1 * 2 ^ 63 else 0) + (ez - -1074 + 1) * 2 ^ 52 + (Z.pos mz - 1 * 2 ^ 52))
    with ((if s then 1 else 0) * 2^63 + (ez + 1075) * 2^52 + (Z.pos mz - 2^52)) by (destruct s; lia).
  apply exp_of; [destruct s; lia| lia| lia].
Qed.


Theorem widen_range : forall md a,
  let d := fst (fp_convert fmt_single fmt_double md a) in
  0 <= d < 2^64 /\ (d_exp' d = 2047 \/ d_exp' d < 1151).
Proof.
  intros md a. cbv zeta. unfold fp_convert.
  assert (NAN : 0 <= fp_canonical_nan fmt_double < 2^64 /\ d_exp' (fp_canonical_nan fmt_double) = 2047) by (vm_compute; repeat split; congruence).
  assert (ZER : forall s, 0 <= fp_encode fmt_double (S754_zero s) < 2^64 /\ d_exp' (fp_encode fmt_double (S754_zero s)) = 0)
    by (intros [|]; vm_compute; repeat split; congruence).
  assert (INF : forall s, 0 <= fp_encode fmt_double (S754_infinity s) < 2^64 /\ d_exp' (fp_encode fmt_double (S754_infinity s)) = 2047)
    by (intros [|]; vm_compute; repeat split; congruence).
  destruct (fp_is_nan fmt_single a); cbn [fst].
  - destruct NAN as [R E]. split; [exact R| left; exact E].
  - destruct (fp_decode fmt_single a) as [s|s| |s m e] eqn:DEC; cbn [fst].
    + destruct (ZER s) as [R E]. split; [exact R| right; rewrite E; lia].
    + destruct (INF s) as [R E]. split; [exact R| left; exact E].
    + destruct NAN as [R E]. split; [exact R| left; exact E].
    + destruct (decode_single_finite a s m e DEC) as [Hm He].
      destruct (round_exact_widen md s m e Hm He) as [mz [ER DZ]].
      unfold enc. cbn [fst]. rewrite ER.
      pose proof (digits2_bound m 24 ltac:(lia) Hm) as D24.
      destruct (encode_double_normal s mz (Z.pos (digits2_pos m) + e - 53) DZ ltac:(lia)) as [R E].
      split; [exact R| right; rewrite E; lia].
Qed.


Theorem widen_range3 : forall md a,
  let d := fst (fp_convert fmt_single fmt_double md a) in
  0 <= d < 2^64 /\ ((d = 0x7ff0000000000000 \/ d = 0xfff0000000000000 \/ d = 0x7ff8000000000000) \/ d_exp' d < 1151).
Proof.
  intros md a. cbv zeta. destruct (widen_range md a) as [R [E|E]]; (split; [exact R|]); [|right; exact E]. left.
  revert R E. unfold fp_convert.
  assert (NAN : fp_canonical_nan fmt_double = 0x7ff8000000000000) by (vm_compute; reflexivity).
  assert (INF : forall s, fp_encode fmt_double (S754_infinity s) = if s then 0xfff0000000000000 else 0x7ff0000000000000) by (intros [|]; vm_compute; reflexivity).
  assert (ZER : forall s, d_exp' (fp_encode fmt_double (S754_zero s)) = 0) by (intros [|]; vm_compute; reflexivity).
  destruct (fp_is_nan fmt_single a); cbn [fst].
  - intros _ _. right; right; exact NAN.
  - destruct (fp_decode fmt_single a) as [s|s| |s m e] eqn:DEC; cbn [fst].
    + intros _ E. rewrite ZER in E. discriminate E.
    + intros _ _. rewrite INF. destruct s; [right; left | left]; reflexivity.
    + intros _ _. right; right; exact NAN.
    + intros _ E. exfalso.
      destruct (decode_single_finite a s m e DEC) as [Hm He].
      destruct (round_exact_widen md s m e Hm He) as [mz [ER DZ]].
      unfold enc in E. cbn [fst] in E. rewrite ER in E.
      pose proof (digits2_bound m 24 ltac:(lia) Hm) as D24.
      destruct (encode_double_normal s mz (Z.pos (digits2_pos m) + e - 53) DZ ltac:(lia)) as [_ E']. rewrite E' in E. lia.
Qed.
