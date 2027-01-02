(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* pc-inflate            (F2, ruled by                     /       ): the byte-exact InflateState.iadler32_upd against the
   C's adler32_z (AdlerModel.adler32_z_spec: equal for ANY adler value on a non-NULL buffer), against adler32_model
   (equal on a canonical adler value), and its range. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZChecksum
  ubsan_halts.ZlibSpec.zmodel.ZChkArith ubsan_halts.ZlibSpec.zmodel.ZChkAdl ubsan_halts.ZlibSpec.zmodel.AdlerModel
  ubsan_halts.ZlibSpec.zmodel.InflateState.
Import ListNotations.
Local Open Scope Z_scope.

(** the walks' form: the C's adler32_z on the bytes, whatever the adler value *)
Lemma iadler32_upd_spec : forall a P d, P <> 0 -> iadler32_upd a (bZ d) = adler32_z_spec a P d.
Proof.
  intros a P d HP. unfold iadler32_upd, adler32_z_spec, csub, lo16, hi16.
  replace (P =? 0) with false by (symmetry; apply Z.eqb_neq; exact HP).
  destruct d as [|b [|b1 d]]; [reflexivity| |
    replace (Z.of_nat (length (b :: b1 :: d)) =? 1) with false by (symmetry; apply Z.eqb_neq; cbn [length]; lia); reflexivity].
  cbn [bZ map]. replace (bnth [b] 0) with (bv_unsigned b) by reflexivity.
  rewrite (Z.mod_small (bv_unsigned b) (2 ^ 8)) by (pose proof (u8_range b); lia). reflexivity.
Qed.

Lemma iadler32_upd_range32 : forall a bs, 0 <= iadler32_upd a bs < 2 ^ 32.
Proof.
  intros a bs. unfold iadler32_upd.
  pose proof (Z.mod_pos_bound a (2 ^ 16) ltac:(lia)) as H1.
  pose proof (Z.mod_pos_bound a (2 ^ 32) ltac:(lia)) as H2.
  assert (H3 : 0 <= (a mod 2 ^ 32) / 2 ^ 16 < 2 ^ 16)
    by (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  assert (L : forall lo hi, 0 <= lo < 2 ^ 16 -> 0 <= hi < 2 ^ 16 -> 0 <= Z.lor (hi * 2 ^ 16) lo < 2 ^ 32).
  { intros lo hi Hlo Hhi. rewrite <- Z.shiftl_mul_pow2 by lia. rewrite combine_lor by lia.
    rewrite <- Z.add_nocarry_lxor.
    - rewrite Z.shiftl_mul_pow2 by lia. lia.
    - rewrite Z.land_comm. apply land_shiftl_disj; [change (2 ^ 16) with 65536; lia| lia| lia]. }
  assert (MB : forall z, 0 <= z mod ABASE < 2 ^ 16)
    by (intros z; pose proof (Z.mod_pos_bound z ABASE ltac:(unfold ABASE; lia)); unfold ABASE in *; lia).
  destruct bs as [|x [|y bs]].
  - cbn [adl_raw]. apply L; apply MB.
  - pose proof (Z.mod_pos_bound x (2 ^ 8) ltac:(lia)) as Hx. cbv zeta.
    destruct (Z.ltb_spec 65520 (a mod 2 ^ 16 + x mod 2 ^ 8)) as [A1|A1];
      [ destruct (Z.ltb_spec 65520 (a mod 2 ^ 16 + x mod 2 ^ 8 - 65521 + (a mod 2 ^ 32) / 2 ^ 16))
      | destruct (Z.ltb_spec 65520 (a mod 2 ^ 16 + x mod 2 ^ 8 + (a mod 2 ^ 32) / 2 ^ 16)) ];
      apply L; lia.
  - destruct (adl_raw (x :: y :: bs) (a mod 2 ^ 16) ((a mod 2 ^ 32) / 2 ^ 16)) as [u v].
    apply L; apply MB.
Qed.

(** on a canonical adler value and bytes, the model's old form *)
Lemma iadler32_upd_canon : forall a bs, adler_canon a -> Forall (fun x => 0 <= x < 256) bs ->
  iadler32_upd a bs = adler32_model a bs.
Proof.
  intros a bs (Ha & Hlo & Hhi) HB. unfold lo16, hi16 in Hlo, Hhi.
  assert (H1 : Z.land a 65535 = a mod 2 ^ 16) by (change 65535 with (Z.ones 16); apply Z.land_ones; lia).
  assert (H2 : Z.land (Z.shiftr a 16) 65535 = (a mod 2 ^ 32) / 2 ^ 16).
  { change 65535 with (Z.ones 16). rewrite Z.land_ones, Z.shiftr_div_pow2 by lia. symmetry. apply mod32_div16. lia. }
  unfold iadler32_upd, adler32_model. rewrite H1, H2.
  assert (MB : forall z, 0 <= z mod ABASE < 65536)
    by (intros z; pose proof (Z.mod_pos_bound z ABASE ltac:(unfold ABASE; lia)); unfold ABASE in *; lia).
  destruct bs as [|x [|y bs]].
  - cbn [adl adl_raw]. rewrite <- Z.shiftl_mul_pow2 by lia.
    apply combine_lor; [apply MB| apply (proj1 (MB _))].
  - inversion HB as [|x0 l0 Hx _]; subst. rewrite (Z.mod_small x (2 ^ 8)) by lia. cbv zeta. cbn [adl].
    rewrite (Z.mod_small (a mod 2 ^ 16) ABASE) by (unfold ABASE in *; pose proof (Z.mod_pos_bound a (2 ^ 16)); lia).
    rewrite (Z.mod_small ((a mod 2 ^ 32) / 2 ^ 16) ABASE)
      by (unfold ABASE in *; split; [apply Z.div_pos; [apply Z.mod_pos_bound; lia| lia]| lia]).
    pose proof (Z.mod_pos_bound a (2 ^ 16) ltac:(lia)) as M1.
    assert (M2 : 0 <= (a mod 2 ^ 32) / 2 ^ 16) by (apply Z.div_pos; [apply Z.mod_pos_bound; lia| lia]).
    rewrite <- (csub_mod (a mod 2 ^ 16 + x)) by (unfold ABASE in *; lia). unfold csub.
    set (a1 := if 65520 <? a mod 2 ^ 16 + x then a mod 2 ^ 16 + x - 65521 else a mod 2 ^ 16 + x).
    assert (A1 : 0 <= a1 < ABASE) by (unfold a1, ABASE in *; destruct (Z.ltb_spec 65520 (a mod 2 ^ 16 + x)); lia).
    rewrite (Z.add_comm ((a mod 2 ^ 32) / 2 ^ 16) a1).
    rewrite <- (csub_mod (a1 + (a mod 2 ^ 32) / 2 ^ 16)) by (unfold ABASE in *; lia). unfold csub.
    set (b1 := if 65520 <? a1 + (a mod 2 ^ 32) / 2 ^ 16 then a1 + (a mod 2 ^ 32) / 2 ^ 16 - 65521
               else a1 + (a mod 2 ^ 32) / 2 ^ 16).
    assert (B1 : 0 <= b1 < ABASE) by (unfold b1, ABASE in *; destruct (Z.ltb_spec 65520 (a1 + (a mod 2 ^ 32) / 2 ^ 16)); lia).
    rewrite <- Z.shiftl_mul_pow2 by lia. apply combine_lor; unfold ABASE in *; lia.
  - rewrite adl_raw_mod. destruct (adl_raw (x :: y :: bs) (a mod 2 ^ 16) ((a mod 2 ^ 32) / 2 ^ 16)) as [u v].
    cbn [fst snd]. rewrite <- Z.shiftl_mul_pow2 by lia.
    apply combine_lor; [apply MB| apply (proj1 (MB _))].
Qed.
