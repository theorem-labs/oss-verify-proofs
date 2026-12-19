(* SPDX-License-Identifier: MIT *)
(* zero12v-pipe3 SCRATCH (B155 link 3; PLAYBOOK rule 9): ported from runs/aura2-walks2-root/theories/Harness/Structure/Aura2ClassEnv.v by the installed
   retarget_decoder_next.py --add (tag Aura2=ZERO12V; literal decisions runs/zero12v-pipe3/port/a2-z12-decisions2.json) and
   runs/zero12v-pipe3/scripts/fix_names.py (AURA2 rule-table modules -> Codec.Rule.Z12Check / Z12Inst; a2_ -> z12_).  Run
   names 'zero12v-skel*', 'zero12v-walks*', 'zero12v-entry*' in the comments below are AURA2's runs (aura2-...), renamed by
   the tag pass; AURA2 job / certificate names in comments describe AURA2's data, not ZERO12V's. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJ2EntOk.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YP0m YP0e YO0b YO0c YP0l YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvJ2EntOk.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition Require Import ZERO12VClasses.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.WalkData Require Import ZERO12VClassData.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel Require Import ZERO12VHarnessFacts.
Lemma lor_add : forall a r k, 0 <= k -> 0 <= a -> 0 <= r < 2 ^ k -> a mod 2 ^ k = 0 -> Z.lor a r = a + r.
Proof.
intros a r k Hk Ha Hr Hm.
assert (HL : Z.land a r = 0).
{ apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
  destruct (Z.lt_ge_cases i k) as [Hik|Hik].
  - assert (Ea : a = (a / 2 ^ k) * 2 ^ k) by (pose proof (Z.div_mod a (2 ^ k) ltac:(lia)); lia).
    rewrite Ea, <- Z.shiftl_mul_pow2 by lia. rewrite Z.shiftl_spec_low by lia. reflexivity.
  - rewrite <- (Z.mod_small r (2 ^ k)) by lia. rewrite Z.mod_pow2_bits_high by lia. apply andb_false_r. }
rewrite <- Z.lxor_lor by exact HL. symmetry. apply Z.add_nocarry_lxor. exact HL.
Qed.
Lemma zcanon_small : forall z, 0 <= z < 2 ^ 64 -> zcanon z = z.
Proof. intros z H. apply zcanon_id. unfold M64. lia. Qed.
Definition s32 (u : Z) : Z := if u <? 2 ^ 31 then u else u - 2 ^ 32.

Section B.
Variable E : env.
Lemma U_le32 : forall k (top : sv -> sv) b0 b1 b2 b3,
  U E (SData 1 k 1) = b0 -> U E (SData 1 (k+1) 1) = b1 -> U E (SData 1 (k+2) 1) = b2 ->
  0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 -> 0 <= b3 < 256 ->
  U E (top (SData 1 (k+3) 1)) mod 2 ^ 8 = b3 ->
  U E (le32sv k top) = zcanon (s32 (b0 + 256 * b1 + 2 ^ 16 * b2 + 2 ^ 24 * b3)).
Proof.
intros k top b0 b1 b2 b3 E0 E1 E2 R0 R1 R2 R3 E3.
unfold le32sv. rewrite U_SExt, !U_SAlu, !U_SLit, E0, E1, E2. cbn [zalu_raw].
set (t := U E (top (SData 1 (k + 3) 1))). pose proof (U_range E (top (SData 1 (k + 3) 1))) as Rt. fold t in Rt.
rewrite !(zcanon_small 24), !(zcanon_small 16), !(zcanon_small 8) by lia.
change (Z.land 24 63) with 24. change (Z.land 16 63) with 16. change (Z.land 8 63) with 8.
rewrite !Z.shiftl_mul_pow2 by lia.
rewrite (zcanon_small (b1 * 2 ^ 8)) by lia.
rewrite (lor_add (b1 * 2 ^ 8) b0 8) by (try split; try lia; rewrite Z.mod_mul by lia; reflexivity).
rewrite (zcanon_small (b1 * 2 ^ 8 + b0)) by lia.
rewrite (zcanon_small (b2 * 2 ^ 16)) by lia.
unfold M64 in Rt. fold t in E3.
set (hi := zcanon (t * 2 ^ 24)).
assert (Rhi : 0 <= hi < 2 ^ 64) by (unfold hi, zcanon, M64; apply Z.mod_pos_bound; lia).
assert (Mhi : hi mod 2 ^ 24 = 0).
{ unfold hi, zcanon, M64. rewrite <- Znumtheory.Zmod_div_mod; [rewrite Z.mod_mul by lia; reflexivity | lia | lia |].
  exists (2 ^ 40). reflexivity. }
assert (H32 : hi mod 2 ^ 32 = b3 * 2 ^ 24).
{ unfold hi, zcanon, M64. rewrite <- Znumtheory.Zmod_div_mod; [| lia | lia | exists (2 ^ 32); reflexivity].
  replace (2 ^ 32) with (2 ^ 8 * 2 ^ 24) by reflexivity. rewrite Z.mul_mod_distr_r by lia. rewrite E3. reflexivity. }
assert (Bhi : hi <= 2 ^ 64 - 2 ^ 24).
{ pose proof (Z.div_mod hi (2 ^ 24) ltac:(lia)) as D. rewrite Mhi in D.
  assert (hi / 2 ^ 24 < 2 ^ 40) by (apply Z.div_lt_upper_bound; lia). lia. }
assert (Mhi16 : hi mod 2 ^ 16 = 0).
{ rewrite (Znumtheory.Zmod_div_mod (2 ^ 16) (2 ^ 24) hi); [rewrite Mhi; reflexivity | lia | lia | exists (2 ^ 8); reflexivity]. }
rewrite (lor_add hi (b2 * 2 ^ 16) 24) by lia.
rewrite (zcanon_small (hi + b2 * 2 ^ 16)) by lia.
rewrite (lor_add (hi + b2 * 2 ^ 16) (b1 * 2 ^ 8 + b0) 16).
2-4: try lia.
2:{ rewrite Z.add_mod, Mhi16, Z.mod_mul by lia. reflexivity. }
rewrite (zcanon_small (hi + b2 * 2 ^ 16 + (b1 * 2 ^ 8 + b0))) by lia.
replace ((hi + b2 * 2 ^ 16 + (b1 * 2 ^ 8 + b0)) mod 2 ^ Z.of_N 32) with (b0 + 256 * b1 + 2 ^ 16 * b2 + 2 ^ 24 * b3).
2:{ change (2 ^ Z.of_N 32) with (2 ^ 32). replace (hi + b2 * 2 ^ 16 + (b1 * 2 ^ 8 + b0)) with (hi + (b2 * 2 ^ 16 + (b1 * 2 ^ 8 + b0))) by lia.
    rewrite (Z.add_mod hi _ (2 ^ 32)) by lia. rewrite H32.
    rewrite (Z.mod_small (b2 * 2 ^ 16 + (b1 * 2 ^ 8 + b0))) by lia. rewrite Z.mod_small by lia. lia. }
f_equal. unfold s32, bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N].
set (u := b0 + 256 * b1 + 2 ^ 16 * b2 + 2 ^ 24 * b3).
assert (0 <= u < 2 ^ 32) by (unfold u; lia).
clearbody u. clear -H. destruct (Z.ltb_spec u (2 ^ 31)); cbn in *; Z.div_mod_to_equations; lia.
Qed.
End B.

(** the trailer bytes in the entry environment of the pre-open walk (DrvJ2EntOk.l_envJ: stream 1 = the last 1024
    payload bytes) *)
Lemma U_trailer : forall regs fregs v40 v41 v43 pl p k, (1024 <= length pl)%nat -> 0 <= k < 1024 ->
  U (l_envJ regs fregs v40 v41 v43 pl p) (SData 1 k 1) = byte_at pl (Z.of_nat (length pl) - 1024 + k).
Proof.
intros regs fregs v40 v41 v43 pl p k Hl Hk. unfold U. cbn [sv_denot]. rewrite Z_to_bv_unsigned. unfold data_word, l_envJ. cbn [ed].
cbn [Nat.eqb]. rewrite skipn_skipn. unfold byte_at.
replace (Z.to_nat (Z.of_nat (length pl) - 1024 + k)) with (Z.to_nat k + (length pl - 1024))%nat by lia.
set (j := (Z.to_nat k + (length pl - 1024))%nat).
assert (Hj : (j < length pl)%nat) by (unfold j; lia).
destruct (nth_error pl j) as [x|] eqn:Hn; [| apply nth_error_None in Hn; lia].
destruct (nth_error_split pl j Hn) as (l1 & l2 & -> & Hl1).
rewrite skipn_app. rewrite (skipn_all2 l1) by lia.
replace (j - length l1)%nat with 0%nat by lia. cbn [app skipn firstn N.to_nat Pos.to_nat bytes_le_to_Z].
change (firstn (N.to_nat 1) (x :: l2)) with [x]. cbn [bytes_le_to_Z].
change (Z.shiftl 0 8) with 0. rewrite Z.lor_0_r. apply bv_wrap_small.
pose proof (bv_unsigned_in_range 8 x) as R. unfold bv_modulus in *. cbn in *. lia.
Qed.
Lemma byte_at_range : forall pl o, 0 <= byte_at pl o < 256.
Proof.
intros pl o. unfold byte_at. destruct (nth_error pl (Z.to_nat o)) as [x|]; [|lia].
pose proof (bv_unsigned_in_range 8 x) as R. unfold bv_modulus in R. cbn in R. lia.
Qed.
Lemma s32_range : forall u, 0 <= u < 2 ^ 32 -> - 2 ^ 31 <= s32 u < 2 ^ 31.
Proof. intros u H. unfold s32. destruct (Z.ltb_spec u (2 ^ 31)); lia. Qed.
Lemma s64_canon : forall z, - 2 ^ 63 <= z < 2 ^ 63 -> s64 (zcanon z) = z.
Proof.
intros z H. unfold s64, zcanon, M64. destruct (Z.ltb_spec z 0).
- replace (z mod 2 ^ 64) with (z + 2 ^ 64).
  2:{ symmetry. rewrite <- (Z.mod_add z 1) by lia. apply Z.mod_small. lia. }
  destruct (Z.ltb_spec (z + 2 ^ 64) (2 ^ 63)); lia.
- rewrite Z.mod_small by lia. destruct (Z.ltb_spec z (2 ^ 63)); lia.
Qed.

Section T.
Variables (regs fregs : bvmap 5 word) (v40 v41 v43 : Z) (pl : list byte) (p : Z).
Let E := l_envJ regs fregs v40 v41 v43 pl p.
Let n := Z.of_nat (length pl).
Hypothesis Hn : 1024 < n.
Lemma U_TW : U E TW = zcanon (trailer_w n pl).
Proof.
change TW with (le32sv 0 (SExt true 8)). unfold trailer_w, le32s. fold (s32 (byte_at pl (n - 1024) + 256 * byte_at pl (n - 1024 + 1) +
  2 ^ 16 * byte_at pl (n - 1024 + 2) + 2 ^ 24 * byte_at pl (n - 1024 + 3))).
pose proof (byte_at_range pl (n - 1024)). pose proof (byte_at_range pl (n - 1024 + 1)).
pose proof (byte_at_range pl (n - 1024 + 2)). pose proof (byte_at_range pl (n - 1024 + 3)).
apply U_le32; try assumption.
- replace (n - 1024) with (n - 1024 + 0) by lia. apply U_trailer; unfold n in *; lia.
- apply U_trailer; unfold n in *; lia.
- apply U_trailer; unfold n in *; lia.
- rewrite U_SExt. unfold E. rewrite U_trailer by (unfold n in *; lia). cbn [Z.of_N].
  replace (Z.of_nat (length pl) - 1024 + (0 + 3)) with (n - 1024 + 3) by (unfold n; lia).
  set (b := byte_at pl (n - 1024 + 3)).
  assert (Rb : 0 <= b < 256) by exact (byte_at_range _ _).
  unfold zcanon, M64, bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N].
  clearbody b. clear -Rb. Z.div_mod_to_equations. cbn in *. lia.
Qed.
Lemma U_TH : U E TH = zcanon (trailer_h n pl).
Proof.
change TH with (le32sv 4 (fun x => x)). unfold trailer_h, le32s.
replace (n - 1020) with (n - 1024 + 4) by lia.
fold (s32 (byte_at pl (n - 1024 + 4) + 256 * byte_at pl (n - 1024 + 4 + 1) +
  2 ^ 16 * byte_at pl (n - 1024 + 4 + 2) + 2 ^ 24 * byte_at pl (n - 1024 + 4 + 3))).
pose proof (byte_at_range pl (n - 1024 + 4)). pose proof (byte_at_range pl (n - 1024 + 4 + 1)).
pose proof (byte_at_range pl (n - 1024 + 4 + 2)). pose proof (byte_at_range pl (n - 1024 + 4 + 3)).
apply U_le32; try assumption; unfold E; rewrite U_trailer by (unfold n in *; lia).
- reflexivity.
- f_equal. unfold n. lia.
- f_equal. unfold n. lia.
- replace (Z.of_nat (length pl) - 1024 + (4 + 3)) with (n - 1024 + 4 + 3) by (unfold n; lia). apply Z.mod_small. cbn. lia.
Qed.
Lemma U_TBPCS : U E TBPCS = zcanon (trailer_bpcs n pl).
Proof.
change TBPCS with (le32sv 16 (fun x => x)). unfold trailer_bpcs, le32s.
replace (n - 1008) with (n - 1024 + 16) by lia.
fold (s32 (byte_at pl (n - 1024 + 16) + 256 * byte_at pl (n - 1024 + 16 + 1) +
  2 ^ 16 * byte_at pl (n - 1024 + 16 + 2) + 2 ^ 24 * byte_at pl (n - 1024 + 16 + 3))).
pose proof (byte_at_range pl (n - 1024 + 16)). pose proof (byte_at_range pl (n - 1024 + 16 + 1)).
pose proof (byte_at_range pl (n - 1024 + 16 + 2)). pose proof (byte_at_range pl (n - 1024 + 16 + 3)).
apply U_le32; try assumption; unfold E; rewrite U_trailer by (unfold n in *; lia).
- reflexivity.
- f_equal. unfold n. lia.
- f_equal. unfold n. lia.
- replace (Z.of_nat (length pl) - 1024 + (16 + 3)) with (n - 1024 + 16 + 3) by (unfold n; lia). apply Z.mod_small. cbn. lia.
Qed.
Lemma acond_lt : forall a b, acond_ok E (mkAC BC_LT a b) <-> s64 (U E a) < s64 (U E b).
Proof. intros a b. unfold acond_ok. cbn [ac_c ac_a ac_b]. rewrite branch_lt. unfold U. rewrite Z.ltb_lt. tauto. Qed.
Lemma acond_ge : forall a b, acond_ok E (mkAC BC_GE a b) <-> s64 (U E b) <= s64 (U E a).
Proof. intros a b. unfold acond_ok. cbn [ac_c ac_a ac_b]. rewrite branch_ge. unfold U. rewrite negb_true_iff, Z.ltb_ge. tauto. Qed.
Lemma acond_ltu : forall a b, acond_ok E (mkAC BC_LTU a b) <-> U E a < U E b.
Proof. intros a b. unfold acond_ok. cbn [ac_c ac_a ac_b]. rewrite branch_ltu. unfold U. rewrite Z.ltb_lt. tauto. Qed.

Lemma trailer_w_range : - 2 ^ 31 <= trailer_w n pl < 2 ^ 31.
Proof.
unfold trailer_w, le32s. apply s32_range.
pose proof (byte_at_range pl (n - 1024)). pose proof (byte_at_range pl (n - 1024 + 1)).
pose proof (byte_at_range pl (n - 1024 + 2)). pose proof (byte_at_range pl (n - 1024 + 3)). lia.
Qed.
Lemma trailer_h_range : - 2 ^ 31 <= trailer_h n pl < 2 ^ 31.
Proof.
unfold trailer_h, le32s. apply s32_range.
pose proof (byte_at_range pl (n - 1020)). pose proof (byte_at_range pl (n - 1020 + 1)).
pose proof (byte_at_range pl (n - 1020 + 2)). pose proof (byte_at_range pl (n - 1020 + 3)). lia.
Qed.
Lemma trailer_bpcs_range : - 2 ^ 31 <= trailer_bpcs n pl < 2 ^ 31.
Proof.
unfold trailer_bpcs, le32s. apply s32_range.
pose proof (byte_at_range pl (n - 1008)). pose proof (byte_at_range pl (n - 1008 + 1)).
pose proof (byte_at_range pl (n - 1008 + 2)). pose proof (byte_at_range pl (n - 1008 + 3)). lia.
Qed.


Lemma U_W0 : U E W0 = zcanon (trailer_w n pl).
Proof. unfold W0. rewrite U_SAlu, U_TW, U_SLit. cbn [zalu_raw]. unfold zcanon, M64. rewrite Z.add_0_r, Z.mod_mod by lia. reflexivity. Qed.
Lemma U_H0 : U E ZERO12VClassData.H0 = zcanon (trailer_h n pl).
Proof. unfold H0. rewrite U_SAlu, U_TH, U_SLit. cbn [zalu_raw]. unfold zcanon, M64. rewrite Z.add_0_r, Z.mod_mod by lia. reflexivity. Qed.

Lemma bpcs_conditions : trailer_bpcs n pl < 0 -> conds_ok E CF_BPCS_NEG.
Proof. intros H. unfold CF_BPCS_NEG;split;[|exact I]. apply acond_lt. rewrite U_TBPCS,U_SLit,!s64_canon; pose proof trailer_bpcs_range;lia. Qed.
Lemma bpcs_nonneg_cond : 0 <= trailer_bpcs n pl -> acond_ok E (mkAC BC_GE TBPCS (SLit 0)).
Proof. intros H. apply acond_ge. rewrite U_TBPCS,U_SLit,!s64_canon; pose proof trailer_bpcs_range;lia. Qed.
Lemma stride_positive : 0<trailer_w n pl -> U E STRIDE = 8 * trailer_w n pl.
Proof.
intro Hw. pose proof trailer_w_range.
unfold STRIDE. rewrite !U_SAlu, U_W0, !U_SLit. cbn [zalu_raw]. change (Z.land (zcanon 32) 63) with 32. change (Z.land (zcanon 29) 63) with 29.
rewrite (zcanon_small (trailer_w n pl)) by lia. rewrite Z.shiftl_mul_pow2 by lia.
rewrite (zcanon_small (trailer_w n pl * 2 ^ 32)) by nia. rewrite Z.shiftr_div_pow2 by lia.
replace (trailer_w n pl * 2 ^ 32) with ((8 * trailer_w n pl) * 2 ^ 29) by ring. rewrite Z.div_mul by lia.
apply zcanon_small. lia.
Qed.

Lemma check_implies_dims : conds_ok E CF_CHECK -> dims_pass (trailer_w n pl) (trailer_h n pl).
Proof.
intro C. unfold CF_CHECK in C; cbn [conds_ok] in C.
destruct C as (CW & CH & CS & CP & _).
pose proof (trailer_w_range) as WR.
pose proof (trailer_h_range) as HR.
change (acond_ok E (mkAC BC_LT (SLit 0) W0)) in CW.
change (acond_ok E (mkAC BC_LT (SLit 0) ZERO12VClassData.H0)) in CH.
apply acond_lt in CW. apply acond_lt in CH.
rewrite U_W0,U_SLit,!s64_canon in CW by lia.
rewrite U_H0,U_SLit,!s64_canon in CH by lia.
split;[exact CW|]. split;[exact CH|].
pose proof (stride_positive CW) as US.
change (acond_ok E (mkAC BC_GE (SLit 2147482622) STRIDE)) in CS.
apply acond_ge in CS. rewrite US,U_SLit,s64_canon in CS by lia.
unfold s64 in CS. destruct (Z.ltb_spec (8*trailer_w n pl) (2^63));[|nia].
change (acond_ok E (mkAC BC_LTU PROD (SLit 2147483647))) in CP.
apply acond_ltu in CP. rewrite U_SLit in CP. unfold PROD in CP.
rewrite U_SMd,!U_SAlu,US,U_H0,!U_SLit in CP by exact Hn. cbn [zmd_raw zalu_raw] in CP.
change (Z.land (zcanon 32) 63) with 32 in CP. change (zcanon 1024) with 1024 in CP. change (zcanon 128) with 128 in CP.
rewrite (zcanon_small (trailer_h n pl)) in CP by lia. rewrite (zcanon_small (8*trailer_w n pl+1024)) in CP by nia.
rewrite (zcanon_small (trailer_h n pl+128)) in CP by lia. rewrite Z.shiftl_mul_pow2 in CP by lia.
rewrite (zcanon_small ((trailer_h n pl+128)*2^32)) in CP by nia. rewrite Z.shiftr_div_pow2 in CP by lia. rewrite Z.div_mul in CP by lia.
rewrite (zcanon_small (trailer_h n pl+128)) in CP by lia.
rewrite zcanon_small in CP by nia. change (zcanon 2147483647) with 2147483647 in CP. nia.
Qed.

Hypothesis HD : dims_pass (trailer_w n pl) (trailer_h n pl).
Lemma U_STRIDE : U E STRIDE = 8 * trailer_w n pl.
Proof.
destruct HD as (Hw & Hh & Hp). pose proof trailer_w_range.
unfold STRIDE. rewrite !U_SAlu, U_W0, !U_SLit. cbn [zalu_raw]. change (Z.land (zcanon 32) 63) with 32. change (Z.land (zcanon 29) 63) with 29.
rewrite (zcanon_small (trailer_w n pl)) by lia. rewrite Z.shiftl_mul_pow2 by lia.
rewrite (zcanon_small (trailer_w n pl * 2 ^ 32)) by nia. rewrite Z.shiftr_div_pow2 by lia.
replace (trailer_w n pl * 2 ^ 32) with ((8 * trailer_w n pl) * 2 ^ 29) by ring. rewrite Z.div_mul by lia.
apply zcanon_small. lia.
Qed.
Lemma check_conds : conds_ok E CF_CHECK.
Proof.
pose proof U_STRIDE as US. destruct HD as (Hw & Hh & Hp). pose proof trailer_w_range. pose proof trailer_h_range.
unfold CF_CHECK. cbn [conds_ok neg_bc]. split; [|split; [|split; [|split; [|exact I]]]].
- apply acond_lt. rewrite U_W0, U_SLit, !s64_canon by lia. exact Hw.
- apply acond_lt. rewrite U_H0, U_SLit, !s64_canon by lia. exact Hh.
- apply acond_ge. rewrite US, U_SLit. rewrite s64_canon by lia. unfold s64.
  destruct (Z.ltb_spec (8 * trailer_w n pl) (2 ^ 63)); nia.
- apply acond_ltu. rewrite U_SLit. unfold PROD. rewrite U_SMd, !U_SAlu, US, U_H0, !U_SLit. cbn [zmd_raw zalu_raw].
  change (Z.land (zcanon 32) 63) with 32. change (zcanon 1024) with 1024. change (zcanon 128) with 128.
  rewrite (zcanon_small (trailer_h n pl)) by lia. rewrite (zcanon_small (8 * trailer_w n pl + 1024)) by nia.
  rewrite (zcanon_small (trailer_h n pl + 128)) by lia. rewrite Z.shiftl_mul_pow2 by lia.
  rewrite (zcanon_small ((trailer_h n pl + 128) * 2 ^ 32)) by nia. rewrite Z.shiftr_div_pow2 by lia. rewrite Z.div_mul by lia.
  rewrite (zcanon_small (trailer_h n pl + 128)) by lia.
  rewrite zcanon_small by nia. change (zcanon 2147483647) with 2147483647. nia.
Qed.
Lemma U_add0 : forall x, U E (SAlu ALU_ADD x (SLit 0)) = U E x.
Proof. intros x. rewrite U_SAlu, U_SLit. cbn [zalu_raw]. rewrite Z.add_0_r. apply zcanon_id. apply U_range. Qed.
Lemma conds_ok_app : forall l1 l2, conds_ok E l1 -> conds_ok E l2 -> conds_ok E (l1 ++ l2).
Proof. induction l1 as [|c l1 IH]; cbn; [tauto|]. intros l2 [H1 H2] H3. split; [exact H1 | apply IH; assumption]. Qed.
Lemma nz_conds : conds_ok E CF_NZ.
Proof.
destruct HD as (Hw & Hh & Hp). pose proof trailer_w_range. pose proof trailer_h_range.
unfold CF_NZ. cbn [conds_ok]. unfold acond_ok. cbn [ac_c ac_a ac_b]. rewrite !branch_ne.
change (bv_unsigned (sv_denot E TW)) with (U E TW). change (bv_unsigned (sv_denot E TH)) with (U E TH).
change (bv_unsigned (sv_denot E (SLit 0))) with (U E (SLit 0)).
rewrite U_TW, U_TH, U_SLit, !zcanon_small by lia. split; [|split; [|exact I]]; apply negb_true_iff, Z.eqb_neq; lia.
Qed.
Lemma check2_conds : conds_ok E CF_CHECK2.
Proof.
pose proof U_STRIDE as US. destruct HD as (Hw & Hh & Hp). pose proof trailer_w_range. pose proof trailer_h_range.
assert (UW2 : U E W2 = U E W0) by (unfold W2; apply U_add0).
assert (UH3 : U E H3 = U E ZERO12VClassData.H0) by (unfold H3; rewrite !U_add0; reflexivity).
assert (US2 : U E STRIDE2 = 8 * trailer_w n pl).
{ rewrite <- US. unfold STRIDE2, STRIDE. rewrite !U_SAlu, UW2. reflexivity. }
unfold CF_CHECK2. cbn [conds_ok neg_bc]. split; [|split; [|split; [|split; [|exact I]]]].
- apply acond_lt. rewrite UW2, U_W0, U_SLit, !s64_canon by lia. exact Hw.
- apply acond_lt. rewrite UH3, U_H0, U_SLit, !s64_canon by lia. exact Hh.
- apply acond_ge. rewrite US2, U_SLit. rewrite s64_canon by lia. unfold s64.
  destruct (Z.ltb_spec (8 * trailer_w n pl) (2 ^ 63)); nia.
- apply acond_ltu. rewrite U_SLit. unfold PROD2. rewrite U_SMd, U_SAlu, US2, U_SAlu, UH3, U_H0, !U_SLit. cbn [zmd_raw zalu_raw].
  change (zcanon 1024) with 1024. change (zcanon 128) with 128.
  rewrite (zcanon_small (trailer_h n pl)) by lia. rewrite (zcanon_small (8 * trailer_w n pl + 1024)) by nia.
  rewrite (zcanon_small (trailer_h n pl + 128)) by lia.
  rewrite zcanon_small by nia. change (zcanon 2147483647) with 2147483647. nia.
Qed.
Hypothesis HM : 2 ^ 24 < trailer_w n pl * trailer_h n pl.
Lemma maxpix_conds : conds_ok E CF_MAXPIX.
Proof.
destruct HD as (Hw & Hh & Hp). pose proof trailer_w_range. pose proof trailer_h_range.
assert (UW2 : U E W2 = U E W0) by (unfold W2; apply U_add0).
assert (UH3 : U E H3 = U E ZERO12VClassData.H0) by (unfold H3; rewrite !U_add0; reflexivity).
unfold CF_MAXPIX. cbn [conds_ok neg_bc]. split; [|exact I].
apply acond_lt. unfold PIX. rewrite U_SMd, !U_SAlu, UH3, UW2, U_H0, U_W0, !U_SLit. cbn [zmd_raw zalu_raw].
change (Z.land (zcanon 32) 63) with 32.
rewrite (zcanon_small (trailer_h n pl)) by lia. rewrite (zcanon_small (trailer_w n pl)) by lia.
rewrite Z.shiftl_mul_pow2 by lia. rewrite (zcanon_small (trailer_w n pl * 2 ^ 32)) by nia.
rewrite Z.shiftr_div_pow2 by lia. rewrite Z.div_mul by lia. rewrite (zcanon_small (trailer_w n pl)) by lia.
rewrite (zcanon_small (trailer_h n pl * trailer_w n pl)) by nia. rewrite s64_canon by lia.
unfold s64. destruct (Z.ltb_spec (trailer_h n pl * trailer_w n pl) (2 ^ 63)); nia.
Qed.
Lemma open_fails_conds0 : conds_ok E CF_OPEN_FAILS.
Proof.
unfold CF_OPEN_FAILS. apply conds_ok_app; [apply check_conds|]. apply conds_ok_app; [apply nz_conds|].
apply conds_ok_app; [apply check2_conds | apply maxpix_conds].
Qed.
End T.
Lemma open_fails_conds : forall regs fregs v40 v41 v43 pl p, C_openfail_dims (Z.of_nat (length pl)) pl ->
  conds_ok (l_envJ regs fregs v40 v41 v43 pl p) CF_OPEN_FAILS.
Proof. intros regs fregs v40 v41 v43 pl p (Hn & HD & HM). exact (open_fails_conds0 regs fregs v40 v41 v43 pl p Hn HD HM). Qed.
End NativeWorldImage.
