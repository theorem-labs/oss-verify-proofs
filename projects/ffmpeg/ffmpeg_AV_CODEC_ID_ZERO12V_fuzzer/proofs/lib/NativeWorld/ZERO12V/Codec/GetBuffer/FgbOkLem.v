(* SPDX-License-Identifier: MIT *)
(** Small facts for ff_get_buffer's success proof and for OBLIGATION4's frame clause ([FfgbSpec.S_ff_get_buffer_nl]):
      [fld4_inj]             two 4-byte little-endian readings of the same bytes agree modulo 2^32;
      [hframe_of_nl_fail]    on the failure side [GBfail_fuzz3] keeps the layout, so [hframe_nl] gives [hframe];
      [ffgb_nl_of_hframe]    a contract in [Y216Spec.S_ff_get_buffer]'s form (with [hframe]) implies the same contract in
                             [S_ff_get_buffer_nl]'s form (the closed EINVAL exit is stated in the first form). *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep YO05 YO03 YO0j YO0m YO0o YO09 YO04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang MRUser CallKit.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Spec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbHarness.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbFuzz2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbFuzz3.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FfgbSpec FgbCall.
Import ListNotations.
Open Scope Z_scope.

(* a 4-byte value from its little-endian bytes *)
Lemma le4_recon : forall v, v mod 2 ^ 32 =
  le_byte v 4 0 + 2 ^ 8 * le_byte v 4 1 + 2 ^ 16 * le_byte v 4 2 + 2 ^ 24 * le_byte v 4 3.
Proof.
intros v. unfold le_byte. change (8 * Z.of_nat 4) with 32.
change (8 * Z.of_nat 0) with 0. change (8 * Z.of_nat 1) with 8. change (8 * Z.of_nat 2) with 16. change (8 * Z.of_nat 3) with 24.
set (x := v mod 2 ^ 32). assert (Hx : 0 <= x < 2 ^ 32) by (apply Z.mod_pos_bound; lia). clearbody x.
rewrite !Z.shiftr_div_pow2 by lia. rewrite Z.pow_0_r, Z.div_1_r.
Z.div_mod_to_equations. lia.
Qed.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

Lemma fld4_inj : forall m a v1 v2, fld4 m a v1 -> fld4 m a v2 -> v1 mod 2 ^ 32 = v2 mod 2 ^ 32.
Proof.
intros m a v1 v2 H1 H2.
assert (K : forall k, (k < 4)%nat -> le_byte v1 4 k = le_byte v2 4 k).
{ intros k Hk. pose proof (H1 k Hk) as P0. rewrite (H2 k Hk) in P0.
  assert (P : Z_to_bv 8 (le_byte v2 4 k) = Z_to_bv 8 (le_byte v1 4 k)) by congruence.
  apply (f_equal bv_unsigned) in P. rewrite !Z_to_bv_unsigned in P. unfold bv_wrap, bv_modulus in P.
  change (2 ^ Z.of_N 8) with 256 in P.
  assert (R : forall v, 0 <= le_byte v 4 k < 256) by (intros v; unfold le_byte; apply Z.mod_pos_bound; lia).
  rewrite !Z.mod_small in P by apply R. symmetry. exact P. }
rewrite (le4_recon v1), (le4_recon v2). rewrite (K 0%nat), (K 1%nat), (K 2%nat), (K 3%nat) by lia. reflexivity.
Qed.
Lemma h4_inj : forall h a v1 v2, h4 h a v1 -> h4 h a v2 -> 0 <= v1 < 2 ^ 32 -> 0 <= v2 < 2 ^ 32 -> v1 = v2.
Proof.
intros h a v1 v2 H1 H2 R1 R2. pose proof (fld4_inj _ _ _ _ H1 H2) as E. rewrite !Z.mod_small in E by lia. exact E.
Qed.

Section c. Context {rc : RunCeil}.

Lemma hframe_of_nl_fail : forall fp X h h' cf r, hframe_nl fp X h h' -> GBfail_fuzz3 h cf h' r -> hframe fp X h h'.
Proof.
intros fp X h h' cf r (H1 & H2 & H4 & H5 & H6 & H7) (_ & (SL & _) & _).
refine (conj H1 (conj H2 (conj _ (conj H4 (conj H5 (conj H6 H7)))))). rewrite SL. apply layout_le_refl.
Qed.

Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis ERRNO_LOW : 0 <= errno_addr B /\ errno_addr B + 4 <= alloc_ceiling.

Lemma ffgb_nl_of_hframe : forall GBstk (GBpre' : hstate -> Z * Z -> Prop) (GBok' : hstate -> Z * Z -> hstate -> gbx -> Prop) pc,
  0 <= GBstk ->
  s_holds API (@S_ff_get_buffer native_image_ctx rc GBstk GBpre' GBfp_e2 GBX_e GBfail_fuzz3 GBok') pc ->
  s_holds API (S_ff_get_buffer_nl GBstk GBpre' GBok') pc.
Proof.
intros GBstk GBpre' GBok' pc Hs H. pose proof YM05.alloc_ceiling_val as ACV.
apply (s_holds_conseq_wf API ERRNO_LOW _ _ pc H).
- intros [[[c f] w] ht]. reflexivity.
- cbn [sc_stk S_ff_get_buffer S_ff_get_buffer_nl]. lia.
- intros h [[[c f] w] ht] x Hx. exact Hx.
- intros h [[[c f] w] ht] Hp. exact Hp.
- intros h [[[c f] w] ht] h' r _ _ _ _ (Hfr & Hk & Hr). cbn [sc_ret S_ff_get_buffer_nl].
  exact (conj (hframe_nl_of _ _ _ _ Hfr) (conj Hk Hr)).
- intros h a h' x [].
- intros h [[[c f] w] ht] h' r x _ (Hfr & _) HMRh (m & HMRh') Hx Hn Hw.
  destruct Hfr as (_ & _ & _ & _ & _ & C5 & _).
  assert (No : ~ owned B (h_L h) (h_A h) x) by (intros Ho; pose proof (mr_owned_low B MR LAWS _ _ _ _ x HMRh Ho); lia).
  assert (No' : ~ owned B (h_L h') (h_A h') x) by (intros Ho; pose proof (mr_owned_low B MR LAWS _ _ _ _ x HMRh' Ho); lia).
  exact (proj1 (proj2 (C5 x (or_introl Hx) No No' (fun q => q) Hn)) Hw).
Qed.
End c.
End NativeWorldImage.
Print Assumptions fld4_inj.
Print Assumptions ffgb_nl_of_hframe.
