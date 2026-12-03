(* SPDX-License-Identifier: MIT *)
(** fuzz_get_buffer2's success contract as ff_get_buffer's success proof uses it: [FgbSok3.S_fgb2_okb] plus one post
    clause, "frame->data[1] and frame->data[2] differ" ([S_fgb2_okd]).

    Why: OBLIGATION4's success post asks [Y216Spec.gb_ok], whose planes are pairwise disjoint.  [S_fgb2_okb]'s post
    names the nine new blocks only through [Gb2Chainr2.new3] (each new relative to the ENTRY state) and the allocation
    chain only through its sizes, so the second and third data blocks (both of size [sz12 w ht]) are not known to be
    different blocks: a post with pd2 = pd3 satisfies every clause.  The implementation proof knows it (the third
    allocation's block is new relative to the state after the second; [Gb2ChainN2r3]: [Npd3], [Hold3]); this clause
    exports it.  With pd2 <> pd3 as pointer values, the two (pd, sz12) pairs are different live blocks, so their
    ranges are disjoint ([mr_blocks_disjoint]).

    Also [fld8_inj]: two 8-byte little-endian readings of the same bytes agree modulo 2^64. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YO0d YO0o.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import Gb2Spec Gb2SpecN.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.Gb2Chainr2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FgbSok3.
Import ListNotations.
Open Scope Z_scope.

Module G := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.Gb2Chainr2.

(* an 8-byte value from its little-endian bytes *)
Lemma le8_recon : forall v, v mod 2 ^ 64 =
  le_byte v 8 0 + 2 ^ 8 * le_byte v 8 1 + 2 ^ 16 * le_byte v 8 2 + 2 ^ 24 * le_byte v 8 3 +
  2 ^ 32 * le_byte v 8 4 + 2 ^ 40 * le_byte v 8 5 + 2 ^ 48 * le_byte v 8 6 + 2 ^ 56 * le_byte v 8 7.
Proof.
intros v. unfold le_byte. change (8 * Z.of_nat 8) with 64.
change (8 * Z.of_nat 0) with 0. change (8 * Z.of_nat 1) with 8. change (8 * Z.of_nat 2) with 16. change (8 * Z.of_nat 3) with 24.
change (8 * Z.of_nat 4) with 32. change (8 * Z.of_nat 5) with 40. change (8 * Z.of_nat 6) with 48. change (8 * Z.of_nat 7) with 56.
set (x := v mod 2 ^ 64). assert (Hx : 0 <= x < 2 ^ 64) by (apply Z.mod_pos_bound; lia). clearbody x.
rewrite !Z.shiftr_div_pow2 by lia. rewrite Z.pow_0_r, Z.div_1_r.
Z.div_mod_to_equations. lia.
Qed.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

Lemma fld8_inj : forall m a v1 v2, fld8 m a v1 -> fld8 m a v2 -> v1 mod 2 ^ 64 = v2 mod 2 ^ 64.
Proof.
intros m a v1 v2 H1 H2.
assert (K : forall k, (k < 8)%nat -> le_byte v1 8 k = le_byte v2 8 k).
{ intros k Hk. pose proof (H1 k Hk) as P0. rewrite (H2 k Hk) in P0.
  assert (P : Z_to_bv 8 (le_byte v2 8 k) = Z_to_bv 8 (le_byte v1 8 k)) by congruence.
  apply (f_equal bv_unsigned) in P. rewrite !Z_to_bv_unsigned in P. unfold bv_wrap, bv_modulus in P.
  change (2 ^ Z.of_N 8) with 256 in P.
  assert (R : forall v, 0 <= le_byte v 8 k < 256) by (intros v; unfold le_byte; apply Z.mod_pos_bound; lia).
  rewrite !Z.mod_small in P by apply R. symmetry. exact P. }
rewrite (le8_recon v1), (le8_recon v2).
rewrite (K 0%nat), (K 1%nat), (K 2%nat), (K 3%nat), (K 4%nat), (K 5%nat), (K 6%nat), (K 7%nat) by lia. reflexivity.
Qed.
Lemma h8_inj : forall h a v1 v2, h8 h a v1 -> h8 h a v2 -> 0 <= v1 < 2 ^ 64 -> 0 <= v2 < 2 ^ 64 -> v1 = v2.
Proof.
intros h a v1 v2 H1 H2 R1 R2. pose proof (fld8_inj _ _ _ _ H1 H2) as E. rewrite !Z.mod_small in E by lia. exact E.
Qed.

Section c. Context {rc : RunCeil}.
(* the post: [FgbSok3.fgb2_post_b] and the second and third data pointers differ *)
Definition planes_differ (h' : hstate) (frame : Z) : Prop :=
  forall d1 d2, h8 h' (frame + 8) d1 -> h8 h' (frame + 16) d2 -> 0 <= d1 < 2 ^ 64 -> 0 <= d2 < 2 ^ 64 -> d1 <> d2.
Definition fgb2_post_d (b0 : rbound) (h : hstate) (a : Z * Z * Z * Z * Z * Z * Z * Z) (h' : hstate) (r : Z) : Prop :=
  fgb2_post_b b0 h a h' r /\ let '(_, frame, _, _, _, _, _, _) := a in planes_differ h' frame.
Definition S_fgb2_okd (ALpre : hstate -> Z -> Prop) (b0 : rbound) (fv stk : Z) : scontract (Z * Z * Z * Z * Z * Z * Z * Z) :=
  SC stk (fun a => let '(ctx, frame, _, _, _, _, _, _) := a in [ctx; frame])
     (fun _ a x => let '(ctx, frame, cod, _, _, _, _, _) := a in g_cells2 ctx frame cod x)
     (G.fgb2_pre_full ALpre b0 fv) (fgb2_post_d b0) s_noexit.
End c.
End NativeWorldImage.
Print Assumptions fld8_inj.
