(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From LinuxProcessSemantics.Common Require Import PropExec FPSteps Hoare.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep YO05 YO03 YO0j YO0m YO0o YO09 YO04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBLoop ExtBFrame.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import FnBaseH.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import MRUser FnInv FnRet CallSiteK CallKit.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import FfgbRo.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import ImgRo.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Log Require Import AvLog.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FfgbSpec FgbE FgbCall FgbEinval.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvLogEnt.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YAddr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import Gb2Spec FgbProps FgbUnrefN FgbEnomemE FgbEnomem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import AvLogEnt.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import Gb2SpecN AlN FgbUnref FgbUnrefN FgbProps FgbEnomem FgbEnomem3.
Import ListNotations.
Open Scope Z_scope.

(** The two callee preconditions the ENOMEM exit carries from the entry ([AL_PRE] for fuzz_get_buffer2's
    avcodec_align_dimensions2, [av_log_pre]) read memory below the ceiling outside the write set W1. *)
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Section c. Context {rc : RunCeil}.

Lemma al_pre_wst : forall c f, AX_page_end <= c -> c + 880 <= alloc_ceiling -> AX_page_end <= f -> (c + 880 <= f \/ f + 424 <= c) ->
  wst (fun h => AL_PRE PIXDESC47 AL_JT47 h c) (W1f c f).
Proof.
intros c f Hc0 Hc1 Hf0 Dcf h h' (H0 & H1 & H24 & H136 & H720 & Hd & Hj & D1 & D2) _ _ _ E.
pose proof YM05.alloc_ceiling_val as ACV. pose proof eimg as EI.
assert (K : (PIXDESC47 + 112 <=? errno_addr B) || (errno_addr B + 4 <=? PIXDESC47) = true /\
            (AL_JT47 + 4 <=? errno_addr B) || (errno_addr B + 4 <=? AL_JT47) = true) by (split; vm_compute; reflexivity).
destruct K as [K1 K2]. apply orb_prop in K1, K2. rewrite !Z.leb_le in K1, K2.
assert (Lit : PIXDESC47 + 112 <= AX_page_end /\ AL_JT47 + 4 <= AX_page_end /\ 0 <= PIXDESC47 /\ 0 <= AL_JT47 /\
  (PIXDESC47 + 112 <= AP \/ AP + 8 <= PIXDESC47) /\ (AL_JT47 + 4 <= AP \/ AP + 8 <= AL_JT47))
  by (unfold PIXDESC47, AL_JT47, AP, ALLOC_PIXELS_G; lia).
assert (NW : forall a, AX_page_end <= a -> a + 1 <= c + 140 \/ c + 144 <= a -> a + 1 <= f \/ f + 424 <= a -> ~ W1f c f a)
  by (intros a Ha Hb Hf; unfold W1f, W0f, AP, ALLOC_PIXELS_G; lia).
split; [exact H0|]. split; [exact H1|].
split; [apply (h4_keep (W1f c f) h h' (c + 24) 200 ltac:(lia) ltac:(lia)); [intros i Hi; split; [lia | apply NW; lia] | exact E | exact H24]|].
split; [apply (h4_keep (W1f c f) h h' (c + 136) 47 ltac:(lia) ltac:(lia)); [intros i Hi; split; [lia | apply NW; lia] | exact E | exact H136]|].
split; [apply (h4_keep (W1f c f) h h' (c + 720) 0 ltac:(lia) ltac:(lia)); [intros i Hi; split; [lia | apply NW; lia] | exact E | exact H720]|].
split; [intros i Hi; rewrite E by (try lia; unfold W1f, W0f; lia); exact (Hd i Hi)|].
split; [intros i Hi; rewrite E by (try lia; unfold W1f, W0f; lia); exact (Hj i Hi)|].
split; [exact D1 | exact D2].
Qed.

Lemma av_log_pre_wst : forall c f, AX_page_end <= c -> c + 880 <= alloc_ceiling -> AX_page_end <= f -> (c + 880 <= f \/ f + 424 <= c) ->
  wst (fun h => av_log_pre h c) (W1f c f).
Proof.
intros c f Hc0 Hc1 Hf0 Dcf h h' (H0 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8) _ _ _ E.
pose proof YM05.alloc_ceiling_val as ACV. pose proof eimg as EI.
assert (K : (((AL_CLS + 32 <=? errno_addr B) || (errno_addr B + 4 <=? AL_CLS + 24)) &&
    ((AL_CBP + 8 <=? errno_addr B) || (errno_addr B + 4 <=? AL_CBP)) && ((AL_LVL + 4 <=? errno_addr B) || (errno_addr B + 4 <=? AL_LVL))) = true)
  by (vm_compute; reflexivity).
apply andb_prop in K as [K K3]. apply andb_prop in K as [K1 K2].
apply orb_prop in K1, K2, K3. rewrite !Z.leb_le in K1, K2, K3.
assert (Lit : AL_LVL + 4 <= AX_page_end /\ AL_CLS + 32 <= AX_page_end /\ AL_CBP + 8 <= AX_page_end /\ 0 <= AL_CLS /\
  0 <= AL_CBP /\ 0 <= AL_LVL /\ AL_CBP + 8 <= AL_LVL /\ (AL_CLS + 32 <= AP \/ AP + 8 <= AL_CLS + 24) /\ (AL_LVL + 4 <= AP \/ AP + 8 <= AL_CBP))
  by (unfold AL_CLS, AL_CBP, AL_LVL, AP, ALLOC_PIXELS_G; lia).
unfold av_log_pre. split; [exact H0|]. split; [exact H1|]. split; [exact H2|].
split; [apply (h8_keep (W1f c f) h h' c AL_CLS ltac:(lia) ltac:(lia)); [intros i Hi; split; [lia | unfold W1f, W0f, AP, ALLOC_PIXELS_G; lia] | exact E | exact H3]|].
split; [apply (h4_keep (W1f c f) h h' (c + 8) 0 ltac:(lia) ltac:(lia)); [intros i Hi; split; [lia | unfold W1f, W0f, AP, ALLOC_PIXELS_G; lia] | exact E | exact H4]|].
split; [apply (h4_keep (W1f c f) h h' (AL_CLS + 24) AL_VER ltac:(lia) ltac:(lia)); [intros i Hi; split; [lia | unfold W1f, W0f; lia] | exact E | exact H5]|].
split; [apply (h4_keep (W1f c f) h h' (AL_CLS + 28) 8 ltac:(lia) ltac:(lia)); [intros i Hi; split; [lia | unfold W1f, W0f; lia] | exact E | exact H6]|].
split; [apply (h8_keep (W1f c f) h h' AL_CBP AL_CB ltac:(lia) ltac:(lia)); [intros i Hi; split; [lia | unfold W1f, W0f; lia] | exact E | exact H7]|].
apply (h4_keep (W1f c f) h h' AL_LVL 0 ltac:(lia) ltac:(lia)); [intros i Hi; split; [lia | unfold W1f, W0f; lia] | exact E | exact H8].
Qed.
(* the same with the weakened placement (a structure lies above the image end or below its read-only start) *)
Lemma eimg2 : AX_page_ro <= errno_addr B /\ errno_addr B + 4 <= AX_page_end.
Proof.
assert (H : in_img B (errno_addr B + 3)) by (apply OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.CallKit.errno_img; lia).
assert (H0 : in_img B (errno_addr B)) by (apply OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.CallKit.errno_img; lia).
pose proof (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.CallKit.img_rng _ H). pose proof (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.CallKit.img_rng _ H0). lia.
Qed.
Lemma al_pre_wst2 : forall c f, (AX_page_end <= c \/ 4096 <= c /\ c + 880 <= AX_page_ro) -> c + 880 <= alloc_ceiling ->
  (AX_page_end <= f \/ 4096 <= f /\ f + 424 <= AX_page_ro) -> (c + 880 <= f \/ f + 424 <= c) ->
  wst (fun h => AL_PRE PIXDESC47 AL_JT47 h c) (W1f c f).
Proof.
intros c f Hc0 Hc1 Hf0 Dcf h h' (H0 & H1 & H24 & H136 & H720 & Hd & Hj & D1 & D2) _ _ _ E.
pose proof YM05.alloc_ceiling_val as ACV. pose proof eimg2 as EI.
assert (K : (PIXDESC47 + 112 <=? errno_addr B) || (errno_addr B + 4 <=? PIXDESC47) = true /\
            (AL_JT47 + 4 <=? errno_addr B) || (errno_addr B + 4 <=? AL_JT47) = true) by (split; vm_compute; reflexivity).
destruct K as [K1 K2]. apply orb_prop in K1, K2. rewrite !Z.leb_le in K1, K2.
assert (Lit : PIXDESC47 + 112 <= AX_page_end /\ AL_JT47 + 4 <= AX_page_end /\ AX_page_ro <= PIXDESC47 /\ AX_page_ro <= AL_JT47 /\ AX_page_ro <= AP /\
  (PIXDESC47 + 112 <= AP \/ AP + 8 <= PIXDESC47) /\ (AL_JT47 + 4 <= AP \/ AP + 8 <= AL_JT47))
  by (unfold PIXDESC47, AL_JT47, AP, ALLOC_PIXELS_G; lia).
assert (NW : forall a, AX_page_end <= a \/ a + 1 <= AX_page_ro -> a + 1 <= c + 140 \/ c + 144 <= a -> a + 1 <= f \/ f + 424 <= a -> ~ W1f c f a)
  by (intros a Ha Hb Hf; unfold W1f, W0f, AP, ALLOC_PIXELS_G; lia).
split; [exact H0|]. split; [exact H1|].
split; [apply (h4_keep (W1f c f) h h' (c + 24) 200 ltac:(lia) ltac:(lia)); [intros i Hi; split; [lia | apply NW; lia] | exact E | exact H24]|].
split; [apply (h4_keep (W1f c f) h h' (c + 136) 47 ltac:(lia) ltac:(lia)); [intros i Hi; split; [lia | apply NW; lia] | exact E | exact H136]|].
split; [apply (h4_keep (W1f c f) h h' (c + 720) 0 ltac:(lia) ltac:(lia)); [intros i Hi; split; [lia | apply NW; lia] | exact E | exact H720]|].
split; [intros i Hi; rewrite E by (try lia; unfold W1f, W0f; lia); exact (Hd i Hi)|].
split; [intros i Hi; rewrite E by (try lia; unfold W1f, W0f; lia); exact (Hj i Hi)|].
split; [exact D1 | exact D2].
Qed.

Lemma av_log_pre_wst2 : forall c f, (AX_page_end <= c \/ 4096 <= c /\ c + 880 <= AX_page_ro) -> c + 880 <= alloc_ceiling ->
  (AX_page_end <= f \/ 4096 <= f /\ f + 424 <= AX_page_ro) -> (c + 880 <= f \/ f + 424 <= c) ->
  wst (fun h => av_log_pre h c) (W1f c f).
Proof.
intros c f Hc0 Hc1 Hf0 Dcf h h' (H0 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8) _ _ _ E.
pose proof YM05.alloc_ceiling_val as ACV. pose proof eimg2 as EI.
assert (K : (((AL_CLS + 32 <=? errno_addr B) || (errno_addr B + 4 <=? AL_CLS + 24)) &&
    ((AL_CBP + 8 <=? errno_addr B) || (errno_addr B + 4 <=? AL_CBP)) && ((AL_LVL + 4 <=? errno_addr B) || (errno_addr B + 4 <=? AL_LVL))) = true)
  by (vm_compute; reflexivity).
apply andb_prop in K as [K K3]. apply andb_prop in K as [K1 K2].
apply orb_prop in K1, K2, K3. rewrite !Z.leb_le in K1, K2, K3.
assert (Lit : AL_LVL + 4 <= AX_page_end /\ AL_CLS + 32 <= AX_page_end /\ AL_CBP + 8 <= AX_page_end /\ AX_page_ro <= AL_CLS /\
  AX_page_ro <= AL_CBP /\ AX_page_ro <= AL_LVL /\ AX_page_ro <= AP /\ AL_CBP + 8 <= AL_LVL /\ (AL_CLS + 32 <= AP \/ AP + 8 <= AL_CLS + 24) /\ (AL_LVL + 4 <= AP \/ AP + 8 <= AL_CBP))
  by (unfold AL_CLS, AL_CBP, AL_LVL, AP, ALLOC_PIXELS_G; lia).
unfold av_log_pre. split; [exact H0|]. split; [exact H1|]. split; [exact H2|].
split; [apply (h8_keep (W1f c f) h h' c AL_CLS ltac:(lia) ltac:(lia)); [intros i Hi; split; [lia | unfold W1f, W0f, AP, ALLOC_PIXELS_G; lia] | exact E | exact H3]|].
split; [apply (h4_keep (W1f c f) h h' (c + 8) 0 ltac:(lia) ltac:(lia)); [intros i Hi; split; [lia | unfold W1f, W0f, AP, ALLOC_PIXELS_G; lia] | exact E | exact H4]|].
split; [apply (h4_keep (W1f c f) h h' (AL_CLS + 24) AL_VER ltac:(lia) ltac:(lia)); [intros i Hi; split; [lia | unfold W1f, W0f; lia] | exact E | exact H5]|].
split; [apply (h4_keep (W1f c f) h h' (AL_CLS + 28) 8 ltac:(lia) ltac:(lia)); [intros i Hi; split; [lia | unfold W1f, W0f; lia] | exact E | exact H6]|].
split; [apply (h8_keep (W1f c f) h h' AL_CBP AL_CB ltac:(lia) ltac:(lia)); [intros i Hi; split; [lia | unfold W1f, W0f; lia] | exact E | exact H7]|].
apply (h4_keep (W1f c f) h h' AL_LVL 0 ltac:(lia) ltac:(lia)); [intros i Hi; split; [lia | unfold W1f, W0f; lia] | exact E | exact H8].
Qed.
End c.
End NativeWorldImage.
