(* SPDX-License-Identifier: MIT *)
(** Statement only (agent big, 2026-11-20): ff_decode_frame_props on the harness's frame for every frame width /
    height, [FgbProps2.S_frame_props_c2] with ONE clause changed: the frame's width / height before the call range
    over [1, 2^31) instead of [1, 16384] (as the QOI root's ported FgbProps2: ff_decode_frame_props never reads them).
    The proof is a separate module (frame_props2g_holds). *)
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
From OSSVerify.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.images Require Plain.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBLoop ExtBFrame Y216Nest Y216NestArith.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YAddr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import FnBaseH.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Impl0.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import LibBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import MRUser FnInv FnRet CallSiteK CallKit.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbArith Gb2Spec Gb2Eng Gb2SpecN.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import FfgbRo FfgbSites.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import ImgRo.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FfgbSpec ZdenW.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReEntry.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FgbE FgbEinval FgbEinv3 FgbCsNeg FgbUnref.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FgbProps.

Definition F5lit : list chunk := [mkChunk 280 (CZero 4); mkChunk 284 (CVal 4 (SLit 2)); mkChunk 288 (CVal 4 (SLit 2)); mkChunk 292 (CVal 4 (SLit 2)); mkChunk 296 (CZero 4)].
Definition F5c2 : list chunk := mkChunk 276 (CVal 4 (SOff 206 0)) :: F5lit.
Definition F52 : YP09.region := YP09.mkRegion (Some 11%nat) 276 300 276 300 F5c2.
Definition p_atoms2 : list (nat * afact) := p_atoms ++ [(206%nat, mkAF 0 (2^31-1) 0)].
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FgbProps2.
Import ListNotations.
Open Scope Z_scope.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Section c. Context {rc : RunCeil}.
Definition fp_pre2g (h : hstate) (a : Z * Z * Z * Z) : Prop :=
  let '(c, f, avci, lpp) := a in
  IMG_RO FP_RO h /\
  (AX_page_end <= c \/ 4096 <= c /\ c + 880 <= AX_page_ro) /\ c + 880 <= alloc_ceiling /\
  (AX_page_end <= f \/ 4096 <= f /\ f + 424 <= AX_page_ro) /\ f + 424 <= alloc_ceiling /\
  (AX_page_end <= avci \/ 4096 <= avci /\ avci + 64 <= AX_page_ro) /\ avci + 64 <= alloc_ceiling /\
  (AX_page_end <= lpp \/ 4096 <= lpp /\ lpp + 104 <= AX_page_ro) /\ lpp + 104 <= alloc_ceiling /\
  (c + 880 <= f \/ f + 424 <= c) /\ (c + 880 <= avci + 56 \/ avci + 64 <= c) /\ (c + 880 <= lpp \/ lpp + 104 <= c) /\
  (f + 424 <= avci + 56 \/ avci + 64 <= f) /\ (f + 424 <= lpp \/ lpp + 104 <= f) /\ (avci + 64 <= lpp \/ lpp + 104 <= avci + 56) /\
  h4 h (c + 12) 0 /\ h8 h (c + 16) FFGB_DECODER /\ h8 h (c + 40) avci /\ h4 h (c + 64) 0 /\ h8 h (c + 128) (2 ^ 32) /\
  h4 h (c + 784) 0 /\ h4 h (c + 856) 0 /\ (exists sdp, 0 <= sdp < 2 ^ 64 /\ h8 h (c + 776) sdp) /\
  h8 h (avci + 56) lpp /\ h4 h (lpp + 56) 0 /\
  (exists pf v1 v2 v3 v4 v5 v6 pts dur pfl, fp_vals h c lpp pf v1 v2 v3 v4 v5 v6 pts dur pfl) /\
  (exists w ht, h4 h (f + 104) w /\ h4 h (f + 108) ht /\ 1 <= w < 2 ^ 31 /\ 1 <= ht < 2 ^ 31) /\
  (forall E, Forall (chunk_ok zsegs E (h_mem h) f) fdef_wh2) /\ h8 h (f + 96) f /\
  (exists p n, In (p, n) (user_blocks (h_A h)) /\ ptr_addr (h_L h) p <= f /\ f + 424 <= ptr_addr (h_L h) p + n) /\
  (exists fl, 0 <= fl < 2 ^ 31 /\ h4 h (f + 276) fl).
Definition S_frame_props_c2g : scontract (Z * Z * Z * Z) :=
  SC FP_STK (fun a => let '(c, f, _, _) := a in [c; f]) (fun _ _ _ => False) fp_pre2g fp_post2 s_noexit.
(* the old precondition implies the new one *)
Lemma fp_pre2g_of_old : forall h a, fp_pre2 h a -> fp_pre2g h a.
Proof.
intros h [[[c f] avci] lpp] H. cbn [fp_pre2 fp_pre2g] in *.
destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 & H20 &
  H21 & H22 & H23 & H24 & H25 & H26 & (w & ht & Hw & Hh & Rw & Rh) & H28).
repeat (split; [assumption|]). split; [exists w, ht; repeat split; auto; lia|]. exact H28.
Qed.
End c.
End NativeWorldImage.
