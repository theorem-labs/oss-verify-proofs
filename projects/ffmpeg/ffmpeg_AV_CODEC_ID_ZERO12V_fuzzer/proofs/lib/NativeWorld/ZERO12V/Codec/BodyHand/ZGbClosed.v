From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZScalar.
(* SCRATCH, runtime receipt pending; revision-3 legacy join, allocator room carried.
   Provider assembly ported from V210X; ZERO12V's existing rows_z/e7_z are reused.
   No failure-complete OKFC join is imported. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02 OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.ZAllocator OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VnWire.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YP09 YM05 YO0i YO0f.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d YL01.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require CallKit.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import LibBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import LibEntry.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import AvLogEnt FfgbRo.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Spec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Log Require Import AvLog.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FfgbSpec GbHarness GbFuzz2 GbFuzz3 FgbProps FgbUnref FgbEinval FgbUnrefN FgbCsNeg FgbEnomemWst.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec Require Import ZERO12VCodecFacts.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.CsN.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZRuN ZProps ZCtx ZAlloc.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Ba2 OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Bz2 OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.BaRun2 OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.RsRun.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require GbFmt Params OkHelpP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import Fg2SpecP FfgbP FfgbEP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import FfgbGenP Fg2OkP_1 FfgbStrP FfgbJoinPe FfgbJoinFlP.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbOkLem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZSpec ZGbPost ZGBLocal ZDecode ZPacket.
Module MC := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.MChain.
Open Scope Z_scope.


Lemma rows_z_positive : forall w, 1 <= w < 2 ^ 21 ->
  0 <= rowY_z w <= GbFmt.ls0f Params.pf w /\
  0 <= rowC_z w <= GbFmt.ls12f Params.pf w.
Proof.
intros w Hw. destruct (rows_z w Hw) as [Y C].
assert (YP : 0 <= rowY_z w) by (unfold rowY_z; clear - Hw; lia).
assert (CP : 0 <= rowC_z w).
{ unfold rowC_z. assert (D : 0 <= (w+1)/2) by (apply Z.div_pos; clear - Hw; lia).
  clear - D; lia. }
repeat split; assumption.
Qed.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation TAPI rc := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.ZAllocator.tgt_API native_image_ctx rc) (only parsing).

Section q. Context {rc : RunCeil}.
Local Notation API := (TAPI rc) (only parsing).
Local Notation AX := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VnWire.vnull_AX native_image_ctx rc) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

(* ---------- the callee contracts of the buffer path on this binary (as the q_ lemmas of CljrCodec411) ---------- *)
Lemma q_CTXO : forall L A m md x, aa_MR API L A m md -> CallKit.ctxX x -> owned B L A x.
Proof. intros L A m md x H1 H2. exact (codec_ctx_owned native_image_ctx rc L A m md x H1 H2). Qed.
Lemma q_BZ : s_holds API OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Bz2.S_buffer_allocz3 CA_av_buffer_allocz.
Proof.
change CA_av_buffer_allocz with OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.BaRun2.BZ_ENTRY.
exact (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Bz2.av_buffer_allocz_holds native_image_ctx rc API AX
  (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Ba2.av_buffer_alloc_holds native_image_ctx rc API AX
     (zero12v_av_malloc_all native_image_ctx rc) (zero12v_av_mallocz native_image_ctx rc))).
Qed.
Lemma q_CS : s_holds API (S_check_size2_pos 128) FFGB_CHECK_SIZE2.
Proof. exact (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.CsN.check_size2_pos_holds native_image_ctx rc API AX codec_ERRNO_LOW). Qed.
Lemma q_FP : s_holds API OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BigS.FgbProps2GS.S_frame_props_c2g FFGB_FRAME_PROPS.
Proof. exact (@ZProps.frame_props2g_holds native_image_ctx rc API AX codec_ERRNO_LOW). Qed.
Lemma q_RU : s_holds API (S_rs_unref_null 32) FFGB_RS_UNREF.
Proof. exact (@ZRuN.rs_unref_null_holds native_image_ctx rc API AX codec_ERRNO_LOW). Qed.
Lemma q_RS : s_holds API OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Rs.S_refstruct_alloc0 FFGB_RS_ALLOC.
Proof. change OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.FfgbRo.FFGB_RS_ALLOC with OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.RsRun.RS_ENTRY. exact (zero12v_refstruct_alloc0 native_image_ctx rc). Qed.
Lemma q_CSN : s_holds API (S_check_size2_neg CSN_STK (@csn_pre native_image_ctx)) FFGB_CHECK_SIZE2.
Proof. exact (@check_size2_neg_holds native_image_ctx rc API AX codec_ERRNO_LOW). Qed.
Lemma q_FU : s_holds API (S_frame_unref_nobuf FU_STK fu_pre_n) FFGB_FRAME_UNREF.
Proof. exact (@frame_unref_n_holds native_image_ctx rc API AX codec_ERRNO_LOW). Qed.
Lemma q_LOG : s_holds API (@S_av_log native_image_ctx AL_STK av_log_pre) AV_LOG.
Proof. exact (@av_log_holds native_image_ctx rc API AX codec_ERRNO_LOW). Qed.

Lemma gb_stk_v : GB_STK = 8624. Proof. vm_compute. reflexivity. Qed.
Lemma fstk_v : FSTK = 8544. Proof. vm_compute. reflexivity. Qed.
Lemma rs_stk_v : OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Rs.RS_STACK = 8336. Proof. vm_compute. reflexivity. Qed.
Lemma fp_stk_v : FP_STK = 256. Proof. vm_compute. reflexivity. Qed.
Lemma al_stk_v : AL_STK = 6320. Proof. vm_compute. reflexivity. Qed.
Lemma csn_stk_v : CSN_STK = 6384. Proof. vm_compute. reflexivity. Qed.
Lemma fu_stk_v : FU_STK = 256. Proof. vm_compute. reflexivity. Qed.

Local Notation GBP := (GBpre_jP (@csn_pre native_image_ctx) av_log_pre fu_pre_n GB_STK) (only parsing).

(* Revision-3 provider with ZERO12V rows 2*w and 2*ceil(w/2), including odd widths. *)
Theorem zero12v_gb_e7 : s_holds API (@S_ff_get_bufferP native_image_ctx rc rowY_z rowC_z GB_STK GBP
  GBfp_e2 GBX_e GBfail_fuzz3 (GBok_e7P OkHelpP.SARC MC.mchain)) FF_GET_BUFFER.
Proof.
pose proof gb_stk_v as G. pose proof fstk_v as F. pose proof rs_stk_v as R. pose proof fp_stk_v as P.
pose proof al_stk_v as L. pose proof csn_stk_v as C. pose proof fu_stk_v as U.
exact (@ffgbPe_joined7_of_fl native_image_ctx rc API AX codec_ERRNO_LOW q_CTXO rowY_z rowC_z rows_z_positive
  (codec_ERRNO_blk _ AX) codec_ALLOC_img codec_ALLOC_ctx codec_ALLOC_static q_BZ 128 GB_STK 32 q_CS
  ltac:(clear - G; scalar_lia) q_FP ltac:(clear - G P; scalar_lia) ltac:(clear - G F; scalar_lia) q_RU ltac:(clear - G; scalar_lia) q_RS
  ltac:(clear - G R; scalar_lia)
  (@csn_pre native_image_ctx) av_log_pre fu_pre_n CSN_STK AL_STK FU_STK
  q_CSN q_LOG q_FU csn_pre_stable av_log_pre_low fu_pre_n_stable
  ltac:(clear - G L C U; scalar_lia) OkHelpP.SARC FU_STK q_FU av_log_pre_wst2 ltac:(clear - G U; scalar_lia)).
Qed.

(* GB, exactly the body's hypothesis *)
Theorem zero12v_GB : s_holds API (@S_ff_get_bufferP native_image_ctx rc rowY_z rowC_z GB_STK GBP
  GBfp_e2 GBX_e GBfail_fuzz3 (@GBok_z native_image_ctx rc)) FF_GET_BUFFER.
Proof. exact (ffgbP_post_weak API _ _ _ _ _ _ _ _ _ _ e7_z zero12v_gb_e7). Qed.

(* GB_local, exactly the body's hypothesis *)
Theorem zero12v_GB_local : forall h1 h2 cf, hlow_eq h1 h2 -> GBP h1 cf -> GBP h2 cf.
Proof.
pose proof gb_stk_v as G. pose proof fstk_v as F. pose proof rs_stk_v as R. pose proof fp_stk_v as P.
pose proof al_stk_v as L. pose proof csn_stk_v as C. pose proof fu_stk_v as U.
exact (@GBpre_jPe_local native_image_ctx rc codec_ERRNO_LOW 128 GB_STK ltac:(clear - G; scalar_lia) ltac:(clear - G P; scalar_lia)
  (@csn_pre native_image_ctx) av_log_pre fu_pre_n CSN_STK AL_STK FU_STK
  csn_pre_stable av_log_pre_low fu_pre_n_stable ltac:(clear - G L C U; scalar_lia) OkHelpP.SARC FU_STK av_log_pre_wst2
  ltac:(clear - G U; scalar_lia)).
Qed.

(* The old S_zero12v entailment is still conditional on PACKET. *)
Theorem zero12v_requested_if_packet : PACKET -> s_holds API S_zero12v CA_decode_frame.
Proof. exact (zero12v_decode_conditional zero12v_GB). Qed.
(* Explicit packet caller preconditions, using the already-defined contract boundary. *)
Theorem zero12v_body_closed : s_holds API S_packet CA_decode_frame.
Proof. exact (zero12v_packet_contract zero12v_GB). Qed.
End q.
End NativeWorldImage.
