(* SPDX-License-Identifier: MIT *)
(* FfgbJoinPe: PROVED: ffgbP_enomem, ffgbPe_joined, GBpre_jPe_local.
   Content: THE END THEOREM ffgbPe_joined: s_holds API (S_ff_get_bufferP rowY rowC GBstk
   (GBpre_jP CSpre LOGpre FUpre GBstk) GBfp_e2 GBX_e GBfail_fuzz3 (GBok_e6P sar_ok mchain)) FF_GET_BUFFER: EINVAL \/ ENOMEM \/ success,
   exactly the shape the decode-rule adapters (canon PreP / OkAdP / HeldP) take as ff_get_buffer's contract.
   Template of the three-plane buffer-path set ffgb3 (ProofKit, FFmpeg/Composition/Ffgb3), rendered into a decoder
   root by stage_canon.py --set ffgb3 as theories/Harness/NativeExecution/Ffgb3/FfgbJoinPe.v (logical
   NativeWorld.Exp.Ffgb3.FfgbJoinPe); substitutions ZERO12V_fuzzer / ZERO12V only.  Requires the decode-rule set canon rendered
   in the same root (GbFmt, Fg2SpecP, FfgbP, FfgbEP) and the decoder-local NativeWorld.Exp.Canon.Params.
   Descends from CLJR (in-progress-proofs/ffmpeg-cljr-main) theories/Codec/Gb411/FfgbJoin411e.v;
   generator chain: runs/ffgb-generic2/scripts/gen_e.py (HAND rewrites + SUBS, asserted).
   Template made by runs/ffgb-template/scripts/mk_templates.py.  Comments below that name format 7 / codec 36 / 411
   are inherited from the CLJR text and describe its format-7 instance.
   Checked: Dune build at format 7 (CLJR) in a private root copy; scratch compiles at formats 75 and 0 on the R210
   image.  No Admitted / Axiom; end theorems assume only the Rocq primitives and Classical_Prop.classic. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YM06 YM02 YP09 YO0i YO0f YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d YO0o YL07 YL01.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YO0d YO0o.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang ImgRo LibBase Conseq.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require CallKit.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Spec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import FfgbRo FfgbSites.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import LibEntry.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Log Require Import AvLog.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbArith Gb2Spec Gb2SpecN FfgbSpec FgbE FgbEinval FgbSok3 GbFuzzNl GbFuzz GbHarness GbFuzz2 GbFuzz3 FgbRes FfgbSpec5 FfgbSpec6 FgbOkLem FgbProps FgbFail5 FgbJoinLoc.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.MChain OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Rs OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Bz2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BigS Require FgbProps2GS.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import Fg2SpecP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import Fg2CbSpecP Fg2OkP_1 Fg2OkP_4.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import FgbOkPreP FgbSokP_6 FgbJoinLocP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YAddr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FgbUnrefN FgbEnomem FgbEnomem2 FgbEnomemWst.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import AlNP FgbRefuseP FgbEnomem2P FgbFail5P FfgbJoinP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require GbFmt.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Params.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import Fg2SpecP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import Fg2CbSpecP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import FfgbP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import FfgbGenP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import FfgbOkJoinP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import FfgbEP.
Import ListNotations.
Open Scope Z_scope.
Module MC := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.MChain.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Local Notation ALP := (AL_PREP Params.PIXDESC Params.AL_JT) (only parsing).

(* avcodec_align_dimensions2's 411 precondition: below the ceiling, outside the ENOMEM write set (FgbEnomemWst.al_pre_wst2 at 411) *)
Section w. Context {rc : RunCeil}.
Lemma alP_pre_wst2 : forall c f, (AX_page_end <= c \/ 4096 <= c /\ c + 880 <= AX_page_ro) -> c + 880 <= alloc_ceiling ->
  (AX_page_end <= f \/ 4096 <= f /\ f + 424 <= AX_page_ro) -> (c + 880 <= f \/ f + 424 <= c) ->
  wst (fun h => ALP h c) (W1f c f).
Proof.
intros c f Hc0 Hc1 Hf0 Dcf h h' (H0 & H1 & H24 & H136 & H720 & Hd & Hj & D1 & D2) _ _ _ E.
pose proof YM05.alloc_ceiling_val as ACV. pose proof eimg2 as EI.
assert (K : (Params.PIXDESC + 112 <=? errno_addr B) || (errno_addr B + 4 <=? Params.PIXDESC) = true /\
            (Params.AL_JT + 4 <=? errno_addr B) || (errno_addr B + 4 <=? Params.AL_JT) = true) by (split; vm_compute; reflexivity).
destruct K as [K1 K2]. apply orb_prop in K1, K2. rewrite !Z.leb_le in K1, K2.
assert (Lit : Params.PIXDESC + 112 <= AX_page_end /\ Params.AL_JT + 4 <= AX_page_end /\
  AX_page_ro <= Params.PIXDESC /\ AX_page_ro <= Params.AL_JT /\ AX_page_ro <= AP /\
  (Params.PIXDESC + 112 <= AP \/ AP + 8 <= Params.PIXDESC) /\
  (Params.AL_JT + 4 <= AP \/ AP + 8 <= Params.AL_JT))
  by (unfold AP, ALLOC_PIXELS_G; lia).
assert (NW : forall a, AX_page_end <= a \/ a + 1 <= AX_page_ro -> a + 1 <= c + 140 \/ c + 144 <= a -> a + 1 <= f \/ f + 424 <= a -> ~ W1f c f a)
  by (intros a Ha Hb Hf; unfold W1f, W0f, AP, ALLOC_PIXELS_G; lia).
split; [exact H0|]. split; [exact H1|].
split; [apply (h4_keep (W1f c f) h h' (c + 24) Params.CODEC ltac:(lia) ltac:(lia)); [intros i Hi; split; [lia | apply NW; lia] | exact E | exact H24]|].
split; [apply (h4_keep (W1f c f) h h' (c + 136) Params.FMT ltac:(lia) ltac:(lia)); [intros i Hi; split; [lia | apply NW; lia] | exact E | exact H136]|].
split; [apply (h4_keep (W1f c f) h h' (c + 720) 0 ltac:(lia) ltac:(lia)); [intros i Hi; split; [lia | apply NW; lia] | exact E | exact H720]|].
split; [intros i Hi; rewrite E by (try lia; unfold W1f, W0f; lia); exact (Hd i Hi)|].
split; [intros i Hi; rewrite E by (try lia; unfold W1f, W0f; lia); exact (Hj i Hi)|].
split; [exact D1 | exact D2].
Qed.
Lemma alP_local : forall (h h' : hstate) (c : Z), ALP h c ->
  h_L h' = h_L h -> h_A h' = h_A h -> h_md h' = h_md h ->
  (forall a, 0 <= a < alloc_ceiling -> mbyte zsegs (h_mem h') a = mbyte zsegs (h_mem h) a) -> ALP h' c.
Proof.
intros h h' c (H0 & H1 & H24 & H136 & H720 & Hd & Hj & D1 & D2) _ _ _ Hm. pose proof YM05.alloc_ceiling_val as ACV.
split; [exact H0|]. split; [exact H1|].
split; [intros k Hk; unfold h4, fld4 in *; rewrite Hm by lia; exact (H24 k Hk)|].
split; [intros k Hk; unfold h4, fld4 in *; rewrite Hm by lia; exact (H136 k Hk)|].
split; [intros k Hk; unfold h4, fld4 in *; rewrite Hm by lia; exact (H720 k Hk)|].
split; [intros i Hi; rewrite Hm by lia; exact (Hd i Hi)|].
split; [intros i Hi; rewrite Hm by lia; exact (Hj i Hi)|].
split; assumption.
Qed.
End w.

Section j. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.
Hypothesis ERRNO_LOW : 0 <= errno_addr B /\ errno_addr B + 4 <= alloc_ceiling.
Hypothesis CTXO : forall L A m md x, MR L A m md -> CallKit.ctxX x -> owned B L A x.
Variables (rowY rowC : Z -> Z).
Hypothesis ROWS : forall w, 1 <= w < 2 ^ 21 -> 0 <= rowY w <= GbFmt.ls0f Params.pf w /\ 0 <= rowC w <= GbFmt.ls12f Params.pf w.
Hypothesis ERRNO_blk : forall L A m md p n i, MR L A m md -> In (p, n) (user_blocks A) -> 0 <= i < n ->
  ~ (errno_addr B <= ptr_addr L p + i < errno_addr B + 4).
(* fuzz_get_buffer2's environment (Fg2OkP_4) *)
Hypothesis ALLOC_img : forall i, 0 <= i < 16 -> in_img B (ALLOC_PIXELS_G + i).
Hypothesis ALLOC_ctx : forall i, 0 <= i < 16 -> ~ (ms_ctx B <= ALLOC_PIXELS_G + i < ms_ctx B + CTX_SIZE).
Hypothesis ALLOC_static : forall i, 0 <= i < 16 -> ~ static_owned B (ALLOC_PIXELS_G + i).
Hypothesis BZ : s_holds API OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Bz2.S_buffer_allocz3 CA_av_buffer_allocz.
(* the success path's other callees *)
Variables (CSstk GBstk RUstk : Z).
Hypothesis CS : s_holds API (S_check_size2_pos CSstk) FFGB_CHECK_SIZE2.
Hypothesis STK : 16 <= CSstk /\ 80 + CSstk <= GBstk /\ 96 <= GBstk.
Hypothesis FP : s_holds API OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BigS.FgbProps2GS.S_frame_props_c2g FFGB_FRAME_PROPS.
Hypothesis STKP : 80 + FP_STK <= GBstk.
Hypothesis STKG : 80 + FSTK <= GBstk.
Hypothesis RU : s_holds API (S_rs_unref_null RUstk) FFGB_RS_UNREF.
Hypothesis STKU : 16 <= RUstk /\ 80 + RUstk <= GBstk.
Hypothesis RS : s_holds API OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Rs.S_refstruct_alloc0 FFGB_RS_ALLOC.
Hypothesis STKR : 80 + OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Rs.RS_STACK <= GBstk.
(* the EINVAL path's callees (FgbFail5) *)
Variables (CSpre LOGpre FUpre : hstate -> Z -> Prop) (CSNstk LOGstk FUstk : Z).
Hypothesis CSN : s_holds API (S_check_size2_neg CSNstk CSpre) FFGB_CHECK_SIZE2.
Hypothesis LOG : s_holds API (@S_av_log native_image_ctx LOGstk LOGpre) AV_LOG.
Hypothesis FU : s_holds API (S_frame_unref_nobuf FUstk FUpre) FFGB_FRAME_UNREF.
Hypothesis CS_st : low_stable CSpre 800.
Hypothesis LOG_st : low_stable LOGpre 800.
Hypothesis FU_st : low_stable FUpre 424.
Hypothesis STKE : 0 <= CSNstk /\ 0 <= LOGstk /\ 0 <= FUstk /\ 80 + CSNstk <= GBstk /\ 80 + LOGstk <= GBstk /\ 80 + FUstk <= GBstk.
Variable sar_ok : Z -> Z -> Z -> Prop.

(* the ENOMEM leg's own premises *)
Variable FUNstk : Z.
Hypothesis FUN : s_holds API (S_frame_unref_nobuf FUNstk fu_pre_n) FFGB_FRAME_UNREF.
Hypothesis LOGW_st : forall c f, (AX_page_end <= c \/ 4096 <= c /\ c + 880 <= AX_page_ro) -> c + 880 <= alloc_ceiling ->
  (AX_page_end <= f \/ 4096 <= f /\ f + 424 <= AX_page_ro) -> (c + 880 <= f \/ f + 424 <= c) ->
  wst (fun h => LOGpre h c) (W1f c f).
Hypothesis STKM : 0 <= FUNstk /\ 80 + (176 + 48) <= GBstk /\ 80 + FUNstk <= GBstk.

(* [GBpre_jPe] / [GBpre_em3_P] are canon-adapters3's [FfgbEP.GBpre_jP] / [FfgbEP.GBpre_em3P] (imported) *)
Local Notation GBpre_jPe := (GBpre_jP CSpre LOGpre FUpre GBstk) (only parsing).

Theorem ffgbP_enomem : forall GBok', s_holds API (S_ff_get_buffer_nrP rowY rowC GBstk (GBpre_em3P LOGpre ALP) GBok') FF_GET_BUFFER.
Proof.
intros GBok'. destruct STKE as (E1 & E2 & E3 & E4 & E5 & E6). destruct STKM as (M1 & M2 & M3).
apply (nrP_of_false API ERRNO_LOW rowY rowC); [lia|].
apply (gnl_of_nl API ERRNO_LOW GBstk _ _ FF_GET_BUFFER ltac:(lia)).
apply (ffgb_nl_of_hframe API ERRNO_LOW GBstk _ _ FF_GET_BUFFER ltac:(lia)).
pose proof (al_P_holds API AX ERRNO_LOW) as AL.
pose proof (fgb2_refuse_holds_P API AX ERRNO_LOW 48 ALP ltac:(lia) AL
  ltac:(intros h c (_ & Hc & _); exact Hc) (alP_local (rc := rc))) as GB2.
eapply (ffgb_enomem5_P LOGpre 48 ALP GBstk (fun _ _ _ _ => False) API AX ERRNO_LOW CSstk LOGstk FUNstk);
  [exact CS | exact FP | exact GB2 | exact LOG | exact FUN | exact (alP_pre_wst2 (rc := rc)) | exact LOGW_st | lia].
Qed.

(* THE RESULT: S_ff_get_bufferP rowY rowC at FF_GET_BUFFER, failure post GBfail_fuzz3, class EINVAL \/ ENOMEM \/ success *)
Theorem ffgbPe_joined : s_holds API (@S_ff_get_bufferP native_image_ctx rc rowY rowC GBstk GBpre_jPe GBfp_e2 GBX_e GBfail_fuzz3
  (GBok_e6P sar_ok MC.mchain)) FF_GET_BUFFER.
Proof.
apply (nrP_or API rowY rowC); [eapply ffgbP_einval; eassumption|].
apply (nrP_or API rowY rowC); [apply ffgbP_enomem|].
eapply ffgbP_ok; eassumption.
Qed.

Lemma GBpre_jPe_local : forall h1 h2 cf, hlow_eq h1 h2 -> GBpre_jPe h1 cf -> GBpre_jPe h2 cf.
Proof.
intros h1 h2 cf E [H|[H|H]].
- left. exact (GBpre_ev3_local CSpre LOGpre FUpre GBstk CS_st LOG_st FU_st h1 h2 cf E H).
- right. left. destruct STKE as (E1 & E2 & E3 & E4 & E5 & E6). destruct STKM as (M1 & M2 & M3).
  eapply (GBpre_em3_P_local LOGpre 48 ALP GBstk ERRNO_LOW CSstk LOGstk FUNstk);
    first [exact E | exact H | exact (alP_pre_wst2 (rc := rc)) | exact LOGW_st | (unfold FP_STK in *; lia) | lia | idtac].
- right. right. exact (GBpre_okP_local h1 h2 cf E H).
Qed.
End j.
End NativeWorldImage.
