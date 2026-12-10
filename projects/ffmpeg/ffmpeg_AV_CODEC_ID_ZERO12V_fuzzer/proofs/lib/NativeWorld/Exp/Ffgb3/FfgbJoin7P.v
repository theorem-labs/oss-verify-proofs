(* SPDX-License-Identifier: MIT *)
(* FfgbJoin7P: PROVED: ffgbP_ok7, ffgbPe_joined7, ffgbPe_joined_of7, GBok_e7P_local.
   Content: the three-way joined contract with the strengthened post GBok_e7P; the installed GBok_e6P statement recovered from it.
   Template of the three-plane buffer-path set ffgb3 (ProofKit, FFmpeg/Composition/Ffgb3), rendered into a decoder
   root by stage_canon.py --set ffgb3 as theories/Harness/NativeExecution/Ffgb3/FfgbJoin7P.v (logical
   NativeWorld.Exp.Ffgb3.FfgbJoin7P); substitutions ZERO12V_fuzzer / ZERO12V only.  Requires the decode-rule set canon rendered
   in the same root (GbFmt, Fg2SpecP, FfgbP, FfgbEP) and the decoder-local NativeWorld.Exp.Canon.Params.
   Descends from CLJR (in-progress-proofs/ffmpeg-cljr-main) theories/new (revision 2);
   generator chain: runs/ffgb-post-strength/scripts/mk_join7.py: FfgbJoinPe's imports and section copied, new theorems.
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import FfgbStrP FfgbJoinPe.
Import ListNotations.
Open Scope Z_scope.
Module MC := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.MChain.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Local Notation ALP := (AL_PREP Params.PIXDESC Params.AL_JT) (only parsing).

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


Theorem ffgbP_ok7 : s_holds API (S_ff_get_buffer_nrP rowY rowC GBstk GBpre_okP (GBok_e7P sar_ok MC.mchain)) FF_GET_BUFFER.
Proof.
apply (ffgb_ok_holds_P7 API AX ERRNO_LOW CTXO rowY rowC ROWS CSstk GBstk OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.Fg2OkP_1.FSTK RUstk CS STK FP STKP);
  try assumption.
- unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.Fg2OkP_1.FSTK in *. clear - STKG. lia.
- unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.Fg2OkP_1.FSTK. lia.
- exact (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.Fg2OkP_4.fgb2_okd_P_holds API AX ERRNO_LOW ALLOC_img ALLOC_ctx ALLOC_static ERRNO_blk BZ).
Qed.

(* THE RESULT (strengthened): EINVAL \/ ENOMEM \/ success, success post GBok_e7P *)
Theorem ffgbPe_joined7 : s_holds API (@S_ff_get_bufferP native_image_ctx rc rowY rowC GBstk GBpre_jPe GBfp_e2 GBX_e GBfail_fuzz3
  (GBok_e7P sar_ok MC.mchain)) FF_GET_BUFFER.
Proof.
apply (nrP_or API rowY rowC); [eapply ffgbP_einval; eassumption|].
apply (nrP_or API rowY rowC); [eapply ffgbP_enomem; eassumption|].
exact ffgbP_ok7.
Qed.

(* the installed joined statement (post GBok_e6P) follows *)
Theorem ffgbPe_joined_of7 : s_holds API (@S_ff_get_bufferP native_image_ctx rc rowY rowC GBstk GBpre_jPe GBfp_e2 GBX_e GBfail_fuzz3
  (GBok_e6P sar_ok MC.mchain)) FF_GET_BUFFER.
Proof. exact (ffgbP_post_weak API _ _ _ _ _ _ _ _ _ _ (GBok_e7_e6 sar_ok MC.mchain) ffgbPe_joined7). Qed.
End j.

(* ---------- GBok_e7P is local ---------- *)
Section l. Context {rc : RunCeil}.
Lemma GBok_e7P_local : forall sar_ok h1 h2 h1' h2' cf x, hlow_eq h1 h2 -> hlow_eq h1' h2' ->
  GBok_e7P sar_ok MC.mchain h1 cf h1' x -> GBok_e7P sar_ok MC.mchain h2 cf h2' x.
Proof.
intros sar_ok h1 h2 h1' h2' [c f] x H1 H2 (H6 & G).
split; [exact (GBok_e6P_local sar_ok h1 h2 h1' h2' (c, f) x H1 H2 H6)|].
pose proof YM05.alloc_ceiling_val as ACV.
pose proof H1 as (EL & EA & Emd & Em). pose proof H2 as (EL' & EA' & Emd' & Em').
assert (Hb : 0 <= c + 112 /\ c + 120 <= alloc_ceiling).
{ pose proof H6 as H6'. unfold GBok_e6P, GBok_e5P, GBok_e2P in H6'. destruct H6' as (((Hg & _) & _ & _) & _ & _ & _). cbn in Hg. destruct Hg as (P & sz & xs & w1 & ht1 & _ & _ & A1 & A2 & _). split; assumption. }
destruct Hb as (Hc0 & Hc1).
assert (X4 : forall a v, 0 <= a -> a + 4 <= alloc_ceiling -> h4 h1 a v -> h4 h2 a v)
  by (unfold h4, fld4; intros a v Ha Hb H k Hk; rewrite <- Em by lia; apply H; exact Hk).
cbn beta iota in G |- *.
destruct G as (w & ht & Hw & Hh & R1 & R2 & R3 & E1 & E2 & E3 & E4 & E5 & E6 & p0 & p1 & p2 & B0 & N0 & Q0 & B1 & N1 & Q1 & B2 & N2 & Q2).
exists w, ht. split; [apply X4; [clear - Hc0; lia | clear - Hc1; lia | exact Hw]|].
split; [apply X4; [clear - Hc0; lia | clear - Hc1; lia | exact Hh]|].
do 3 (split; [assumption|]). do 6 (split; [assumption|]).
exists p0, p1, p2. rewrite <- EA, <- EA', <- EL'. tauto.
Qed.
End l.
End NativeWorldImage.
