(* SPDX-License-Identifier: MIT *)
(* FfgbJoinFlP: PROVED: ffgbPe_joined7_fl (any call flags); ffgbPe_joined7_of_fl, ffgbPe_joined_of7_fl (the old joined statements at 0).
   Content: revision 3 (sets-rev3b): the public joined provider EINVAL \/ ENOMEM \/ success, success
   post GBok_e7P, for ANY call flags fl (S_ff_get_buffer_flP fl); nrP_or_fl; legs ffgbP_einval_fl, ffgbP_enomem_fl, ffgbP_ok7_fl.
   Template of the three-plane buffer-path set ffgb3 (ProofKit, FFmpeg/Composition/Ffgb3), rendered into a decoder
   root by stage_canon.py --set ffgb3 as theories/Harness/NativeExecution/Ffgb3/FfgbJoinFlP.v (logical
   NativeWorld.Exp.Ffgb3.FfgbJoinFlP); substitutions ZERO12V_fuzzer / ZERO12V only.  Requires the decode-rule set canon rendered
   in the same root (GbFmt, Fg2SpecP, FfgbP, FfgbEP) and the decoder-local NativeWorld.Exp.Canon.Params.
   Descends from CLJR (in-progress-proofs/ffmpeg-cljr-main) theories/the set's FfgbJoin7P source (imports and section) and FfgbJoinP.nrP_or;
   generator chain: runs/sets-rev3/ffgb3/scripts/mk_flags.py (job sets-rev3b; asserted edits).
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import FfgbStrP FfgbJoinPe FfgbJoin7P.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require FgbEinvalFlP FgbEnomemFlP.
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


Lemma nrP_or_fl : forall fl stk P1 P2 G pc,
  s_holds API (S_ff_get_buffer_nr_flP fl rowY rowC stk P1 G) pc -> s_holds API (S_ff_get_buffer_nr_flP fl rowY rowC stk P2 G) pc ->
  s_holds API (S_ff_get_buffer_nr_flP fl rowY rowC stk (fun h cf => P1 h cf \/ P2 h cf) G) pc.
Proof.
intros fl stk P1 P2 G pc H1 H2 s [[[c f] w] ht] (Habi & Hfp & Hpre).
cbn [sc_pre S_ff_get_buffer_nr_flP S_ff_get_buffer_flP] in Hpre. destruct Hpre as ([Hp|Hp] & R).
- exact (H1 s (c, f, w, ht) (conj Habi (conj Hfp (conj Hp R)))).
- exact (H2 s (c, f, w, ht) (conj Habi (conj Hfp (conj Hp R)))).
Qed.
(* ---------- the three legs and the joined provider for ANY call flags fl ---------- *)
Theorem ffgbP_ok7_fl : forall fl,
  s_holds API (S_ff_get_buffer_nr_flP fl rowY rowC GBstk GBpre_okP (GBok_e7P sar_ok MC.mchain)) FF_GET_BUFFER.
Proof.
intros fl. apply (ffgb_ok_holds_flP7 API AX ERRNO_LOW CTXO rowY rowC ROWS CSstk GBstk OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.Fg2OkP_1.FSTK RUstk CS STK FP STKP);
  try assumption.
- unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.Fg2OkP_1.FSTK in *. clear - STKG. lia.
- unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.Fg2OkP_1.FSTK. lia.
- exact (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.Fg2OkP_4.fgb2_okd_P_holds API AX ERRNO_LOW ALLOC_img ALLOC_ctx ALLOC_static ERRNO_blk BZ).
Qed.
Theorem ffgbP_einval_fl : forall fl GBok',
  s_holds API (S_ff_get_buffer_nr_flP fl rowY rowC GBstk (GBpre_ev3 CSpre LOGpre FUpre GBstk) GBok') FF_GET_BUFFER.
Proof.
intros fl GBok'. destruct STKE as (E1 & E2 & E3 & E4 & E5 & E6).
exact (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.FgbEinvalFlP.ffgb_einval_flP CSpre LOGpre FUpre GBstk rowY rowC GBok' API AX ERRNO_LOW CSNstk LOGstk FUstk
  CSN LOG FU CS_st LOG_st FU_st (conj E1 (conj E2 (conj E3 (conj E4 (conj E5 E6))))) fl).
Qed.
Theorem ffgbP_enomem_fl : forall fl GBok',
  s_holds API (S_ff_get_buffer_nr_flP fl rowY rowC GBstk (GBpre_em3P LOGpre ALP) GBok') FF_GET_BUFFER.
Proof.
intros fl GBok'. destruct STKE as (E1 & E2 & E3 & E4 & E5 & E6). destruct STKM as (M1 & M2 & M3).
pose proof (al_P_holds API AX ERRNO_LOW) as AL.
pose proof (fgb2_refuse_holds_P API AX ERRNO_LOW 48 ALP ltac:(lia) AL
  ltac:(intros h c (_ & Hc & _); exact Hc) (alP_local (rc := rc))) as GB2.
eapply (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.FgbEnomemFlP.ffgb_enomem_flP LOGpre 48 ALP GBstk rowY rowC GBok' API AX ERRNO_LOW CSstk LOGstk FUNstk);
  [exact CS | exact FP | exact GB2 | exact LOG | exact FUN | exact (alP_pre_wst2 (rc := rc)) | exact LOGW_st | lia].
Qed.

(* THE RESULT for any flags: EINVAL \/ ENOMEM \/ success, success post GBok_e7P, ABI argument list [c; f; fl] *)
Theorem ffgbPe_joined7_fl : forall fl,
  s_holds API (@S_ff_get_buffer_flP native_image_ctx rc fl rowY rowC GBstk GBpre_jPe GBfp_e2 GBX_e GBfail_fuzz3
    (GBok_e7P sar_ok MC.mchain)) FF_GET_BUFFER.
Proof.
intros fl.
apply (nrP_or_fl fl); [apply ffgbP_einval_fl|].
apply (nrP_or_fl fl); [apply ffgbP_enomem_fl|].
exact (ffgbP_ok7_fl fl).
Qed.

(* the old joined statements, derived from the any-flags provider at fl = 0 *)
Theorem ffgbPe_joined7_of_fl : s_holds API (@S_ff_get_bufferP native_image_ctx rc rowY rowC GBstk GBpre_jPe GBfp_e2 GBX_e GBfail_fuzz3
  (GBok_e7P sar_ok MC.mchain)) FF_GET_BUFFER.
Proof. exact (ffgbPe_joined7_fl 0). Qed.
Theorem ffgbPe_joined_of7_fl : s_holds API (@S_ff_get_bufferP native_image_ctx rc rowY rowC GBstk GBpre_jPe GBfp_e2 GBX_e GBfail_fuzz3
  (GBok_e6P sar_ok MC.mchain)) FF_GET_BUFFER.
Proof. exact (ffgbP_post_weak API _ _ _ _ _ _ _ _ _ _ (GBok_e7_e6 sar_ok MC.mchain) ffgbPe_joined7_of_fl). Qed.
End j.

(* ---------- GBok_e7P is local ---------- *)
End NativeWorldImage.
