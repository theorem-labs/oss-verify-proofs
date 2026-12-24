(* SPDX-License-Identifier: MIT *)
(* FgbFail5P: PROVED: ffgb_enomem5_P.
   Content: the ENOMEM leg with the frame cleanup (frame_unref at fu_pre_n).
   Template of the three-plane buffer-path set ffgb3 (ProofKit, FFmpeg/Composition/Ffgb3), rendered into a decoder
   root by stage_canon.py --set ffgb3 as theories/Harness/NativeExecution/Ffgb3/FgbFail5P.v (logical
   NativeWorld.Exp.Ffgb3.FgbFail5P); substitutions ZERO12V_fuzzer / ZERO12V only.  Requires the decode-rule set canon rendered
   in the same root (GbFmt, Fg2SpecP, FfgbP, FfgbEP) and the decoder-local NativeWorld.Exp.Canon.Params.
   Descends from CLJR (in-progress-proofs/ffmpeg-cljr-main) theories/Codec/Gb411/FgbFail5_411.v;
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
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From LinuxProcessSemantics.Common Require Import PropExec FPSteps Hoare.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep YO05 YO03 YO0j YO0m YO0o YO09 YO04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBLoop ExtBFrame Y216Nest Y216NestArith.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import FnBaseH.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Impl0.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import LibBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import MRUser FnInv FnRet CallSiteK CallKit.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import FfgbRo.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import ImgRo.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Spec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbHarness.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbFuzz.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbFuzz2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbFuzz3.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Log Require Import AvLog.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FfgbSpec FgbE FgbCall FgbEinval.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import LibEntry.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvLogEnt.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YAddr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import Gb2Spec FgbEinv3 FgbProps FgbUnrefN FgbEnomemE2 FgbEnomem2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FgbProps2 FgbEinv4.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FgbEnomem4.

From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FgbFail5.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import FgbEnomemE2P.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BigS Require Import FgbProps2GS.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import AlNP FgbRefuseP FgbEnomem2P.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require GbFmt.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Params.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import Fg2SpecP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import Fg2CbSpecP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import FfgbP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import FfgbGenP.
Import ListNotations.
Open Scope Z_scope.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

(* ================= ENOMEM ================= *)
Section em. Context {rc : RunCeil}.
Variables (LOGpre : hstate -> Z -> Prop) (ALstk : Z) (ALpre : hstate -> Z -> Prop) (EMstk : Z).
Local Notation SM := (S_ffgb_enomem2_P LOGpre ALpre EMstk).
Definition GBpre_em3_P (h : hstate) (cf : Z * Z) : Prop :=
  let '(c, f) := cf in
  0 <= c /\ c + 880 <= alloc_ceiling /\
  forall w ht, 0 <= w < 2 ^ 32 -> 0 <= ht < 2 ^ 32 -> h4 h (c + 112) w -> h4 h (c + 116) ht -> sc_pre SM h (c, f, w, ht).
Variable GBok' : hstate -> Z * Z -> hstate -> gbx -> Prop.
Definition S_ffgb5_em_P : scontract (Z * Z * Z * Z) :=
  @S_ff_get_buffer native_image_ctx rc EMstk GBpre_em3_P GBfp_e2 GBX_e GBfail_fuzz3 GBok'.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.
Hypothesis ERRNO_LOW : 0 <= errno_addr B /\ errno_addr B + 4 <= alloc_ceiling.
Variables (CSstk LOGstk FUstk : Z).
Hypothesis CS : s_holds API (S_check_size2_pos CSstk) FFGB_CHECK_SIZE2.
Hypothesis FP : s_holds API S_frame_props_c2g FFGB_FRAME_PROPS.
Hypothesis GB2 : s_holds API (S_fgb2_refuse_P ALstk ALpre) FGB2.
Hypothesis LOG : s_holds API (@S_av_log native_image_ctx LOGstk LOGpre) AV_LOG.
Hypothesis FU : s_holds API (S_frame_unref_nobuf FUstk fu_pre_n) FFGB_FRAME_UNREF.
Hypothesis AL_st : forall c f, (AX_page_end <= c \/ 4096 <= c /\ c + 880 <= AX_page_ro) -> c + 880 <= alloc_ceiling ->
  (AX_page_end <= f \/ 4096 <= f /\ f + 424 <= AX_page_ro) -> (c + 880 <= f \/ f + 424 <= c) ->
  wst (fun h => ALpre h c) (W1f c f).
Hypothesis LOG_st : forall c f, (AX_page_end <= c \/ 4096 <= c /\ c + 880 <= AX_page_ro) -> c + 880 <= alloc_ceiling ->
  (AX_page_end <= f \/ 4096 <= f /\ f + 424 <= AX_page_ro) -> (c + 880 <= f \/ f + 424 <= c) ->
  wst (fun h => LOGpre h c) (W1f c f).
Hypothesis STK : 0 <= CSstk /\ 0 <= ALstk /\ 0 <= LOGstk /\ 0 <= FUstk /\ 80 + CSstk <= EMstk /\ 80 + FP_STK <= EMstk /\
  80 + (176 + ALstk) <= EMstk /\ 80 + LOGstk <= EMstk /\ 80 + FUstk <= EMstk.


Theorem ffgb_enomem5_P : s_holds API S_ffgb5_em_P FF_GET_BUFFER.
Proof.
pose proof (ffgb_enomem2_P_holds LOGpre ALstk ALpre EMstk API AX ERRNO_LOW CSstk LOGstk FUstk CS FP GB2 LOG FU AL_st LOG_st STK) as H0.
pose proof (s_holds_map API gmod SM FF_GET_BUFFER H0) as H.
pose proof YM05.alloc_ceiling_val as ACV.
apply (s_holds_conseq_wf API ERRNO_LOW (S_map gmod SM) S_ffgb5_em_P FF_GET_BUFFER H).
- intros [[[c f] w] ht]. reflexivity.
- cbn [sc_stk S_map S_ffgb_enomem2_P S_ffgb5_em_P S_ff_get_buffer]. destruct STK as (S1 & S2 & S3 & S4 & S5 & _). lia.
- intros h a x [].
- intros h [[[c f] w] ht] ((_ & _ & Hg) & Hw & Hh). exact (Hg _ _ (mod32 w) (mod32 ht) (h4_mod _ _ _ Hw) (h4_mod _ _ _ Hh)).
- intros h [[[c f] w] ht] h' r ((Hc0 & Hc1 & Hg) & Hw & Hh) HWF Hbd HMR Hr.
  pose proof (Hg _ _ (mod32 w) (mod32 ht) (h4_mod _ _ _ Hw) (h4_mod _ _ _ Hh)) as Hp.
  cbn [sc_ret S_map gmod S_ffgb_enomem2_P S_ffgb5_em_P S_ff_get_buffer] in Hr |- *. destruct Hr as (Hr & (SL & SA & Smd & Sm) & Hd' & Hwr & HwW).
  cbn [sc_pre S_ffgb_enomem2_P] in Hp.
  destruct Hp as (_ & _ & _ & Hf0 & Hf1 & Dcf & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (Hd & _) & _ &
    (pF & nF & HinF & HF1 & HF2) & _).
  destruct (mr_model B MR LAWS _ _ _ _ HMR) as (_ & Hlz & Hmt).
  assert (FWB : forall a, f <= a < f + 424 -> writable_at zsegs (h_mem h) a).
  { intros a Ha. destruct (mr_blocks B MR LAWS _ _ _ _ pF nF (a - ptr_addr (h_L h) pF) HMR HinF ltac:(lia)) as ([bb Hb] & _).
    replace (ptr_addr (h_L h) pF + (a - ptr_addr (h_L h) pF)) with a in Hb by lia.
    unfold writable_at, wview. rewrite Hb. discriminate. }
  (* nothing outside GBfp_e2 changes: the frame is back at its entry bytes *)
  assert (HS0 : hsame (GBfp_e2 (c, f)) h h').
  { split; [exact SL|]. split; [exact SA|]. split; [exact Smd|]. intros a Ha Hn.
    destruct (zdec_e f a (f + 424)) as [Hi|Hi].
    - assert (Hnf : ~ (120 <= a - f < 124) /\ ~ (276 <= a - f < 280)).
      { split; intros Q; apply Hn; left; [exists 120, 4 | exists 276, 4]; (split; [unfold FRAME_W2, FRAME_W; cbn; tauto | lia]). }
      replace a with (f + (a - f)) by lia.
      split; [exact (dflt_same_x (mkEnv (fun _ => Z_to_bv 64 0) (fun _ => [])) h h' f Hd Hd' (a - f) ltac:(lia) (proj1 Hnf) (proj2 Hnf))|].
      split; intros _; [apply Hwr; lia | apply FWB; lia].
    - apply Sm; [exact Ha|]. intros [Hx|Hx]; [unfold W0f in Hx; destruct Hx as [Hx|Hx]; [lia | apply Hn; cbn [GBfp_e2]; right; left; exact Hx]|].
      apply Hn. cbn [GBfp_e2]. right. right. exact Hx. }
  assert (HS0' : hsame (W1f c f) h h') by (split; [exact SL|]; split; [exact SA|]; split; [exact Smd | exact Sm]).
  destruct HS0 as (SL0 & SA0 & Smd0 & Sm0).
  split.
  { split; [rewrite SA0; exact HWF|]. split; [rewrite SA0; exact Hbd|]. split; [rewrite SL0; apply layout_le_refl|].
    split; [intros p n _ _; rewrite SL0; reflexivity|]. split; [|split].
    - exists (m_vmmaps (h_md h)). rewrite Smd0. destruct (h_md h) as [fd [maps lazy mat] io fs proc lim tm].
      cbn in Hlz, Hmt |- *. subst. reflexivity.
    - intros a Ha _ _ _ Hn. apply Sm0; [destruct Ha as [Ha|Ha]; [lia | pose proof (img_rng a Ha); lia] | exact Hn].
    - intros p n i Hin _ Hi Hn. destruct (mr_blocks_range B MR LAWS _ _ _ _ p n HMR Hin) as [P1 P2].
      exact (proj1 (Sm0 (ptr_addr (h_L h) p + i) ltac:(lia) Hn)). }
  split; [intros b Hb; rewrite SA0; exact Hb|].
  left. split; [lia|]. split.
  + split; [split; [right; exact Hr | intros b Hb; rewrite SA0 in Hb; exact Hb]|].
    exact (dflt_fields (mkEnv (fun _ => Z_to_bv 64 0) (fun _ => [])) h' f Hd' ltac:(lia) Hf1).
  + split.
    * split; [exact SL0|]. split; [exact SA0|]. split; [exact Smd0|]. exact Sm0.
    * intros a Ha Hw'. assert (D : W1f c f a \/ ~ W1f c f a) by (unfold W1f, W0f; lia).
      destruct D as [D|D]; [exact (HwW a D) | exact (proj1 (proj2 (Sm a Ha D)) Hw')].
- intros h a h' x [].
- intros h [[[c f] w] ht] h' r x ((_ & _ & Hg) & Hw4 & Hh4) Hr _ _ Hx _ Hw. cbn [sc_ret S_map gmod S_ffgb_enomem2_P] in Hr.
  pose proof (Hg _ _ (mod32 w) (mod32 ht) (h4_mod _ _ _ Hw4) (h4_mod _ _ _ Hh4)) as Hp. cbn [sc_pre S_ffgb_enomem2_P] in Hp. destruct Hp as (_ & _ & Hc1' & _ & Hf1 & _).
  destruct Hr as (_ & (_ & _ & _ & Sm) & _). apply (proj1 (proj2 (Sm x ltac:(lia) ltac:(unfold W1f, W0f, AP, ALLOC_PIXELS_G in *; lia)))). exact Hw.
Qed.

Lemma GBpre_em3_P_local : forall h1 h2 cf, hlow_eq h1 h2 -> GBpre_em3_P h1 cf -> GBpre_em3_P h2 cf.
Proof.
intros h1 h2 [c f] (EL & EA & Emd & Em) (Hc0 & Hc1 & Hg). pose proof YM05.alloc_ceiling_val as ACV.
assert (Em' : forall a, 0 <= a < alloc_ceiling -> mbyte zsegs (h_mem h2) a = mbyte zsegs (h_mem h1) a) by (intros; symmetry; apply Em; lia).
assert (Ew : forall (X : Z -> Prop) a, 0 <= a < alloc_ceiling -> ~ (errno_addr B <= a < errno_addr B + 4) -> ~ X a ->
  mbyte zsegs (h_mem h2) a = mbyte zsegs (h_mem h1) a) by (intros X a Ha _ _; exact (Em' a Ha)).
assert (X4 : forall a v, 0 <= a -> a + 4 <= alloc_ceiling -> h4 h1 a v -> h4 h2 a v)
  by (unfold h4, fld4; intros a v Ha Hb H k Hk; rewrite Em' by lia; apply H; exact Hk).
assert (Y4 : forall a v, 0 <= a -> a + 4 <= alloc_ceiling -> h4 h2 a v -> h4 h1 a v)
  by (unfold h4, fld4; intros a v Ha Hb H k Hk; rewrite Em by lia; apply H; exact Hk).
assert (X8 : forall a v, 0 <= a -> a + 8 <= alloc_ceiling -> h8 h1 a v -> h8 h2 a v)
  by (unfold h8, fld8, word_mem; intros a v Ha Hb H k Hk; rewrite Em' by lia; apply H; exact Hk).
split; [exact Hc0|]. split; [exact Hc1|]. intros w ht Rw0 Rh0 Hw Hh.
pose proof (Hg w ht Rw0 Rh0 (Y4 (c + 112) w ltac:(lia) ltac:(lia) Hw) (Y4 (c + 116) ht ltac:(lia) ltac:(lia) Hh)) as Hp.
cbn [sc_pre S_ffgb_enomem2_P] in Hp |- *.
destruct Hp as (Hro & Q1 & Q2 & Q3 & Q4 & Q5 & H12 & H16 & Hw4 & Hh4 & Hcw4 & Hch4 & H136 & H408 & H536 & H720 & Rw & Rh &
  (maxp & Hmp8 & Hsz) & (avci & lpp & Hfpc) & (cid & alloc & maxa & H24 & Rcid & Hd24 & Hap & Hmap & Ralloc & Rmaxa & Hbud) &
  Hapo & Hal & Hlog & (Hdf & (fl & Rfl & H276)) & Hinit & (pF & nF & HinF & HF1 & HF2) & (pC & nC & HinC & HC1 & HC2)).
assert (APv : 0 <= AP /\ AP + 16 <= AX_page_end) by (unfold AP, ALLOC_PIXELS_G; lia).
assert (DEC : FFGB_DECODER + 192 <= AX_page_end) by (unfold FFGB_DECODER; lia).
refine (conj _ (conj Q1 (conj Q2 (conj Q3 (conj Q4 (conj Q5 _)))))).
{ unfold RO in *. apply (img_ro_eq FFGB_RO h1 h2); [|exact Hro].
  intros x Hx. destruct (ffgb_ro_low x Hx) as [R1 _]. apply Em'. lia. }
split; [(apply X4; [lia | lia | exact H12])|]. split; [(apply X8; [lia | lia | exact H16])|].
split; [exact Hw|]. split; [exact Hh|].
split; [(apply X4; [lia | lia | exact Hcw4])|]. split; [(apply X4; [lia | lia | exact Hch4])|].
split; [(apply X4; [lia | lia | exact H136])|]. split; [(apply X8; [lia | lia | exact H408])|].
split; [(apply X8; [lia | lia | exact H536])|]. split; [(apply X4; [lia | lia | exact H720])|].
split; [exact Rw|]. split; [exact Rh|].
split; [exists maxp; split; [(apply X8; [lia | lia | exact Hmp8]) | exact Hsz]|].
split; [exists avci, lpp; exact (fp_ctx_st c f avci lpp h1 h2 Hfpc (eq_sym EL) (eq_sym EA) (eq_sym Emd) (Ew (W1f c f)))|].
split; [exists cid, alloc, maxa; split; [(apply X4; [lia | lia | exact H24])|]; split; [exact Rcid|];
  split; [unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.Gb2Spec.h1 in *; rewrite Em' by (unfold FFGB_DECODER; lia); exact Hd24|];
  split; [(apply X8; [lia | lia | exact Hap])|];
  split; [(apply X8; [unfold MAX_ALLOC_PIXELS_G; lia | unfold MAX_ALLOC_PIXELS_G; lia | exact Hmap])|]; tauto|].
split; [rewrite <- EL, <- EA; exact Hapo|].
split; [exact (AL_st c f Q1 Q2 Q3 Q5 h1 h2 Hal (eq_sym EL) (eq_sym EA) (eq_sym Emd) (Ew (W1f c f)))|].
split; [exact (LOG_st c f Q1 Q2 Q3 Q5 h1 h2 Hlog (eq_sym EL) (eq_sym EA) (eq_sym Emd) (Ew (W1f c f)))|].
split; [split; [apply (dflt_x_move h1 h2 f Hdf); intros i Hi; apply Em'; lia | exists fl; split; [exact Rfl | apply X4; [lia | lia | exact H276]]]|].
split; [rewrite <- EA; exact Hinit|].
split; [exists pF, nF; rewrite <- EL, <- EA; split; [exact HinF|]; split; [exact HF1 | exact HF2]|].
exists pC, nC. rewrite <- EL, <- EA. split; [exact HinC|]. split; [exact HC1 | exact HC2].
Qed.
End em.
End NativeWorldImage.
