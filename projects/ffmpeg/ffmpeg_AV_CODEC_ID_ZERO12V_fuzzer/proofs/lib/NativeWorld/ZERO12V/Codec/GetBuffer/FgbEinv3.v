(* SPDX-License-Identifier: MIT *)
(** ff_get_buffer's EINVAL exit as the failure side of OBLIGATION3, for the class of calls whose dimensions
    av_image_check_size2 refuses:
      [ffgb_einval3]   [Y216Spec.S_ff_get_buffer] with footprint [GBfp_e2], no exempt set, failure post
                       [GbFuzz3.GBfail_fuzz3] (and any success post), under the precondition [GBpre_ev]: the
                       precondition of [FfgbSpec.S_ffgb_einval] plus the frame at get_frame_defaults on entry
                       ([frame_dflt]); from [FgbEinval.ffgb_einval_holds];
      [GBpre_ev_local] [GBpre_ev] depends only on memory below the ceiling (the [GB_local] premise of the y216 proof);
      [y216_decode_einval]  decode_frame's contract over it ([TdecOut3.y216_decode3_holds], av_log closed);
                       its failure case is [GbSpec3.tfail3 (-22)] ([einval3_tfail]).
    Why the entry frame must be at defaults: av_frame_unref rewrites all 424 bytes of the AVFrame, and OBLIGATION3's
    failure post keeps every byte outside FRAME_W2; [frame_dflt] on entry makes the bytes before and after equal. *)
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import LibBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import MRUser FnInv FnRet CallSiteK CallKit.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import FfgbRo.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import ImgRo.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Spec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbHarness.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbFuzz2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbFuzz3.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Log Require Import AvLog.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FfgbSpec FgbE FgbCall FgbEinval.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import LibEntry.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvLogEnt.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Export GbDflt.
Import ListNotations.
Open Scope Z_scope.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

Section c. Context {rc : RunCeil}.
Variable sar_ok : Z -> Z -> Z -> Prop.
Variables (CSpre LOGpre FUpre : hstate -> Z -> Prop) (EVstk : Z).
Local Notation SE := (S_ffgb_einval CSpre FUpre EVstk LOGpre).

(* the class precondition: avctx below the ceiling, and for the context's width / height the EINVAL exit's
   precondition with the frame at get_frame_defaults *)
Definition GBpre_ev (h : hstate) (cf : Z * Z) : Prop :=
  let '(c, f) := cf in
  0 <= c /\ c + 800 <= alloc_ceiling /\
  forall w ht, h4 h (c + 112) w -> h4 h (c + 116) ht -> sc_pre SE h (c, f, w, ht) /\ frame_dflt h f.

Definition S_ffgb3_ev : scontract (Z * Z * Z * Z) :=
  @S_ff_get_buffer native_image_ctx rc EVstk GBpre_ev GBfp_e2 GBX_e GBfail_fuzz3 (GBok_e2 sar_ok).

Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.
Hypothesis ERRNO_LOW : 0 <= errno_addr B /\ errno_addr B + 4 <= alloc_ceiling.
Variables (CSstk LOGstk FUstk : Z).
Hypothesis CS : s_holds API (S_check_size2_neg CSstk CSpre) FFGB_CHECK_SIZE2.
Hypothesis LOG : s_holds API (@S_av_log native_image_ctx LOGstk LOGpre) AV_LOG.
Hypothesis FU : s_holds API (S_frame_unref_nobuf FUstk FUpre) FFGB_FRAME_UNREF.
Hypothesis CS_st : low_stable CSpre 800.
Hypothesis LOG_st : low_stable LOGpre 800.
Hypothesis FU_st : low_stable FUpre 424.
Hypothesis STK : 0 <= CSstk /\ 0 <= LOGstk /\ 0 <= FUstk /\ 80 + CSstk <= EVstk /\ 80 + LOGstk <= EVstk /\ 80 + FUstk <= EVstk.

(* the class precondition depends only on memory below the ceiling (y216's [GB_local]) *)
Lemma GBpre_ev_local : forall h1 h2 cf, hlow_eq h1 h2 -> GBpre_ev h1 cf -> GBpre_ev h2 cf.
Proof.
intros h1 h2 [c f] (EL & EA & Emd & Em) (Hc0 & Hc1 & Hg). pose proof YM05.alloc_ceiling_val as ACV.
assert (Em' : forall a, 0 <= a < alloc_ceiling -> mbyte zsegs (h_mem h2) a = mbyte zsegs (h_mem h1) a) by (intros; symmetry; apply Em; lia).
assert (X4 : forall a v, 0 <= a -> a + 4 <= alloc_ceiling -> h4 h1 a v -> h4 h2 a v)
  by (unfold h4, fld4; intros a v Ha Hb H k Hk; rewrite Em' by lia; apply H; exact Hk).
assert (Y4 : forall a v, 0 <= a -> a + 4 <= alloc_ceiling -> h4 h2 a v -> h4 h1 a v)
  by (unfold h4, fld4; intros a v Ha Hb H k Hk; rewrite Em by lia; apply H; exact Hk).
assert (X8 : forall a v, 0 <= a -> a + 8 <= alloc_ceiling -> h8 h1 a v -> h8 h2 a v)
  by (unfold h8, fld8, word_mem; intros a v Ha Hb H k Hk; rewrite Em' by lia; apply H; exact Hk).
split; [exact Hc0|]. split; [exact Hc1|]. intros w ht Hw Hh.
destruct (Hg w ht (Y4 (c + 112) w ltac:(lia) ltac:(lia) Hw) (Y4 (c + 116) ht ltac:(lia) ltac:(lia) Hh)) as (Hp & Hd).
cbn [sc_pre S_ffgb_einval] in Hp |- *.
destruct Hp as (Hro & Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & H12 & H16 & Hw1 & Hh1 & H536 & Q15 & Q16 &
  (maxp & Hmp8 & Hmp) & Hcs & Hlog & Hfu & Hinit & (pF & nF & HinF & HF1 & HF2)).
assert (Hlow : forall a, 0 <= a < alloc_ceiling -> ~ (errno_addr B <= a < errno_addr B + 4) -> mbyte zsegs (h_mem h2) a = mbyte zsegs (h_mem h1) a)
  by (intros a Ha _; exact (Em' a Ha)).
split.
- refine (conj _ (conj Q1 (conj Q2 (conj Q3 (conj Q4 (conj Q5 (conj Q6 (conj Q7 (conj Q8 (conj Q9 (conj _ (conj _ (conj Hw (conj Hh
    (conj _ (conj Q15 (conj Q16 (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))))))))))))))))).
  + unfold RO in *. apply (img_ro_eq FFGB_RO h1 h2); [|exact Hro].
    intros x Hx. destruct (ffgb_ro_low x Hx) as [R1 _]. apply Em'. lia.
  + exact (X4 (c + 12) 0 ltac:(lia) ltac:(lia) H12).
  + exact (X8 (c + 16) FFGB_DECODER ltac:(lia) ltac:(lia) H16).
  + exact (X8 (c + 536) 0 ltac:(lia) ltac:(lia) H536).
  + exists maxp. split; [exact (X8 (c + 792) maxp ltac:(lia) ltac:(lia) Hmp8) | exact Hmp].
  + exact (CS_st h1 h2 c Hcs Q6 (eq_sym EL) (eq_sym EA) (eq_sym Emd) Hlow).
  + exact (LOG_st h1 h2 c Hlog Q6 (eq_sym EL) (eq_sym EA) (eq_sym Emd) Hlow).
  + exact (FU_st h1 h2 f Hfu Q7 (eq_sym EL) (eq_sym EA) (eq_sym Emd) Hlow).
  + rewrite <- EA. exact Hinit.
  + exists pF, nF. rewrite <- EL, <- EA. split; [exact HinF|]. split; [exact HF1 | exact HF2].
- apply (dflt_move h1 h2 f Hd). intros i Hi. apply Em'. lia.
Qed.

Theorem ffgb_einval3 : s_holds API S_ffgb3_ev FF_GET_BUFFER.
Proof.
pose proof (ffgb_einval_holds API AX ERRNO_LOW CSstk LOGstk FUstk EVstk CSpre LOGpre FUpre CS LOG FU CS_st LOG_st FU_st STK) as H.
pose proof YM05.alloc_ceiling_val as ACV.
apply (s_holds_conseq_wf API ERRNO_LOW SE S_ffgb3_ev FF_GET_BUFFER H).
- intros [[[c f] w] ht]. reflexivity.
- cbn [sc_stk S_ffgb_einval S_ffgb3_ev S_ff_get_buffer]. lia.
- intros h a x [].
- intros h [[[c f] w] ht] ((_ & _ & Hg) & Hw & Hh). exact (proj1 (Hg w ht Hw Hh)).
- intros h [[[c f] w] ht] h' r ((Hc0 & Hc1 & Hg) & Hw & Hh) HWF Hbd HMR Hr.
  destruct (Hg w ht Hw Hh) as (Hp & Hd).
  cbn [sc_ret S_ffgb_einval S_ffgb3_ev S_ff_get_buffer] in Hr |- *. destruct Hr as (Hr & (SL & SA & Smd & Sm) & Hd' & Hwr).
  cbn [sc_pre S_ffgb_einval] in Hp.
  destruct Hp as (_ & _ & _ & Hf0 & Hf1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (pF & nF & HinF & HF1 & HF2)).
  destruct (mr_model B MR LAWS _ _ _ _ HMR) as (_ & Hlz & Hmt).
  assert (HS0 : hsame (fun _ => False) h h').
  { split; [exact SL|]. split; [exact SA|]. split; [exact Smd|]. intros a Ha _.
    destruct (zdec_e f a (f + 424)) as [Hi|Hi]; [|exact (Sm a Ha Hi)].
    replace a with (f + (a - f)) by lia. split; [exact (dflt_same (mkEnv (fun _ => Z_to_bv 64 0) (fun _ => [])) h h' f Hd Hd' (a - f) ltac:(lia))|].
    split; intros _; [apply Hwr; lia|].
    destruct (mr_blocks B MR LAWS _ _ _ _ pF nF (f + (a - f) - ptr_addr (h_L h) pF) HMR HinF ltac:(lia)) as ([bb Hb] & _).
    replace (ptr_addr (h_L h) pF + (f + (a - f) - ptr_addr (h_L h) pF)) with (f + (a - f)) in Hb by lia.
    unfold writable_at, wview. rewrite Hb. discriminate. }
  destruct HS0 as (SL0 & SA0 & Smd0 & Sm0).
  split.
  { split; [rewrite SA0; exact HWF|]. split; [rewrite SA0; exact Hbd|]. split; [rewrite SL0; apply layout_le_refl|].
    split; [intros p n _ _; rewrite SL0; reflexivity|]. split; [|split].
    - exists (m_vmmaps (h_md h)). rewrite Smd0. destruct (h_md h) as [fd [maps lazy mat] io fs proc lim tm].
      cbn in Hlz, Hmt |- *. subst. reflexivity.
    - intros a Ha _ _ _ _. apply Sm0; [destruct Ha as [Ha|Ha]; [lia | pose proof (img_rng a Ha); lia] | tauto].
    - intros p n i Hin _ Hi _. destruct (mr_blocks_range B MR LAWS _ _ _ _ p n HMR Hin) as [P1 P2].
      exact (proj1 (Sm0 (ptr_addr (h_L h) p + i) ltac:(lia) (fun q => q))). }
  split; [intros b Hb; rewrite SA0; exact Hb|].
  left. split; [lia|]. split.
  + split; [split; [left; exact Hr | intros b Hb; rewrite SA0 in Hb; exact Hb]|].
    exact (dflt_fields (mkEnv (fun _ => Z_to_bv 64 0) (fun _ => [])) h' f Hd' Hf0 Hf1).
  + split.
    * split; [exact SL0|]. split; [exact SA0|]. split; [exact Smd0|]. intros a Ha _. exact (Sm0 a Ha (fun q => q)).
    * intros a Ha Hw'. exact (proj1 (proj2 (Sm0 a Ha (fun q => q))) Hw').
- intros h a h' x [].
- intros h [[[c f] w] ht] h' r x ((_ & _ & Hg) & Hw4 & Hh4) Hr _ _ Hx _ Hw. cbn [sc_ret S_ffgb_einval] in Hr.
  destruct (Hg w ht Hw4 Hh4) as (Hp & _). cbn [sc_pre S_ffgb_einval] in Hp. destruct Hp as (_ & _ & _ & _ & Hf1 & _).
  destruct Hr as (_ & (_ & _ & _ & Sm) & _). apply (proj1 (proj2 (Sm x ltac:(lia) ltac:(lia)))). exact Hw.
Qed.

End c.
End NativeWorldImage.
Print Assumptions ffgb_einval3.
