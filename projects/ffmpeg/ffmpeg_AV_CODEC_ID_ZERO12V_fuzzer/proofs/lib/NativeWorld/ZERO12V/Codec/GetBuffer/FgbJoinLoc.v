(* SPDX-License-Identifier: MIT *)
(** Locality of ff_get_buffer's success-outcome class precondition and postcondition: [FgbOkPre.GBpre_ok] and
    [FfgbSpec5.GBok_e5] depend only on the layout, the allocator state, the model and the memory below the allocator
    ceiling ([hlow_eq]).  Used to transport the contract across the harness's frame hops (the join of the three
    outcomes). *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YM06 YM02 YP09 YO0i YO0f YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YO0d YO0o.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang ImgRo.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import FfgbRo.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import LibBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbFuzz2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FfgbSpec FgbProps FgbEinval FgbEinv4 FgbSok2 FgbSok3 FgbOkPre FfgbSpec5 Gb2Spec Gb2SpecN.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.MChain.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbSok OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbOkPre OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FfgbSpec5.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvPreAll OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.RsRun OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.BaRun2.
Open Scope Z_scope.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Section c. Context {rc : RunCeil}.

Lemma GBpre_ok_local : forall h1 h2 cf, hlow_eq h1 h2 ->
  OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbOkPre.GBpre_ok h1 cf -> OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbOkPre.GBpre_ok h2 cf.
Proof.
intros h1 h2 [c f] (EL & EA & Emd & Em) (w & ht & maxp & avci & lpp & pt & fl & alloc & maxa & b0 & Hs & Hc & Hr & M1 & M2 & M3).
pose proof YM05.alloc_ceiling_val as ACV.
assert (Em' : forall a, 0 <= a < alloc_ceiling -> mbyte zsegs (h_mem h2) a = mbyte zsegs (h_mem h1) a) by (intros; symmetry; apply Em; lia).
assert (X4 : forall a v, 0 <= a -> a + 4 <= alloc_ceiling -> h4 h1 a v -> h4 h2 a v)
  by (unfold h4, fld4; intros a v Ha Hb H k Hk; rewrite Em' by lia; apply H; exact Hk).
assert (X8 : forall a v, 0 <= a -> a + 8 <= alloc_ceiling -> h8 h1 a v -> h8 h2 a v)
  by (unfold h8, fld8, word_mem; intros a v Ha Hb H k Hk; rewrite Em' by lia; apply H; exact Hk).
assert (XW : forall a v, 0 <= a -> a + 8 <= alloc_ceiling -> word_mem zsegs (h_mem h1) a v -> word_mem zsegs (h_mem h2) a v)
  by (unfold word_mem; intros a v Ha Hb H k Hk; rewrite Em' by lia; apply H; exact Hk).
assert (APv : ALLOC_PIXELS_G + 8 <= alloc_ceiling /\ 0 <= ALLOC_PIXELS_G /\ MAX_ALLOC_PIXELS_G + 8 <= alloc_ceiling /\ 0 <= MAX_ALLOC_PIXELS_G /\
  AL_JT47 + 4 <= alloc_ceiling /\ 0 <= AL_JT47 /\
  OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvPreAll.MAXA + 8 <= alloc_ceiling /\ 0 <= OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvPreAll.MAXA /\
  OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.REPL + 4 <= alloc_ceiling /\ 0 <= OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.REPL /\
  OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.RsRun.RSGOT + 8 <= alloc_ceiling /\ 0 <= OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.RsRun.RSGOT).
{ unfold ALLOC_PIXELS_G, MAX_ALLOC_PIXELS_G, AL_JT47, OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvPreAll.MAXA, OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.REPL, OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.RsRun.RSGOT.
  lia. }
destruct APv as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12).
exists w, ht, maxp, avci, lpp, pt, fl, alloc, maxa, b0.
unfold fgb2_cls in Hc. destruct Hc as (Hc24 & HcAP & HcMAP & (Ca1 & Ca2) & (Ca3 & Ca4) & Ca5 & Ca6 & Hjt & Hres & Rm1' & Rm2' & Rm3' & Hcon & HblkC).
unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Ba2.consts in Hcon. destruct Hcon as (K1 & K2 & K3).
assert (FP' : OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvPreAll.MAXA + 8 <= alloc_ceiling /\ 0 <= OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvPreAll.MAXA /\
  OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.BaRun2.FREEP + 8 <= alloc_ceiling /\ 0 <= OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.BaRun2.FREEP /\ OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.REPL + 4 <= alloc_ceiling /\ 0 <= OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.REPL).
{ unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvPreAll.MAXA, OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.BaRun2.FREEP, OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.REPL. lia. }
destruct FP' as (F1 & F2 & F3 & F4 & F5 & F6).
destruct Hs as (Hro & Hfro & Hc0 & Hc1 & Hf0 & Hf1 & Ha0 & Ha1 & Hl0 & Hl1 & D1 & D2 & D3 & D4 & D5 & D6 &
  H12 & H16 & Hw4 & Hh4 & Hwh8 & Hcw4 & Hch4 & H136 & H408 & H536 & H720 & H792 & (Rw1 & Rw2) & (Rh1 & Rh2) & (Rm1 & Rm2) & Hsz &
  H40 & H64 & H128 & H784 & H856 & Hsdp & Hi56 & Hp56 & Hvals & ((Hdf & Hd96) & H120 & H276 & (Rpt1 & Rpt2) & (Rfl1 & Rfl2)) & (pF & nF & HinF & HFb1 & HFb2) &
  (pC & nC & HinC & HCb1 & HCb2)).
unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbSok.sok_pre, fgb2_cls, OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Ba2.consts.
repeat (lazymatch goal with |- _ /\ _ => split end).
all: try assumption.
all: first
  [ (apply X4; [lia | lia | assumption])
  | (apply X8; [lia | lia | assumption])
  | (simple apply XW; [lia | lia | assumption])
  | (rewrite <- EA; assumption)
  | (rewrite <- EL, <- EA; assumption)
  | (intros i Hi; rewrite Em' by lia; apply M2; exact Hi)
  | (apply (dflt_x_move h1 h2 f (conj Hdf Hd96)); intros i Hi; apply Em'; lia)
  | (unfold RO; apply (img_ro_eq FFGB_RO h1 h2); [intros x Hx; destruct (ffgb_ro_low x Hx) as [R1 _]; apply Em'; lia | assumption])
  | (apply (img_ro_eq FP_RO h1 h2); [intros x Hx; destruct (fp_ro_low x Hx) as (R1 & R2 & R3); apply Em'; lia | assumption])
  | (intros i Hi; unfold img_same in *; rewrite Em' by lia; apply Hjt; exact Hi)
  | idtac ].
- destruct Hsdp as (sdp & S1 & S2). exists sdp. split; [exact S1 | apply X8; [lia | lia | exact S2]].
- destruct Hvals as (pf & v1 & v2 & v3 & v4 & v5 & v6 & pts & dur & pfl & Hv). exists pf, v1, v2, v3, v4, v5, v6, pts, dur, pfl.
  unfold fp_vals in Hv |- *. destruct Hv as (V1 & V2 & V3 & V4 & V5 & V6 & V7 & V8 & V9 & V10 & Vr).
  repeat split; try tauto; first [(apply X4; [lia | lia | assumption]) | (apply X8; [lia | lia | assumption])].
- exists pF, nF. rewrite <- EL, <- EA. split; [exact HinF | split; assumption].
- exists pC, nC. rewrite <- EL, <- EA. split; [exact HinC | split; assumption].
Qed.

Lemma GBok_e5_local : forall sar_ok h1 h2 h1' h2' cf x, hlow_eq h1 h2 -> hlow_eq h1' h2' ->
  FfgbSpec5.GBok_e5 sar_ok OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.MChain.mchain h1 cf h1' x ->
  FfgbSpec5.GBok_e5 sar_ok OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.MChain.mchain h2 cf h2' x.
Proof.
intros sar_ok h1 h2 h1' h2' [c f] x H1 H2 Hok.
pose proof YM05.alloc_ceiling_val as ACV.
pose proof H1 as (EL & EA & Emd & Em). pose proof H2 as (EL' & EA' & Emd' & Em').
destruct Hok as (Hok2 & Hro & w & ht & Hw & Hh & l & Hch & Hsz & Hres).
assert (Hb : 0 <= c + 112 /\ c + 120 <= alloc_ceiling).
{ destruct Hok2 as (Hg & _). cbn in Hg. destruct Hg as (P & sz & xs & w0 & ht0 & _ & _ & A1 & A2 & _). split; assumption. }
destruct Hb as (Hc0 & Hc1). cbn [fst] in Hw, Hh.
assert (Em1 : forall a, 0 <= a < alloc_ceiling -> mbyte zsegs (h_mem h2) a = mbyte zsegs (h_mem h1) a) by (intros; symmetry; apply Em; lia).
assert (X4 : forall a v, 0 <= a -> a + 4 <= alloc_ceiling -> h4 h1 a v -> h4 h2 a v)
  by (unfold h4, fld4; intros a v Ha Hb H k Hk; rewrite Em1 by lia; apply H; exact Hk).
split; [exact (GBok_e2_local sar_ok h1 h2 h1' h2' (c, f) x H1 H2 Hok2)|].
split.
- unfold RO in *. apply (img_ro_eq FFGB_RO h1' h2'); [|exact Hro].
  intros y Hy. destruct (ffgb_ro_low y Hy) as [R1 _]. symmetry. apply Em'. lia.
- exists w, ht. cbn [fst]. split; [apply X4; [lia | lia | exact Hw]|]. split; [apply X4; [lia | lia | exact Hh]|].
  exists l. rewrite <- EA, <- EA'. split; [exact Hch|]. split; [exact Hsz | exact Hres].
Qed.

End c. End NativeWorldImage.
Print Assumptions GBpre_ok_local.
Print Assumptions GBok_e5_local.
