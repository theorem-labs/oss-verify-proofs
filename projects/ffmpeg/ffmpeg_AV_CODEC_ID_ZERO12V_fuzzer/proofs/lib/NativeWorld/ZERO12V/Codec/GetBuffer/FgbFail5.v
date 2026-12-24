(* SPDX-License-Identifier: MIT *)
(** The failure classes of the joined ff_get_buffer contract, restated so that they can hold (2026-11-19, agent adapter).

    FINDING. [FgbEinv4.GBpre_ev2] and [FgbEnomem4.GBpre_em2] say "for EVERY w, ht with h4 h (c + 112) w and
    h4 h (c + 116) ht, the exit's precondition holds at (c, f, w, ht)".  [h4] reads four bytes, so it holds of w and of
    w + 2^32 alike, and both exits' preconditions bound the width ([0 <= w <= 2^31 - 9], resp. [1 <= w <= 16384]).
    So on every heap where avctx's width cell is readable both class preconditions are FALSE: the EINVAL and ENOMEM
    disjuncts of [FfgbCodec4.GBpre_j] can never be established, and the closed EINVAL / ENOMEM contracts over them
    are vacuous on real calls (they stay as they are; nothing below changes them).

    Here: [GBpre_ev3] / [GBpre_em3] quantify over the values in [0, 2^32) only.  The contracts over them are proved
    from the same exit contracts ([FgbEinval.ffgb_einval_holds], [FgbEnomem2.ffgb_enomem2_holds]) taken at the
    arguments' 32-bit values ([gmod]): [S_map] re-indexes a contract's arguments, [s_holds_map] is immediate from
    [s_holds]' definition, and the old proofs [FgbEinv4g.ffgb_einval4g] / [FgbEnomem4g.ffgb_enomem4g] go through
    verbatim at [gmod a] (the failure posts do not mention w, ht).  [GBpre_ev3_local] / [GBpre_em3_local]: locality as
    [GBpre_ev2_local] / [GBpre_em2_local]. *)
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YAddr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import Gb2Spec GbDflt FgbProps FgbUnrefN FgbEnomemE2 FgbEnomem2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FgbProps2 FgbEinv4.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FgbEnomem4.
Import ListNotations.
Open Scope Z_scope.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

(* ---------- re-indexing a contract's arguments ---------- *)
Section mp. Context {rc : RunCeil}.
Definition S_map {X Y : Type} (g : X -> Y) (S : scontract Y) : scontract X :=
  SC (sc_stk S) (fun a => sc_a S (g a)) (fun h a x => sc_fp S h (g a) x) (fun h a => sc_pre S h (g a))
     (fun h a h' r => sc_ret S h (g a) h' r) (fun h a h' x => sc_exit S h (g a) h' x).
Lemma s_holds_map : forall (API : AllocAPI B) {X Y : Type} (g : X -> Y) (S : scontract Y) pc,
  s_holds API S pc -> s_holds API (S_map g S) pc.
Proof. intros API X Y g S pc H s a Hp. exact (H s (g a) Hp). Qed.
End mp.
(* the arguments' 32-bit values: what the four-byte cells determine *)
Definition gmod (a : Z * Z * Z * Z) : Z * Z * Z * Z := let '(c, f, w, ht) := a in (c, f, w mod 2 ^ 32, ht mod 2 ^ 32).
Lemma le_byte_mod4 : forall v k, (k < 4)%nat -> le_byte (v mod 2 ^ 32) 4 k = le_byte v 4 k.
Proof. intros v k Hk. unfold le_byte. change (2 ^ (8 * Z.of_nat 4)) with (2 ^ 32). rewrite Zmod_mod. reflexivity. Qed.
Lemma h4_mod : forall h a v, h4 h a v -> h4 h a (v mod 2 ^ 32).
Proof. intros h a v H k Hk. rewrite le_byte_mod4 by exact Hk. exact (H k Hk). Qed.
Lemma mod32 : forall v, 0 <= v mod 2 ^ 32 < 2 ^ 32.
Proof. intros v. apply Z.mod_pos_bound. lia. Qed.

(* ================= EINVAL ================= *)
Section ev. Context {rc : RunCeil}.
Variables (CSpre LOGpre FUpre : hstate -> Z -> Prop) (EVstk : Z).
Local Notation SE := (S_ffgb_einval CSpre FUpre EVstk LOGpre).
Definition GBpre_ev3 (h : hstate) (cf : Z * Z) : Prop :=
  let '(c, f) := cf in
  0 <= c /\ c + 800 <= alloc_ceiling /\
  (* avctx lies in one live user block (sizeof(AVCodecContext) = 880); the exit contract does not need it, the
     decode rule's success adapter does (avctx+140, sw_pix_fmt, is a cell of its pattern) *)
  (exists p s, In (p, s) (user_blocks (h_A h)) /\ ptr_addr (h_L h) p <= c /\ c + 880 <= ptr_addr (h_L h) p + s) /\
  forall w ht, 0 <= w < 2 ^ 32 -> 0 <= ht < 2 ^ 32 -> h4 h (c + 112) w -> h4 h (c + 116) ht ->
    sc_pre SE h (c, f, w, ht) /\ frame_dflt_x h f.
Variable GBok' : hstate -> Z * Z -> hstate -> gbx -> Prop.
Definition S_ffgb5_evg : scontract (Z * Z * Z * Z) :=
  @S_ff_get_buffer native_image_ctx rc EVstk GBpre_ev3 GBfp_e2 GBX_e GBfail_fuzz3 GBok'.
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

Theorem ffgb_einval5g : s_holds API S_ffgb5_evg FF_GET_BUFFER.
Proof.
pose proof (ffgb_einval_holds API AX ERRNO_LOW CSstk LOGstk FUstk EVstk CSpre LOGpre FUpre CS LOG FU CS_st LOG_st FU_st STK) as H0.
pose proof (s_holds_map API gmod SE FF_GET_BUFFER H0) as H.
pose proof YM05.alloc_ceiling_val as ACV.
apply (s_holds_conseq_wf API ERRNO_LOW (S_map gmod SE) S_ffgb5_evg FF_GET_BUFFER H).
- intros [[[c f] w] ht]. reflexivity.
- cbn [sc_stk S_map S_ffgb_einval S_ffgb5_evg S_ff_get_buffer]. lia.
- intros h a x [].
- intros h [[[c f] w] ht] ((_ & _ & _ & Hg) & Hw & Hh). exact (proj1 (Hg _ _ (mod32 w) (mod32 ht) (h4_mod _ _ _ Hw) (h4_mod _ _ _ Hh))).
- intros h [[[c f] w] ht] h' r ((Hc0 & Hc1 & _ & Hg) & Hw & Hh) HWF Hbd HMR Hr.
  destruct (Hg _ _ (mod32 w) (mod32 ht) (h4_mod _ _ _ Hw) (h4_mod _ _ _ Hh)) as (Hp & Hd).
  cbn [sc_ret S_map gmod S_ffgb_einval S_ffgb5_evg S_ff_get_buffer] in Hr |- *. destruct Hr as (Hr & (SL & SA & Smd & Sm) & Hd' & Hwr).
  cbn [sc_pre S_ffgb_einval] in Hp.
  destruct Hp as (_ & _ & _ & Hf0 & Hf1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (pF & nF & HinF & HF1 & HF2)).
  destruct (mr_model B MR LAWS _ _ _ _ HMR) as (_ & Hlz & Hmt).
  assert (HS0 : hsame (GBfp_e2 (c, f)) h h').
  { split; [exact SL|]. split; [exact SA|]. split; [exact Smd|]. intros a Ha Hfp.
    destruct (zdec_e f a (f + 424)) as [Hi|Hi]; [|exact (Sm a Ha Hi)].
    assert (Hnf : ~ (120 <= a - f < 124) /\ ~ (276 <= a - f < 280)).
    { split; intros Q; apply Hfp; left; [exists 120, 4 | exists 276, 4]; (split; [unfold FRAME_W2, FRAME_W; cbn; tauto | lia]). }
    replace a with (f + (a - f)) by lia. split; [exact (dflt_same_x (mkEnv (fun _ => Z_to_bv 64 0) (fun _ => [])) h h' f Hd Hd' (a - f) ltac:(lia) (proj1 Hnf) (proj2 Hnf))|].
    split; intros _; [replace a with (f + (a - f)) by lia; apply Hwr; lia|].
    destruct (mr_blocks B MR LAWS _ _ _ _ pF nF (f + (a - f) - ptr_addr (h_L h) pF) HMR HinF ltac:(lia)) as ([bb Hb] & _).
    replace (ptr_addr (h_L h) pF + (f + (a - f) - ptr_addr (h_L h) pF)) with (f + (a - f)) in Hb by lia.
    unfold writable_at, wview. rewrite Hb. discriminate. }
  destruct HS0 as (SL0 & SA0 & Smd0 & Sm0).
  split.
  { split; [rewrite SA0; exact HWF|]. split; [rewrite SA0; exact Hbd|]. split; [rewrite SL0; apply layout_le_refl|].
    split; [intros p n _ _; rewrite SL0; reflexivity|]. split; [|split].
    - exists (m_vmmaps (h_md h)). rewrite Smd0. destruct (h_md h) as [fd [maps lazy mat] io fs proc lim tm].
      cbn in Hlz, Hmt |- *. subst. reflexivity.
    - intros a Ha _ _ _ Hfp. apply Sm0; [destruct Ha as [Ha|Ha]; [lia | pose proof (img_rng a Ha); lia] | exact Hfp].
    - intros p n i Hin _ Hi Hfp. destruct (mr_blocks_range B MR LAWS _ _ _ _ p n HMR Hin) as [P1 P2].
      exact (proj1 (Sm0 (ptr_addr (h_L h) p + i) ltac:(lia) Hfp)). }
  split; [intros b Hb; rewrite SA0; exact Hb|].
  left. split; [lia|]. split.
  + split; [split; [left; exact Hr | intros b Hb; rewrite SA0 in Hb; exact Hb]|].
    exact (dflt_fields (mkEnv (fun _ => Z_to_bv 64 0) (fun _ => [])) h' f Hd' Hf0 Hf1).
  + split.
    * split; [exact SL0|]. split; [exact SA0|]. split; [exact Smd0|]. intros a Ha Hfp. exact (Sm0 a Ha Hfp).
    * intros a Ha Hw'. destruct (zdec_e f a (f + 424)) as [Hi|Hi]; [replace a with (f + (a - f)) by lia; apply Hwr; lia|].
      exact (proj1 (proj2 (Sm a Ha Hi)) Hw').
- intros h a h' x [].
- intros h [[[c f] w] ht] h' r x ((_ & _ & _ & Hg) & Hw4 & Hh4) Hr _ _ Hx _ Hw. cbn [sc_ret S_map gmod S_ffgb_einval] in Hr.
  destruct (Hg _ _ (mod32 w) (mod32 ht) (h4_mod _ _ _ Hw4) (h4_mod _ _ _ Hh4)) as (Hp & _). cbn [sc_pre S_ffgb_einval] in Hp.
  destruct Hp as (_ & _ & _ & _ & Hf1 & _).
  destruct Hr as (_ & (_ & _ & _ & Sm) & _). apply (proj1 (proj2 (Sm x ltac:(lia) ltac:(lia)))). exact Hw.
Qed.

(* the class precondition depends only on memory below the ceiling *)
Lemma GBpre_ev3_local : forall h1 h2 cf, hlow_eq h1 h2 -> GBpre_ev3 h1 cf -> GBpre_ev3 h2 cf.
Proof.
intros h1 h2 [c f] (EL & EA & Emd & Em) (Hc0 & Hc1 & (pc & sc & Hpc & Hpc1 & Hpc2) & Hg). pose proof YM05.alloc_ceiling_val as ACV.
assert (Em' : forall a, 0 <= a < alloc_ceiling -> mbyte zsegs (h_mem h2) a = mbyte zsegs (h_mem h1) a) by (intros; symmetry; apply Em; lia).
assert (X4 : forall a v, 0 <= a -> a + 4 <= alloc_ceiling -> h4 h1 a v -> h4 h2 a v)
  by (unfold h4, fld4; intros a v Ha Hb H k Hk; rewrite Em' by lia; apply H; exact Hk).
assert (Y4 : forall a v, 0 <= a -> a + 4 <= alloc_ceiling -> h4 h2 a v -> h4 h1 a v)
  by (unfold h4, fld4; intros a v Ha Hb H k Hk; rewrite Em by lia; apply H; exact Hk).
assert (X8 : forall a v, 0 <= a -> a + 8 <= alloc_ceiling -> h8 h1 a v -> h8 h2 a v)
  by (unfold h8, fld8, word_mem; intros a v Ha Hb H k Hk; rewrite Em' by lia; apply H; exact Hk).
split; [exact Hc0|]. split; [exact Hc1|]. split; [exists pc, sc; rewrite <- EL, <- EA; exact (conj Hpc (conj Hpc1 Hpc2))|].
intros w ht Rw Rh Hw Hh.
destruct (Hg w ht Rw Rh (Y4 (c + 112) w ltac:(lia) ltac:(lia) Hw) (Y4 (c + 116) ht ltac:(lia) ltac:(lia) Hh)) as (Hp & Hd).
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
- apply (dflt_x_move h1 h2 f Hd). intros i Hi. apply Em'. lia.
Qed.
End ev.

(* ================= ENOMEM ================= *)
Section em. Context {rc : RunCeil}.
Variables (LOGpre : hstate -> Z -> Prop) (ALstk : Z) (ALpre : hstate -> Z -> Prop) (EMstk : Z).
Local Notation SM := (S_ffgb_enomem2 LOGpre ALpre EMstk).
Definition GBpre_em3 (h : hstate) (cf : Z * Z) : Prop :=
  let '(c, f) := cf in
  0 <= c /\ c + 880 <= alloc_ceiling /\
  forall w ht, 0 <= w < 2 ^ 32 -> 0 <= ht < 2 ^ 32 -> h4 h (c + 112) w -> h4 h (c + 116) ht -> sc_pre SM h (c, f, w, ht).
Variable GBok' : hstate -> Z * Z -> hstate -> gbx -> Prop.
Definition S_ffgb5_emg : scontract (Z * Z * Z * Z) :=
  @S_ff_get_buffer native_image_ctx rc EMstk GBpre_em3 GBfp_e2 GBX_e GBfail_fuzz3 GBok'.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.
Hypothesis ERRNO_LOW : 0 <= errno_addr B /\ errno_addr B + 4 <= alloc_ceiling.
Variables (CSstk LOGstk FUstk : Z).
Hypothesis CS : s_holds API (S_check_size2_pos CSstk) FFGB_CHECK_SIZE2.
Hypothesis FP : s_holds API S_frame_props_c2 FFGB_FRAME_PROPS.
Hypothesis GB2 : s_holds API (S_fgb2_refuse ALstk ALpre) FGB2.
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


Theorem ffgb_enomem5g : s_holds API S_ffgb5_emg FF_GET_BUFFER.
Proof.
pose proof (ffgb_enomem2_holds LOGpre ALstk ALpre EMstk API AX ERRNO_LOW CSstk LOGstk FUstk CS FP GB2 LOG FU AL_st LOG_st STK) as H0.
pose proof (s_holds_map API gmod SM FF_GET_BUFFER H0) as H.
pose proof YM05.alloc_ceiling_val as ACV.
apply (s_holds_conseq_wf API ERRNO_LOW (S_map gmod SM) S_ffgb5_emg FF_GET_BUFFER H).
- intros [[[c f] w] ht]. reflexivity.
- cbn [sc_stk S_map S_ffgb_enomem2 S_ffgb5_emg S_ff_get_buffer]. destruct STK as (S1 & S2 & S3 & S4 & S5 & _). lia.
- intros h a x [].
- intros h [[[c f] w] ht] ((_ & _ & Hg) & Hw & Hh). exact (Hg _ _ (mod32 w) (mod32 ht) (h4_mod _ _ _ Hw) (h4_mod _ _ _ Hh)).
- intros h [[[c f] w] ht] h' r ((Hc0 & Hc1 & Hg) & Hw & Hh) HWF Hbd HMR Hr.
  pose proof (Hg _ _ (mod32 w) (mod32 ht) (h4_mod _ _ _ Hw) (h4_mod _ _ _ Hh)) as Hp.
  cbn [sc_ret S_map gmod S_ffgb_enomem2 S_ffgb5_emg S_ff_get_buffer] in Hr |- *. destruct Hr as (Hr & (SL & SA & Smd & Sm) & Hd' & Hwr & HwW).
  cbn [sc_pre S_ffgb_enomem2] in Hp.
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
- intros h [[[c f] w] ht] h' r x ((_ & _ & Hg) & Hw4 & Hh4) Hr _ _ Hx _ Hw. cbn [sc_ret S_map gmod S_ffgb_enomem2] in Hr.
  pose proof (Hg _ _ (mod32 w) (mod32 ht) (h4_mod _ _ _ Hw4) (h4_mod _ _ _ Hh4)) as Hp. cbn [sc_pre S_ffgb_enomem2] in Hp. destruct Hp as (_ & _ & Hc1' & _ & Hf1 & _).
  destruct Hr as (_ & (_ & _ & _ & Sm) & _). apply (proj1 (proj2 (Sm x ltac:(lia) ltac:(unfold W1f, W0f, AP, ALLOC_PIXELS_G in *; lia)))). exact Hw.
Qed.

Lemma GBpre_em3_local : forall h1 h2 cf, hlow_eq h1 h2 -> GBpre_em3 h1 cf -> GBpre_em3 h2 cf.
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
cbn [sc_pre S_ffgb_enomem2] in Hp |- *.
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
Print Assumptions ffgb_einval5g.
Print Assumptions ffgb_enomem5g.
