(* SPDX-License-Identifier: MIT *)
(** ff_get_buffer's EINVAL exit (dimensions refused) as the failure side of OBLIGATION3, ON THE HARNESS'S FRAME: the
    new version of [FgbEinv3] whose class precondition [GBpre_ev2] asks the entry frame at get_frame_defaults EXCEPT
    pict_type (+120) and flags (+276), which may hold any value ([frame_dflt_x]).  The generic decode layer sets both
    before the codec's decode callback (decode.c, decode_simple_internal: pict_type := initial_pict_type (1 for this
    intra-only decoder), flags |= intra_only_flag (KEY = 2)); [FgbEinv3.GBpre_ev] asked them 0, which no real call
    satisfies (contract tester, 550 corpus calls).

    The proof is [FgbEinv3]'s with two changes: (1) the failure post's frame clause: av_frame_unref rewrites all 424
    frame bytes; the bytes outside FRAME_W2 are get_frame_defaults' before and after (so unchanged), the two fields
    are inside FRAME_W2 = the footprint [GBfp_e2] (so [fail_same]'s [hsame (GBfp_e2 cf)] holds, while the stronger
    "no byte changes" of [FgbEinv3] does not); (2) av_frame_unref's precondition is instantiated in the closed form
    with [FgbUnrefN.fu_pre_n] (reference fields NULL, others arbitrary) instead of [FgbUnref.fu_pre]. *)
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
Import ListNotations.
Open Scope Z_scope.

From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FgbProps.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbDflt.

(* get_frame_defaults' bytes except pict_type (+120..+124) and flags (+276..+280) *)
Definition fdx_chunks : list chunk :=
  filter (fun ch => negb (Z.eqb (c_off ch) 120 || Z.eqb (c_off ch) 160)) fdef_chunks ++
  [mkChunk 160 (CZero 116); mkChunk 280 (CZero 4)].
Lemma fdx_cover : forall i, 0 <= i < 424 ->
  (exists ch, In ch fdx_chunks /\ covers ch i = true) \/ 96 <= i < 104 \/ 120 <= i < 124 \/ 276 <= i < 280.
Proof.
assert (C : forallb (fun k => existsb (fun ch => covers ch (Z.of_nat k)) fdx_chunks ||
   ((96 <=? Z.of_nat k) && (Z.of_nat k <? 104)) || ((120 <=? Z.of_nat k) && (Z.of_nat k <? 124)) ||
   ((276 <=? Z.of_nat k) && (Z.of_nat k <? 280))) (seq 0 424) = true) by (vm_compute; reflexivity).
intros i Hi. rewrite forallb_forall in C. specialize (C (Z.to_nat i) ltac:(apply in_seq; lia)). rewrite Z2Nat.id in C by lia.
apply orb_prop in C as [C|C4]; [apply orb_prop in C as [C|C3]; [apply orb_prop in C as [C|C2]|]|].
- left. apply existsb_exists in C. exact C.
- right; left. apply andb_prop in C2 as [C1 C2]. apply Z.leb_le in C1. apply Z.ltb_lt in C2. lia.
- right; right; left. apply andb_prop in C3 as [C1 C2]. apply Z.leb_le in C1. apply Z.ltb_lt in C2. lia.
- right; right; right. apply andb_prop in C4 as [C1 C2]. apply Z.leb_le in C1. apply Z.ltb_lt in C2. lia.
Qed.
Lemma fdx_lit : forall ch, In ch fdx_chunks -> lit_chunk ch = true /\ 0 <= c_off ch /\ c_off ch + c_len ch <= 424.
Proof.
assert (C : forallb (fun ch => lit_chunk ch && (0 <=? c_off ch) && (c_off ch + c_len ch <=? 424)) fdx_chunks = true)
  by (vm_compute; reflexivity).
intros ch Hch. rewrite forallb_forall in C. specialize (C ch Hch).
apply andb_prop in C as [C C2]. apply andb_prop in C as [C0 C1]. apply Z.leb_le in C1, C2. tauto.
Qed.
Lemma fdef_fdx : cover_ok fdef_chunks fdx_chunks = true. Proof. vm_compute. reflexivity. Qed.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

Section c. Context {rc : RunCeil}.
(* the frame as the decode callback receives it: get_frame_defaults except pict_type and flags *)
Definition frame_dflt_x (h : hstate) (f : Z) : Prop :=
  (forall E, Forall (chunk_ok zsegs E (h_mem h) f) fdx_chunks) /\ h8 h (f + 96) f.
Lemma dflt_dflt_x : forall h f, frame_dflt h f -> frame_dflt_x h f.
Proof. intros h f (D1 & D96). split; [intros E; exact (cover_chunks E E _ f _ _ fdef_fdx (D1 E)) | exact D96]. Qed.
Lemma dflt_same_x : forall (E : env) h h' f, frame_dflt_x h f -> frame_dflt h' f ->
  forall i, 0 <= i < 424 -> ~ (120 <= i < 124) -> ~ (276 <= i < 280) ->
  mbyte zsegs (h_mem h') (f + i) = mbyte zsegs (h_mem h) (f + i).
Proof.
intros E h h' f (D1 & D96) Hd' i Hi N1 N2. destruct (dflt_dflt_x h' f Hd') as (D1' & D96').
destruct (fdx_cover i Hi) as [(ch & Hin & Hcv)|[Hi96|[Hi120|Hi276]]]; [| |lia|lia].
- pose proof (D1 E) as Q. pose proof (D1' E) as Q'. rewrite Forall_forall in Q, Q'.
  destruct (fdx_lit ch Hin) as (Hl & _).
  rewrite (lit_byte E _ f ch i Hl (Q' ch Hin) Hcv), (lit_byte E _ f ch i Hl (Q ch Hin) Hcv). reflexivity.
- unfold h8, fld8, word_mem in D96, D96'.
  replace (f + i) with (f + 96 + Z.of_nat (Z.to_nat (i - 96))) by lia.
  rewrite D96, D96' by lia. reflexivity.
Qed.
Lemma dflt_x_move : forall h h' f, frame_dflt_x h f ->
  (forall i, 0 <= i < 424 -> mbyte zsegs (h_mem h') (f + i) = mbyte zsegs (h_mem h) (f + i)) -> frame_dflt_x h' f.
Proof.
intros h h' f (D1 & D96) Hm. split.
- intros E. rewrite Forall_forall. intros ch Hch. destruct (fdx_lit ch Hch) as (Hl & O1 & O2).
  pose proof (D1 E) as Q. rewrite Forall_forall in Q.
  apply (chunk_ok_move E E (h_mem h) (h_mem h') f ch Hl); [|exact (Q ch Hch)].
  intros i Hi. replace (f + c_off ch + i) with (f + (c_off ch + i)) by lia. apply Hm. lia.
- unfold h8, fld8, word_mem in *. intros k Hk. replace (f + 96 + Z.of_nat k) with (f + (96 + Z.of_nat k)) by lia.
  rewrite Hm by lia. replace (f + (96 + Z.of_nat k)) with (f + 96 + Z.of_nat k) by lia. exact (D96 k Hk).
Qed.

Variable sar_ok : Z -> Z -> Z -> Prop.
Variables (CSpre LOGpre FUpre : hstate -> Z -> Prop) (EVstk : Z).
Local Notation SE := (S_ffgb_einval CSpre FUpre EVstk LOGpre).

(* the class precondition: avctx below the ceiling, and for the context's width / height the EINVAL exit's
   precondition with the frame at get_frame_defaults *)
Definition GBpre_ev2 (h : hstate) (cf : Z * Z) : Prop :=
  let '(c, f) := cf in
  0 <= c /\ c + 800 <= alloc_ceiling /\
  forall w ht, h4 h (c + 112) w -> h4 h (c + 116) ht -> sc_pre SE h (c, f, w, ht) /\ frame_dflt_x h f.

Definition S_ffgb4_ev : scontract (Z * Z * Z * Z) :=
  @S_ff_get_buffer native_image_ctx rc EVstk GBpre_ev2 GBfp_e2 GBX_e GBfail_fuzz3 (GBok_e2 sar_ok).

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
Lemma GBpre_ev2_local : forall h1 h2 cf, hlow_eq h1 h2 -> GBpre_ev2 h1 cf -> GBpre_ev2 h2 cf.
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
- apply (dflt_x_move h1 h2 f Hd). intros i Hi. apply Em'. lia.
Qed.

Theorem ffgb_einval4 : s_holds API S_ffgb4_ev FF_GET_BUFFER.
Proof.
pose proof (ffgb_einval_holds API AX ERRNO_LOW CSstk LOGstk FUstk EVstk CSpre LOGpre FUpre CS LOG FU CS_st LOG_st FU_st STK) as H.
pose proof YM05.alloc_ceiling_val as ACV.
apply (s_holds_conseq_wf API ERRNO_LOW SE S_ffgb4_ev FF_GET_BUFFER H).
- intros [[[c f] w] ht]. reflexivity.
- cbn [sc_stk S_ffgb_einval S_ffgb4_ev S_ff_get_buffer]. lia.
- intros h a x [].
- intros h [[[c f] w] ht] ((_ & _ & Hg) & Hw & Hh). exact (proj1 (Hg w ht Hw Hh)).
- intros h [[[c f] w] ht] h' r ((Hc0 & Hc1 & Hg) & Hw & Hh) HWF Hbd HMR Hr.
  destruct (Hg w ht Hw Hh) as (Hp & Hd).
  cbn [sc_ret S_ffgb_einval S_ffgb4_ev S_ff_get_buffer] in Hr |- *. destruct Hr as (Hr & (SL & SA & Smd & Sm) & Hd' & Hwr).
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
- intros h [[[c f] w] ht] h' r x ((_ & _ & Hg) & Hw4 & Hh4) Hr _ _ Hx _ Hw. cbn [sc_ret S_ffgb_einval] in Hr.
  destruct (Hg w ht Hw4 Hh4) as (Hp & _). cbn [sc_pre S_ffgb_einval] in Hp. destruct Hp as (_ & _ & _ & _ & Hf1 & _).
  destruct Hr as (_ & (_ & _ & _ & Sm) & _). apply (proj1 (proj2 (Sm x ltac:(lia) ltac:(lia)))). exact Hw.
Qed.

End c.
End NativeWorldImage.
Print Assumptions ffgb_einval4.
