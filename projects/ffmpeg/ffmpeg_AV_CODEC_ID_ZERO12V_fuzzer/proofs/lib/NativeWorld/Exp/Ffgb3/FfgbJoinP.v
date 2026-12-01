(* SPDX-License-Identifier: MIT *)
(* FfgbJoinP: PROVED: ffgbP_einval, ffgbP_ok, ffgbP_joined2.
   Content: the EINVAL leg (from CLJR's format-independent FgbFail5.ffgb_einval5g),
   the success leg (FfgbOkJoinP) and their join; GBX_e_low, GBok_e6P_local.
   Template of the three-plane buffer-path set ffgb3 (ProofKit, FFmpeg/Composition/Ffgb3), rendered into a decoder
   root by stage_canon.py --set ffgb3 as theories/Harness/NativeExecution/Ffgb3/FfgbJoinP.v (logical
   NativeWorld.Exp.Ffgb3.FfgbJoinP); substitutions ZERO12V_fuzzer / ZERO12V only.  Requires the decode-rule set canon rendered
   in the same root (GbFmt, Fg2SpecP, FfgbP, FfgbEP) and the decoder-local NativeWorld.Exp.Canon.Params.
   Descends from CLJR (in-progress-proofs/ffmpeg-cljr-main) theories/Codec/Gb411/FfgbJoin411.v;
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require GbFmt.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Params.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import Fg2SpecP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import Fg2CbSpecP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import FfgbP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import FfgbGenP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import FfgbOkJoinP.
Import ListNotations.
Open Scope Z_scope.
Module MC := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.MChain.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

Section c. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Hypothesis ERRNO_LOW : 0 <= errno_addr B /\ errno_addr B + 4 <= alloc_ceiling.
Variables (rowY rowC : Z -> Z).

(* ---------- the 411 form's structural lemmas ([FgbJoin.nr_stk] / [nr_or], [FfgbSpec6.nr_post]) ---------- *)
Lemma nrP_stk : forall stk stk' P G pc, 0 <= stk <= stk' ->
  s_holds API (S_ff_get_buffer_nrP rowY rowC stk P G) pc -> s_holds API (S_ff_get_buffer_nrP rowY rowC stk' P G) pc.
Proof.
intros stk stk' P G pc Hs H. pose proof YM05.alloc_ceiling_val as ACV.
apply (s_holds_conseq API ERRNO_LOW _ _ pc H).
- intros [[[c f] w] ht]. reflexivity.
- cbn [sc_stk S_ff_get_buffer_nrP S_ff_get_bufferP]. lia.
- intros h [[[c f] w] ht] x Hx. exact Hx.
- intros h a Hp. exact Hp.
- intros h a h' r _ Hr. exact Hr.
- intros h a h' x _ [].
- intros h [[[c f] w] ht] h' r x _ Hr HMRh (m & HMRh') Hx Hn Hw.
  cbn [sc_ret S_ff_get_buffer_nrP S_ff_get_bufferP] in Hr. destruct Hr as (Hfr & _).
  destruct Hfr as (_ & _ & _ & _ & C5 & _).
  assert (No : ~ owned B (h_L h) (h_A h) x)
    by (intros Ho; pose proof (mr_owned_low B (aa_MR API) (aa_laws API) _ _ _ _ x HMRh Ho); lia).
  assert (No' : ~ owned B (h_L h') (h_A h') x)
    by (intros Ho; pose proof (mr_owned_low B (aa_MR API) (aa_laws API) _ _ _ _ x HMRh' Ho); lia).
  exact (proj1 (proj2 (C5 x (or_introl Hx) No No' (fun q => q) Hn)) Hw).
Qed.

Lemma nrP_or : forall stk P1 P2 G pc,
  s_holds API (S_ff_get_buffer_nrP rowY rowC stk P1 G) pc -> s_holds API (S_ff_get_buffer_nrP rowY rowC stk P2 G) pc ->
  s_holds API (S_ff_get_buffer_nrP rowY rowC stk (fun h cf => P1 h cf \/ P2 h cf) G) pc.
Proof.
intros stk P1 P2 G pc H1 H2 s [[[c f] w] ht] (Habi & Hfp & Hpre).
cbn [sc_pre S_ff_get_buffer_nrP S_ff_get_bufferP] in Hpre. destruct Hpre as ([Hp|Hp] & R).
- exact (H1 s (c, f, w, ht) (conj Habi (conj Hfp (conj Hp R)))).
- exact (H2 s (c, f, w, ht) (conj Habi (conj Hfp (conj Hp R)))).
Qed.

(* a leg that never succeeds: Targa's nr form at GBok' := False gives the 411 form for every GBok' *)
Lemma nrP_of_false : forall stk P G pc, 0 <= stk ->
  s_holds API (S_ff_get_buffer_nr stk P (fun _ _ _ _ => False)) pc -> s_holds API (S_ff_get_buffer_nrP rowY rowC stk P G) pc.
Proof.
intros stk P G pc Hs H. pose proof YM05.alloc_ceiling_val as ACV.
apply (s_holds_conseq API ERRNO_LOW _ _ pc H).
- intros [[[c f] w] ht]. reflexivity.
- cbn [sc_stk S_ff_get_buffer_nrP S_ff_get_bufferP S_ff_get_buffer_nr S_ff_get_buffer_gnl]. lia.
- intros h [[[c f] w] ht] x Hx. exact Hx.
- intros h a Hp. exact Hp.
- intros h [[[c f] w] ht] h' r _ Hr. cbn [sc_ret S_ff_get_buffer_nr S_ff_get_buffer_gnl S_ff_get_buffer_nrP S_ff_get_bufferP] in Hr |- *.
  destruct Hr as (Hfr & Hk & [Hfail | (_ & x & _ & _ & [])]). exact (conj Hfr (conj Hk (or_introl Hfail))).
- intros h a h' x _ [].
- intros h [[[c f] w] ht] h' r x _ Hr HMRh (m & HMRh') Hx Hn Hw.
  cbn [sc_ret S_ff_get_buffer_nr S_ff_get_buffer_gnl] in Hr. destruct Hr as (Hfr & _).
  destruct Hfr as (_ & _ & _ & _ & C5 & _).
  assert (No : ~ owned B (h_L h) (h_A h) x)
    by (intros Ho; pose proof (mr_owned_low B (aa_MR API) (aa_laws API) _ _ _ _ x HMRh Ho); lia).
  assert (No' : ~ owned B (h_L h') (h_A h') x)
    by (intros Ho; pose proof (mr_owned_low B (aa_MR API) (aa_laws API) _ _ _ _ x HMRh' Ho); lia).
  exact (proj1 (proj2 (C5 x (or_introl Hx) No No' (fun q => q) Hn)) Hw).
Qed.
End c.

(* ---------- the join ---------- *)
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

Definition GBpre_j2P (h : hstate) (cf : Z * Z) : Prop :=
  GBpre_ev3 CSpre LOGpre FUpre GBstk h cf \/ GBpre_okP h cf.

Theorem ffgbP_einval : forall GBok', s_holds API (S_ff_get_buffer_nrP rowY rowC GBstk (GBpre_ev3 CSpre LOGpre FUpre GBstk) GBok') FF_GET_BUFFER.
Proof.
intros GBok'. destruct STKE as (E1 & E2 & E3 & E4 & E5 & E6).
apply (nrP_of_false API ERRNO_LOW rowY rowC); [lia|].
apply (gnl_of_nl API ERRNO_LOW GBstk _ _ FF_GET_BUFFER ltac:(lia)).
apply (ffgb_nl_of_hframe API ERRNO_LOW GBstk _ _ FF_GET_BUFFER ltac:(lia)).
exact (ffgb_einval5g CSpre LOGpre FUpre GBstk (fun _ _ _ _ => False) API AX ERRNO_LOW CSNstk LOGstk FUstk CSN LOG FU CS_st LOG_st FU_st
  (conj E1 (conj E2 (conj E3 (conj E4 (conj E5 E6)))))).
Qed.

Theorem ffgbP_ok : s_holds API (S_ff_get_buffer_nrP rowY rowC GBstk GBpre_okP (GBok_e6P sar_ok MC.mchain)) FF_GET_BUFFER.
Proof. eapply (ffgb_ok_joined API AX ERRNO_LOW CTXO rowY rowC ROWS); eassumption. Qed.

(* THE RESULT: S_ff_get_bufferP rowY rowC at FF_GET_BUFFER, failure post GBfail_fuzz3, class EINVAL \/ success *)
Theorem ffgbP_joined2 : s_holds API (@S_ff_get_bufferP native_image_ctx rc rowY rowC GBstk GBpre_j2P GBfp_e2 GBX_e GBfail_fuzz3
  (GBok_e6P sar_ok MC.mchain)) FF_GET_BUFFER.
Proof. exact (nrP_or API rowY rowC GBstk _ _ _ FF_GET_BUFFER (ffgbP_einval _) ffgbP_ok). Qed.

Lemma GBpre_j2P_local : forall h1 h2 cf, hlow_eq h1 h2 -> GBpre_j2P h1 cf -> GBpre_j2P h2 cf.
Proof.
intros h1 h2 cf E [H|H].
- left. exact (GBpre_ev3_local CSpre LOGpre FUpre GBstk CS_st LOG_st FU_st h1 h2 cf E H).
- right. exact (GBpre_okP_local h1 h2 cf E H).
Qed.
End j.

Lemma GBX_e_low {rc : RunCeil} : forall cf a, GBX_e cf a -> a < alloc_ceiling.
Proof. intros cf a []. Qed.

(* ---------- GBok_e6P is local (GBok_local of the decode contract) ---------- *)
Section l. Context {rc : RunCeil}.
Lemma GBok_eP_local : forall h1 h2 h1' h2' cf x, hlow_eq h1 h2 -> hlow_eq h1' h2' -> GBok_eP h1 cf h1' x -> GBok_eP h2 cf h2' x.
Proof.
intros h1 h2 h1' h2' [c f] x (L1 & A1 & _ & M1) (L2 & A2 & _ & M2)
  (P & sz & xs & w & ht & Hw & Hh & C0 & C1 & Hb & Hs & E0 & E1 & E2 & Hc & Hsafe).
pose proof YM05.alloc_ceiling_val as ACV.
exists P, sz, xs, w, ht. rewrite <- L2. split; [|split; [|split; [exact C0|split; [exact C1|split]]]].
- intros k Hk. rewrite <- M1 by lia. exact (Hw k Hk).
- intros k Hk. rewrite <- M1 by lia. exact (Hh k Hk).
- intros i Hi. rewrite <- A1, <- A2. exact (Hb i Hi).
- split; [exact Hs|]. split; [exact E0|]. split; [exact E1|]. split; [exact E2|]. split; [|exact Hsafe].
  unfold cells_at, cells_safe in *. rewrite Forall_forall in Hc, Hsafe |- *. intros [[a n] v] Hin.
  destruct (Hsafe _ Hin) as (Ha & Hn & Hn0 & _). apply (fld_low h1' h2' n a v Ha Hn Hn0); [|exact (Hc _ Hin)].
  intros b Hb'. symmetry. apply M2. exact Hb'.
Qed.
Lemma GBok_e6P_local : forall sar_ok h1 h2 h1' h2' cf x, hlow_eq h1 h2 -> hlow_eq h1' h2' ->
  GBok_e6P sar_ok MC.mchain h1 cf h1' x -> GBok_e6P sar_ok MC.mchain h2 cf h2' x.
Proof.
intros sar_ok h1 h2 h1' h2' [c f] x H1 H2 (Hok & PO & (w0 & ht0 & l0 & Hw0 & Hh0 & Rw0 & Rh0 & Hp0 & Hch0 & Hm0) & LP).
pose proof YM05.alloc_ceiling_val as ACV.
pose proof H1 as (EL & EA & Emd & Em). pose proof H2 as (EL' & EA' & Emd' & Em').
destruct Hok as ((Hg & Hex) & Hro & w & ht & Hw & Hh & l & Hch & Hsz & Hres).
assert (Hb : 0 <= c + 112 /\ c + 120 <= alloc_ceiling).
{ pose proof Hg as Hg'. cbn in Hg'. destruct Hg' as (P & sz & xs & w1 & ht1 & _ & _ & A1 & A2 & _). split; assumption. }
destruct Hb as (Hc0 & Hc1). cbn [fst] in Hw, Hh, Hw0, Hh0.
assert (Em1 : forall a, 0 <= a < alloc_ceiling -> mbyte zsegs (h_mem h2) a = mbyte zsegs (h_mem h1) a) by (intros; symmetry; apply Em; lia).
assert (X4 : forall a v, 0 <= a -> a + 4 <= alloc_ceiling -> h4 h1 a v -> h4 h2 a v)
  by (unfold h4, fld4; intros a v Ha Hb H k Hk; rewrite Em1 by lia; apply H; exact Hk).
split; [split; [split|split]|split; [exact PO|split; [|exact LP]]].
- exact (GBok_eP_local h1 h2 h1' h2' (c, f) x H1 H2 Hg).
- exact (exact_ok_local sar_ok h1 h2 h1' h2' (c, f) x H1 H2 Hex).
- unfold ROP in *. apply (img_ro_eq FFGB_ROP h1' h2'); [|exact Hro].
  intros y Hy. destruct (ffgb_ro_lowP y Hy) as [R1 _]. symmetry. apply Em'. lia.
- exists w, ht. cbn [fst]. split; [apply X4; [lia | lia | exact Hw]|]. split; [apply X4; [lia | lia | exact Hh]|].
  exists l. rewrite <- EA, <- EA'. split; [exact Hch|]. split; [exact Hsz | exact Hres].
- exists w0, ht0, l0. cbn [fst]. rewrite <- EA, <- EA'.
  split; [apply X4; [lia | lia | exact Hw0]|]. split; [apply X4; [lia | lia | exact Hh0]|]. tauto.
Qed.
End l.
End NativeWorldImage.
