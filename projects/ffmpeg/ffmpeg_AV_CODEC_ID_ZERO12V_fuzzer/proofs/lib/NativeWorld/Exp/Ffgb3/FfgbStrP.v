(* SPDX-License-Identifier: MIT *)
(* FfgbStrP: PROVED (definitions, weakening, record arithmetic).
   Content: gb_geoP / GBok_e7P (exact linesizes, planes = fresh blocks of the callback sizes, checked dimensions),
   GBok_e7_e6, ffgbP_post_weak, geo_rows_P.
   Template of the three-plane buffer-path set ffgb3 (ProofKit, FFmpeg/Composition/Ffgb3), rendered into a decoder
   root by stage_canon.py --set ffgb3 as theories/Harness/NativeExecution/Ffgb3/FfgbStrP.v (logical
   NativeWorld.Exp.Ffgb3.FfgbStrP); substitutions ZERO12V_fuzzer / ZERO12V only.  Requires the decode-rule set canon rendered
   in the same root (GbFmt, Fg2SpecP, FfgbP, FfgbEP) and the decoder-local NativeWorld.Exp.Canon.Params.
   Descends from CLJR (in-progress-proofs/ffmpeg-cljr-main) theories/new (revision 2: the strengthened success post);
   generator chain: hand-written once in runs/ffgb-post-strength (src/hand/FfgbStrP.v).
   Template made by runs/ffgb-template/scripts/mk_templates.py.  Comments below that name format 7 / codec 36 / 411
   are inherited from the CLJR text and describe its format-7 instance.
   Checked: Dune build at format 7 (CLJR) in a private root copy; scratch compiles at formats 75 and 0 on the R210
   image.  No Admitted / Axiom; end theorems assume only the Rocq primitives and Classical_Prop.classic. *)
(* Revision 3 (runs/sets-rev3, B068): adds the consumer-facing corollaries rows_of_bytes_P, GBok_e7_rows, GBok_e7_rows_at (row widths within the linesizes).  Source runs/sets-rev3/ffgb3/src/ from the recorded edits
   runs/sets-rev3/ffgb3/scripts/edit_src.py over revision 2's source. *)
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang ImgRo LibBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require CallKit.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Spec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import FfgbRo FfgbSites.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbArith Gb2Spec Gb2SpecN FfgbSpec FgbSok3 GbFuzzNl GbFuzz GbHarness GbFuzz2 GbFuzz3 FgbRes FfgbSpec5 FfgbSpec6 FgbOkAux FgbEinval.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.Gb2Chainr2 OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Ba2 OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.AllocFacts.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require GbFmt.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Params.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbOkLem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import Fg2SpecP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import Fg2CbSpecP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import FfgbP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import FfgbGenP.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.FgbWeakP.
Import ListNotations.
Open Scope Z_scope.

(* ---------- arithmetic over the record ---------- *)
Lemma crs_le_P : forall k w a, 0 <= k -> w <= a -> a mod 2 ^ k = 0 -> GbFmt.ceil_rshift k w <= a / 2 ^ k.
Proof.
intros k w a Hk Hwa Hm. unfold GbFmt.ceil_rshift.
assert (P : 0 < 2 ^ k) by (apply Z.pow_pos_nonneg; lia).
assert (E : (- a) / 2 ^ k = - (a / 2 ^ k)).
{ apply Z.mod_divide in Hm; [|lia]. destruct Hm as [q ->]. rewrite Z.div_mul by lia.
  replace (- (q * 2 ^ k)) with ((- q) * 2 ^ k) by ring. rewrite Z.div_mul by lia. reflexivity. }
assert (M : (- a) / 2 ^ k <= (- w) / 2 ^ k) by (apply Z.div_le_mono; lia).
clear - E M. lia.
Qed.
Lemma mod_trans_P : forall x a b, 0 < a -> 0 < b -> x mod a = 0 -> a mod b = 0 -> x mod b = 0.
Proof.
intros x a b Ha Hb H1 H2. apply Z.mod_divide; [lia|]. apply Z.mod_divide in H1; [|lia]. apply Z.mod_divide in H2; [|lia].
exact (Z.divide_trans _ _ _ H2 H1).
Qed.

(* row byte widths fit the linesizes (< 2^31), and ht (resp. AV_CEIL_RSHIFT(ht, vs)) rows of the linesize fit the
   plane's allocation size; byte widths: bpp0 * w (plane 0), cbpp * AV_CEIL_RSHIFT(w, cs) (planes 1, 2) *)
Theorem geo_rows_P : forall w ht, 1 <= w < 2 ^ 21 -> 1 <= ht < 2 ^ 21 ->
  0 <= GbFmt.pf_bpp0 Params.pf * w <= GbFmt.ls0f Params.pf w /\ GbFmt.ls0f Params.pf w < 2 ^ 31 /\
  0 <= GbFmt.pf_cbpp Params.pf * GbFmt.ceil_rshift (GbFmt.pf_cshift Params.pf) w <= GbFmt.ls12f Params.pf w /\
  GbFmt.ls12f Params.pf w < 2 ^ 31 /\
  GbFmt.ls0f Params.pf w * ht <= sz0_P w ht /\
  GbFmt.ls12f Params.pf w * GbFmt.ceil_rshift (GbFmt.pf_vshift Params.pf) ht <= sz12_P w ht.
Proof.
intros w ht Hw Hh.
destruct (GbFmt.ok_facts Params.pf Params.pf_ok) as (W8 & H1 & K0 & B0 & C0 & Mk & _ & _ & _ & _ & (V0 & V1) & Mv).
destruct (GbFmt.awf_facts Params.pf Params.pf_ok w ltac:(lia)) as (A1 & A2 & A3).
destruct (GbFmt.ahf_facts Params.pf Params.pf_ok ht ltac:(lia)) as (D1 & D3).
destruct (GbFmt.chf_eq Params.pf Params.pf_ok ht ltac:(lia)) as (CE & CE1 & CE2).
destruct (ls_rng_P w Hw) as (L0 & L1).
assert (Pk : 0 < 2 ^ GbFmt.pf_cshift Params.pf) by (apply Z.pow_pos_nonneg; lia).
assert (Pv : 0 < 2 ^ GbFmt.pf_vshift Params.pf) by (apply Z.pow_pos_nonneg; lia).
assert (Am : GbFmt.awf Params.pf w mod 2 ^ GbFmt.pf_cshift Params.pf = 0)
  by (apply (mod_trans_P _ (GbFmt.pf_walign Params.pf)); [lia | lia | exact A2 | exact Mk]).
assert (Hm : GbFmt.ahf Params.pf ht mod 2 ^ GbFmt.pf_vshift Params.pf = 0).
{ apply (mod_trans_P _ (GbFmt.pf_halign Params.pf)); [lia | lia | | exact Mv].
  unfold GbFmt.ahf. destruct (GbArith.ffalign_bounds ht (GbFmt.pf_halign Params.pf) ltac:(lia) ltac:(lia)) as [_ M]. exact M. }
pose proof (crs_le_P _ w _ K0 (proj1 A1) Am) as Cw.
pose proof (crs_le_P _ ht _ V0 (proj1 D1) Hm) as Ch.
assert (Cw0 : 0 <= GbFmt.ceil_rshift (GbFmt.pf_cshift Params.pf) w).
{ unfold GbFmt.ceil_rshift. assert (- w / 2 ^ GbFmt.pf_cshift Params.pf < 0) by (apply Z.div_lt_upper_bound; lia). clear - H. lia. }
assert (Ch0 : 0 <= GbFmt.ceil_rshift (GbFmt.pf_vshift Params.pf) ht).
{ unfold GbFmt.ceil_rshift. assert (- ht / 2 ^ GbFmt.pf_vshift Params.pf < 0) by (apply Z.div_lt_upper_bound; lia). clear - H. lia. }
rewrite (GbFmt.ls0f_eq Params.pf Params.pf_ok w ltac:(lia)) in L0 |- *.
rewrite (GbFmt.ls12f_eq Params.pf Params.pf_ok w ltac:(lia)) in L1 |- *.
unfold sz0_P, sz12_P, GbFmt.sz0f, GbFmt.sz12f.
rewrite (GbFmt.ls0f_eq Params.pf Params.pf_ok w ltac:(lia)), (GbFmt.ls12f_eq Params.pf Params.pf_ok w ltac:(lia)), CE.
set (b0 := GbFmt.pf_bpp0 Params.pf) in *. set (cb := GbFmt.pf_cbpp Params.pf) in *.
set (aw := GbFmt.awf Params.pf w) in *. set (ah := GbFmt.ahf Params.pf ht) in *.
set (cw := GbFmt.ceil_rshift (GbFmt.pf_cshift Params.pf) w) in *. set (aw' := aw / 2 ^ GbFmt.pf_cshift Params.pf) in *.
set (ch := GbFmt.ceil_rshift (GbFmt.pf_vshift Params.pf) ht) in *. set (ah' := ah / 2 ^ GbFmt.pf_vshift Params.pf) in *.
assert (X1 : b0 * w <= b0 * aw) by (apply Z.mul_le_mono_nonneg_l; lia).
assert (X2 : cb * cw <= cb * aw') by (apply Z.mul_le_mono_nonneg_l; lia).
assert (X3 : b0 * aw * ht <= b0 * aw * ah) by (apply Z.mul_le_mono_nonneg_l; lia).
assert (X4 : cb * aw' * ch <= cb * aw' * ah') by (apply Z.mul_le_mono_nonneg_l; lia).
assert (X5 : 0 <= b0 * w) by (apply Z.mul_nonneg_nonneg; lia).
assert (X6 : 0 <= cb * cw) by (apply Z.mul_nonneg_nonneg; lia).
clear - X1 X2 X3 X4 X5 X6 L0 L1. lia.
Qed.

(* revision 3: a decoder whose row byte widths are at most the natural ones (bpp0 * w, cbpp * AV_CEIL_RSHIFT(w, cs))
   meets the joins' ROWS bound (rows within the exact linesizes), for every format record with pf_ok *)
Lemma rows_of_bytes_P : forall rowY rowC : Z -> Z,
  (forall w, 1 <= w < 2 ^ 21 -> rowY w <= GbFmt.pf_bpp0 Params.pf * w /\
     rowC w <= GbFmt.pf_cbpp Params.pf * GbFmt.ceil_rshift (GbFmt.pf_cshift Params.pf) w) ->
  forall w, 1 <= w < 2 ^ 21 -> rowY w <= GbFmt.ls0f Params.pf w /\ rowC w <= GbFmt.ls12f Params.pf w.
Proof.
intros rowY rowC H w Hw. destruct (H w Hw) as (A0 & A1).
destruct (geo_rows_P w 1 Hw ltac:(lia)) as ((_ & G0) & _ & (_ & G1) & _). split; lia.
Qed.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Section c. Context {rc : RunCeil}.

(* the strengthened geometry: exact linesizes, planes = fresh blocks of the callback's sizes, the checked dimensions *)
Definition gb_geoP (h : hstate) (cf : Z * Z) (h' : hstate) (x : gbx) : Prop :=
  let '(c, f) := cf in
  exists w ht, h4 h (c + 112) w /\ h4 h (c + 116) ht /\
    1 <= w < 2 ^ 21 /\ 1 <= ht < 2 ^ 21 /\ w * ht <= 2 ^ 24 /\
    gl0 x = GbFmt.ls0f Params.pf w /\ gl1 x = GbFmt.ls12f Params.pf w /\ gl2 x = GbFmt.ls12f Params.pf w /\
    ge0 x = gd0 x + sz0_P w ht /\ ge1 x = gd1 x + sz12_P w ht /\ ge2 x = gd2 x + sz12_P w ht /\
    exists p0 p1 p2 : sptr,
      In (p0, sz0_P w ht) (user_blocks (h_A h')) /\ ~ In (p0, sz0_P w ht) (user_blocks (h_A h)) /\ ptr_addr (h_L h') p0 = gd0 x /\
      In (p1, sz12_P w ht) (user_blocks (h_A h')) /\ ~ In (p1, sz12_P w ht) (user_blocks (h_A h)) /\ ptr_addr (h_L h') p1 = gd1 x /\
      In (p2, sz12_P w ht) (user_blocks (h_A h')) /\ ~ In (p2, sz12_P w ht) (user_blocks (h_A h)) /\ ptr_addr (h_L h') p2 = gd2 x.

(* THE STRENGTHENED SUCCESS POST *)
Definition GBok_e7P (sar_ok : Z -> Z -> Z -> Prop) (Achain : astate -> list (sptr * Z) -> astate -> Prop)
    (h : hstate) (cf : Z * Z) (h' : hstate) (x : gbx) : Prop :=
  GBok_e6P sar_ok Achain h cf h' x /\ gb_geoP h cf h' x.

Lemma GBok_e7_e6 : forall sar_ok Achain h cf h' x, GBok_e7P sar_ok Achain h cf h' x -> GBok_e6P sar_ok Achain h cf h' x.
Proof. intros sar_ok Achain h cf h' x [H _]. exact H. Qed.

(* revision 3, consumer-facing: the success relation bounds the row widths by the plane linesizes *)
Lemma GBok_e7_rows : forall (rowY rowC : Z -> Z) sar_ok Achain h c f h' x,
  (forall w, 1 <= w < 2 ^ 21 -> rowY w <= GbFmt.ls0f Params.pf w /\ rowC w <= GbFmt.ls12f Params.pf w) ->
  GBok_e7P sar_ok Achain h (c, f) h' x ->
  exists w, h4 h (c + 112) w /\ 1 <= w < 2 ^ 21 /\ rowY w <= gl0 x /\ rowC w <= gl1 x /\ rowC w <= gl2 x.
Proof.
intros rowY rowC sar_ok Achain h c f h' x HR [_ G]. unfold gb_geoP in G. cbn beta iota in G.
destruct G as (w & ht & Hw & _ & Rw & _ & _ & E0 & E1 & E2 & _). destruct (HR w Rw) as (R0 & R1).
exists w. rewrite E0, E1, E2. split; [exact Hw|]. split; [exact Rw|]. split; [exact R0|]. split; exact R1.
Qed.
(* the same at the call's width argument (the contract's w, read at ctx+112 at the call) *)
Lemma GBok_e7_rows_at : forall (rowY rowC : Z -> Z) sar_ok Achain h c f h' x w0,
  (forall w, 1 <= w < 2 ^ 21 -> rowY w <= GbFmt.ls0f Params.pf w /\ rowC w <= GbFmt.ls12f Params.pf w) ->
  h4 h (c + 112) w0 -> 0 <= w0 < 2 ^ 32 -> GBok_e7P sar_ok Achain h (c, f) h' x ->
  1 <= w0 < 2 ^ 21 /\ rowY w0 <= gl0 x /\ rowC w0 <= gl1 x /\ rowC w0 <= gl2 x.
Proof.
intros rowY rowC sar_ok Achain h c f h' x w0 HR H0 R0 HG.
destruct (GBok_e7_rows rowY rowC sar_ok Achain h c f h' x HR HG) as (w & Hw & Rw & G0 & G1 & G2).
assert (E : w0 = w) by (apply (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbOkLem.h4_inj _ _ _ _ H0 Hw); lia). subst w0.
split; [exact Rw|]. split; [exact G0|]. split; [exact G1 | exact G2].
Qed.
Variable API : AllocAPI B.
(* post consequence for the success post of S_ff_get_bufferP (any class, footprint, failure post) *)
Lemma ffgbP_post_weak : forall rowY rowC GBstk GBpre GBfp GBX GBfail (G1 G2 : hstate -> Z * Z -> hstate -> gbx -> Prop) pc,
  (forall h cf h' x, G1 h cf h' x -> G2 h cf h' x) ->
  s_holds API (S_ff_get_bufferP rowY rowC GBstk GBpre GBfp GBX GBfail G1) pc ->
  s_holds API (S_ff_get_bufferP rowY rowC GBstk GBpre GBfp GBX GBfail G2) pc.
Proof.
intros rowY rowC GBstk GBpre GBfp GBX GBfail G1 G2 pc HG H. unfold S_ff_get_bufferP in *.
eapply (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.FgbWeakP.s_holds_post_mr API); [exact H|].
intros h a h' r m _ HR _. destruct a as [[[c f] w] ht]. cbn beta iota in HR |- *.
destruct HR as (Hf & Hk & [Hl|(Hr & y & Y1 & Y2 & Y3)]).
- split; [exact Hf|]. split; [exact Hk|]. left. exact Hl.
- split; [exact Hf|]. split; [exact Hk|]. right. split; [exact Hr|]. exists y. split; [exact Y1|]. split; [exact Y2|].
  exact (HG _ _ _ _ Y3).
Qed.
End c.
End NativeWorldImage.
