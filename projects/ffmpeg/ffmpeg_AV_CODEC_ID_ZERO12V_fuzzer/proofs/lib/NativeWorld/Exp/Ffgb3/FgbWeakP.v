(* SPDX-License-Identifier: MIT *)
(* FgbWeakP: PROVED: fgb_weak_strong (NOT used by the end theorems).
   Content: at formats whose plane sizes differ, the weak callback post implies
   the strengthened one (used only by the CLJR-local format-7 comparison).
   Template of the three-plane buffer-path set ffgb3 (ProofKit, FFmpeg/Composition/Ffgb3), rendered into a decoder
   root by stage_canon.py --set ffgb3 as theories/Harness/NativeExecution/Ffgb3/FgbWeakP.v (logical
   NativeWorld.Exp.Ffgb3.FgbWeakP); substitutions ZERO12V_fuzzer / ZERO12V only.  Requires the decode-rule set canon rendered
   in the same root (GbFmt, Fg2SpecP, FfgbP, FfgbEP) and the decoder-local NativeWorld.Exp.Canon.Params.
   Descends from CLJR (in-progress-proofs/ffmpeg-cljr-main) theories/new;
   generator chain: hand-written once in runs/ffgb-generic (src/hand/FgbWeakP.v).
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang ImgRo LibBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require CallKit.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Spec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import FfgbRo FfgbSites.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbArith Gb2Spec Gb2SpecN FfgbSpec FgbSok3 GbFuzzNl GbFuzz GbHarness GbFuzz2 GbFuzz3 FgbRes FfgbSpec5 FfgbSpec6 FgbOkAux FgbEinval.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.Gb2Chainr2 OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Ba2 OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.AllocFacts.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require GbFmt.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Params.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import Fg2SpecP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import Fg2CbSpecP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import FfgbP.
Import ListNotations.
Open Scope Z_scope.
Module G := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.Gb2Chainr2.
Module D := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbG2d.

Lemma sz_pos_P : forall w h, 1 <= w -> 1 <= h -> 1 <= sz0_P w h /\ 1 <= sz12_P w h.
Proof.
intros w h Hw Hh.
destruct (GbFmt.ok_facts Params.pf Params.pf_ok) as (W8 & H1 & K0 & B0 & C0 & _).
destruct (GbFmt.awf_facts Params.pf Params.pf_ok w Hw) as (A1 & A2 & A3).
pose proof (GbFmt.cw_bounds Params.pf Params.pf_ok w Hw) as (D1 & D2).
destruct (GbFmt.ahf_facts Params.pf Params.pf_ok h Hh) as (B1 & B3).
destruct (GbFmt.chf_eq Params.pf Params.pf_ok h Hh) as (CE & C1 & C2).
unfold sz0_P, sz12_P, GbFmt.sz0f, GbFmt.sz12f. rewrite CE, (GbFmt.ls0f_eq Params.pf Params.pf_ok w Hw), (GbFmt.ls12f_eq Params.pf Params.pf_ok w Hw).
assert (L0 : 1 * 1 <= GbFmt.pf_bpp0 Params.pf * GbFmt.awf Params.pf w) by (apply Z.mul_le_mono_nonneg; lia).
assert (L1 : 1 * 1 <= GbFmt.pf_cbpp Params.pf * (GbFmt.awf Params.pf w / 2 ^ GbFmt.pf_cshift Params.pf)) by (apply Z.mul_le_mono_nonneg; lia).
split.
- assert (1 * 1 <= GbFmt.pf_bpp0 Params.pf * GbFmt.awf Params.pf w * GbFmt.ahf Params.pf h) by (apply Z.mul_le_mono_nonneg; lia). lia.
- assert (1 * 1 <= GbFmt.pf_cbpp Params.pf * (GbFmt.awf Params.pf w / 2 ^ GbFmt.pf_cshift Params.pf) *
    (GbFmt.ahf Params.pf h / 2 ^ GbFmt.pf_vshift Params.pf)) by (apply Z.mul_le_mono_nonneg; lia). lia.
Qed.

(* the plane sizes differ at every admitted size iff bpp0 2^cshift 2^vshift <> cbpp (decided per instance) *)
Lemma szne_P : GbFmt.pf_bpp0 Params.pf * 2 ^ GbFmt.pf_cshift Params.pf * 2 ^ GbFmt.pf_vshift Params.pf <> GbFmt.pf_cbpp Params.pf ->
  forall w ht, 1 <= w <= 2 ^ 24 -> 1 <= ht <= 2 ^ 24 -> sz0_P w ht <> sz12_P w ht.
Proof.
intros Hne w h Hw Hh E.
destruct (GbFmt.ok_facts Params.pf Params.pf_ok) as (W8 & H1 & K0 & B0 & C0 & Mk & _ & _ & _ & _ & (V0 & V1) & Mv).
destruct (GbFmt.awf_facts Params.pf Params.pf_ok w ltac:(lia)) as (A1 & A2 & A3).
destruct (GbFmt.chf_eq Params.pf Params.pf_ok h ltac:(lia)) as (CE & C1 & C2).
pose proof (GbFmt.cw_bounds Params.pf Params.pf_ok w ltac:(lia)) as (D1 & D2).
assert (Pk : 0 < 2 ^ GbFmt.pf_cshift Params.pf) by (apply Z.pow_pos_nonneg; lia).
assert (Pv : 0 < 2 ^ GbFmt.pf_vshift Params.pf) by (apply Z.pow_pos_nonneg; lia).
assert (Ma : GbFmt.awf Params.pf w mod 2 ^ GbFmt.pf_cshift Params.pf = 0).
{ apply Z.mod_divide in A2 as [q Hq]; [|lia]. apply Z.mod_divide in Mk as [r Hr]; [|lia]. rewrite Hq, Hr.
  replace (q * (r * 2 ^ GbFmt.pf_cshift Params.pf)) with ((q * r) * 2 ^ GbFmt.pf_cshift Params.pf) by ring. apply Z.mod_mul. lia. }
assert (Mh : GbFmt.ahf Params.pf h mod 2 ^ GbFmt.pf_vshift Params.pf = 0).
{ assert (Mh0 : GbFmt.ahf Params.pf h mod GbFmt.pf_halign Params.pf = 0) by (unfold GbFmt.ahf, GbArith.ffalign; apply Z.mod_mul; lia).
  apply Z.mod_divide in Mh0 as [q Hq]; [|lia]. apply Z.mod_divide in Mv as [r Hr]; [|lia]. rewrite Hq, Hr.
  replace (q * (r * 2 ^ GbFmt.pf_vshift Params.pf)) with ((q * r) * 2 ^ GbFmt.pf_vshift Params.pf) by ring. apply Z.mod_mul. lia. }
assert (EA : GbFmt.awf Params.pf w = GbFmt.awf Params.pf w / 2 ^ GbFmt.pf_cshift Params.pf * 2 ^ GbFmt.pf_cshift Params.pf)
  by (pose proof (Z.div_mod (GbFmt.awf Params.pf w) (2 ^ GbFmt.pf_cshift Params.pf) ltac:(lia)); lia).
assert (EH : GbFmt.ahf Params.pf h = GbFmt.ahf Params.pf h / 2 ^ GbFmt.pf_vshift Params.pf * 2 ^ GbFmt.pf_vshift Params.pf)
  by (pose proof (Z.div_mod (GbFmt.ahf Params.pf h) (2 ^ GbFmt.pf_vshift Params.pf) ltac:(lia)); lia).
unfold sz0_P, sz12_P, GbFmt.sz0f, GbFmt.sz12f in E.
rewrite CE, (GbFmt.ls0f_eq Params.pf Params.pf_ok w ltac:(lia)), (GbFmt.ls12f_eq Params.pf Params.pf_ok w ltac:(lia)) in E.
rewrite EA in E at 1. rewrite EH in E at 1.
set (Q := GbFmt.awf Params.pf w / 2 ^ GbFmt.pf_cshift Params.pf) in *. set (R := GbFmt.ahf Params.pf h / 2 ^ GbFmt.pf_vshift Params.pf) in *.
apply Hne. apply (Z.mul_reg_r _ _ (Q * R)); [assert (0 < Q * R) by (apply Z.mul_pos_pos; lia); lia|].
assert (L : GbFmt.pf_bpp0 Params.pf * 2 ^ GbFmt.pf_cshift Params.pf * 2 ^ GbFmt.pf_vshift Params.pf * (Q * R) =
  GbFmt.pf_bpp0 Params.pf * (Q * 2 ^ GbFmt.pf_cshift Params.pf) * (R * 2 ^ GbFmt.pf_vshift Params.pf)) by ring.
assert (Rr : GbFmt.pf_cbpp Params.pf * (Q * R) = GbFmt.pf_cbpp Params.pf * Q * R) by ring.
rewrite L, Rr. exact E.
Qed.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Section c. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.

Lemma s_holds_post_mr {Args} : forall stk (aa : Args -> list Z) fp pre (R R' : hstate -> Args -> hstate -> Z -> Prop) ex pc,
  s_holds API (SC stk aa fp pre R ex) pc ->
  (forall h a h' r m, pre h a -> R h a h' r -> MR (h_L h') (h_A h') m (h_md h') -> R' h a h' r) ->
  s_holds API (SC stk aa fp pre R' ex) pc.
Proof.
intros stk aa fp pre R R' ex pc H HR s a P.
apply (SR_mono _ _ _ _ (H s a P)).
intros c [s' [(-> & Hstd & Hscr & (h' & Hoff & Hr)) | X]].
- exists s'. left. split; [reflexivity|]. split; [exact Hstd|]. split; [exact Hscr|].
  exists h'. split; [exact Hoff|]. destruct P as (_ & _ & Hp). pose proof Hoff as (OL & OA & Omd & _). pose proof Hstd as (_ & _ & HMR').
  apply (HR _ _ _ _ (s_mem s') Hp Hr). rewrite OL, OA, Omd. exact HMR'.
- exists s'. right. exact X.
Qed.

(* X3b's fuzz_get_buffer2 success contract (post: plane 1 vs plane 2 only) *)
Definition fgb2_post_dW (b0 : rbound) (h : hstate) (a : Z * Z * Z * Z * Z * Z * Z * Z) (h' : hstate) (r : Z) : Prop :=
  fgb2_post_bP b0 h a h' r /\ let '(_, frame, _, _, _, _, _, _) := a in D.planes_differ h' frame.
Definition S_fgb2_okd_W (ALpre : hstate -> Z -> Prop) (b0 : rbound) (fv stk : Z) : scontract (Z * Z * Z * Z * Z * Z * Z * Z) :=
  SC stk (fun a => let '(ctx, frame, _, _, _, _, _, _) := a in [ctx; frame])
     (fun _ a x => let '(ctx, frame, cod, _, _, _, _, _) := a in g_cells2 ctx frame cod x)
     (fgb2_pre_fullP ALpre b0 fv) (fgb2_post_dW b0) s_noexit.

Section w.
Hypothesis SZNE : forall w ht, 1 <= w <= 2 ^ 24 -> 1 <= ht <= 2 ^ 24 -> sz0_P w ht <> sz12_P w ht.
Theorem fgb_weak_strong : forall ALpre b0 fv stk pc,
  s_holds API (S_fgb2_okd_W ALpre b0 fv stk) pc -> s_holds API (S_fgb2_okd_P ALpre b0 fv stk) pc.
Proof.
intros ALpre b0 fv stk pc H. unfold S_fgb2_okd_P. unfold S_fgb2_okd_W in H.
apply (s_holds_post_mr _ _ _ _ _ _ _ _ H).
intros h a h' r m Hpre Hr HMR'. destruct a as [[[[[[[ctx frame] cod] cid] w] ht] alloc] maxp].
destruct Hr as (Hb & PD). split; [exact Hb|]. cbn beta iota. split; [exact PD|].
pose proof Hb as (((Hr0 & Hap2 & (pr1 & pb1 & pd1 & pr2 & pb2 & pd2 & pr3 & pb3 & pd3 & N1 & N2 & N3 & Bu1 & Bu2 & Bu3 & Fok) &
  Hkeep & Hun) & Hres2 & Hchain) & Hvm & B3).
destruct Hpre as ((Hc & _) & _). cbn beta iota in Hc.
destruct Hc as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Rw & Rh & _).
pose proof (sz_pos_P w ht ltac:(lia) ltac:(lia)) as (S0 & S12). pose proof (SZNE w ht Rw Rh) as NE.
unfold G.new3 in N1, N2, N3. destruct N1 as (_ & _ & _ & _ & Id1 & _). destruct N2 as (_ & _ & _ & _ & Id2 & _).
destruct N3 as (_ & _ & _ & _ & Id3 & _).
destruct Fok as (Fd1 & Fd2 & Fd3 & _).
pose proof YM05.alloc_ceiling_val as ACV.
pose proof (mr_blocks_range B MR LAWS _ _ _ _ _ _ HMR' Id1) as (P1 & Q1).
pose proof (mr_blocks_range B MR LAWS _ _ _ _ _ _ HMR' Id2) as (P2 & Q2).
pose proof (mr_blocks_range B MR LAWS _ _ _ _ _ _ HMR' Id3) as (P3 & Q3).
assert (N12 : (pd1, sz0_P w ht) <> (pd2, sz12_P w ht)) by (intros E; injection E as _ E; exact (NE E)).
assert (N13 : (pd1, sz0_P w ht) <> (pd3, sz12_P w ht)) by (intros E; injection E as _ E; exact (NE E)).
pose proof (blk_disj API _ _ _ _ _ _ _ _ HMR' Id1 Id2 N12) as J12.
pose proof (blk_disj API _ _ _ _ _ _ _ _ HMR' Id1 Id3 N13) as J13.
split.
- intros d0 d1 H0 H1 R0 R1 E. subst d1.
  pose proof (D.h8_inj h' frame d0 _ H0 Fd1 R0 ltac:(lia)) as E1. pose proof (D.h8_inj h' (frame + 8) d0 _ H1 Fd2 R0 ltac:(lia)) as E2.
  lia.
- intros d0 d2 H0 H2 R0 R2 E. subst d2.
  pose proof (D.h8_inj h' frame d0 _ H0 Fd1 R0 ltac:(lia)) as E1. pose proof (D.h8_inj h' (frame + 16) d0 _ H2 Fd3 R0 ltac:(lia)) as E2.
  lia.
Qed.
End w.
End c.
End NativeWorldImage.
