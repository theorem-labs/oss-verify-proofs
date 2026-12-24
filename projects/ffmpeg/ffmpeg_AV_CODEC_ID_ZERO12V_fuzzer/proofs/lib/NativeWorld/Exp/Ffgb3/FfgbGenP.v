(* SPDX-License-Identifier: MIT *)
(* FfgbGenP: PROVED (definitions and record lemmas).
   Content: the parts of the success chain that do not generalise mechanically: gb_okP rowY rowC
   (the decoder's row widths are parameters), S_ff_get_bufferP, S_ff_get_buffer_nrP, the record arithmetic (ls_rng_P,
   sz_nonneg_P, gb_ranges_P, gb_rowsP) and read-only range lemmas.
   Template of the three-plane buffer-path set ffgb3 (ProofKit, FFmpeg/Composition/Ffgb3), rendered into a decoder
   root by stage_canon.py --set ffgb3 as theories/Harness/NativeExecution/Ffgb3/FfgbGenP.v (logical
   NativeWorld.Exp.Ffgb3.FfgbGenP); substitutions ZERO12V_fuzzer / ZERO12V only.  Requires the decode-rule set canon rendered
   in the same root (GbFmt, Fg2SpecP, FfgbP, FfgbEP) and the decoder-local NativeWorld.Exp.Canon.Params.
   Descends from CLJR (in-progress-proofs/ffmpeg-cljr-main) theories/replaces CljrSpec.gb_ok411 / S_ff_get_buffer411 / Ffgb411.S_ff_get_buffer_nr411 and the 411 arithmetic;
   generator chain: hand-written once in runs/ffgb-generic (src/hand/FfgbGenP.v).
   Template made by runs/ffgb-template/scripts/mk_templates.py.  Comments below that name format 7 / codec 36 / 411
   are inherited from the CLJR text and describe its format-7 instance.
   Checked: Dune build at format 7 (CLJR) in a private root copy; scratch compiles at formats 75 and 0 on the R210
   image.  No Admitted / Axiom; end theorems assume only the Rocq primitives and Classical_Prop.classic. *)
(* Revision 3 (runs/sets-rev3, B068): adds S_ff_get_buffer_flP / S_ff_get_buffer_nr_flP (any call flags) and flags_zeroP / flags_nr_zeroP.  Source runs/sets-rev3/ffgb3/src/ from the recorded edits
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import Params Fg2SpecP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import Fg2CbSpecP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import FfgbP.
Import ListNotations.
Open Scope Z_scope.

(* ---------- arithmetic over the record (plain Z) ---------- *)
Notation SZLO := (73) (only parsing).
(* per instance, by computation: the smallest plane sizes of the record exceed every small block (24 / 48 / 72) *)
Lemma pf_szlo : SZLO <= GbFmt.pf_cbpp pf * (GbFmt.pf_walign pf / 2 ^ GbFmt.pf_cshift pf) * (GbFmt.pf_halign pf / 2 ^ GbFmt.pf_vshift pf) /\
  SZLO <= GbFmt.pf_bpp0 pf * GbFmt.pf_walign pf * GbFmt.pf_halign pf.
Proof. split; apply Z.leb_le; vm_compute; reflexivity. Qed.

Lemma ls_rng_P : forall w, 1 <= w < 2 ^ 21 -> 1 <= GbFmt.ls0f pf w <= 2 ^ 28 /\ 1 <= GbFmt.ls12f pf w <= 2 ^ 28.
Proof.
intros w Hw.
destruct (GbFmt.ok_facts pf pf_ok) as (W8 & H1 & K0 & B0 & C0 & Mk & _ & _ & S0 & S1 & _).
destruct (GbFmt.awf_facts pf pf_ok w ltac:(lia)) as (A1 & A2 & A3).
pose proof (GbFmt.cw_bounds pf pf_ok w ltac:(lia)) as (D1 & D2).
rewrite (GbFmt.ls0f_eq pf pf_ok w ltac:(lia)), (GbFmt.ls12f_eq pf pf_ok w ltac:(lia)).
set (wa := GbFmt.pf_walign pf) in *. set (ha := GbFmt.pf_halign pf) in *. set (a := GbFmt.awf pf w) in *.
set (BND := 2 ^ 24 + 2 ^ 21 * (wa + ha) + wa * ha) in *.
assert (Ha : a <= BND).
{ assert (wa <= 2 ^ 21 * wa) by lia. assert (0 <= 2 ^ 21 * ha) by lia. assert (0 <= wa * ha) by (apply Z.mul_nonneg_nonneg; lia). unfold BND. lia. }
assert (P0 : GbFmt.pf_bpp0 pf * a <= GbFmt.pf_bpp0 pf * BND) by (apply Z.mul_le_mono_nonneg_l; lia).
assert (P1 : GbFmt.pf_cbpp pf * (a / 2 ^ GbFmt.pf_cshift pf) <= GbFmt.pf_cbpp pf * BND) by (apply Z.mul_le_mono_nonneg_l; lia).
assert (N0 : 1 * 1 <= GbFmt.pf_bpp0 pf * a) by (apply Z.mul_le_mono_nonneg; lia).
assert (N1 : 1 * 1 <= GbFmt.pf_cbpp pf * (a / 2 ^ GbFmt.pf_cshift pf)) by (apply Z.mul_le_mono_nonneg; lia).
lia.
Qed.

Lemma sz_nonneg_P : forall w h, 1 <= w < 2 ^ 21 -> 1 <= h -> 0 <= sz0_P w h /\ 0 <= sz12_P w h.
Proof.
intros w h Hw Hh. destruct (ls_rng_P w Hw) as (L0 & L1).
destruct (GbFmt.ahf_facts pf pf_ok h Hh) as (B1 & B3).
destruct (GbFmt.chf_eq pf pf_ok h Hh) as (CE & C1 & C2).
unfold sz0_P, sz12_P, GbFmt.sz0f, GbFmt.sz12f. rewrite CE. split; apply Z.mul_nonneg_nonneg; lia.
Qed.

Theorem gb_ranges_P : forall w h, 1 <= w < 2 ^ 21 -> 1 <= h < 2 ^ 21 -> w * h <= 2 ^ 24 ->
  1 <= GbFmt.ls0f pf w <= 2 ^ 28 /\ 1 <= GbFmt.ls12f pf w <= 2 ^ 28 /\ SZLO <= sz12_P w h /\ SZLO <= sz0_P w h /\
  1 <= sz0_P w h <= 2 ^ 31 /\ 1 <= sz12_P w h <= 2 ^ 31 /\ 0 <= GbFmt.pixelsf pf w h <= 2 ^ 28.
Proof.
intros w h Hw Hh Hwh.
pose proof (sizes_reqP w h Hw Hh Hwh) as F. rewrite Forall_forall in F.
pose proof (F (sz0_P w h) ltac:(unfold ffgb_sizesP; cbn [In]; tauto)) as F0.
pose proof (F (sz12_P w h) ltac:(unfold ffgb_sizesP; cbn [In]; tauto)) as F12. cbv beta in F0, F12. clear F.
destruct (ls_rng_P w Hw) as (L0 & L1).
destruct (GbFmt.ok_facts pf pf_ok) as (W8 & H1 & K0 & B0 & C0 & Mk & _ & _ & _ & _ & (V0 & V1) & Mv).
destruct (GbFmt.awf_facts pf pf_ok w ltac:(lia)) as (A1 & A2 & A3).
destruct (GbFmt.ahf_facts pf pf_ok h ltac:(lia)) as (B1 & B3).
destruct (GbFmt.chf_eq pf pf_ok h ltac:(lia)) as (CE & C1 & C2).
pose proof (GbFmt.cw_bounds pf pf_ok w ltac:(lia)) as (D1 & D2).
destruct pf_szlo as (Z12 & Z0).
assert (Pk : 0 < 2 ^ GbFmt.pf_cshift pf) by (apply Z.pow_pos_nonneg; lia).
assert (Pv : 0 < 2 ^ GbFmt.pf_vshift pf) by (apply Z.pow_pos_nonneg; lia).
assert (E0 : sz0_P w h = GbFmt.pf_bpp0 pf * GbFmt.awf pf w * GbFmt.ahf pf h).
{ unfold sz0_P, GbFmt.sz0f. rewrite (GbFmt.ls0f_eq pf pf_ok w ltac:(lia)). ring. }
assert (E12 : sz12_P w h = GbFmt.pf_cbpp pf * (GbFmt.awf pf w / 2 ^ GbFmt.pf_cshift pf) * (GbFmt.ahf pf h / 2 ^ GbFmt.pf_vshift pf)).
{ unfold sz12_P, GbFmt.sz12f. rewrite CE, (GbFmt.ls12f_eq pf pf_ok w ltac:(lia)). ring. }
assert (Dw : GbFmt.pf_walign pf / 2 ^ GbFmt.pf_cshift pf <= GbFmt.awf pf w / 2 ^ GbFmt.pf_cshift pf) by (apply Z.div_le_mono; lia).
assert (Dh : GbFmt.pf_halign pf / 2 ^ GbFmt.pf_vshift pf <= GbFmt.ahf pf h / 2 ^ GbFmt.pf_vshift pf) by (apply Z.div_le_mono; lia).
assert (Nw : 0 <= GbFmt.pf_walign pf / 2 ^ GbFmt.pf_cshift pf) by (apply Z.div_pos; lia).
assert (Nh : 0 <= GbFmt.pf_halign pf / 2 ^ GbFmt.pf_vshift pf) by (apply Z.div_pos; lia).
assert (M12 : GbFmt.pf_cbpp pf * (GbFmt.pf_walign pf / 2 ^ GbFmt.pf_cshift pf) * (GbFmt.pf_halign pf / 2 ^ GbFmt.pf_vshift pf)
  <= sz12_P w h).
{ rewrite E12. apply Z.mul_le_mono_nonneg; [apply Z.mul_nonneg_nonneg; lia | apply Z.mul_le_mono_nonneg_l; lia | lia | exact Dh]. }
assert (M0 : GbFmt.pf_bpp0 pf * GbFmt.pf_walign pf * GbFmt.pf_halign pf <= sz0_P w h).
{ rewrite E0. apply Z.mul_le_mono_nonneg; [apply Z.mul_nonneg_nonneg; lia | apply Z.mul_le_mono_nonneg_l; lia | lia | lia]. }
assert (PX : GbFmt.pixelsf pf w h <= sz0_P w h).
{ rewrite E0. unfold GbFmt.pixelsf. rewrite <- Z.mul_assoc.
  assert (0 <= GbFmt.awf pf w * GbFmt.ahf pf h) by (apply Z.mul_nonneg_nonneg; lia).
  assert (1 * (GbFmt.awf pf w * GbFmt.ahf pf h) <= GbFmt.pf_bpp0 pf * (GbFmt.awf pf w * GbFmt.ahf pf h)) by (apply Z.mul_le_mono_nonneg_r; lia).
  lia. }
assert (NX : 0 <= GbFmt.pixelsf pf w h) by (unfold GbFmt.pixelsf; apply Z.mul_nonneg_nonneg; lia).
lia.
Qed.

(* the row, linesize and product clauses of gb_okP (Ffgb411.gb411_rows over the record and the decoder's row widths) *)
Theorem gb_rowsP : forall (rowY rowC : Z -> Z) w ht maxp,
  (forall w, 1 <= w < 2 ^ 21 -> 0 <= rowY w <= GbFmt.ls0f pf w /\ 0 <= rowC w <= GbFmt.ls12f pf w) ->
  1 <= w -> GbFmt.size2_okN (GbArith.ffalign w 8) ht maxp -> maxp <= 2 ^ 24 -> forall d0 d1 d2,
  0 <= GbFmt.ls0f pf w /\ GbFmt.ls0f pf w * ht < 2 ^ 31 /\ 0 <= GbFmt.ls12f pf w < 2 ^ 31 /\
  d0 + GbFmt.ls0f pf w * (ht - 1) + rowY w <= d0 + sz0_P w ht /\
  d1 + GbFmt.ls12f pf w * (GbFmt.ceil_rshift (GbFmt.pf_vshift pf) ht - 1) + rowC w <= d1 + sz12_P w ht /\
  d2 + GbFmt.ls12f pf w * (GbFmt.ceil_rshift (GbFmt.pf_vshift pf) ht - 1) + rowC w <= d2 + sz12_P w ht.
Proof.
intros rowY rowC w ht maxp ROWS Hw Hs Hm d0 d1 d2.
destruct (GbFmt.dims_of_size2 w ht maxp Hw Hs Hm) as (D1 & D2 & D3).
destruct (ROWS w ltac:(lia)) as (RY & RC).
destruct (GbFmt.ls_bounds_g pf pf_ok w ht maxp Hw Hs Hm) as (L0 & L1 & L2 & L3).
destruct (GbFmt.ahf_facts pf pf_ok ht ltac:(lia)) as (B1 & B3).
destruct (GbFmt.extents_g pf pf_ok w ht maxp Hw Hs Hm (rowY w) (rowC w) d0 d1 d2 RY RC) as (E0 & E1 & E2).
assert (P : GbFmt.ls0f pf w * ht <= GbFmt.ls0f pf w * GbFmt.ahf pf ht) by (apply Z.mul_le_mono_nonneg_l; lia).
unfold sz0_P, sz12_P. lia.
Qed.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
(* [Ffgb411.ffgb_ro_low411] over FFGB_ROP *)
Lemma ffgb_ro_lowP : forall x, ro_cell FFGB_ROP x -> 0 <= x < CEIL_MIN /\ ~ (errno_addr B <= x < errno_addr B + 4).
Proof.
intros x Hx. apply ro_cell_in in Hx as (a & n & Hin & Hr).
assert (C : forallb (fun an => (0 <=? fst an) && (fst an + snd an <=? CEIL_MIN) &&
   ((fst an + snd an <=? errno_addr B) || (errno_addr B + 4 <=? fst an))) FFGB_ROP = true) by (vm_compute; reflexivity).
rewrite forallb_forall in C. specialize (C (a, n) Hin). cbn [fst snd] in C.
apply andb_prop in C as [C C3]. apply andb_prop in C as [C1 C2]. apply Z.leb_le in C1. apply Z.leb_le in C2.
apply orb_prop in C3 as [C3|C3]; apply Z.leb_le in C3; lia.
Qed.
(* [FfgbRo411.ro411_incl] over FFGB_ROP *)
Lemma roP_incl : forall an, In an FFGB_RO -> In an FFGB_ROP.
Proof. intros an H. unfold FFGB_RO in H. unfold FFGB_ROP, FFGB_RO. cbn [skipn app]. cbn [In] in H |- *. tauto. Qed.
Section c. Context {rc : RunCeil}.
(* [Ffgb411.ro_of_411] *)
Lemma ro_of_P : forall h, ROP h -> RO h.
Proof. intros h H. unfold ROP, RO, IMG_RO in *. rewrite Forall_forall in H |- *. intros an Hin. exact (H an (roP_incl an Hin)). Qed.
End c.
End NativeWorldImage.

Section NativeWorldImage2.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Section c. Context {rc : RunCeil}.
(* [Ffgb411.cells_safe_of411] *)
Lemma cells_safe_ofP : forall c f w ht x ad sz xs, (forall y, Rg c f ad y -> 0 <= y < alloc_ceiling /\ ~ planes x y) ->
  cells_safe x (tdec_cellsP c f w ht x ad sz xs).
Proof.
intros c f w ht x ad sz xs NP. unfold cells_safe, tdec_cellsP, frame_postP, buf_cells, ref_cells. cbn [map app Nat.add].
repeat apply Forall_cons; try apply Forall_nil;
  match goal with |- 0 <= ?a /\ ?a + ?n <= alloc_ceiling /\ 0 <= ?n /\ _ =>
    let Ra := fresh in let Rb := fresh in
    assert (Ra : Rg c f ad a) by (unfold Rg; lia); assert (Rb : Rg c f ad (a + n - 1)) by (unfold Rg; lia);
    pose proof (NP _ Ra); pose proof (NP _ Rb);
    split; [lia|]; split; [lia|]; split; [lia|]; intros k Hk; apply NP; unfold Rg; lia end.
Qed.

(* ---------- ff_get_buffer's success geometry over the record ([CljrSpec.gb_ok411] generalised) ---------- *)
Definition gb_okP (rowY rowC : Z -> Z) (c f w h : Z) (x : gbx) (h' : hstate) : Prop :=
  h8 h' f (gd0 x) /\ h8 h' (f + 8) (gd1 x) /\ h8 h' (f + 16) (gd2 x) /\
  h4 h' (f + 64) (gl0 x) /\ h4 h' (f + 68) (gl1 x) /\ h4 h' (f + 72) (gl2 x) /\
  0 <= gl0 x /\ 0 <= gl1 x < 2 ^ 31 /\ 0 <= gl2 x < 2 ^ 31 /\ gl0 x * h < 2 ^ 31 /\
  4096 <= gd0 x /\ 4096 <= gd1 x /\ 4096 <= gd2 x /\
  ge0 x <= alloc_ceiling /\ ge1 x <= alloc_ceiling /\ ge2 x <= alloc_ceiling /\
  (1 <= h -> gd0 x + gl0 x * (h - 1) + rowY w <= ge0 x /\
             gd1 x + gl1 x * (GbFmt.ceil_rshift (GbFmt.pf_vshift pf) h - 1) + rowC w <= ge1 x /\
             gd2 x + gl2 x * (GbFmt.ceil_rshift (GbFmt.pf_vshift pf) h - 1) + rowC w <= ge2 x) /\
  hrange h' (gd0 x) (ge0 x - gd0 x) /\ hrange h' (gd1 x) (ge1 x - gd1 x) /\ hrange h' (gd2 x) (ge2 x - gd2 x) /\
  (ge0 x <= gd1 x \/ ge1 x <= gd0 x) /\ (ge0 x <= gd2 x \/ ge2 x <= gd0 x) /\ (ge1 x <= gd2 x \/ ge2 x <= gd1 x) /\
  1 <= w /\ 1 <= h /\ h4 h' (c + 112) w /\ h4 h' (c + 116) h.

(* [CljrSpec.S_ff_get_buffer411] with gb_okP *)
Definition S_ff_get_bufferP (rowY rowC : Z -> Z) (GBstk : Z) (GBpre : hstate -> Z * Z -> Prop) (GBfp GBX : Z * Z -> Z -> Prop)
    (GBfail : hstate -> Z * Z -> hstate -> Z -> Prop) (GBok' : hstate -> Z * Z -> hstate -> gbx -> Prop) : scontract (Z * Z * Z * Z) :=
  SC GBstk (fun a => let '(c, f, _, _) := a in [c; f; 0])
     (fun _ a x => let '(c, f, _, _) := a in GBfp (c, f) x)
     (fun h a => let '(c, f, w, ht) := a in GBpre h (c, f) /\ h4 h (c + 112) w /\ h4 h (c + 116) ht /\
        0 <= w < 2 ^ 32 /\ 0 <= ht < 2 ^ 32)
     (fun h a h' r => let '(c, f, w, ht) := a in
        CallKit.hframe_nl (GBfp (c, f)) (GBX (c, f)) h h' /\ keeps_blocks h h' /\
        ((bv_swrap 64 r < 0 /\ GBfail h (c, f) h' r) \/
         (r = 0 /\ exists x, gb_okP rowY rowC c f w ht x h' /\ (forall y, planes x y -> fresh_low h y) /\ GBok' h (c, f) h' x)))
     s_noexit.

(* [Ffgb411.S_ff_get_buffer_nr411]: the harness instance (GBfp_e2, GBX_e, GBfail_fuzz3) *)
Definition S_ff_get_buffer_nrP (rowY rowC : Z -> Z) (GBstk : Z) (GBpre' : hstate -> Z * Z -> Prop)
    (GBok' : hstate -> Z * Z -> hstate -> gbx -> Prop) : scontract (Z * Z * Z * Z) :=
  S_ff_get_bufferP rowY rowC GBstk GBpre' GBfp_e2 GBX_e GBfail_fuzz3 GBok'.

(* revision 3: the call flags (ff_get_buffer's third argument, register a2) are any value; the video+DR1 path does
   not read them.  Old names unchanged; at fl = 0 the new contracts ARE the old ones (flags_zeroP, by conversion). *)
Definition S_ff_get_buffer_flP (fl : Z) (rowY rowC : Z -> Z) (GBstk : Z) (GBpre : hstate -> Z * Z -> Prop) (GBfp GBX : Z * Z -> Z -> Prop)
    (GBfail : hstate -> Z * Z -> hstate -> Z -> Prop) (GBok' : hstate -> Z * Z -> hstate -> gbx -> Prop) : scontract (Z * Z * Z * Z) :=
  SC GBstk (fun a => let '(c, f, _, _) := a in [c; f; fl])
     (fun _ a x => let '(c, f, _, _) := a in GBfp (c, f) x)
     (fun h a => let '(c, f, w, ht) := a in GBpre h (c, f) /\ h4 h (c + 112) w /\ h4 h (c + 116) ht /\
        0 <= w < 2 ^ 32 /\ 0 <= ht < 2 ^ 32)
     (fun h a h' r => let '(c, f, w, ht) := a in
        CallKit.hframe_nl (GBfp (c, f)) (GBX (c, f)) h h' /\ keeps_blocks h h' /\
        ((bv_swrap 64 r < 0 /\ GBfail h (c, f) h' r) \/
         (r = 0 /\ exists x, gb_okP rowY rowC c f w ht x h' /\ (forall y, planes x y -> fresh_low h y) /\ GBok' h (c, f) h' x)))
     s_noexit.
Definition S_ff_get_buffer_nr_flP (fl : Z) (rowY rowC : Z -> Z) (GBstk : Z) (GBpre' : hstate -> Z * Z -> Prop)
    (GBok' : hstate -> Z * Z -> hstate -> gbx -> Prop) : scontract (Z * Z * Z * Z) :=
  S_ff_get_buffer_flP fl rowY rowC GBstk GBpre' GBfp_e2 GBX_e GBfail_fuzz3 GBok'.
Lemma flags_zeroP : forall rowY rowC GBstk GBpre GBfp GBX GBfail GBok',
  S_ff_get_buffer_flP 0 rowY rowC GBstk GBpre GBfp GBX GBfail GBok' = S_ff_get_bufferP rowY rowC GBstk GBpre GBfp GBX GBfail GBok'.
Proof. reflexivity. Qed.
Lemma flags_nr_zeroP : forall rowY rowC GBstk GBpre GBok',
  S_ff_get_buffer_nr_flP 0 rowY rowC GBstk GBpre GBok' = S_ff_get_buffer_nrP rowY rowC GBstk GBpre GBok'.
Proof. reflexivity. Qed.
End c.
End NativeWorldImage2.
