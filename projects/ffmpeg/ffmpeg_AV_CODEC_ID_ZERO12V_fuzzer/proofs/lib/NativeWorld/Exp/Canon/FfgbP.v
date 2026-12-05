(* FfgbP: DEFINITIONS (one lemma).
   Content: the ff_get_buffer-level vocabulary the adapters consume, at the record's format: success relation
   GBok_e6P, the success-class precondition, read-only image ranges, frame post state.
   Template of the canonical decode-rule set (ProofKit, FFmpeg/Composition/Canon), rendered into a decoder root by
   stage_canon.py as theories/Harness/NativeExecution/Canon/FfgbP.v (logical NativeWorld.Exp.Canon.FfgbP); the only
   substitutions are ZERO12V_fuzzer (binary tag) and ZERO12V (codec library tag).  The decoder-local inputs it imports
   (NativeWorld.Exp.Canon.Params: FMT, CODEC, WAK, STEP, CS, VS, PIXDESC, AL_JT, pf) are written per decoder.
   Generated from runs/canon-template3/src/gen/FfgbP.v by runs/canon-template3/scripts/mk_templates.py
   (history: runs/canon-adapters{,2,3}, runs/canon-template{,2,3}, runs/canon-widen).
   Checked: Dune build at format 7 (CLJR) in a private root copy; scratch compiles at formats 75 and 0 against the
   R210 image with CLJR's get_buffer chain renamed onto it.  No Admitted / Axiom; assumptions of the end theorems:
   Rocq primitives, Classical_Prop.classic, FunctionalExtensionality.functional_extensionality_dep. *)
(** FfgbP: the ff_get_buffer-level vocabulary the canonical adapters consume, generic over X3's pixel-format record
    (X3.Params: FMT, CODEC, PIXDESC, AL_JT, pf over the widened R210Gb.GbFmt; X3.Fg2SpecP: sz0_P, sz12_P, rb_fgb2_P).
    Text: CLJR's Gb411/Ffgb411.v, Gb411/FgbSok411.v ([sok_pre_411]), Gb411/FgbOkPre411.v ([GBpre_ok411]) and
    Link/CDecOkH.v ([sizes_req_411]) with every format / codec literal replaced by a record field:
      7 (frame+116, ctx+140, ctx+136)  -> FMT          36 (ctx+24)                -> CODEC
      FFGB_DESC7 (= FFGB_DESC47 - 40 * 112) -> FFGB_DESCP = FFGB_DESC47 + (FMT - 47) * 112
      Fg2Eng411.AL_JT7                -> AL_JT        sz0_411 / sz12_411 / GbFmt.pf411 -> sz0_P / sz12_P / pf
    Nothing else changed.  The decoder's own plane geometry (CLJR: CljrSpec.gb_ok411, with the decoder's row widths
    falign4 / steps4) is NOT here: it is the decoder record's [dc_geo]. *)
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FgbE FgbCall FgbCsNeg FgbUnref FgbProps FgbS FgbEinv4.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YAddr.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.AllocFacts OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Ba2.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvPreAll OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.RsRun.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.MChain.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require GbFmt.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import Params Fg2SpecP.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Module G := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.Gb2Chainr2.

(* the read-only image ranges: CLJR's FfgbRo411.FFGB_RO411 with the descriptor entry of FMT *)
Definition FFGB_DESCP : Z := FFGB_DESC47 + (FMT - 47) * 112.
Definition FFGB_ROP : list (Z * Z) := [(FFGB_DESCP, 112); (FFGB_DECODER, 192)] ++ skipn 2 FFGB_RO ++ [(FFGB_DESC47, 112)].

(* [Ffgb411.frame_post411] / [tdec_cells411] with FMT *)
Definition frame_postP (f w ht : Z) (x : gbx) (ad : nat -> Z) (xs : nat -> Z) : list (Z * Z * Z) :=
  [(0, 8, ad 0%nat); (8, 8, ad 1%nat); (16, 8, ad 2%nat); (24, 8, 0); (32, 8, 0); (40, 8, 0); (48, 8, 0); (56, 8, 0);
   (64, 4, gl0 x); (68, 4, gl1 x); (72, 4, gl2 x); (76, 4, 0); (80, 4, 0); (84, 4, 0); (88, 4, 0); (92, 4, 0);
   (96, 8, f); (104, 4, w); (108, 4, ht); (116, 4, FMT);
   (124, 8, xs 0%nat); (136, 8, xs 1%nat); (168, 8, xs 2%nat);
   (184, 8, ad 6%nat); (192, 8, ad 7%nat); (200, 8, ad 8%nat); (208, 8, 0); (216, 8, 0); (224, 8, 0); (232, 8, 0); (240, 8, 0);
   (280, 4, xs 4%nat); (284, 4, xs 5%nat); (288, 4, xs 6%nat); (292, 4, xs 7%nat); (296, 4, xs 8%nat);
   (376, 8, ad 9%nat + 32); (408, 8, xs 9%nat); (416, 4, xs 10%nat)].
Definition tdec_cellsP (c f w ht : Z) (x : gbx) (ad sz xs : nat -> Z) : list (Z * Z * Z) :=
  map (fun t => let '(o, n, v) := t in (f + o, n, v)) (frame_postP f w ht x ad xs) ++ [(c + 140, 4, FMT)] ++
  buf_cells ad sz 0 ++ buf_cells ad sz 1 ++ buf_cells ad sz 2 ++ ref_cells ad.

(* the ten allocation sizes ([Ffgb411.ffgb_sizes411]) *)
Definition ffgb_sizesP (w ht : Z) : list Z := [sz0_P w ht; 48; 24; sz12_P w ht; 48; 24; sz12_P w ht; 48; 24; 72].

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Section c. Context {rc : RunCeil}.

Definition ROP (h : hstate) : Prop := IMG_RO FFGB_ROP h.

(* [Ffgb411.fgb2_cls411] at CODEC / pf / AL_JT *)
Definition fgb2_clsP (h : hstate) (c w ht alloc maxa : Z) (b0 : rbound) : Prop :=
  h4 h (c + 24) CODEC /\ h8 h ALLOC_PIXELS_G alloc /\ h8 h MAX_ALLOC_PIXELS_G maxa /\ 0 <= alloc < 2 ^ 64 /\ 0 <= maxa < 2 ^ 64 /\
  (alloc + GbFmt.pixelsf pf w ht) mod 2 ^ 64 <= maxa /\ w * ht <= 2 ^ 24 /\ img_same h AL_JT 4 /\
  res_ok (h_A h) b0 /\ G.room3 b0 (sz0_P w ht) /\ G.room3 (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.AllocFacts.rb3 b0 (sz0_P w ht)) (sz12_P w ht) /\
  G.room3 (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.AllocFacts.rb3 (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.AllocFacts.rb3 b0 (sz0_P w ht)) (sz12_P w ht)) (sz12_P w ht) /\
  OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Ba2.consts (h_mem h) CA_av_buffer_default_free /\
  (exists p n, In (p, n) (user_blocks (h_A h)) /\ ptr_addr (h_L h) p <= c + 12 /\ c + 880 <= ptr_addr (h_L h) p + n).

(* [Ffgb411.GBok_e411] .. [GBok_e6_411] *)
Definition GBok_eP (h : hstate) (cf : Z * Z) (h' : hstate) (x : gbx) : Prop :=
  let '(c, f) := cf in
  exists (P : nat -> sptr) (sz xs : nat -> Z) (w ht : Z),
    h4 h (c + 112) w /\ h4 h (c + 116) ht /\ 0 <= c + 112 /\ c + 120 <= alloc_ceiling /\
    (forall i, (i < 10)%nat -> In (P i, blen sz i) (user_blocks (h_A h')) /\ ~ In (P i, blen sz i) (user_blocks (h_A h))) /\
    (forall i, (i < 3)%nat -> 1 <= sz i <= 2 ^ 31) /\
    gd0 x = ptr_addr (h_L h') (P 0%nat) /\ gd1 x = ptr_addr (h_L h') (P 1%nat) /\ gd2 x = ptr_addr (h_L h') (P 2%nat) /\
    cells_at h' (tdec_cellsP c f w ht x (fun i => ptr_addr (h_L h') (P i)) sz xs) /\
    cells_safe x (tdec_cellsP c f w ht x (fun i => ptr_addr (h_L h') (P i)) sz xs).

Variable sar_ok : Z -> Z -> Z -> Prop.
Variable Achain : astate -> list (sptr * Z) -> astate -> Prop.
Definition GBok_e2P (h : hstate) (cf : Z * Z) (h' : hstate) (x : gbx) : Prop := GBok_eP h cf h' x /\ exact_ok sar_ok h cf h' x.
Definition GBok_e5P (h : hstate) (cf : Z * Z) (h' : hstate) (x : gbx) : Prop :=
  GBok_e2P h cf h' x /\ ROP h' /\
  exists w ht, h4 h (fst cf + 112) w /\ h4 h (fst cf + 116) ht /\
  exists l, Achain (h_A h) l (h_A h') /\ map snd l = ffgb_sizesP w ht /\
    forall b, res_ok (h_A h) b -> rooms b (ffgb_sizesP w ht) -> res_ok (h_A h') (fold_left rb_malloc (ffgb_sizesP w ht) b).
Definition pix_chainP (h : hstate) (cf : Z * Z) (h' : hstate) : Prop :=
  exists w ht l, h4 h (fst cf + 112) w /\ h4 h (fst cf + 116) ht /\ 0 <= w < 2 ^ 32 /\ 0 <= ht < 2 ^ 32 /\
    w * ht <= 2 ^ 24 /\ Achain (h_A h) l (h_A h') /\ map snd l = ffgb_sizesP w ht.
(* THE SUCCESS POST at the record's format *)
Definition GBok_e6P (h : hstate) (cf : Z * Z) (h' : hstate) (x : gbx) : Prop :=
  GBok_e5P h cf h' x /\ planes_off_img x /\ pix_chainP h cf h' /\ lines_pos x.
End c.

Section c2. Context {rc : RunCeil}.
(* [FgbSok411.sok_pre_411] with ROP and ctx+136 = FMT *)
Definition sok_preP (h : hstate) (c f w ht maxp avci lpp pt fl : Z) : Prop :=
  ROP h /\ IMG_RO FP_RO h /\
  (AX_page_end <= c \/ 4096 <= c /\ c + 880 <= AX_page_ro) /\ c + 880 <= alloc_ceiling /\ (AX_page_end <= f \/ 4096 <= f /\ f + 424 <= AX_page_ro) /\ f + 424 <= alloc_ceiling /\
  (AX_page_end <= avci \/ 4096 <= avci /\ avci + 64 <= AX_page_ro) /\ avci + 64 <= alloc_ceiling /\ (AX_page_end <= lpp \/ 4096 <= lpp /\ lpp + 104 <= AX_page_ro) /\ lpp + 104 <= alloc_ceiling /\
  (c + 880 <= f \/ f + 424 <= c) /\ (c + 880 <= avci + 56 \/ avci + 64 <= c) /\ (c + 880 <= lpp \/ lpp + 104 <= c) /\
  (f + 424 <= avci + 56 \/ avci + 64 <= f) /\ (f + 424 <= lpp \/ lpp + 104 <= f) /\ (avci + 64 <= lpp \/ lpp + 104 <= avci + 56) /\
  h4 h (c + 12) 0 /\ h8 h (c + 16) FFGB_DECODER /\ h4 h (c + 112) w /\ h4 h (c + 116) ht /\ h8 h (c + 112) (w + 2 ^ 32 * ht) /\
  h4 h (c + 120) w /\ h4 h (c + 124) ht /\ h4 h (c + 136) FMT /\ h8 h (c + 408) FGB2 /\ h8 h (c + 536) 0 /\
  h4 h (c + 720) 0 /\ h8 h (c + 792) maxp /\
  1 <= w < 2 ^ 31 /\ 1 <= ht /\ 0 <= maxp <= 2 ^ 24 /\ size2_ok (ffalign8 w) ht maxp /\
  h8 h (c + 40) avci /\ h4 h (c + 64) 0 /\ h8 h (c + 128) (2 ^ 32) /\ h4 h (c + 784) 0 /\ h4 h (c + 856) 0 /\
  (exists sdp, 0 <= sdp < 2 ^ 64 /\ h8 h (c + 776) sdp) /\ h8 h (avci + 56) lpp /\ h4 h (lpp + 56) 0 /\
  (exists pf v1 v2 v3 v4 v5 v6 pts dur pfl, fp_vals h c lpp pf v1 v2 v3 v4 v5 v6 pts dur pfl) /\
  (frame_dflt_x h f /\ h4 h (f + 120) pt /\ h4 h (f + 276) fl /\ 0 <= pt < 2 ^ 32 /\ 0 <= fl < 2 ^ 31) /\
  (exists p n, In (p, n) (user_blocks (h_A h)) /\ ptr_addr (h_L h) p <= f /\ f + 424 <= ptr_addr (h_L h) p + n) /\
  (exists p n, In (p, n) (user_blocks (h_A h)) /\ ptr_addr (h_L h) p <= c + 12 /\ c + 144 <= ptr_addr (h_L h) p + n).
(* [FgbOkPre411.GBpre_ok411]: the class precondition of ff_get_buffer's success outcome *)
Definition GBpre_okP (h : hstate) (cf : Z * Z) : Prop :=
  let '(c, f) := cf in exists w ht maxp avci lpp pt fl alloc maxa b0,
    sok_preP h c f w ht maxp avci lpp pt fl /\ fgb2_clsP h c w ht alloc maxa b0 /\ room (rb_fgb2_P b0 w ht) 72 /\
    word_mem zsegs (h_mem h) OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvPreAll.MAXA OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvPreAll.MAXV /\
    (forall i, 0 <= i < 4 -> mbyte zsegs (h_mem h) (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.REPL + i) = Some (Z_to_bv 8 0)) /\
    word_mem zsegs (h_mem h) OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.RsRun.RSGOT CA_av_free.
End c2.
End NativeWorldImage.

(* [CDecOkH.sizes_req_411] for every format of the record: each of the ten sizes is at most 2^28 (the success sites'
   request bound OK_REQ).  NOT a mechanical generalisation: the 411 proof used only dims_g ((w + 128)(ht + 128) < 2^28),
   which suffices for 1 byte per sample but not for 2 (format 75: 2 w' h' can exceed 2^28); the generic lemma also
   takes w ht <= 2^24 (ff_get_buffer's size check, carried by [pix_chainP]).  Proof over GbFmt's record facts. *)
Lemma sizes_reqP : forall w ht, 1 <= w < 2 ^ 21 -> 1 <= ht < 2 ^ 21 -> w * ht <= 2 ^ 24 ->
  Forall (fun s => 0 <= s <= 2 ^ 28) (ffgb_sizesP w ht).
Proof.
intros w h Hw Hh Hwh.
destruct (GbFmt.ok_facts pf pf_ok) as (W8 & H1 & K0 & B0 & C0 & Mk & _ & _ & S0 & S1).
destruct (GbFmt.awf_facts pf pf_ok w ltac:(lia)) as (A1 & A2 & A3). destruct (GbFmt.ahf_facts pf pf_ok h ltac:(lia)) as (B1 & B3).
pose proof (GbFmt.cw_bounds pf pf_ok w ltac:(lia)) as Dk.
destruct (GbFmt.chf_eq pf pf_ok h ltac:(lia)) as (CE & C1 & C2).
set (a := GbFmt.awf pf w) in *. set (b := GbFmt.ahf pf h) in *.
set (wa := GbFmt.pf_walign pf) in *. set (ha := GbFmt.pf_halign pf) in *.
set (BND := 2 ^ 24 + 2 ^ 21 * (wa + ha) + wa * ha) in *.
assert (Pab : a * b <= BND).
{ assert (P1 : a * b <= (w + wa) * (h + ha)) by (apply Z.mul_le_mono_nonneg; lia).
  assert (E : (w + wa) * (h + ha) = w * h + w * ha + wa * h + wa * ha) by ring.
  assert (P2 : w * ha <= 2 ^ 21 * ha) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (P3 : wa * h <= wa * 2 ^ 21) by (apply Z.mul_le_mono_nonneg_l; lia).
  unfold BND. lia. }
assert (Nab : 0 <= a * b) by (apply Z.mul_nonneg_nonneg; lia).
set (a' := a / 2 ^ GbFmt.pf_cshift pf) in *. set (b' := b / 2 ^ GbFmt.pf_vshift pf) in *.
assert (Q : a' * b' <= a * b) by (apply Z.mul_le_mono_nonneg; lia).
assert (Nq : 0 <= a' * b') by (apply Z.mul_nonneg_nonneg; lia).
assert (Z0 : sz0_P w h = GbFmt.pf_bpp0 pf * (a * b)).
{ unfold sz0_P, GbFmt.sz0f. rewrite (GbFmt.ls0f_eq pf pf_ok w ltac:(lia)). fold a b. ring. }
assert (Z1 : sz12_P w h = GbFmt.pf_cbpp pf * (a' * b')).
{ unfold sz12_P, GbFmt.sz12f. rewrite CE, (GbFmt.ls12f_eq pf pf_ok w ltac:(lia)). fold a b a' b'. ring. }
assert (R0 : GbFmt.pf_bpp0 pf * (a * b) <= GbFmt.pf_bpp0 pf * BND) by (apply Z.mul_le_mono_nonneg_l; lia).
assert (R1 : GbFmt.pf_cbpp pf * (a' * b') <= GbFmt.pf_cbpp pf * BND) by (apply Z.mul_le_mono_nonneg_l; lia).
assert (N0 : 0 <= GbFmt.pf_bpp0 pf * (a * b)) by (apply Z.mul_nonneg_nonneg; lia).
assert (N1 : 0 <= GbFmt.pf_cbpp pf * (a' * b')) by (apply Z.mul_nonneg_nonneg; lia).
unfold ffgb_sizesP. rewrite Z0, Z1. clearbody a b wa ha BND a' b'. repeat constructor; lia.
Qed.
