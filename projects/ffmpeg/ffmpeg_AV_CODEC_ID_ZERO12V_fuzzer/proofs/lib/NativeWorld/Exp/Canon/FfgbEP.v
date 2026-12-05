(* FfgbEP: DEFINITIONS only.
   Content: ff_get_buffer's EINVAL / ENOMEM class preconditions and the joined precondition GBpre_jP at the record.
   Template of the canonical decode-rule set (ProofKit, FFmpeg/Composition/Canon), rendered into a decoder root by
   stage_canon.py as theories/Harness/NativeExecution/Canon/FfgbEP.v (logical NativeWorld.Exp.Canon.FfgbEP); the only
   substitutions are ZERO12V_fuzzer (binary tag) and ZERO12V (codec library tag).  The decoder-local inputs it imports
   (NativeWorld.Exp.Canon.Params: FMT, CODEC, WAK, STEP, CS, VS, PIXDESC, AL_JT, pf) are written per decoder.
   Generated from runs/canon-template3/src/gen/FfgbEP.v by runs/canon-template3/scripts/mk_templates.py
   (history: runs/canon-adapters{,2,3}, runs/canon-template{,2,3}, runs/canon-widen).
   Checked: Dune build at format 7 (CLJR) in a private root copy; scratch compiles at formats 75 and 0 against the
   R210 image with CLJR's get_buffer chain renamed onto it.  No Admitted / Axiom; assumptions of the end theorems:
   Rocq primitives, Classical_Prop.classic, FunctionalExtensionality.functional_extensionality_dep. *)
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require FgbFail5 FgbEnomem2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import FfgbP.
Import ListNotations.
Open Scope Z_scope.
(** FfgbEP (runs/canon-template): ff_get_buffer's EINVAL / ENOMEM class preconditions and the joined
    class precondition, generic over X3's pixel-format record, in FfgbP's style.  Text: CLJR's Gb411/Fg2Spec411.v
    ([AL_PRE411]), Gb411/FgbEnomem2_411.v ([S_ffgb_enomem2_411]'s precondition), Gb411/FgbFail5_411.v
    ([GBpre_em3_411]) and Gb411/FfgbJoin411e.v ([GBpre_j411e]) with every format / codec literal replaced:
      36 (ctx+24) -> CODEC     7 (ctx+136) -> FMT     GbFmt.pf411 -> pf     PIXDESC7 / AL_JT7 -> PIXDESC / AL_JT
    EINVAL ([FgbFail5.GBpre_ev3]) has no format literal and is used as is.  The ENOMEM precondition reads
    FfgbSpec.RO (FFGB_RO) and GetBuffer.FgbEnomem2.fp_ctx, the same text as the 411 copies. *)
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Local Notation AP := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.Gb2Spec.ALLOC_PIXELS_G (only parsing).
Section c. Context {rc : RunCeil}.
(* [Fg2Spec411.AL_PRE411] at CODEC / FMT *)
Definition AL_PREP (desc jt : Z) (h : hstate) (ctx : Z) : Prop :=
  0 <= ctx /\ ctx + 724 <= alloc_ceiling /\ h4 h (ctx + 24) CODEC /\ h4 h (ctx + 136) FMT /\ h4 h (ctx + 720) 0 /\
  img_same h desc 112 /\ img_same h jt 4 /\
  (ctx + 724 <= desc \/ desc + 112 <= ctx + 24) /\ (ctx + 724 <= jt \/ jt + 4 <= ctx + 24).
(* [FgbEnomem2_411.S_ffgb_enomem2_411]'s precondition at FMT / pf *)
Definition em_preP (LOGpre ALpre : hstate -> Z -> Prop) (h : hstate) (a : Z * Z * Z * Z) : Prop :=
  let '(c, f, w, ht) := a in
        OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FfgbSpec.RO h /\ (AX_page_end <= c \/ 4096 <= c /\ c + 880 <= AX_page_ro) /\ c + 880 <= alloc_ceiling /\
        (AX_page_end <= f \/ 4096 <= f /\ f + 424 <= AX_page_ro) /\ f + 424 <= alloc_ceiling /\
        (c + 880 <= f \/ f + 424 <= c) /\
        h4 h (c + 12) 0 /\ h8 h (c + 16) FFGB_DECODER /\ h4 h (c + 112) w /\ h4 h (c + 116) ht /\
        h4 h (c + 120) w /\ h4 h (c + 124) ht /\ h4 h (c + 136) FMT /\ h8 h (c + 408) FGB2 /\ h8 h (c + 536) 0 /\
        h4 h (c + 720) 0 /\ 1 <= w < 2 ^ 31 /\ 1 <= ht /\
        (exists maxp, h8 h (c + 792) maxp /\ size2_ok (ffalign8 w) ht maxp) /\
        (exists avci lpp, OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbEnomem2.fp_ctx h (c, f, avci, lpp)) /\
        (exists cid alloc maxa, h4 h (c + 24) cid /\ 0 <= cid < 2 ^ 32 /\ h1 h (FFGB_DECODER + 24) 2 /\
           h8 h AP alloc /\ h8 h MAX_ALLOC_PIXELS_G maxa /\ 0 <= alloc < 2 ^ 64 /\ 0 <= maxa < 2 ^ 64 /\
           maxa < (alloc + GbFmt.pixelsf pf w ht) mod 2 ^ 64) /\
        (forall i, 0 <= i < 8 -> ~ owned B (h_L h) (h_A h) (AP + i)) /\
        ALpre h c /\ LOGpre h c /\ (frame_dflt_x h f /\ (exists fl, 0 <= fl < 2 ^ 31 /\ h4 h (f + 276) fl)) /\ st_init_done (h_A h) = true /\
        (exists p n, In (p, n) (user_blocks (h_A h)) /\ ptr_addr (h_L h) p <= f /\ f + 424 <= ptr_addr (h_L h) p + n) /\
        (exists p n, In (p, n) (user_blocks (h_A h)) /\ ptr_addr (h_L h) p <= c + 140 /\ c + 144 <= ptr_addr (h_L h) p + n).
(* [FgbFail5_411.GBpre_em3_411] (its stack parameter does not occur in the precondition) *)
Definition GBpre_em3P (LOGpre ALpre : hstate -> Z -> Prop) (h : hstate) (cf : Z * Z) : Prop :=
  let '(c, f) := cf in
  0 <= c /\ c + 880 <= alloc_ceiling /\
  forall w ht, 0 <= w < 2 ^ 32 -> 0 <= ht < 2 ^ 32 -> h4 h (c + 112) w -> h4 h (c + 116) ht -> em_preP LOGpre ALpre h (c, f, w, ht).
(* [FfgbJoin411e.GBpre_j411e]: EINVAL \/ ENOMEM \/ success, at the record's descriptor and align entries *)
Definition GBpre_jP (CSpre LOGpre FUpre : hstate -> Z -> Prop) (GBstk : Z) (h : hstate) (cf : Z * Z) : Prop :=
  OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbFail5.GBpre_ev3 CSpre LOGpre FUpre GBstk h cf \/
  GBpre_em3P LOGpre (AL_PREP PIXDESC AL_JT) h cf \/ GBpre_okP h cf.
End c.
End NativeWorldImage.
