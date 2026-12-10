(* DecCanonX: RULE DATA (no proofs).
   Content: the WIDENED tables: the decoder check type xchk, DEC_CANONX p X (DEC_CANON with an optional decoder-chosen
   executable check conjoined to every arm) and DEC_CANONX_Gp p X (the same over the guarded table).  X = None is the narrow
   table by conversion.  Soundness: CanonWX.canon_soundX / canon_soundX_Gp.  The check itself is decoder-local data.
   Template of the canonical decode-rule set (ProofKit, FFmpeg/Composition/Canon), rendered into a decoder root by
   stage_canon.py as theories/Harness/NativeExecution/Canon/DecCanonX.v (logical NativeWorld.Exp.Canon.DecCanonX); the only
   substitutions are ZERO12V_fuzzer (binary tag) and ZERO12V (codec library tag).  The decoder-local inputs it imports
   (NativeWorld.Exp.Canon.Params: FMT, CODEC, WAK, STEP, CS, VS, PIXDESC, AL_JT, pf) are written per decoder.
   Generated from runs/canon-template3/src/gen/DecCanonX.v by runs/canon-template3/scripts/mk_templates.py
   (history: runs/canon-adapters{,2,3}, runs/canon-template{,2,3}, runs/canon-widen).
   Checked: Dune build at format 7 (CLJR) in a private root copy; scratch compiles at formats 75 and 0 against the
   R210 image with CLJR's get_buffer chain renamed onto it.  No Admitted / Axiom; assumptions of the end theorems:
   Rocq primitives, Classical_Prop.classic, FunctionalExtensionality.functional_extensionality_dep. *)
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YP0m YP0e YP09 YP0l YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import LinFM.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvDefs Drv6Defs DrvJCDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link Require Import SiteZero SiteAlloc PatFacts LinkLib.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import ZERO12VRulesBase ZERO12VRules AvLogEnt.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.FfgbRo OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvLogImg OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvPreAll OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.RsRun OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.BaRun2.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.Gb2Spec OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbProps OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FfgbSpec.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.GbFuzz2.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import DecCanon.

From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import DecCanonGp.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.

(* =====================================================================================================================
   THE WIDENED TABLES (runs/canon-widen design, rebased in runs/canon-template3; soundness: CanonWX.canon_soundX and
   CanonWX.canon_soundX_Gp).  A decoder may add ONE executable check  x : xchk  over the walker's call state; it is
   conjoined (outermost, after the record's cdec_chk and, in the guarded table, after the guard's dims check) to EVERY
   arm.  With X = None each table IS the narrow one by conversion:
     DEC_CANONX    p None = DecCanon.DEC_CANON p          DEC_CANONX_Gp p None = DecCanonGp.DEC_CANON_Gp p.
   The check is decoder-local executable data (PLAYBOOK rule 8: it belongs in the decoder's own data module, beside
   its walk table); its soundness (XCHK: a passing check yields the decoder invariant Dinv of the call heap, footprint
   Dfp below the allocator ceiling and off errno) is a decoder obligation proved in the decoder's instance file.
   The check reads the CALL state only; the guard's facts (ctx <u ctx+w, ctx <u ctx+h) are post-state facts, so
   neither check sees anything the other produces: the order of the conjuncts is irrelevant to soundness.
   ===================================================================================================================== *)
Definition xchk : Type := sstate -> list (nat * sv) -> nat -> bool.
Definition DEC_CANONX (p : canon_p) (X : option xchk) : list srule2 :=
  match X with None => DEC_CANON p | Some x => map (wchk2 x) (DEC_CANON p) end.
Definition DEC_CANONX_Gp (p : canon_p) (X : option xchk) : list srule2 :=
  match X with None => DEC_CANON_Gp p | Some x => map (wchk2 x) (DEC_CANON_Gp p) end.
End NativeWorldImage.
