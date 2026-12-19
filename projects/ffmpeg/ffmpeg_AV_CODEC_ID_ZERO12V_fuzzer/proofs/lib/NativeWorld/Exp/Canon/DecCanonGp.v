(* DecCanonGp: RULE DATA (no proofs).
   Content: the GUARDED canonical table DEC_CANON_Gp p: DEC_CANON with the three allocating arms guarded
   (dims check repeated in the site check; post conditions ctx <u ctx+w, ctx <u ctx+h).  The table a new decoder's native walks
   use (zero-dimension classes need the guard).  Its soundness theorem is CanonGp.canon_sound_Gp.
   Template of the canonical decode-rule set (ProofKit, FFmpeg/Composition/Canon), rendered into a decoder root by
   stage_canon.py as theories/Harness/NativeExecution/Canon/DecCanonGp.v (logical NativeWorld.Exp.Canon.DecCanonGp); the only
   substitutions are ZERO12V_fuzzer (binary tag) and ZERO12V (codec library tag).  The decoder-local inputs it imports
   (NativeWorld.Exp.Canon.Params: FMT, CODEC, WAK, STEP, CS, VS, PIXDESC, AL_JT, pf) are written per decoder.
   Generated from runs/canon-template3/src/gen/DecCanonGp.v by runs/canon-template3/scripts/mk_templates.py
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

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.

(* =====================================================================================================================
   THE GUARDED TABLE G' (runs/canon-adapters2 design; table-level soundness: CanonGp.canon_sound_Gp).
   The three allocating arms (E-held, OK-frame x2) additionally
     (1) repeat the record's dimension check  dimg_chk p  inside their own site check (the same computation that
         wchk2 cdec_chk already makes at the same call state, so every state passing an arm of DEC_CANON passes the
         corresponding arm here), and
     (2) add two post conditions  ctx <u ctx + w  and  ctx <u ctx + h  (w, h: the 4-byte width / height cells at
         avctx+112 / +116) to the new facts.
   Purpose: at a zero dimension the guard conditions are false, so a native walk can refute the continuation of a
   buffer arm and the zero-dimension classes become walkable; in the unguarded DEC_CANON those continuations cannot
   be refuted.  (1) is what makes (2) provable: the guard reads the 4-byte cell as a 64-bit term whose upper bits
   are unconstrained unless the dims check bounds it below 2^31 (GuardP.guard_okP uses DIMS for that).
   The clean / E-buffer arms are unchanged and unguarded.
   ===================================================================================================================== *)
Section CanonGp.
Variable p : canon_p.
Definition guard_conds (ss : sstate) : list acond :=
  match sr_get (ss_regs ss) 10 with
  | SOff bc oc =>
    match cval_at (ss_mem ss) (Some bc) (oc + 112) 4, cval_at (ss_mem ss) (Some bc) (oc + 116) 4 with
    | Some w, Some h => [mkAC BC_LTU (SOff bc oc) (SAlu ALU_ADD (SOff bc oc) w);
                         mkAC BC_LTU (SOff bc oc) (SAlu ALU_ADD (SOff bc oc) h)]
    | _, _ => [] end
  | _ => [] end.
Definition guardAp (N : asite) : asite :=
  AS (ZS (fun ss gs k => dimg_chk p ss && zs_chk (a_z N) ss gs k) (zs_mem (a_z N)) (zs_res (a_z N)))
     (a_new N) (a_fin N)
     (fun ss k => let F := a_facts N ss k in mkFacts (f_atoms F) (guard_conds ss ++ f_conds F) (f_alias F))
     (a_step N) (a_req N).
Definition DEC_CANON_Gp : list srule2 :=
  map (wchk2 (cdec_chk p))
      [CR_clean p; CR_buf p (-22); CR_buf p (-12);
       arule (cp_stk p) (cp_pc p) (guardAp (NC_hugeK p));
       arule (cp_stk p) (cp_pc p) (guardAp (NC_tokK p false));
       arule (cp_stk p) (cp_pc p) (guardAp (NC_tokK p true))].
End CanonGp.
End NativeWorldImage.
