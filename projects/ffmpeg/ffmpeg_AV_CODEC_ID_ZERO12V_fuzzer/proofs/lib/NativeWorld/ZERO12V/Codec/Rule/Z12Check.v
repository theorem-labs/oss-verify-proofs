(* SCRATCH (runs/zero12v-pipe1, job zero12v-pipe1 / B155; PLAYBOOK rule 9: counts only once Dune-built).
   Rule DATA only (PLAYBOOK rule 8: no proofs, no contract statements): ZERO12V's canonical record, its decoder
   check for the widened guarded canonical table (NEW_DECODER.md section 3a) and the full harness rule list.
   Model: AURA2's Entry2/A2Tab0.v, A2Check.v, A2TabX.v.  The check is IF2's candidate
   (runs/body-to-rule-table-if2/InstZero12v.v x_candidate): the complete canonical call check at this record, which
   carries the context / frame / packet / payload block facts, plus one image-chunk check for the 8 read-only bytes
   the decoder loads at its CLD site (rod_z).  Its soundness is Codec/Rule/Z12Inst.v (xchk_z_sound). *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YP0m YP0e YP09 YP0l YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Sites Require Import Zero12vBody.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import Params.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvDefs Drv6Defs DrvJCDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonGp OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonX.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.
Import ListNotations. Open Scope Z_scope.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
(* zero12v_decode_frame's frame 176 + GB_STK 8624 (= ZSpec.STK_Z; equality proved in Z12Inst.v) *)
Definition STK_Z12 : Z := 8800.
Definition p_z12 : OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.canon_p :=
  OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.CanonP CA_decode_frame STK_Z12 FMT CODEC 0 3 [(PIXDESC, 112); (AL_JT, 4)] PIXDESC
    OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.dimg_ok.
(* the decoder check: canonical call check + the 8 image bytes at the CLD constant *)
Definition x_z : OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonX.xchk := fun ss gs k =>
  OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.cdec_chk p_z12 ss gs k &&
  OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.img_chk (ss_mem ss) CA_z12_kconst 8.
(* the guarded widened canonical decode rule with ZERO12V's check *)
Definition DEC_Z12X : list srule2 := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonX.DEC_CANONX_Gp p_z12 (Some x_z).
(* the full harness rule list: decode rule + the library tail rsu / mvref / crop *)
Definition RULES_Z12X : list (list srule2) :=
  DEC_Z12X :: tl (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.RULES_CANON_Gp p_z12).
(* the entry walk's narrow table (AURA2 RULES_A2E0 analogue): the entry walk stops at the harness loop head *)
Definition RULES_Z12E0 : list (list srule2) := [OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonGp.DEC_CANON_Gp p_z12].
End NativeWorldImage.
