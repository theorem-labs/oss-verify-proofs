(* SCRATCH, runtime receipt pending. Stack byte presence follows from the ABI call precondition. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02 OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08 OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec Require Import ZERO12VCodecFacts.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang LibBase.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Fpu.
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0i YP09 YP02 YO0f YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YI04 YO0d FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import LibEntry FnBaseH EngBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZBr ZEng ZLoop.
Open Scope Z_scope.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Section s. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Lemma entry_stack_present : forall stk L A regs mem md,
 call_pre_k B (aa_MR API) stk L A regs mem md -> 176 <= stk ->
 forall i, 40 <= i < 72 -> mem (Z_to_bv 64 (spZ regs - 176 + i)) <> None.
Proof.
intros stk L A regs mem md Hcp Hstk i Hi.
destruct Hcp as (_ & _ & _ & _ & _ & Hceil & Hsp63 & Hwr & _).
pose proof alloc_ceiling_val as AC.
assert (HP : exists b, mem (Z_to_bv 64 (spZ regs - 176 + i)) = Some b).
{ apply (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.writable_off_img_present mem (spZ regs - 176 + i)).
- clear - Hceil Hstk Hsp63 Hi AC. lia.
- intros Himg. apply OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0d.in_img1_img in Himg.
  pose proof (codec_IMG_LOW (spZ regs - 176 + i) Himg) as HL.
  clear - Hceil Hstk Hi HL. lia.
- apply Hwr. clear - Hstk Hi. lia.
}
destruct HP as [b Hb]. rewrite Hb. discriminate.
Qed.
Lemma entry_stk_pres {fx : FPState} : forall stk L A regs mem md E ms0 ms,
 call_pre_k B (aa_MR API) stk L A regs mem md -> 176 <= stk ->
 ms_mem ms0 = mem -> msteps zsegs ms0 ms -> u E (rA 2) = spZ regs - 176 -> stk_pres E ms.
Proof.
intros stk L A regs mem md E ms0 ms Hcp Hstk Hmem Hrun Hsp i Hi.
rewrite Hsp. apply (YI04.msteps_mem_grows zsegs ms0 ms Hrun).
rewrite Hmem. exact (entry_stack_present stk L A regs mem md Hcp Hstk i Hi).
Qed.
End s.
End NativeWorldImage.
