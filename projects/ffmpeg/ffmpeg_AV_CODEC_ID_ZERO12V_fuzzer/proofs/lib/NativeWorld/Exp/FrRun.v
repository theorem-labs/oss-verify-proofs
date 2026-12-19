(* av_free tail-calls free with auipc and jalr. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d YAddr.
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From LinuxProcessSemantics.Common Require Import PropExec SeqExec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK1a YK11 YO0i.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage YH00 YH02 ZImage.

Definition AVF : Z := CA_av_free.
(* The assembler rounds the high immediate up when the signed 12-bit low
   immediate is negative. Both instruction words are checked against the ELF below. *)
Local Definition avf_delta : Z := AX_free - AVF.
Local Definition avf_hi : Z := (avf_delta + 2048) / 4096.
Local Definition avf_lo : Z := avf_delta - avf_hi * 4096.
Definition AVF_W0 : bv 32 := Z_to_bv 32 (avf_hi * 4096 + 0x317).
Definition AVF_W1 : bv 32 := Z_to_bv 32 ((avf_lo mod 4096) * 2^20 + 0x30067).
Definition AVF_I20 : bv 20 := Z_to_bv 20 avf_hi.
Definition AVF_I12 : bv 12 := Z_to_bv 12 avf_lo.
Definition AVF_T1 : word := Z_to_bv 64 (AVF + Z.shiftl (bv_signed AVF_I20) 12).
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Section b. Context {fx : PropExec.FPState}.
Lemma fetch_avf0 : fetch_word zsegs (Z_to_bv 64 AVF) = Some AVF_W0.
Proof. rewrite <- (Z_to_bv_bv_unsigned 32 AVF_W0). apply (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.src0tbl_ok native_image_ctx). vm_compute. reflexivity. Qed.
Lemma fetch_avf1 : fetch_word zsegs (Z_to_bv 64 (AVF + 4)) = Some AVF_W1.
Proof. rewrite <- (Z_to_bv_bv_unsigned 32 AVF_W1). apply (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.src0tbl_ok native_image_ctx). vm_compute. reflexivity. Qed.
End b.
Lemma avf_e0 : is_ecall AVF_W0 = false. Proof. vm_compute. reflexivity. Qed.
Lemma avf_d0 : decode_any AVF_W0 = Some (Auipc 6 AVF_I20, 4%Z). Proof. unfold AVF_W0, AVF_I20. vm_refl_bv. Qed.
Lemma avf_v0 : v_auipc (Z_to_bv 64 AVF) (Z.shiftl (bv_signed AVF_I20) 12) = AVF_T1. Proof. apply bv_eq. vm_compute. reflexivity. Qed.
Lemma avf_v4 : v_addi (Z_to_bv 64 AVF) 4 = Z_to_bv 64 (AVF + 4). Proof. apply bv_eq. vm_compute. reflexivity. Qed.
Lemma avf_e1 : is_ecall AVF_W1 = false. Proof. vm_compute. reflexivity. Qed.
Lemma avf_d1 : decode_any AVF_W1 = Some (Jalr 0 6 AVF_I12, 4%Z). Proof. unfold AVF_W1, AVF_I12. vm_refl_bv. Qed.
Lemma avf_v1 : v_jalr AVF_T1 (bv_signed AVF_I12) = Z_to_bv 64 (ms_free B). Proof. apply bv_eq. vm_compute. reflexivity. Qed.
End NativeWorldImage.
