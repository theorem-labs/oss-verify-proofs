(* SPDX-License-Identifier: MIT *)
(* av_log(&imgutils, AV_LOG_ERROR, fmt, ...) with av_log_level = 0: the run of AvLogEnt with the context's class
   imgutils_class (libavutil/imgutils.c) instead of the codec-context class.  av_image_check_size2 keeps its ImgUtils
   context { class, log_offset, log_ctx } on its own stack, so the context atom ranges up to 2^63 - 16 (not 2^47).
   imgutils_class's version (+24) and log_level_offset_offset (+28 = offsetof(ImgUtils, log_offset) = 8) have the
   same values as the codec-context class's, so the walked path is AvLogEnt's.  Computation only; the contract and
   its proof are in Codec/Log/AvLogStk.v. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Sites Require Import Zero12vHarness.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP02 YP0l YP0k YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBWin ExtBLoop ExtBFrame EngBase LibEntry FnBaseH.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import AvLogEnt.
Import ListNotations.
Open Scope Z_scope.
Local Notation ztbl := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl (only parsing).

Definition IMG_CLS : Z := CA_export_imgutils_class.     (* imgutils_class *)

Definition ai_ctx : region := mkRegion (Some 10%nat) 0 12 0 0 [mkChunk 0 (CVal 8 (SLit IMG_CLS)); mkChunk 8 (CVal 4 (SLit 0))].
Definition ai_cls : region :=
  mkRegion None (IMG_CLS + 24) (IMG_CLS + 32) 0 0 [mkChunk (IMG_CLS + 24) (CVal 4 (SLit AL_VER)); mkChunk (IMG_CLS + 28) (CVal 4 (SLit 8))].
Definition ai_mem : list region := [al_stack; ai_ctx; ai_cls; al_glb].
Definition ai_inv : bx := BX (SX (mkSST AV_LOG al_regs frs ai_mem None (mkFacts [(10%nat, mkAF 4096 (2 ^ 63 - 16) 0)] [] [])) (XS [] [])) [] [] [] 210.

(* Compute the leaf once. The equality below checks it for every segment list. *)
Definition aiLeaves : list bx :=
  Eval vm_compute in match exploreB [] ztbl 400 [AL_RET] 4 ai_inv with Some l => l | None => [] end.
Definition Lai : bx := nth 0 (aiLeaves) ai_inv.
Section eqs. Context {fx : FPState}. Variable segs : list Segment.
Lemma aiE_eq : exploreB segs ztbl 400 [AL_RET] 4 ai_inv = Some [Lai]. Proof. vm_compute. reflexivity. Qed.
End eqs.
Lemma ai_sk_lt : sk_lt 210 (skB ai_inv) (xbB ai_inv) = true. Proof. vm_compute. reflexivity. Qed.
Lemma Lai_shape :
  ss_pc (bss Lai) = AL_RET /\ ss_resv (bss Lai) = None /\ ss_fregs (bss Lai) = frs /\
  forallb (fun n => sv_eqb (nth n (ss_regs (bss Lai)) (SLit 0)) (SOff n 0)) al_keep = true /\
  (exists cs, nth_error (ss_mem (bss Lai)) 0 = Some (mkRegion (Some 2%nat) (-6320) 0 (-6320) 0 cs)).
Proof. vm_compute. repeat split. eexists. reflexivity. Qed.

(* ---------- imgutils_class's two fields are image data ---------- *)
Section rom.
Context `{native_image_ctx : OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.NativeRunImage.NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Lemma rom_ver_img : forall k, (k < 4)%nat -> seg_rom zsegs (Z_to_bv 64 (IMG_CLS + 24 + Z.of_nat k)) = Some (Z_to_bv 8 (YO0f.le_byte AL_VER 4 k)).
Proof. intros k Hk. apply rom_of_loader. do 4 (destruct k as [|k]; [vm_compute; reflexivity|]). lia. Qed.
Lemma rom_off_img : forall k, (k < 4)%nat -> seg_rom zsegs (Z_to_bv 64 (IMG_CLS + 28 + Z.of_nat k)) = Some (Z_to_bv 8 (YO0f.le_byte 8 4 k)).
Proof. intros k Hk. apply rom_of_loader. do 4 (destruct k as [|k]; [vm_compute; reflexivity|]). lia. Qed.
End rom.
