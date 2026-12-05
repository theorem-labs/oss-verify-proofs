(* SPDX-License-Identifier: MIT *)
(* av_log(avctx, AV_LOG_ERROR, fmt, ...) with av_log_level = 0, as engine states and one run (2026-11-17).  Computation
   only; the contract and its proof are in Codec/Log/AvLog.v.
   Code walked (FFmpeg 5ab56a36302c, libavutil/log.c; this binary):
     av_log (0x833e0, av_vlog inlined): the 64-byte va_list frame; avc = the class pointer stored at avctx; since
       avc->version (+24) >= 50.15.2 and avc->log_level_offset_offset (+28) = 8 and level = 16 >= AV_LOG_FATAL,
       level += the int at avctx + 8 (log_level_offset, 0); then the indirect call of av_log_callback (0x1f9ac8);
     av_log_default_callback (0x82eb0): frame 2032 + 4096 + 128 bytes (one stack probe store), level &= 0xff,
       "if (level > av_log_level) return" taken because av_log_level (0x1f9ad8) is 0; epilogue; back in av_log, ret.
   al_inv: registers x_i = atom i except a1 = the literal 16; regions: the 6320 stack bytes below sp, avctx's class
   pointer and log_level_offset, the class's version and offset fields, the two globals.  Run to av_log's ret. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP02 YP0l YP0k YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import FStep YAddr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBWin ExtBLoop ExtBFrame EngBase LibEntry FnBaseH.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YI5c.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require YO0d YN03.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.RunSegmentsPrototype.NativeSuffix.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require YO0f.
From LinuxProcessSemantics.LinuxProcessSem Require Import State Run.
Import ListNotations.
Open Scope Z_scope.
Local Notation ztbl := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl (only parsing).

Definition AL_STK : Z := 6320.
Definition AL_RET : Z := CA_export_av_log_p80.
Definition AL_CLS : Z := CA_export_av_codec_context_class.
Definition AL_VER : Z := 4001636.
Definition AL_CBP : Z := CA_export_av_log_callback.
Definition AL_CB : Z := CA_export_av_log_default_callback.
Definition AL_LVL : Z := CA_export_av_log_level.

Definition al_regs : list sv := map (fun r => if Nat.eqb r 0 then SLit 0 else if Nat.eqb r 11 then SLit 16 else SOff r 0) (seq 0 32).
Definition al_stack : region := mkRegion (Some 2%nat) (-6320) 0 (-6320) 0 [].
Definition al_ctx : region := mkRegion (Some 10%nat) 0 12 0 0 [mkChunk 0 (CVal 8 (SLit AL_CLS)); mkChunk 8 (CVal 4 (SLit 0))].
Definition al_cls : region :=
  mkRegion None (AL_CLS + 24) (AL_CLS + 32) 0 0 [mkChunk (AL_CLS + 24) (CVal 4 (SLit AL_VER)); mkChunk (AL_CLS + 28) (CVal 4 (SLit 8))].
Definition al_glb : region :=
  mkRegion None AL_CBP (AL_LVL + 4) 0 0 [mkChunk AL_CBP (CVal 8 (SLit AL_CB)); mkChunk AL_LVL (CVal 4 (SLit 0))].
Definition al_mem : list region := [al_stack; al_ctx; al_cls; al_glb].
Definition al_inv : bx := BX (SX (mkSST AV_LOG al_regs frs al_mem None (mkFacts [(10%nat, mkAF 4096 (2 ^ 47) 0)] [] [])) (XS [] [])) [] [] [] 210.

(* Compute the leaf once. The equality below checks it for every segment list. *)
Definition alLeaves : list bx :=
  Eval vm_compute in match exploreB [] ztbl 400 [AL_RET] 4 al_inv with Some l => l | None => [] end.
Definition Lal : bx := nth 0 (alLeaves) al_inv.
Section eqs. Context {fx : FPState}. Variable segs : list Segment.
Lemma alE_eq : exploreB segs ztbl 400 [AL_RET] 4 al_inv = Some [Lal]. Proof. vm_compute. reflexivity. Qed.
End eqs.
Lemma al_sk_lt : sk_lt 210 (skB al_inv) (xbB al_inv) = true. Proof. vm_compute. reflexivity. Qed.
Definition al_keep : list nat := [1; 2; 3; 4; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%nat.
Lemma Lal_shape :
  ss_pc (bss Lal) = AL_RET /\ ss_resv (bss Lal) = None /\ ss_fregs (bss Lal) = frs /\
  forallb (fun n => sv_eqb (nth n (ss_regs (bss Lal)) (SLit 0)) (SOff n 0)) al_keep = true /\
  (exists cs, nth_error (ss_mem (bss Lal)) 0 = Some (mkRegion (Some 2%nat) (-6320) 0 (-6320) 0 cs)).
Proof. vm_compute. repeat split. eexists. reflexivity. Qed.

(* ---------- the image constants the path reads ---------- *)
Section rom.
Context `{native_image_ctx : OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.NativeRunImage.NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Lemma rom_of_loader : forall a b, seg_rom OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.loader_segments a = Some b -> seg_rom zsegs a = Some b.
Proof. intros a b H. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs, run_segments. apply OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.RunSegmentsPrototype.NativeSuffix.seg_rom_append_success. exact H. Qed.
(* the class's version and log_level_offset_offset fields *)
Lemma rom_ver : forall k, (k < 4)%nat -> seg_rom zsegs (Z_to_bv 64 (AL_CLS + 24 + Z.of_nat k)) = Some (Z_to_bv 8 (YO0f.le_byte AL_VER 4 k)).
Proof. intros k Hk. apply rom_of_loader. do 4 (destruct k as [|k]; [vm_compute; reflexivity|]). lia. Qed.
Lemma rom_off : forall k, (k < 4)%nat -> seg_rom zsegs (Z_to_bv 64 (AL_CLS + 28 + Z.of_nat k)) = Some (Z_to_bv 8 (YO0f.le_byte 8 4 k)).
Proof. intros k Hk. apply rom_of_loader. do 4 (destruct k as [|k]; [vm_compute; reflexivity|]). lia. Qed.
(* av_log_callback's initial value *)
Lemma rom_cb : forall k, (k < 8)%nat -> seg_rom zsegs (Z_to_bv 64 (AL_CBP + Z.of_nat k)) = Some (Z_to_bv 8 (YO0f.le_byte AL_CB 8 k)).
Proof. intros k Hk. apply rom_of_loader. do 8 (destruct k as [|k]; [vm_compute; reflexivity|]). lia. Qed.
(* the class and the two globals are image data *)
Lemma al_img : forall a, AL_CLS <= a < AL_LVL + 4 -> YO0d.in_img (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) a.
Proof.
intros a Ha. destruct (Z_lt_ge_dec a AX_page_data) as [Lo|Hi].
- apply (YN03.covered_sound (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) AL_CLS (AX_page_data - AL_CLS)); [vm_compute; reflexivity | unfold AL_CLS in *; lia].
- apply OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YI5c.src0_sink_in_img. unfold AL_LVL in *. lia.
Qed.
End rom.
