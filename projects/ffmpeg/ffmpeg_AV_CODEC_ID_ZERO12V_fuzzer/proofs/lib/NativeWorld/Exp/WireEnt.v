From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSyms.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YAddr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvGen.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0g.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
(* The harness entry as lib_pre_x can state it, for the driver (Drv2): a frame of LIB_STACK (16 KiB) below sp (atom
   0), sp >= CEIL_MIN + LIB_STACK, and the globals the harness writes not at their image values:
   atoms 40 = default_cpu_flags (0x1f9ab8, 4 bytes), 41 = cpu_flags (0x1f9abc, 4 bytes); c (0x20a2b0, 8 bytes) and
   av_log_level (0x1f9ad8, 4 bytes) given as parameters; 0x20a2b8..0x20a2c8 and codec_list[0] (0x20af10..18),
   written before any read, writable with no chunk.  The rest of the image is as in DrvGen.d_entry.
   wire_leaf is the leaf check lib_post_x needs from the symbolic state: the return pc, a0 = 0, no reservation, and
   every callee-saved register as at the entry. *)
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YP0m YP0l YP09 YP06 YP03 YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL01.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL0g.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import PmPre DrvDefs DrvGen Drv2Defs.
Import ListNotations.
Open Scope Z_scope.

Definition W_PD : Z := AX_page_data.
Definition W_PE : Z := AX_page_end.
Definition W_C : Z := CS_codec.   (* &ff_zero12v_decoder, the value the first call stores in c *)
Definition w_img (lo hi : Z) : chunk := mkChunk lo (CImg (hi - lo)).
Definition w_data (c lvl : sv) : YP09.region :=
  YP09.mkRegion None W_PD W_PE W_PD W_PE
    [w_img W_PD AX_reset_cpu_flags_default_cpu_flags; mkChunk AX_reset_cpu_flags_default_cpu_flags (CVal 4 (SOff 40 0)); mkChunk AX_cpu_flags (CVal 4 (SOff 41 0));
     w_img (AX_cpu_flags + 4) AX_av_log_level; mkChunk AX_av_log_level (CVal 4 lvl); w_img AX_av_log_level_end AX_c;
     mkChunk AX_c (CVal 8 c); w_img AX_av_cpu_count_printed AX_codec_list; w_img AX_codec_list_8 W_PE].
Definition w_stack : YP09.region := YP09.mkRegion (Some 0%nat) (-LIB_STACK) 0 (-LIB_STACK) 0 [].
Definition w_facts0 : facts :=
  mkFacts [(0%nat, mkAF (CEIL_MIN + LIB_STACK) (2 ^ 47 - 1) 4); (11%nat, mkAF 0 1024 0); (10%nat, mkAF 65536 (2 ^ 47) 0)] [] [].
Definition w_entry_raw (c lvl : sv) : sstate :=
  mkSST HENTRY d_regs0 d_fregs0 (w_stack :: firstn 3 zimg ++ [w_data c lvl]) None w_facts0.
Definition w_entry (c lvl : sv) : sstate := with_mem (w_entry_raw c lvl) (map snd (drv_relayout B (ss_mem (w_entry_raw c lvl)))).
(* the first call (c = NULL) and every later one (c = &ff_zero12v_decoder, av_log_level = AV_LOG_PANIC) *)
Definition w_first : sstate := w_entry (SLit 0) (SOff 43 0).
Definition w_later : sstate := w_entry (SLit W_C) (SLit 0).

Definition W_SAVED : list Z := [2; 3; 4; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27].
Definition wire_leaf (k : nat) (gb : list (nat * Z)) (ss : sstate) : bool :=
  (ss_pc ss =? RET_PC) && sv_eqb (sr_get (ss_regs ss) 10) (SLit 0) &&
  match ss_resv ss with None => true | Some _ => false end &&
  forallb (fun r => sv_eqb (sr_get (ss_regs ss) (Z_to_bv 5 r)) (nth (Z.to_nat r) d_regs0 (SLit 0))) W_SAVED.

End NativeWorldImage.
