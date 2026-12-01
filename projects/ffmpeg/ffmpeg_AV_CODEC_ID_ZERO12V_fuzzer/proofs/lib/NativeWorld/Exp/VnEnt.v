From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPEnt.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafDefs.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Trevor Hansen, 2026-11: written for ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.  VNULL's harness entries
   (DrvPEnt.p_entryG) with relro restricted to the bytes the net contract gives: V_RELRO is the part of the
   contract's read-globals list HX_hr (YAddr; ms_hr src0_msyms) that lies in relro [0x1d5000, 0x1f9000): all of relro
   except the 8 bytes at 0x1f8468, two intervals.  DrvPEnt's P_IMG_RELRO claims all 139,264 bytes of relro, which
   lib_pre_x does not give (rodata_ok covers the read-only segments and HX_hr only).  V_RELRO_eq checks that the
   literal is that filter. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YP09 YP0m YP0l YP0e.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YAddr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YH03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import LeafDefs DrvPEnt.
Import ListNotations.
Open Scope Z_scope.
Definition V_RELRO : list (Z * Z) := [(AX_page_relro, AX_got___stack_chk_guard); ((AX_got___stack_chk_guard + 8), AX_page_data)].
Lemma V_RELRO_eq : V_RELRO = List.filter (fun q => snd q <=? AX_page_data) src0_hr.
Proof. vm_compute. reflexivity. Qed.
Definition v_first : sstate := p_entryG V_RELRO 1 1024 (SLit 0) (SOff 43 0).
Definition v_later : sstate := p_entryG V_RELRO 1 1024 (SLit L_C) (SLit 0).
Definition v_first0 : sstate := p_entryG V_RELRO 0 0 (SLit 0) (SOff 43 0).
Definition v_later0 : sstate := p_entryG V_RELRO 0 0 (SLit L_C) (SLit 0).

End NativeWorldImage.
