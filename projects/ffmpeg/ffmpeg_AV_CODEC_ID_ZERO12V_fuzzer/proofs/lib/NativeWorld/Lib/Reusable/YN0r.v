(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YN0r.v, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/Reusable/YN0r.v for ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer/proofs/lib/Reusable/YN0r.v for ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer, with its module paths changed. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0t.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation bytes_are := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.bytes_are native_image_ctx) (only parsing).
Local Notation src0_msyms := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Local Notation src0segs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.src0segs native_image_ctx) (only parsing).






From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require YZ00.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0s YK0i YK15 YM06 YM02 YP09.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YH03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YO0i YO0f.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN03 YN25.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YN07 YN0t.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YM05.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.
Notation B1 := src0_msyms.
Section b. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Definition kept_regs : list nat := [3; 4; 20; 21; 22; 23; 24; 25; 26; 27]%nat.
Record ntmid (Xz : list sptr) (fuel : nat) (L : layout) (A0 s : astate) (g : sptr)
(regs0 regs1 : bvmap 5 word) (mem0 mem1 : word -> option byte) (md : Model) (gv : Z) : Prop := {
nm_syms : syms_ok B1;
nm_layout : layout_ok L s;
nm_ctx : ly_ctx L = CTX;
nm_sec : 0 <= ly_sec L < 2 ^ 64;
nm_rep : memrepX B1 Xz L s mem1;
nm_statics : statics_ok B1 mem1;
nm_ledger : ledger_ok B1 L s md;
nm_md : m_halted md = None /\ m_vm_lazy md = [] /\ m_vm_materialized md = [];
nm_a0 : getr regs1 (nat_to_reg 10) = Z_to_bv 64 (ptr_addr L g);
nm_s1 : getr regs1 (nat_to_reg 9) = Z_to_bv 64 GUARD;
nm_s2 : getr regs1 (nat_to_reg 18) = Z_to_bv 64 CTX;
nm_sp : getr regs1 (nat_to_reg 2) = Z_to_bv 64 (spZ regs0 - 96);
nm_keep : forall r, In r kept_regs -> getr regs1 (nat_to_reg r) = getr regs0 (nat_to_reg r);
nm_frame :
bytes_are mem1 (spZ regs0 - 48) 8 gv /\
bytes_are mem1 (spZ regs0 - 40) 8 (bv_unsigned (getr regs0 (nat_to_reg 19))) /\
bytes_are mem1 (spZ regs0 - 32) 8 (bv_unsigned (getr regs0 (nat_to_reg 18))) /\
bytes_are mem1 (spZ regs0 - 24) 8 (bv_unsigned (getr regs0 (nat_to_reg 9))) /\
bytes_are mem1 (spZ regs0 - 16) 8 (bv_unsigned (getr regs0 (nat_to_reg 8))) /\
bytes_are mem1 (spZ regs0 - 8) 8 (bv_unsigned (getr regs0 (nat_to_reg 1)));
nm_guard : word_mem src0segs mem1 GUARD gv;
nm_ret : Hoare.ret_ok (getr regs0 (nat_to_reg 1));
nm_tp : getr regs0 (nat_to_reg 4) = Z_to_bv 64 (ms_tp B1);
nm_spf : spZ regs0 mod 16 = 0 /\ alloc_ceiling + NT_FRAME * Z.of_nat (S fuel) <= spZ regs0 /\ spZ regs0 < 2 ^ 63;
nm_stkw : forall a, spZ regs0 - NT_FRAME * Z.of_nat (S fuel) <= a < spZ regs0 -> writable_at src0segs mem1 a;
nm_unch : forall a, 0 <= a < 2 ^ 64 -> ~ alloc_owned L A0 a -> ~ (spZ regs0 - NT_FRAME * Z.of_nat (S fuel) <= a < spZ regs0) ->
mem1 (Z_to_bv 64 a) = mem0 (Z_to_bv 64 a)
}.
End b.

End NativeWorldImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require YZ00.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0s YK0i YK15 YM06 YM02 YP09.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YH03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YO0i YO0f.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN03 YN25.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YN07 YN0t.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YM05.
Import ListNotations.
Local Open Scope Z_scope.
Notation B1 := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms.
