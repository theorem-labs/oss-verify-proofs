(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YH02.v, with its module paths and addresses changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/Reusable/YH02.v for ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer, with its module paths changed, and its addresses and numbers named by Reusable/YAddr.v, which holds this fuzz target's plain binary's values; musl's vmlock, which this binary's __vm_wait reads and zlib's binary does not link, added to the static memory the proofs track, and the proofs extended to it. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer/proofs/lib/Reusable/YH02.v for ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer, with its module paths changed, and a `Proof using` line added to its proofs (Rocq's own suggestions), so that .vos builds skip them. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require YZ00.
From Stdlib Require Import ZArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YP09.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YH03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YO0i YO0f.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YAddr.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.RunSegmentsPrototype Require NativeSuffix.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.StartupScratch Require NativeRunSegments.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Export YH00.
Module LegacySymbols := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YH02.
Section NativeWorld.
Context `{RI : NativeRunImage}.
Section a. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Definition src0_tp : Z := (AX_builtin_tls_c8).
Definition src0_mpcs : malloc_pcs :=
MPcs src0_A_libc_malloc_impl src0_A_libc_free src0_A_get_meta src0_A_nontrivial_free src0_A_alloc_meta
src0_A_alloc_slot src0_A_enframe src0_A_vm_wait src0_A_mmap src0_A_mprotect src0_A_munmap
src0_A_syscall_ret src0_A_errno_location src0_A_stack_chk_fail src0_A_lock src0_A_unlock
src0_A_memcpy src0_A_memset None None.
Definition src0_msyms : malloc_syms :=
MSyms src0segs src0_mpcs src0_A_malloc src0_A_free None src0_D_malloc_context src0_D_malloc_lock src0_D_libc
src0_D_got_stack_chk_guard src0_D_stack_chk_guard None
src0_D_size_classes src0_D_small_cnt_tab src0_D_med_cnt_tab src0_D_debruijn32 src0_tp (-164) None src0_D_vmlock src0_hw src0_hr.

Lemma source_reserved : segments_reserved (ms_segs src0_msyms)
= segments_reserved (ms_segs LegacySymbols.src0_msyms).
Proof. apply NativeRunSegments.run_segments_reserved. Qed.
Lemma source_img_equiv : forall a,
in_img src0_msyms a <-> in_img LegacySymbols.src0_msyms a.
Proof.
intros a. unfold in_img. rewrite source_reserved.
assert (HN : ms_segs src0_msyms <> []).
{ unfold src0_msyms, src0segs, zsegs, loader_segments, LegacyImage.zsegs, run_segments.
  discriminate. }
assert (HL : ms_segs LegacySymbols.src0_msyms <> []) by discriminate.
tauto.
Qed.
Lemma mbyte_append_success : forall segs suffix m a b,
mbyte segs m a = Some b -> mbyte (segs ++ suffix) m a = Some b.
Proof.
intros segs suffix m a b H. unfold mbyte in H |- *.
destruct (m (Z_to_bv 64 a)); [exact H|].
apply NativeSuffix.seg_rom_append_success. exact H.
Qed.
Theorem src0_syms_ok : syms_ok src0_msyms.
Proof.
pose proof (LegacySymbols.src0_syms_ok (rc:=rc)) as HS.
constructor.
- exact (so_ctx_al _ HS).
- exact (so_ctx_lo _ HS).
- exact (so_ctx_hi _ HS).
- rewrite source_reserved. exact (so_rtop _ HS).
- intros mem a Ha. destruct (so_ctx_rw _ HS mem a Ha) as [HW [b HB]].
  split.
  + unfold writable_at in HW |- *.
    change (wview (run_segments loader_segments nri_input nri_sp nri_mbase) mem (Z_to_bv 64 a) <> None).
    rewrite NativeSuffix.native_run_wview. exact HW.
  + exists b. apply mbyte_append_success. exact HB.
- intros a Ha. apply source_img_equiv. apply (so_ctx_img _ HS). exact Ha.
- intros a Ha. apply source_img_equiv. apply (so_statics_img _ HS). exact Ha.
- intros a Ha. apply (so_img_hi _ HS). apply source_img_equiv. exact Ha.
- intros k Hk. destruct (so_size_classes _ HS k Hk) as [lo [hi [Hlo [Hhi HE]]]].
  exists lo, hi. split; [apply NativeSuffix.seg_rom_append_success; exact Hlo|].
  split; [apply NativeSuffix.seg_rom_append_success; exact Hhi|exact HE].
- intros r c Hr Hc. destruct (so_small_cnt _ HS r c Hr Hc) as [b [HB HE]].
  exists b. split; [apply NativeSuffix.seg_rom_append_success; exact HB|exact HE].
- intros c Hc. destruct (so_med_cnt _ HS c Hc) as [b [HB HE]].
  exists b. split; [apply NativeSuffix.seg_rom_append_success; exact HB|exact HE].
- intros k Hk. destruct (so_debruijn _ HS k Hk) as [b [HB HE]].
  exists b. split; [apply NativeSuffix.seg_rom_append_success; exact HB|exact HE].
Qed.
End a.
End NativeWorld.
Print src0_tp.
Print src0_mpcs.
Print src0_msyms.
Print Assumptions src0_syms_ok.
