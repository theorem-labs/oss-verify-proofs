From Stdlib Require Import ZArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YP09.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require YL0g YL05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL0g YL05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.StartupScratch Require NativeRunSegments.
Module LegacyRO := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL0g.
Module LegacyCheck := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL05.

Lemma loader_segments_kernel_free : forall segs,
Forall (fun s => seg_kernel_map s = false) segs -> loader_image_segments segs = segs.
Proof.
intros segs H. unfold loader_image_segments. induction H as [|s segs Hs Htail IH]; [reflexivity|].
cbn. rewrite Hs. cbn.
change (s :: filter (fun x => negb (seg_kernel_map x)) segs = s :: segs).
rewrite IH. reflexivity.
Qed.
Lemma loader_segments_native_run : forall segs inp sp mbase,
loader_image_segments (run_segments segs inp sp mbase) = loader_image_segments segs.
Proof.
intros. unfold loader_image_segments, run_segments.
rewrite list_basics.list.filter_app, NativeRunSegments.vdso_loader_filter_empty, app_nil_r. reflexivity.
Qed.
Lemma in_ro_img_legacy_identity : forall B a,
Forall (fun s => seg_kernel_map s = false) (ms_segs B) ->
OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0g.in_ro_img B a <-> LegacyRO.in_ro_img B a.
Proof.
intros B a H. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0g.in_ro_img, LegacyRO.in_ro_img.
rewrite (loader_segments_kernel_free _ H). reflexivity.
Qed.
Lemma rodata_legacy_identity : forall B mem,
Forall (fun s => seg_kernel_map s = false) (ms_segs B) ->
OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0g.rodata_ok B mem <-> LegacyRO.rodata_ok B mem.
Proof.
intros B mem H. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0g.rodata_ok, LegacyRO.rodata_ok,
OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0g.in_ro_img, LegacyRO.in_ro_img.
rewrite (loader_segments_kernel_free _ H). reflexivity.
Qed.
Lemma ro_check_legacy_identity : forall B rs,
Forall (fun s => seg_kernel_map s = false) (ms_segs B) ->
OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL05.ro_check B rs = LegacyCheck.ro_check B rs.
Proof.
intros B rs H. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL05.ro_check, LegacyCheck.ro_check.
rewrite (loader_segments_kernel_free _ H). reflexivity.
Qed.
Definition replace_segments (B : malloc_syms) segs : malloc_syms :=
MSyms segs (ms_pcs B) (ms_malloc B) (ms_free B) (ms_calloc B) (ms_ctx B) (ms_lock B) (ms_libc B)
(ms_got_guard B) (ms_guard B) (ms_replaced B) (ms_size_classes B) (ms_small_cnt B) (ms_med_cnt B)
(ms_debruijn B) (ms_tp B) (ms_errno_off B) (ms_realloc B) (ms_vmlock B) (ms_hw B) (ms_hr B).
Lemma ro_check_native_suffix : forall B rs inp sp mbase,
OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL05.ro_check (replace_segments B (run_segments (ms_segs B) inp sp mbase)) rs
= OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL05.ro_check B rs.
Proof.
intros. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL05.ro_check. cbn [replace_segments ms_segs ms_hr].
rewrite loader_segments_native_run. reflexivity.
Qed.
From OSSVerify.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.images Require Plain.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Module LegacySymbols := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YH02.
Lemma vnull_loader_kernel_free :
Forall (fun s => seg_kernel_map s = false) Plain.M.loaded_segments.
Proof. repeat constructor; reflexivity. Qed.
Lemma vnull_ro_check_original_scope : forall rs,
OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL05.ro_check LegacySymbols.src0_msyms rs
= LegacyCheck.ro_check LegacySymbols.src0_msyms rs.
Proof. intros. apply ro_check_legacy_identity. exact vnull_loader_kernel_free. Qed.
Lemma source_ro_check : forall (image : NativeRunImage) rs,
OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL05.ro_check (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms image) rs
= LegacyCheck.ro_check LegacySymbols.src0_msyms rs.
Proof.
intros image rs.
change (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL05.ro_check
 (replace_segments LegacySymbols.src0_msyms
 (run_segments (ms_segs LegacySymbols.src0_msyms)
 (nri_input (NativeRunImage:=image)) (nri_sp (NativeRunImage:=image))
 (nri_mbase (NativeRunImage:=image)))) rs = LegacyCheck.ro_check LegacySymbols.src0_msyms rs).
rewrite ro_check_native_suffix. apply vnull_ro_check_original_scope.
Qed.
Ltac native_binary_ro_check := rewrite source_ro_check.
Definition loader_ro_bundle :=
(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL05.ro_check_sound, loader_segments_native_run,
in_ro_img_legacy_identity, rodata_legacy_identity, ro_check_legacy_identity, ro_check_native_suffix, vnull_ro_check_original_scope, source_ro_check).
Print Assumptions loader_ro_bundle.
