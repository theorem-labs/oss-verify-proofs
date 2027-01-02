(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: written for zlib/checksum_fuzzer on the frame of the cgif proof's library; 18 of its 48 lines of code, among them its imports, match lines of proofs/cgif/cgif_rgb_fuzzer/lib/YH05.v up to addresses and numbers, and the rest is new. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/ZImage.v for ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer, with its module paths changed, and its addresses and numbers named by Reusable/YAddr.v, which holds this fuzz target's plain binary's values; its comments restated for this fuzz target. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer/proofs/lib/ZImage.v for ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer, with its module paths changed, and its code table built as the union of one table per reachable function (Text/), left unevaluated and opaque to cbn and simpl, instead of computed from the whole of .text, and its image check computed once, by the kernel; its comments made general. *)
(* Modified by Trevor Hansen, 2026-11: made from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer/proofs/lib/ZImage.v: its z_init_st_ok, restated over the segments of a native run. *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType StackLayout State Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YP0m YP09 YP0l YP02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YP08.
From OSSVerify.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.images Require Plain.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.RunSegmentsPrototype Require NativeSuffix.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Export NativeRunImage.
Module LegacyImage := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ZImage.
Definition loader_segments := LegacyImage.zsegs.
Definition ztext_start := LegacyImage.ztext_start.
Definition ztext_count := LegacyImage.ztext_count.
Definition ztbl := LegacyImage.ztbl.
Definition ztbl_eq := LegacyImage.ztbl_eq.
Definition zimg := LegacyImage.zimg.
Definition zpc0 := LegacyImage.zpc0.
Definition zW := LegacyImage.zW.
Definition zss0 := LegacyImage.zss0.
Definition z_init_pc_eq := LegacyImage.z_init_pc_eq.
Section World.
Context `{RI : NativeRunImage}.
Definition zsegs := run_segments loader_segments nri_input nri_sp nri_mbase.
Lemma ztbl_ok : table_ok zsegs ztbl.
Proof. apply NativeSuffix.ztbl_run_ok. Qed.
Lemma zimg_ok : img_check zsegs zimg = true.
Proof. apply NativeSuffix.zimg_run_ok. Qed.
#[local] Existing Instance PropExec.fx0.
Theorem z_init_st_ok : forall
  (inp : ProcInput) (mbase sp brk : word) (draw : EntryDraw)
  (xw : nat -> word) (xd : nat -> list byte) (two : bool),
  valid_sp sp -> valid_argv (in_argv inp) -> valid_envp (in_envp inp) -> valid_launch inp ->
  entry_launch_ok_va Sv48 (mkEntry sp brk mbase draw) inp ->
  xd UID_DATOM = uid_bytes (in_uid inp) -> xd HWCAP_DATOM = hwcap_bytes (in_hwcap inp) ->
  xd RAND_DATOM = rand_bytes draw -> xd GID_DATOM = gid_bytes (in_gid inp) ->
  (forall d, (LA_DATOM <= d < LA_DATOM + 10)%nat -> xd d = la_bytes (launch_auxv inp sp mbase) d) ->
  xd EXECFN_DATOM = execfn_bytes (ed_top draw) (in_execfn inp) ->
  (if two then 2 <= length (in_argv inp) else True)%nat ->
  st_ok zsegs (E0 sp (lshape_of inp draw) (in_argv inp) (in_envp inp) xw xd) (zss0 two (kb_rseq (in_kernel inp)))
    (init_machine_state zsegs Plain.M.init_pc Plain.M.phdrs sp mbase draw inp).
Proof.
  intros inp mbase sp brk draw xw xd two Hsp Hva Hve Hvl Hlau Hxd Hxh Hxr Hxg Hxla Hxf Htwo.
  unfold zss0, LegacyImage.zss0. rewrite <- LegacyImage.z_init_pc_eq.
  apply (init_st_ok zsegs Plain.M.phdrs inp mbase sp brk draw Plain.M.init_pc Hsp Hva Hve Hvl Hlau
    zW ltac:(split; [unfold zW, LegacyImage.zW; lia | vm_compute; discriminate]) xw xd Hxd Hxh Hxr Hxg Hxla Hxf two zimg Htwo zimg_ok).
Qed.
End World.
