(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: written for zlib/checksum_fuzzer on the frame of the cgif proof's library; 18 of its 48 lines of code, among them its imports, match lines of proofs/cgif/cgif_rgb_fuzzer/lib/YH05.v up to addresses and numbers, and the rest is new. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/ZImage.v for ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer, with its module paths changed, and its addresses and numbers named by Reusable/YAddr.v, which holds this fuzz target's plain binary's values; its comments restated for this fuzz target. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer/proofs/lib/ZImage.v for ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer, with its module paths changed, and its code table built as the union of one table per reachable function (Text/), left unevaluated and opaque to cbn and simpl, instead of computed from the whole of .text, and its image check computed once, by the kernel; its comments made general. *)
(** Symbolic initial memory for the fixed plain image. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout State Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import
  YK11 YP0m YP09 YP0l YP02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import
  YP08.
From OSSVerify.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.images Require Plain.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YAddr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Text Require Import All.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
#[local] Existing Instance PropExec.fx0.
Open Scope Z_scope.

Definition zsegs : list Segment := Plain.M.loaded_segments.
Definition ztext_start : Z := (AX_text_start).
Definition ztext_count : nat := NX_text_insns.
(* the code table: the pieces of Text/, one per function a proof of the program may step through, merged.  It is
   left as the union and never computed into one term here: building that term costs minutes, while the VM computes
   the union once per file, at its first lookup (about 0.1 s), and keeps it. *)
Definition ztbl : ctable := fold_right tunion TEmpty text_parts.
Lemma ztbl_eq : ztbl = fold_right tunion TEmpty text_parts.
Proof. reflexivity. Qed.
Lemma ztbl_ok : table_ok zsegs ztbl.
Proof. rewrite ztbl_eq. apply table_ok_union_all. exact text_parts_ok. Qed.
(* cbn and simpl must not unfold the union: they would work through 593 tables symbolically (a single `cbn in *` over
   a hypothesis that mentions a symbolic run took over 28 minutes).  The VM ignores opacity, so lookups by vm_compute
   are unaffected. *)
#[global] Opaque ztbl.

(* the four LOAD segments, page-aligned: read-only data, code, relro, data + bss *)
Definition zimg : smem :=
  [mkRegion None (AX_page_ro) (AX_page_text) 0 0 [mkChunk (AX_page_ro) (CImg LX_ro)];
   mkRegion None (AX_page_text) (AX_page_relro) 0 0 [mkChunk (AX_page_text) (CImg LX_text)];
   mkRegion None (AX_page_relro) (AX_page_data) (AX_page_relro) (AX_page_data) [mkChunk (AX_page_relro) (CImg LX_relro)];
   mkRegion None (AX_page_data) (AX_page_end) (AX_page_data) (AX_page_end) [mkChunk (AX_page_data) (CImg LX_data)]].
(* The kernel computes the check once, at Qed; `vm_compute. reflexivity.` computed it a second time first, which
   doubled the cost (the check walks every byte of the image). *)
Lemma zimg_ok : img_check zsegs zimg = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Definition zpc0 : Z := (AX_text_start).
Definition zW : Z := 65536.
Definition zss0 (two rseq : bool) : sstate := ss0 zpc0 Plain.M.phdrs zW two rseq zimg.
Lemma z_init_pc_eq : Z.of_N Plain.M.init_pc = zpc0.
Proof. reflexivity. Qed.

(* The head LPS's start state: [init_machine_state] reads the whole input (kernel build, exec file name, the
   entry draw with the stack's end); the symbolic stack takes the layout's shape [lshape_of inp draw]. *)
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
  unfold zss0. rewrite <- z_init_pc_eq.
  apply (init_st_ok zsegs Plain.M.phdrs inp mbase sp brk draw Plain.M.init_pc Hsp Hva Hve Hvl Hlau
    zW ltac:(split; [unfold zW; lia | vm_compute; discriminate]) xw xd Hxd Hxh Hxr Hxg Hxla Hxf two zimg Htwo zimg_ok).
Qed.
