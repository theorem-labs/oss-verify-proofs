(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: written for zlib/checksum_fuzzer on the frame of the cgif proof's library; 18 of its 48 lines of code, among them its imports, match lines of proofs/cgif/cgif_rgb_fuzzer/lib/YH05.v up to addresses and numbers, and the rest is new. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/ZImage.v for ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer, with its module paths changed, and its addresses and numbers named by Reusable/YAddr.v, which holds this fuzz target's plain binary's values; its comments restated for this fuzz target. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer/proofs/lib/ZImage.v for ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer, with its module paths changed, and its code table built as the union of one table per reachable function (Text/), left unevaluated and opaque to cbn and simpl, instead of computed from the whole of .text, and its image check computed once, by the kernel; its comments made general. *)
(* Modified by Trevor Hansen, 2026-11: made from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer/proofs/lib/ZImage.v: its z_init_st_ok, renamed z_init_st_ok_native and restated over the segments of a native run. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Memory Require ReadonlySuffix.
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import
 BvBase RiscvSemantics MemImageType StackLayout Vdso State Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.StartupScratch Require Import VdsoSegs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YP0m YP0l YP02 YP09.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YP08.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d YN0d YAddr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.StartupScratch Require Import NativeRunSegments.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.

Lemma find_segment_append_miss : forall segs extra addr n,
find_segment segs addr n = None ->
find_segment (segs ++ extra) addr n = find_segment extra addr n.
Proof. exact OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Memory.ReadonlySuffix.find_segment_append_miss. Qed.
Lemma find_segment_member : forall segs addr n s,
find_segment segs addr n = Some s -> In s segs.
Proof. exact OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Memory.ReadonlySuffix.find_segment_member. Qed.
Lemma readonly_suffix_wview : forall segs suffix,
(forall s, In s suffix -> seg_writable s = false) ->
forall m a, wview (segs ++ suffix) m a = wview segs m a.
Proof. exact OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Memory.ReadonlySuffix.readonly_suffix_wview. Qed.
Lemma native_run_wview : forall segs inp sp mbase m a,
wview (run_segments segs inp sp mbase) m a = wview segs m a.
Proof.
intros. unfold run_segments. apply readonly_suffix_wview.
intros s Hs. eapply vdso_segments_nw. exact Hs.
Qed.
Lemma code_read_append_hit : forall segs suffix a n s,
find_segment segs (bv_unsigned a) (Z.of_N n) = Some s ->
code_read (segs ++ suffix) a n = code_read segs a n.
Proof.
intros. unfold code_read. rewrite (find_segment_append_hit _ _ _ _ _ H), H. reflexivity.
Qed.
Lemma fetch_word_append_success : forall segs suffix a w,
fetch_word segs a = Some w -> fetch_word (segs ++ suffix) a = Some w.
Proof.
intros segs suffix a w H. unfold fetch_word in H |- *.
destruct (negb (Z.eqb (bv_unsigned a mod 2) 0)); [discriminate|].
assert (HC : code_read (segs ++ suffix) a 4 = code_read segs a 4).
{ unfold code_read.
destruct (find_segment segs (bv_unsigned a) (Z.of_N 4)) as [s|] eqn:Hf.
- rewrite (find_segment_append_hit _ _ _ _ _ Hf). reflexivity.
- unfold code_read in H. rewrite Hf in H. discriminate. }
rewrite HC. exact H.
Qed.
Lemma native_run_table_ok : forall segs t inp sp mbase,
table_ok segs t -> table_ok (run_segments segs inp sp mbase) t.
Proof.
intros segs t inp sp mbase H pc w Hl. unfold run_segments.
apply fetch_word_append_success. apply H. exact Hl.
Qed.
Lemma ztbl_run_ok : forall inp sp mbase,
table_ok (run_segments zsegs inp sp mbase) ztbl.
Proof. intros. apply native_run_table_ok. exact ztbl_ok. Qed.
Lemma native_writable_off_img_present : forall inp sp mbase m a,
0 <= a < 2^64 -> ~ in_img1 a ->
writable_at (run_segments zsegs inp sp mbase) m a -> present m a.
Proof.
intros inp sp mbase m a Ha Hni Hw.
apply (writable_off_img_present m a Ha Hni).
unfold writable_at in Hw |- *. rewrite native_run_wview in Hw. exact Hw.
Qed.
Lemma seg_rom_append_success : forall segs suffix a b,
seg_rom segs a = Some b -> seg_rom (segs ++ suffix) a = Some b.
Proof. exact OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Memory.ReadonlySuffix.seg_rom_append_success. Qed.
Lemma zallb_mono_success : forall f g,
(forall x, f x = true -> g x = true) ->
forall n a, zallb f a n = true -> zallb g a n = true.
Proof.
intros f g Hfg n. induction n as [|n IH]; intros a H; [reflexivity|].
cbn [zallb] in H |- *. apply andb_true_iff in H as [H1 H2].
apply andb_true_iff. split; [apply Hfg; exact H1|apply IH; exact H2].
Qed.
Lemma img_byte_ok_append_success : forall segs suffix a,
img_byte_ok segs a = true -> img_byte_ok (segs ++ suffix) a = true.
Proof.
intros segs suffix a H. unfold img_byte_ok, img_byte in H |- *.
destruct (seg_rom segs (Z_to_bv 64 a)) as [b|] eqn:Hb; [|discriminate].
rewrite (seg_rom_append_success _ _ _ _ Hb). reflexivity.
Qed.
Lemma img_zero_ok_append_success : forall segs suffix a,
img_zero_ok segs a = true -> img_zero_ok (segs ++ suffix) a = true.
Proof.
intros segs suffix a H. unfold img_zero_ok, img_byte in H |- *.
destruct (seg_rom segs (Z_to_bv 64 a)) as [b|] eqn:Hb; [|discriminate].
rewrite (seg_rom_append_success _ _ _ _ Hb). exact H.
Qed.
Lemma img_chunk_ok_append_success : forall segs suffix c,
img_chunk_ok segs c = true -> img_chunk_ok (segs ++ suffix) c = true.
Proof.
intros segs suffix c. unfold img_chunk_ok. destruct (c_val c); try discriminate.
- apply zallb_mono_success. intros x. apply img_zero_ok_append_success.
- apply zallb_mono_success. intros x. apply img_byte_ok_append_success.
Qed.
Lemma native_img_region_ok : forall segs inp sp mbase r,
img_region_ok segs r = true ->
img_region_ok (run_segments segs inp sp mbase) r = true.
Proof.
intros segs inp sp mbase r H. unfold img_region_ok in H |- *.
destruct (r_base r); [discriminate|].
rewrite !andb_true_iff in H |- *. destruct H as [[[[Hlo Hhi] Hwf] Hw] Hc].
repeat split; try assumption.
- eapply zallb_mono_success; [|exact Hw].
intros a Ha. unfold img_writable_ok in Ha |- *. rewrite native_run_wview. exact Ha.
- rewrite forallb_forall in Hc |- *. intros c HcIn. unfold run_segments.
apply img_chunk_ok_append_success. apply Hc. exact HcIn.
Qed.
Lemma native_img_check : forall segs inp sp mbase img,
img_check segs img = true -> img_check (run_segments segs inp sp mbase) img = true.
Proof.
intros segs inp sp mbase img H. unfold img_check in H |- *.
apply andb_true_iff in H as [Hregions Hdisjoint].
apply andb_true_iff. split; [|exact Hdisjoint].
rewrite forallb_forall in Hregions |- *. intros r Hr. apply native_img_region_ok.
apply Hregions. exact Hr.
Qed.
Lemma zimg_run_ok : forall inp sp mbase,
img_check (run_segments zsegs inp sp mbase) zimg = true.
Proof. intros. apply native_img_check. exact zimg_ok. Qed.
From OSSVerify.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.images Require Plain.
#[local] Existing Instance PropExec.fx0.

Class NativeRunImage := {
  nri_input : ProcInput;
  nri_sp : word;
  nri_mbase : word
}.
Definition native_run_image (inp : ProcInput) (sp mbase : word) : NativeRunImage :=
{| nri_input := inp; nri_sp := sp; nri_mbase := mbase |}.
Definition native_segments `{NativeRunImage} : list Segment :=
run_segments zsegs nri_input nri_sp nri_mbase.
Lemma native_image_table `{NativeRunImage} : table_ok native_segments ztbl.
Proof. apply ztbl_run_ok. Qed.
Lemma native_image_memory `{NativeRunImage} : img_check native_segments zimg = true.
Proof. apply zimg_run_ok. Qed.

Theorem z_init_st_ok_native : forall
  (inp : ProcInput) (mbase sp brk : word) (draw : EntryDraw)
  (xw : nat -> word) (xd : nat -> list byte) (two : bool),
  valid_sp sp -> valid_argv (in_argv inp) -> valid_envp (in_envp inp) -> valid_launch inp ->
  entry_launch_ok_va Sv48 (mkEntry sp brk mbase draw) inp ->
  xd UID_DATOM = uid_bytes (in_uid inp) -> xd HWCAP_DATOM = hwcap_bytes (in_hwcap inp) ->
  xd RAND_DATOM = rand_bytes draw -> xd GID_DATOM = gid_bytes (in_gid inp) ->
  (forall d, (LA_DATOM <= d < LA_DATOM + 10)%nat -> xd d = la_bytes (launch_auxv inp sp mbase) d) ->
  xd EXECFN_DATOM = execfn_bytes (ed_top draw) (in_execfn inp) ->
  (if two then 2 <= length (in_argv inp) else True)%nat ->
  st_ok (run_segments zsegs inp sp mbase) (E0 sp (lshape_of inp draw) (in_argv inp) (in_envp inp) xw xd) (zss0 two (kb_rseq (in_kernel inp)))
    (init_machine_state (run_segments zsegs inp sp mbase) Plain.M.init_pc Plain.M.phdrs sp mbase draw inp).
Proof.
  intros inp mbase sp brk draw xw xd two Hsp Hva Hve Hvl Hlau Hxd Hxh Hxr Hxg Hxla Hxf Htwo.
  unfold zss0. rewrite <- z_init_pc_eq.
  apply (init_st_ok (run_segments zsegs inp sp mbase) Plain.M.phdrs inp mbase sp brk draw Plain.M.init_pc Hsp Hva Hve Hvl Hlau
    zW ltac:(split; [unfold zW; lia | vm_compute; discriminate]) xw xd Hxd Hxh Hxr Hxg Hxla Hxf two zimg Htwo (zimg_run_ok inp sp mbase)).
Qed.
Definition suffix_foundation_bundle := (native_run_wview, ztbl_run_ok, zimg_run_ok, native_writable_off_img_present, z_init_st_ok_native).
Print Assumptions suffix_foundation_bundle.

(* Additional source history of the consolidated YP08 library imported above. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer/proofs/lib/Reusable/YP08.v for ffmpeg_AV_CODEC_ID_ANULL_DEC_fuzzer, with its module paths changed, and a `Proof using` line added to its proofs (Rocq's own suggestions), so that .vos builds skip them. *)
