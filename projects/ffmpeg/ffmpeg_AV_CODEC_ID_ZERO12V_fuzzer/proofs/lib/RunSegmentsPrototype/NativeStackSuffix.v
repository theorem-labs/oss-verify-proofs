(* Native suffix placement and raw launch-byte preservation helpers. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import
 BvBase RiscvSemantics MemImageType StackLayout Vdso State Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YP0m YP0l YP02 YP09 YP03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN0d YAddr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.RunSegmentsPrototype Require Import NativeSuffix.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.

Local Transparent vdso_segments.
Lemma vdso_segments_below_entry_stack : forall kb sp mbase s,
 In s (vdso_segments kb sp mbase) ->
 Z.of_N (seg_base s) + Z.of_N (seg_size s)
 <= bv_unsigned sp - stack_max_size.
Proof.
 intros kb sp mbase s Hin.
 set (top := page_round_down_Z
   (Z.min (bv_unsigned mbase) (page_round_down_Z (bv_unsigned sp - stack_max_size)))).
 assert (Ht : top <= bv_unsigned sp - stack_max_size).
 { unfold top. eapply Z.le_trans; [apply page_round_down_Z_le|].
   eapply Z.le_trans; [apply Z.le_min_r|apply page_round_down_Z_le]. }
 pose proof (vdso_text_pages_pos kb) as Hpos.
 pose proof (bv_unsigned_in_range 64 sp) as Hsp.
 change (0 <= bv_unsigned sp < 2^64) in Hsp.
 unfold vdso_segments, vdso_text_base, vdso_pair_top in Hin. cbv zeta in Hin. fold top in Hin.
 destruct (Z.ltb_spec (top - vdso_len kb) page_size) as [Hlow|Hroom]; [contradiction|].
 destruct Hin as [<-|[<-|[]]]; cbn [seg_base seg_size].
 - rewrite !Z2N.id by (unfold vdso_len, vdso_vvar_pages, page_size in *; lia).
   unfold vdso_len, vdso_vvar_pages, page_size in *. lia.
 - assert (Hb : 0 <= top - vdso_text_pages kb * page_size < 2^64).
   { rewrite stack_max_size_val in Ht. unfold vdso_len, vdso_vvar_pages, page_size in *. lia. }
   rewrite Z_to_bv_small by (change (0 <= top - vdso_text_pages kb * page_size < 2^64); exact Hb).
   rewrite !Z2N.id by (unfold vdso_len, vdso_vvar_pages, page_size in *; lia).
   unfold vdso_len, vdso_vvar_pages, page_size in *. lia.
Qed.

From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL0k.
Lemma native_seg_rom_above_entry_stack : forall segs inp sp mbase a,
 (forall s, In s segs ->
   Z.of_N (seg_base s) + Z.of_N (seg_size s) <= bv_unsigned sp) ->
 bv_unsigned sp <= bv_unsigned a ->
 seg_rom (run_segments segs inp sp mbase) a = None.
Proof.
 intros segs inp sp mbase a Himage Ha.
 eapply seg_rom_above with (top := bv_unsigned sp); [|exact Ha].
 rewrite forallb_forall. intros s Hin. apply Z.leb_le.
 unfold run_segments in Hin. apply in_app_iff in Hin as [Hin|Hin].
 - apply Himage. exact Hin.
 - pose proof (vdso_segments_below_entry_stack _ _ _ _ Hin).
   rewrite stack_max_size_val in *. lia.
Qed.

(* This route preserves the original generic launch scope even when a local
   driver stack parameter has not yet been tied to NativeRunImage.nri_sp.
   The writable half is already established by call_post_frame_nh. *)
Lemma native_runs_at_mbyte_writable : forall inp orig_sp mbase spv m m' l,
 AX_page_end <= spv ->
 (forall a, spv <= a -> a < 2^64 ->
   mbyte (run_segments zsegs inp orig_sp mbase) m' a =
   mbyte (run_segments zsegs inp orig_sp mbase) m a /\
   (writable_at (run_segments zsegs inp orig_sp mbase) m a ->
    writable_at (run_segments zsegs inp orig_sp mbase) m' a)) ->
 runs_at spv m l -> runs_at spv m' l.
Proof.
 intros inp orig_sp mbase spv m m' l Hsp Hframe Hruns.
 unfold runs_at in *. rewrite Forall_forall in Hruns |- *.
 intros [a bs] Hin. destruct (Hruns _ Hin) as (Hlo & Hhi & Hb).
 cbn [fst snd] in *. split; [exact Hlo|]. split; [exact Hhi|].
 intros j Hj. specialize (Hb j Hj).
 destruct (nth_error bs j) as [b|] eqn:Hnth.
 2:{ apply nth_error_None in Hnth. lia. }
 destruct (Hframe (a + Z.of_nat j) ltac:(lia) ltac:(lia)) as [Heq Hwrite].
 assert (Hw : writable_at (run_segments zsegs inp orig_sp mbase) m (a + Z.of_nat j)).
 { unfold writable_at, wview. rewrite Hb. discriminate. }
 specialize (Hwrite Hw).
 destruct (native_writable_off_img_present inp orig_sp mbase m' (a + Z.of_nat j)
   ltac:(lia) ltac:(unfold in_img1; lia) Hwrite) as [b' Hb'].
 unfold mbyte in Heq. rewrite Hb, Hb' in Heq. congruence.
Qed.
Definition native_stack_suffix_bundle :=
 (vdso_segments_below_entry_stack,
  (native_seg_rom_above_entry_stack, native_runs_at_mbyte_writable)).
Print Assumptions native_stack_suffix_bundle.
