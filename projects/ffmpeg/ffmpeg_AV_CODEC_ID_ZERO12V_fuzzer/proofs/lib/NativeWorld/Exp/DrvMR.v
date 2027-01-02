(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YL01.v, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/Reusable/YL01.v for ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer, with its module paths changed, and its addresses and numbers named by Reusable/YAddr.v, which holds this fuzz target's plain binary's values; musl's vmlock, which this binary's __vm_wait reads and zlib's binary does not link, added to the static memory the proofs track, and the proofs extended to it; the fuzz target's own globals that its harness writes or reads (ms_hw, ms_hr) added. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer/proofs/lib/Reusable/YL01.v for ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer, with its module paths changed, and a `Proof using` line added to its proofs (Rocq's own suggestions), so that .vos builds skip them. *)
(* Modified by Trevor Hansen, 2026-11: made from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer/proofs/lib/Reusable/YL01.v: its MR_after_frame, renamed MR_RUN_ok, with the regions of heap blocks added. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL1a.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL1b.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0d.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation Hctx := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0k.Hctx native_image_ctx) (only parsing).
Local Notation in_img1_img := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0d.in_img1_img native_image_ctx) (only parsing).
Local Notation wr_checkb := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.wr_checkb native_image_ctx) (only parsing).
Local Notation wr_region_okb := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.wr_region_okb native_image_ctx) (only parsing).
Local Notation writable_off_img_present := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0d.writable_off_img_present native_image_ctx) (only parsing).
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
(* The allocator's state survives a symbolic run whose writes stay in the frame, the kept image, errno, or a ghost
   heap block: DrvSound's MR_RUN (YL01.MR_after_frame, with heap-block regions added). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YP0m YP09 YP06 YO0i YO0f YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YO0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YN0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL1a YL1b.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvDefs.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope Z_scope.
Section m. Context {rc : RunCeil}.
Variable MR : MR_t.
Hypothesis LAWS : MR_laws B MR.
Hypothesis AX : AllocExtra B MR.

Theorem MR_RUN_ok : forall E G gb k L A m m' md rs rs', HeapInv E L A gb k -> MR L A m md ->
  facts_ok E G -> stack_anchored E G -> wr_checkb G DKEEP gb rs = true -> frame_of E rs m m' ->
  skeleton rs' = skeleton rs -> mem_ok zsegs E m' rs' -> MR L A m' md.
Proof.
intros E G gb k L A m m' md rs rs' HH HMR HG HSA Hck HF Hsk HM'.
unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.wr_checkb in Hck. apply andb_prop in Hck as [Hck Hall]. apply andb_prop in Hck as [Hkc Herr].
destruct (mr_model B MR LAWS _ _ _ _ HMR) as (Hh & Hlz & Hmat).
set (keep := DKEEP) in *.
assert (CL : forall a, in_wrange E rs a ->
  alloc_ceiling <= a \/ in_ivl keep a = true \/ (errno_addr B <= a < errno_addr B + 4) \/
  (exists p sz, In (p, sz) (user_blocks A) /\ ptr_addr L p <= a < ptr_addr L p + sz)).
{ intros a (r & Hin & Ha). pose proof (forallb_In _ _ r Hall Hin) as Hr0. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.wr_region_okb in Hr0.
  apply orb_prop in Hr0 as [Hr|Hr].
  - unfold wr_region_ok in Hr.
    apply orb_prop in Hr as [Hr|Hr]; [apply Z.leb_le in Hr; lia|].
    destruct (r_base r) as [n|] eqn:Hb; cbn [base_val] in Ha.
    + destruct (anch_lo G n) as [K|] eqn:HK; [|discriminate]. apply Z.leb_le in Hr.
      pose proof (stack_anchored_sound E G n K HSA HK). left. lia.
    + apply orb_prop in Hr as [Hr|Hr].
      * right; left. eapply sub_ivl_sound; [exact Hr | lia].
      * right; right; left. pose proof (sub_ivl_sound _ _ _ a Hr ltac:(lia)) as Hx.
        destruct (in_ivl_In _ a Hx) as (q & [<-|[]] & Hq). cbn [fst snd] in Hq. exact Hq.
  - destruct (r_base r) as [n|] eqn:Hb; [|discriminate]. cbn [base_val] in Ha.
    destruct (blk_size gb n) as [sz|] eqn:Hbs; [|discriminate].
    apply andb_prop in Hr as [H1 H2]. apply Z.leb_le in H1. apply Z.leb_le in H2.
    destruct HH as (HH1 & _). destruct (HH1 n sz (blk_size_In _ _ _ Hbs)) as (_ & _ & p & Hp & Hpa).
    right; right; right. exists p, sz. split; [exact Hp | lia]. }
assert (NOW : forall a, in_wrange E rs a -> ~ owned B L A a).
{ intros a Hw Ho. destruct (CL a Hw) as [H|[H|[H|(p & sz & Hp & Ha)]]].
  - pose proof (mr_owned_low B MR LAWS _ _ _ _ a HMR Ho). lia.
  - destruct (keep_check_nohw_sound B keep a Hkc H) as (Himg & _ & Hst & Hctx & _).
    destruct Ho as [Ho|Ho]; [| exact (Hst Ho)]. apply Hctx. exact (ax_img AX L A m md a HMR Himg Ho).
  - destruct (errno_check_sound B a Herr H) as (Himg & Hst & Hctx).
    destruct Ho as [Ho|Ho]; [| exact (Hst Ho)]. apply Hctx. exact (ax_img AX L A m md a HMR Himg Ho).
  - destruct (mr_blocks B MR LAWS L A m md p sz (a - ptr_addr L p) HMR Hp ltac:(lia)) as (_ & _ & _ & Hno).
    apply Hno. replace (ptr_addr L p + (a - ptr_addr L p)) with a by lia. exact Ho. }
assert (UN : forall a, ~ in_wrange E rs a -> 0 <= a < 2 ^ 64 -> m' (Z_to_bv 64 a) = m (Z_to_bv 64 a)).
{ intros a Hn Ha. apply (HF (Z_to_bv 64 a)). rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2 ^ 64).
  rewrite Z.mod_small by lia. exact Hn. }
assert (Hac : alloc_ceiling < 2 ^ 64) by (pose proof YM05.alloc_ceiling_val; lia).
eapply (mr_frame B MR LAWS L A m m' md md HMR).
- intros a Ho. pose proof (mr_owned_low B MR LAWS _ _ _ _ a HMR Ho) as Hlow.
  destruct (in_wrange_dec E rs a) as [Hw|Hn]; [exfalso; exact (NOW a Hw Ho)|].
  unfold mbyte. rewrite (UN a Hn) by lia. reflexivity.
- intros a Ho [b Hb]. pose proof (mr_owned_low B MR LAWS _ _ _ _ a HMR Ho) as Hlow.
  destruct (in_wrange_dec E rs a) as [Hw|Hn]; [exfalso; exact (NOW a Hw Ho)|].
  exists b. rewrite (UN a Hn) by lia. exact Hb.
- intros p sz i Hp Hi.
  pose proof (mr_blocks B MR LAWS L A m md p sz i HMR Hp Hi) as ([b Hb] & Hlo & Hhi & _).
  destruct (in_wrange_dec E rs (ptr_addr L p + i)) as [Hw|Hn].
  + apply in_wrange_skeleton with (rs' := rs') in Hw; [| symmetry; exact Hsk].
    destruct Hw as (r & Hin & Hr).
    destruct (mem_ok_region _ E m' rs' r HM' Hin) as (_ & _ & Hwr & _).
    specialize (Hwr (ptr_addr L p + i - base_val E (r_base r)) ltac:(lia)).
    replace (base_val E (r_base r) + (ptr_addr L p + i - base_val E (r_base r))) with (ptr_addr L p + i) in Hwr by lia.
    apply (writable_off_img_present m'); [lia | | exact Hwr].
    intros H1. exact (ax_blocks_img AX L A m md p sz i HMR Hp Hi (in_img1_img _ H1)).
  + exists b. rewrite (UN _ Hn) by lia. exact Hb.
- reflexivity.
- exact Hh.
- exact Hlz.
- exact Hmat. - reflexivity.
Qed.
End m.
Print Assumptions MR_RUN_ok.

End NativeWorldImage.
