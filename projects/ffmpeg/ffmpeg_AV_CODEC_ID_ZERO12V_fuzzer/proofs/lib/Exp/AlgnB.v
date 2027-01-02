(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YL01.v, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/Reusable/YL01.v for ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer, with its module paths changed, and its addresses and numbers named by Reusable/YAddr.v, which holds this fuzz target's plain binary's values; musl's vmlock, which this binary's __vm_wait reads and zlib's binary does not link, added to the static memory the proofs track, and the proofs extended to it; the fuzz target's own globals that its harness writes or reads (ms_hw, ms_hr) added. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer/proofs/lib/Reusable/YL01.v for ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer, with its module paths changed, and a `Proof using` line added to its proofs (Rocq's own suggestions), so that .vos builds skip them. *)
(* Modified by Trevor Hansen, 2026-11: made from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer/proofs/lib/Reusable/YL01.v: its block_region and mem_ok_add_block, renamed wblock_region and mem_ok_add_wblock, with the block's writable range filled in. *)
(* A heap block region writable over [0, sz): mem_ok_add_block (YL01.v) with the writable range filled in. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import
YK11 YK0h YK14 YK1b YK1a YK0s YK15 YM06 YM02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import
YP0m YP0e YP09 YP0l YP06 YP03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import
YP04 YP01 YN3v.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YO0i YO0f YO0x.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN03 YL07.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YAddr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL01.
Import ListNotations.
Open Scope Z_scope.
Section t. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Section y.
Variable B : malloc_syms.
Variable MR : MR_t.
Hypothesis LAWS : MR_laws B MR.
Hypothesis AX : AllocExtra B MR.
Let segs := ms_segs B.
Definition wblock_region (n : nat) (sz : Z) (cs : list chunk) : YP09.region :=
YP09.mkRegion (Some n) 0 sz 0 sz cs.
Theorem mem_ok_add_wblock : forall E m rs G L A md p sz n blks cs,
mem_ok segs E m rs -> facts_ok E G -> stack_anchored E G   ->
MR L A m md -> In (p, sz) (user_blocks A) -> bv_unsigned (ew E n) = ptr_addr L p -> 0 < sz ->
ms_segs B <> [] ->
block_sep_check B G blks rs = true ->
(forall k sz', In (k, sz') blks -> exists q, In (q, sz') (user_blocks A) /\ ptr_addr L q = bv_unsigned (ew E k) /\ q <> p) ->
Forall (chunk_ok segs E m (ptr_addr L p)) cs ->
forallb (chunk_inside (wblock_region n sz cs)) cs = true ->
mem_ok segs E m (wblock_region n sz cs :: rs).
Proof.
intros E m rs G L A md p sz n blks cs (Hwf & Hok & Hpd) HG HSA HMR Hin Hn Hsz Hne Hsep Hblks Hcs Hci.
pose proof (mr_blocks B MR LAWS L A m md p sz) as HB.
destruct (HB 0 HMR Hin ltac:(lia)) as (_ & Hlo & Hhi & _).
split; [| split].
- cbn [regions_wf]. rewrite Hwf, andb_true_r. unfold wblock_region in Hci |- *. unfold region_wf; cbn [r_lo r_hi r_wlo r_whi r_chunks].
rewrite Hci. replace (0 <=? sz) with true by (symmetry; apply Z.leb_le; lia).
cbn. rewrite Z.leb_refl, orb_true_r. reflexivity.
- constructor; [| exact Hok].
unfold region_ok, wblock_region; cbn [r_base r_lo r_hi r_wlo r_whi r_chunks base_val]. rewrite Hn.
split; [lia|]. split; [pose proof (u64_range (ew E n)); assert (alloc_ceiling < 2 ^ 64) by (pose proof YM05.alloc_ceiling_val; lia); lia|].
split; [| exact Hcs].
intros o Ho. apply present_writable. exact (proj1 (HB o HMR Hin Ho)).
- split; [| exact Hpd].
assert (Hall : forall r, In r rs -> extent_disjoint E (wblock_region n sz cs) r).
{ intros r Hr. pose proof (forallb_In _ _ r Hsep Hr) as H. cbn beta in H. unfold extent_disjoint, wblock_region; cbn [r_base r_lo r_hi base_val]. rewrite Hn.
destruct (r_base r) as [k|] eqn:Hb; cbn [base_val].
- destruct (blk_size blks k) as [sz'|] eqn:Hbs.
+ apply andb_prop in H as [H1 H2]. apply Z.leb_le in H1. apply Z.leb_le in H2.
destruct (Hblks k sz' (blk_size_In _ _ _ Hbs)) as (q & Hq & Hqa & Hqp).
pose proof (mr_blocks_disjoint B MR LAWS L A m md HMR) as HD.
assert (Hd : ranges_disjoint (ptr_addr L p, sz) (ptr_addr L q, sz')).
{ unfold blocks in HD. clear -HD Hin Hq Hqp.
induction (user_blocks A) as [|b bl IH]; [destruct Hin|].
cbn [map pairwise] in HD. destruct HD as [Hhd Htl].
destruct Hin as [->|Hin]; destruct Hq as [Hq'|Hq].
- exfalso. apply Hqp. congruence.
- apply Hhd. apply in_map_iff. exists (q, sz'). auto.
- subst b. unfold ranges_disjoint in *. specialize (Hhd (ptr_addr L p, sz) ltac:(apply in_map_iff; exists (p, sz); auto)). cbn [fst snd] in *. lia.
- apply IH; assumption. }
unfold ranges_disjoint in Hd. cbn [fst snd] in Hd. rewrite <- Hqa. lia.
+ destruct (anch_lo G k) as [K|] eqn:HK; [|discriminate]. apply Z.leb_le in H.
pose proof (stack_anchored_sound E G k K HSA HK). lia.
- apply andb_prop in H as [Hnz H]. apply Z.ltb_lt in Hnz.
apply existsb_In in H as (sg & Hsg & H). apply andb_prop in H as [H1 H2]. apply Z.leb_le in H1. apply Z.leb_le in H2.
destruct (Z_le_dec (bv_unsigned (ew E n) + sz) (0 + r_lo r)) as [|C1]; [lia|].
destruct (Z_le_dec (0 + r_hi r) (bv_unsigned (ew E n) + 0)) as [|C2]; [lia|].
exfalso.
destruct (Z_le_dec (r_lo r) (bv_unsigned (ew E n))) as [C3|C3].
+ apply (ax_blocks_img AX L A m md p sz 0 HMR Hin ltac:(lia)).
apply (in_img_of_reserved B sg); [exact Hsg | rewrite <- Hn; lia | exact Hne].
+ apply (ax_blocks_img AX L A m md p sz (r_lo r - ptr_addr L p) HMR Hin ltac:(rewrite <- Hn; lia)).
apply (in_img_of_reserved B sg); [exact Hsg | lia | exact Hne]. }
clear -Hall. induction rs as [|r rs IH]; cbn; [exact I|]. split; [apply Hall; left; reflexivity | apply IH; intros; apply Hall; right; assumption].
Qed.
End y.
End t.
Print Assumptions mem_ok_add_wblock.
