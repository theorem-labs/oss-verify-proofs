(* SPDX-License-Identifier: MIT *)
(** Small generic facts for ff_get_buffer's success post ([FgbSok6]):
      [blk_disj]     two different live blocks have disjoint address ranges ([mr_blocks_disjoint]);
      [new_notin]    a block an allocation step inserts ([l1 ++ (p, n) :: l2]) was not already in the list;
      [fld_bytes]    a field moves between heap views that agree on its bytes;
      [fld_zero]     a field inside zeroed bytes holds 0;
      [cells_safe_of], [noplanes_of]  the success post's cells lie outside the planes when every byte of the frame,
                     avctx->sw_pix_fmt, the AVBuffer / AVBufferRef headers and the FrameDecodeData block does ([Rg]). *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YO0d YO0o.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Spec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbHarness.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbFuzz2.
Import ListNotations.
Open Scope Z_scope.

Lemma pw_pair : forall L (l : list (sptr * Z)) p n q k,
  pairwise ranges_disjoint (map (fun b => (ptr_addr L (fst b), snd b)) l) -> In (p, n) l -> In (q, k) l -> (p, n) <> (q, k) ->
  ptr_addr L p + n <= ptr_addr L q \/ ptr_addr L q + k <= ptr_addr L p.
Proof.
intros L l. induction l as [|b l IH]; intros p n q k HD Hp Hq Hne; [destruct Hp|].
cbn [map pairwise] in HD. destruct HD as [Hhd Htl].
destruct Hp as [Hp'|Hp]; destruct Hq as [Hq'|Hq].
- exfalso. apply Hne. congruence.
- subst b. specialize (Hhd (ptr_addr L q, k) ltac:(apply in_map_iff; exists (q, k); auto)). unfold ranges_disjoint in Hhd. cbn [fst snd] in Hhd. lia.
- subst b. specialize (Hhd (ptr_addr L p, n) ltac:(apply in_map_iff; exists (p, n); auto)). unfold ranges_disjoint in Hhd. cbn [fst snd] in Hhd. lia.
- exact (IH p n q k Htl Hp Hq Hne).
Qed.

Lemma pw_dup : forall (l1 l2 : list (Z * Z)) x, pairwise ranges_disjoint (l1 ++ x :: l2) -> In x (l1 ++ l2) -> 0 < snd x -> False.
Proof.
intros l1. induction l1 as [|a l1 IH]; intros l2 x HD Hin Hx.
- cbn [app pairwise] in HD. destruct HD as [Hhd _]. specialize (Hhd x Hin). unfold ranges_disjoint in Hhd. lia.
- cbn [app pairwise] in HD. destruct HD as [Hhd Htl]. cbn [app In] in Hin. destruct Hin as [<-|Hin].
  + specialize (Hhd a ltac:(apply in_or_app; right; left; reflexivity)). unfold ranges_disjoint in Hhd. lia.
  + exact (IH l2 x Htl Hin Hx).
Qed.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

Lemma fld_bytes : forall h h' n a v, 0 <= n ->
  (forall k, 0 <= k < n -> mbyte zsegs (h_mem h') (a + k) = mbyte zsegs (h_mem h) (a + k)) -> fld h n a v -> fld h' n a v.
Proof. intros h h' n a v Hn E F k Hk. rewrite E by lia. exact (F k Hk). Qed.
Lemma fld_zero : forall h lo len o n, bytes_zero (h_mem h) lo len -> 0 <= o -> 0 <= n -> o + n <= len -> fld h n (lo + o) 0.
Proof.
intros h lo len o n Hz Ho Hn Hl k Hk. replace (lo + o + Z.of_nat k) with (lo + (o + Z.of_nat k)) by lia.
rewrite Hz by lia. unfold le_byte. rewrite Zmod_0_l, Z.shiftr_0_l, Zmod_0_l. reflexivity.
Qed.

Section c. Context {rc : RunCeil}.
(* the bytes the success post's cells occupy: the frame, avctx->sw_pix_fmt, the three AVBuffer and three AVBufferRef
   headers (blocks 3..8) and the FrameDecodeData block (9) *)
Definition Rg (c f : Z) (ad : nat -> Z) (y : Z) : Prop :=
  (f <= y < f + 424) \/ (c + 140 <= y < c + 144) \/ (ad 3%nat <= y < ad 3%nat + 48) \/ (ad 4%nat <= y < ad 4%nat + 48) \/
  (ad 5%nat <= y < ad 5%nat + 48) \/ (ad 6%nat <= y < ad 6%nat + 24) \/ (ad 7%nat <= y < ad 7%nat + 24) \/
  (ad 8%nat <= y < ad 8%nat + 24) \/ (ad 9%nat <= y < ad 9%nat + 72).
Lemma cells_safe_of : forall c f w ht x ad sz xs, (forall y, Rg c f ad y -> 0 <= y < alloc_ceiling /\ ~ planes x y) ->
  cells_safe x (tdec_cells c f w ht x ad sz xs).
Proof.
intros c f w ht x ad sz xs NP. unfold cells_safe, tdec_cells, frame_post, buf_cells, ref_cells. cbn [map app Nat.add].
repeat apply Forall_cons; try apply Forall_nil;
  match goal with |- 0 <= ?a /\ ?a + ?n <= alloc_ceiling /\ 0 <= ?n /\ _ =>
    let Ra := fresh in let Rb := fresh in
    assert (Ra : Rg c f ad a) by (unfold Rg; lia); assert (Rb : Rg c f ad (a + n - 1)) by (unfold Rg; lia);
    pose proof (NP _ Ra); pose proof (NP _ Rb);
    split; [lia|]; split; [lia|]; split; [lia|]; intros k Hk; apply NP; unfold Rg; lia end.
Qed.
Lemma noplanes_of : forall f x, (forall y, f <= y < f + 424 -> ~ planes x y) ->
  noplanes x [(f + 276, 4); (f + 124, 8); (f + 280, 20); (f + 416, 4); (f + 136, 8); (f + 408, 8); (f + 120, 4)].
Proof. intros f x NP. unfold noplanes. repeat apply Forall_cons; try apply Forall_nil; intros k Hk; apply NP; lia. Qed.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.

Lemma blk_disj : forall L A m md p n q k, MR L A m md -> In (p, n) (user_blocks A) -> In (q, k) (user_blocks A) -> (p, n) <> (q, k) ->
  ptr_addr L p + n <= ptr_addr L q \/ ptr_addr L q + k <= ptr_addr L p.
Proof.
intros L A m md p n q k HMR Hp Hq Hne. pose proof (mr_blocks_disjoint B MR LAWS L A m md HMR) as HD. unfold blocks in HD.
exact (pw_pair L _ p n q k HD Hp Hq Hne).
Qed.
Lemma new_notin : forall L A m md l1 l2 p n, MR L A m md -> user_blocks A = l1 ++ (p, n) :: l2 -> 0 < n -> ~ In (p, n) (l1 ++ l2).
Proof.
intros L A m md l1 l2 p n HMR E Hn Hin. pose proof (mr_blocks_disjoint B MR LAWS L A m md HMR) as HD. unfold blocks in HD.
rewrite E, map_app in HD. cbn [map] in HD.
apply (pw_dup _ _ (ptr_addr L p, n) HD); [|exact Hn].
rewrite <- map_app. change (ptr_addr L p, n) with ((fun b : sptr * Z => (ptr_addr L (fst b), snd b)) (p, n)). apply in_map. exact Hin.
Qed.
End c.
End NativeWorldImage.
