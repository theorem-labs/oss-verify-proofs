(* Experiment 10: writes into a LIVE USER BLOCK keep the allocator invariant.
   exp9 reported that fgb2_pre_ok's "frame cells not owned" premise conflicts with a heap-allocated AVFrame.  It does
   not: `owned` (YO0d) is the allocator's footprint MINUS the user blocks, plus allocator statics, and the MR law
   mr_blocks says every cell of a live user block is not owned.  So Exp7.MR_after already covers writes into the
   frame; this file states that as a lemma (user_not_owned) and a variant of MR_after whose write set may lie in user
   blocks or in non-owned memory. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From LinuxProcessSemantics.Common Require Import PropExec FPSteps Hoare SeqExec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep YO05 YO03 YO0j YO0m YO0o YO09 YO04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Impl0.
Import ListNotations.
Open Scope Z_scope.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Section c. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.

Definition in_user (L : layout) (A : astate) (a : Z) : Prop :=
  exists p n, In (p, n) (user_blocks A) /\ ptr_addr L p <= a < ptr_addr L p + n.

Lemma user_not_owned : forall L A m md a, MR L A m md -> in_user L A a -> ~ owned B L A a.
Proof.
intros L A m md a HMR (p & n & Hin & Ha).
destruct (mr_blocks B MR LAWS L A m md p n (a - ptr_addr L p) HMR Hin ltac:(lia)) as (_ & _ & _ & H).
replace (ptr_addr L p + (a - ptr_addr L p)) with a in H by lia. exact H.
Qed.

Lemma MR_after_user : forall L A (m m' : word -> option byte) md (W : Z -> Prop),
  MR L A m md -> (forall a, W a \/ ~ W a) ->
  (forall x : word, ~ W (bv_unsigned x) -> m' x = m x) ->
  (forall a, W a -> in_user L A a \/ ~ owned B L A a) ->
  (forall a, W a -> a < alloc_ceiling -> writable_at zsegs m' a) ->
  MR L A m' md.
Proof.
intros L A m m' md W HMR Hdec Hfr Hno Hwr.
apply (MR_after API AX L A m m' md W HMR Hdec Hfr); [|exact Hwr].
intros a Hw. destruct (Hno a Hw) as [Hu|Hn]; [exact (user_not_owned L A m md a HMR Hu) | exact Hn].
Qed.
End c.
End NativeWorldImage.
