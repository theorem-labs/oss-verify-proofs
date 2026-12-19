(* SCRATCH (link 5): the 8 image bytes at RO_Z (discharge of ZFirst's IMG for zsegs): concrete computation on the
   loader segments (the image), then the run segments extend them by a read-only suffix. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP02 YP0l YP0k YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Memory Require ReadonlySuffix.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZEng ZCld.
Open Scope Z_scope.
Definition img_chk : bool :=
  forallb (fun j => match seg_rom OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.loader_segments (Z_to_bv 64 (RO_Z + Z.of_nat j)) with
                    | Some b => bv_eqb b (byte_of_word (Z_to_bv 64 KCONST) (Z.of_nat j)) | None => false end) (seq 0 8).
Lemma img_chk_ok : img_chk = true.
Proof. vm_compute. reflexivity. Qed.
Lemma img_loader : forall i, 0 <= i < 8 ->
  seg_rom OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.loader_segments (Z_to_bv 64 (RO_Z + i)) = Some (byte_of_word (Z_to_bv 64 KCONST) i).
Proof.
intros i Hi. pose proof img_chk_ok as C. unfold img_chk in C. rewrite forallb_forall in C.
specialize (C (Z.to_nat i) ltac:(apply in_seq; lia)). rewrite Z2Nat.id in C by lia.
destruct (seg_rom OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.loader_segments (Z_to_bv 64 (RO_Z + i))) as [b|]; [|discriminate].
f_equal. destruct (decide (b = byte_of_word (Z_to_bv 64 KCONST) i)) as [H|H]; [exact H|].
rewrite (bv_eqb_neq _ _ H) in C. discriminate.
Qed.
Section n. Context `{native_image_ctx : NativeRunImage}.
Lemma img_z : forall i, 0 <= i < 8 ->
  seg_rom OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs (Z_to_bv 64 (RO_Z + i)) = Some (byte_of_word (Z_to_bv 64 KCONST) i).
Proof.
intros i Hi. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs, run_segments.
apply OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Memory.ReadonlySuffix.seg_rom_append_success. exact (img_loader i Hi).
Qed.
End n.
