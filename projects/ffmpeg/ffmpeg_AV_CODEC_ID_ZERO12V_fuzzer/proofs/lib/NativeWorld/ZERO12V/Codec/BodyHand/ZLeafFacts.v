(* SCRATCH, runtime receipt pending. Success return value and got-word facts at the RET leaf. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZBr ZEng ZEpi.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From LinuxProcessSemantics.Common Require Import PropExec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import EngBase ZdenBase LibEntry ExtBDef ExtBSnd.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d YL08 FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang LibBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Spec.
Import ListNotations.
Open Scope Z_scope.

Section ck. Context {fx : FPState}.
Definition got_region := mkRegion (Some (rA 19)) 0 4 0 4 [mkChunk 0 (CVal 4 (SLit 1))].
Lemma got_in_QE : nth_error (ss_mem (bss QE)) 4 = Some got_region.
Proof. vm_compute. reflexivity. Qed.
Lemma value_in_QE : sr_get (ss_regs (bss QE)) 10%bv = SExt true 32 (SOff aSZ 0).
Proof. vm_compute. reflexivity. Qed.
End ck.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Lemma got_at_leaf {fx : FPState} : forall E ms L A md,
 st_okB zsegs E QE ms -> h4 (HS L A (ms_mem ms) md) (u E (rA 19)) 1 /\
 (forall i, 0 <= i < 4 -> writable_at zsegs (ms_mem ms) (u E (rA 19) + i)).
Proof.
intros E ms L A md HS.
pose proof HS as ((HF & _) & _).
pose proof HF as (_ & _ & _ & _ & _ & _ & _ & HM & _).
assert (Hin : In got_region (ss_mem (bss QE))) by (apply (nth_error_In _ 4); exact got_in_QE).
destruct (mem_ok_region zsegs E (ms_mem ms) _ got_region HM Hin) as (_ & _ & HW & HC).
change (forall i, 0 <= i < 4 -> writable_at zsegs (ms_mem ms) (u E (rA 19) + i)) in HW.
split; [|exact HW].
change (Forall (chunk_ok zsegs E (ms_mem ms) (u E (rA 19))) [mkChunk 0 (CVal 4 (SLit 1))]) in HC.
inversion HC as [|? ? CH _]; subst.
intros k Hk. destruct k as [|[|[|[|k]]]]; try (clear - Hk; lia);
 [pose proof (CH 0 ltac:(cbn [c_len c_val cv_len]; lia)) as (b & C & M)
 |pose proof (CH 1 ltac:(cbn [c_len c_val cv_len]; lia)) as (b & C & M)
 |pose proof (CH 2 ltac:(cbn [c_len c_val cv_len]; lia)) as (b & C & M)
 |pose proof (CH 3 ltac:(cbn [c_len c_val cv_len]; lia)) as (b & C & M)];
 cbn [cbyte c_val c_off cv_len sv_denot byte_of_word] in C;
 injection C as <-; cbn [h_mem]; cbn [c_off] in M; rewrite Z.add_0_r in M; exact M.
Qed.
Lemma size_at_leaf {fx : FPState} : forall E ms,
 st_okB zsegs E QE ms -> u E aSZ < 2 ^ 31 -> bv_unsigned (getr (ms_regs ms) 10%bv) = u E aSZ.
Proof.
intros E ms HS Hsz. pose proof HS as ((HF & _) & _).
pose proof (st_okF_regs_ok zsegs E _ ms HF) as RR.
transitivity (bv_unsigned (sv_denot E (SExt true 32 (SOff aSZ 0))));
 [f_equal; rewrite <- value_in_QE; exact (RR 10%bv)|].
pose proof (u_range E aSZ) as R. rewrite ZBr.u_den. cbn [ZBr.zden].
unfold zext_low. cbv beta iota zeta. rewrite Z.add_0_r, !zc_u.
change (2 ^ Z.of_N 32) with (2 ^ 32).
rewrite Z.mod_small by (clear - R Hsz; lia).
rewrite swrap32_small by (clear - R Hsz; lia). rewrite !zc_u. reflexivity.
Qed.
End NativeWorldImage.
