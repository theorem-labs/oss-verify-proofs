From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZScalar.
(* SCRATCH, runtime receipt pending. Contract-precondition entry lift with an explicit OPEN alias-separation obligation. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZBr ZEng ZImpl1 ZEntry ZStack ZSpec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02 OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.ZAllocator.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem Fpu.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP09 YP0l YP02 YO0f YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d YL08 FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import EngBase LibEntry FnBaseH ExtBDef ExtBSnd.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang LibBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Spec.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.PreP OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.CanonWX.
Import ListNotations.
Open Scope Z_scope.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Section r. Context {rc : RunCeil}.
Let API := @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.ZAllocator.tgt_API native_image_ctx rc.
Theorem entry_from_contract {fx : FPState} : forall L A regs mem md c f g p sz w ht d,
 fc_pre (to_fc API S_zero12v) (FS fx L A regs mem md) (c,f,g,p,sz,w,ht,d) ->
 exists t, 0 <= t < 2 ^ 32 /\
 st_okB zsegs (h_env regs fp_regs (xs5 w ht d sz t)) ent_inv
  (mkst regs (Z_to_bv 64 ENTRY) mem (seg_rom zsegs)) /\
 (forall i, 40 <= i < 72 -> mem (Z_to_bv 64 (spZ regs - 176 + i)) <> None).
Proof.
intros L A regs mem md c f g p sz w ht d Hpre.
pose proof Hpre as ((Hfrm & Harg & Hcp) & Hfp & Hy).
cbn [s_fx s_L s_A s_regs s_mem s_md hs h_L h_A h_mem h_md sc_stk sc_a sc_fp sc_pre S_zero12v] in Hfrm, Harg, Hcp, Hfp, Hy.
destruct Hy as (H3 & HD & HR & DT).
change (c + 32 <= p + 24 \/ p + 36 <= c + 28) in DT.
pose proof (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.PreP.cpreF3_cpreF _ _ _ _ H3) as H1.
unfold Dinv_z in HD. cbn [OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.CanonWX.lnk4] in HD.
destruct HD as ((t & Rt & Ht) & _).
exists t. split; [exact Rt|]. split.
- apply (ZEntry.ent_lift_a API GB_STK PAD_z L A regs mem md c f g p sz w ht d t STK_Z Hfrm Harg Hcp).
  + change (176 <= 8800). scalar_lia.
  + intros x [Hx|Hx]; apply Hfp.
    * left. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.CanonWX.canon_fp. left. exact Hx.
    * right. exact Hx.
  + exact Rt.
  + exact Ht.
  + exact DT.
  + unfold PAD_z. scalar_lia.
  + exact H1.
- exact (entry_stack_present API STK_Z L A regs mem md Hcp ltac:(change (176 <= 8800); scalar_lia)).
Qed.
End r.
End NativeWorldImage.
