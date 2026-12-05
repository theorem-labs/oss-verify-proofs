(* SCRATCH, runtime receipt pending. Concrete body and success tail through the real RET; not the decode contract. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZBr ZEng ZCov ZFrame ZImpl1 ZGbLift ZEpi ZBoundary ZSuccess ZBodyJoin ZReturn.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang LibBase.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem Fpu.
From LinuxProcessSemantics.Common Require Import PropExec FPSteps Hoare.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK14 YK11 YK0h YK0i YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0f.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d YL08 FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import EngBase LibEntry FnBaseH ExtBDef ExtBSnd ExtBFrame ExtBLoop.
Import ListNotations.
Open Scope Z_scope.

Lemma pro_rs13 : forall regs fr sv pv dat n, In n epi_atoms13 ->
 ew (env_pro regs fr sv pv dat) n = ew (env_rs13 regs fr sv) n.
Proof.
intros regs fr sv pv dat n Hn. unfold epi_atoms13 in Hn. apply in_app_iff in Hn as [Hn|Hn].
- cbn [In] in Hn. repeat (destruct Hn as [<-|Hn]; [reflexivity|]). destruct Hn.
- cbn [seq In] in Hn. repeat (destruct Hn as [<-|Hn]; [reflexivity|]). destruct Hn.
Qed.
Lemma epi_in_base : forall n, In n epi_atoms13 -> In n base_ps.
Proof.
intros n Hn. assert (forallb (fun n => existsb (Nat.eqb n) base_ps) epi_atoms13 = true) as C by (vm_compute; reflexivity).
exact (inb_ok n base_ps (In_forallb _ _ _ C Hn)).
Qed.
Section ck. Context {fx : FPState}.
Lemma success_shape : epi_regs_of (ss_regs (bss QE)) = epi_pat13 /\
 ss_resv (bss QE) = None /\ ss_pc (bss QE) = RET_PC /\ ss_fregs (bss QE) = frs /\
 sr_get (ss_regs (bss QE)) 1%bv = SOff 73 0 /\
 sr_get (ss_regs (bss QE)) 10%bv = SExt true 32 (SOff aSZ 0).
Proof. vm_compute. repeat split. Qed.
End ck.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Theorem success_return {fx : FPState} : forall regs0 regs2 fr0 pv dat ms,
 PostGB zsegs (env_pro regs2 fp_regs (sv13 regs0) pv dat) ms ->
 (forall r, In r [3;4] -> getr regs2 (Z_to_bv 5 r) = getr regs0 (Z_to_bv 5 r)) ->
 spZ regs2 + 176 = spZ regs0 ->
 (forall r, reg_get fp_regs r = reg_get fr0 r) -> ret_ok (getr regs0 1%bv) ->
 exists ms',
 msteps zsegs ms (@mkst (fp_of ms') (ms_regs ms') (getr regs0 1%bv) (ms_mem ms') (seg_rom zsegs)) /\
 regs_preserved regs0 (ms_regs ms') /\
 (forall r, reg_get (ms_fregs ms') r = reg_get fr0 r) /\
 frE (env_pro regs2 fp_regs (sv13 regs0) pv dat) (ms_mem ms) (ms_mem ms').
Proof.
intros regs0 regs2 fr0 pv dat ms H CS SP FF HR.
set (E := env_pro regs2 fp_regs (sv13 regs0) pv dat) in *.
destruct (success_tail zsegs ZTbl.dtbl_ok_z body_provider E ms H)
 as (ms3 & E3 & M3 & S3 & A3 & F3).
assert (EV : forall n, In n epi_atoms13 -> ew E3 n = ew (env_rs13 regs2 fp_regs (sv13 regs0)) n).
{ intros n Hn. rewrite (A3 n (epi_in_base n Hn)). exact (pro_rs13 _ _ _ _ _ n Hn). }
pose proof success_shape as (PAT & RV & PC & FP & RA & _).
destruct (finish_leaf E3 QE ms3 regs0 regs2 fr0 fp_regs S3 PAT RV PC FP RA EV CS SP FF HR) as (MR & REG & FREG).
exists ms3. split; [exact (msteps_trans zsegs _ _ _ M3 MR)|].
split; [exact REG|]. split; [exact FREG|exact F3].
Qed.
End NativeWorldImage.
