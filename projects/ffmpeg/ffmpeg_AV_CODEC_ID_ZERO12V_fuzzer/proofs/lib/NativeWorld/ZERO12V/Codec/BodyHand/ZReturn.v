(* SCRATCH, runtime receipt pending. Execute the real RET and recover the ABI after a thirteen-word restore. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZBr ZEng ZImpl1 ZTbl ZEpi.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang LibBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import FnBaseH.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02 OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d YL08 FStep.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem Fpu.
From LinuxProcessSemantics.Common Require Import PropExec FPSteps Hoare.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK14 YK11 YK0h YK0i YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0f.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import EngBase LibEntry ExtBDef ExtBSnd ExtBFrame ExtBLoop.
Import ListNotations.
Open Scope Z_scope.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Lemma finish_leaf {fx : FPState} : forall E L ms regs0 regs2 fr0 fr2,
 st_okB zsegs E L ms -> epi_regs_of (ss_regs (bss L)) = epi_pat13 ->
 ss_resv (bss L) = None -> ss_pc (bss L) = RET_PC -> ss_fregs (bss L) = frs ->
 sr_get (ss_regs (bss L)) 1%bv = SOff 73 0 ->
 (forall n, In n epi_atoms13 -> ew E n = ew (env_rs13 regs2 fr2 (sv13 regs0)) n) ->
 (forall r, In r [3;4] -> getr regs2 (Z_to_bv 5 r) = getr regs0 (Z_to_bv 5 r)) ->
 spZ regs2 + 176 = spZ regs0 ->
 (forall r, reg_get fr2 r = reg_get fr0 r) -> ret_ok (getr regs0 1%bv) ->
 msteps zsegs ms (@mkst (fp_of ms) (ms_regs ms) (getr regs0 1%bv) (ms_mem ms) (seg_rom zsegs)) /\
 regs_preserved regs0 (ms_regs ms) /\ (forall r, reg_get (ms_fregs ms) r = reg_get fr0 r).
Proof.
intros E L ms regs0 regs2 fr0 fr2 HS HP RV PC FP RA EA CS SP FF HR.
pose proof HS as ((HF & _) & _).
pose proof (st_okF_regs_ok zsegs E _ ms HF) as RR.
pose proof HF as (FR & _).
assert (R1 : getr (ms_regs ms) 1%bv = getr regs0 1%bv).
{ transitivity (sv_denot E (SOff 73 0)); [rewrite <- RA; exact (RR 1%bv)|].
  rewrite denot_off0, EA by (cbn; tauto). reflexivity. }
split.
- rewrite <- R1. apply (ZTbl.ret_step E (bss L) ms HF RV).
  + rewrite PC. vm_compute. reflexivity.
  + rewrite R1. exact HR.
- split.
  + exact (epi_regs13 E L regs0 regs0 regs2 (ms_regs ms) fr2 HP RR EA CS SP).
  + exact (epi_fp13 E L fr0 fr2 (ms_fregs ms) regs2 (sv13 regs0) FR FP EA FF).
Qed.
Section ck. Context {fx : FPState}.
Definition Lrs : bx := nth 0 rsLeaves rs_inv.
Definition Lrf : bx := nth 0 rfLeaves rf_inv.
Lemma refusal_leaves : rsLeaves = [Lrs] /\ rfLeaves = [Lrf].
Proof. vm_compute. split; reflexivity. Qed.
Lemma refusal_shapes : forall L, In L [Lrs; Lrf] ->
 epi_regs_of (ss_regs (bss L)) = epi_pat13 /\ ss_resv (bss L) = None /\
 ss_pc (bss L) = RET_PC /\ ss_fregs (bss L) = frs /\
 sr_get (ss_regs (bss L)) 1%bv = SOff 73 0.
Proof. intros L [<-|[<-|[]]]; vm_compute; repeat split. Qed.
Theorem refusal_run : forall P leaves E ms,
 (P = rs_inv /\ leaves = rsLeaves) \/ (P = rf_inv /\ leaves = rfLeaves) ->
 st_okB zsegs E P ms ->
 exists L ms' E', In L [Lrs; Lrf] /\ msteps zsegs ms ms' /\ st_okB zsegs E' L ms' /\
 env_agree 200 E E' /\ frameS E (skB P) (xbB P) (ms_mem ms) (ms_mem ms').
Proof.
intros P leaves E ms [[-> ->]|[-> ->]] HS.
- destruct (exploreB_frame zsegs dtbl dtbl_ok_z _ _ _ rs_inv _ E ms (rsE_eq zsegs) HS ltac:(vm_compute; reflexivity))
   as (L & ms' & E' & HL & M & S & A & _ & _ & _ & F).
  rewrite (proj1 refusal_leaves) in HL. destruct HL as [<-|[]].
  exists Lrs, ms', E'. split; [first [left; reflexivity|right; left; reflexivity]|].
  split; [exact M|]. split; [exact S|]. split; [exact A|exact F].
- destruct (exploreB_frame zsegs dtbl dtbl_ok_z _ _ _ rf_inv _ E ms (rfE_eq zsegs) HS ltac:(vm_compute; reflexivity))
   as (L & ms' & E' & HL & M & S & A & _ & _ & _ & F).
  rewrite (proj2 refusal_leaves) in HL. destruct HL as [<-|[]].
  exists Lrf, ms', E'. split; [first [left; reflexivity|right; left; reflexivity]|].
  split; [exact M|]. split; [exact S|]. split; [exact A|exact F].
Qed.
Lemma log_error : forall E, sv_denot E (sr_get (ss_regs (bss Lrs)) 10%bv) = Z_to_bv 64 (-1094995529).
Proof. intros E. change (sv_denot E (SLit 18446744072614556087) = Z_to_bv 64 (-1094995529)). cbn [sv_denot]. apply bv_eq. reflexivity. Qed.
Lemma buffer_error_passthrough : forall E, sv_denot E (sr_get (ss_regs (bss Lrf)) 10%bv) = ew E (rA 10).
Proof. intros E. change (sv_denot E (SOff (rA 10) 0) = ew E (rA 10)). apply denot_off0. Qed.
End ck.
End NativeWorldImage.
