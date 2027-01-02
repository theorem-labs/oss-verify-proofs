(* Experiment 11: the generic RETURN-LEAF lemma for FnInv.FI.  At an engine state whose pc holds `ret`, with the
   callee-saved registers and ra denoting the entry values, FI gives the function's standard return: ret_std (FP state,
   callee-saved registers, MR), the scratch area writable, and memory outside scratch / W / the exempt set equal to
   the entry memory.  Generic in the function, its table, W and the exempt set. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From LinuxProcessSemantics.Common Require Import PropExec FPSteps Hoare.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep YO05 YO03 YO0j YO0m YO0o YO09 YO04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBLoop ExtBFrame.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import FnBaseH.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import CallSiteK.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReEntry.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import MRUser FnInv.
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
Variable tbl : ctable.
Hypothesis TBL : table_ok zsegs tbl.

Lemma ret_step_t {fx : FPState} : forall E S ms, st_okF zsegs E S ms -> ss_resv S = None ->
  clookup tbl (ss_pc S) = Some 0x8067 -> ret_ok (getr (ms_regs ms) 1) ->
  msteps zsegs ms (@mkst (fp_of ms) (ms_regs ms) (getr (ms_regs ms) 1) (ms_mem ms) (seg_rom zsegs)).
Proof.
intros E S ms HS Hrv Hl Hret.
pose proof (st_okF_mkst zsegs E S ms HS Hrv) as Hms.
assert (Hf : fetch_word zsegs (Z_to_bv 64 (ss_pc S)) = Some (0x00008067%bv : bv 32)).
{ rewrite <- (Z_to_bv_bv_unsigned 32 (0x00008067%bv : bv 32)). apply TBL. exact Hl. }
assert (Hst : RiscvSemantics.step zsegs ms = MachineOk (@mkst (fp_of ms) (ms_regs ms) (getr (ms_regs ms) 1) (ms_mem ms) (seg_rom zsegs))).
{ rewrite Hms at 1. rewrite (@step_jalr_x0 (fp_of ms) zsegs (ms_regs ms) _ (ms_mem ms) (seg_rom zsegs) _ 1%bv 0%bv (getr (ms_regs ms) 1) Hf
    ltac:(reflexivity) OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.decode_ret eq_refl).
  change (bv_signed (0%bv : bv 12)) with 0. unfold ret_ok in Hret. rewrite Hret. reflexivity. }
pose proof HS as (_ & _ & Ssv & _).
eapply mst_step; [exact Ssv | exact Hst | apply mst_refl].
Qed.

Variables (s0 : fstate) (E0 : env) (k0 : nat) (stk : Z) (W : Z -> Prop) (Ex : layout -> astate -> Z -> Prop).

Theorem FI_ret : forall L A md E S ms (Q : config -> Prop),
  FI API s0 E0 k0 stk W Ex L A md E S ms ->
  clookup tbl (ss_pc (bss S)) = Some 0x8067 -> ss_resv (bss S) = None ->
  sv_denot E (sr_get (ss_regs (bss S)) 1%bv) = getr (s_regs s0) 1%bv -> ret_ok (getr (s_regs s0) 1%bv) ->
  (forall r, callee_saved r -> sv_denot E (sr_get (ss_regs (bss S)) (Z_to_bv 5 r)) = getr (s_regs s0) (Z_to_bv 5 r)) ->
  m_halted md = None -> m_vm_lazy md = [] ->
  (forall s', s_L s' = L -> s_A s' = A -> s_md s' = md -> s_mem s' = ms_mem ms -> s_regs s' = ms_regs ms -> ret_std API s0 s' ->
     (forall x, scratch_k B stk (s_regs s0) x -> writable_at zsegs (s_mem s') x) ->
     (forall x, W x -> writable_at zsegs (s_mem s') x) ->
     (forall a, 0 <= a < 2 ^ 64 -> ~ scratch_k B stk (s_regs s0) a -> ~ W a -> ~ Ex L A a ->
        mbyte zsegs (s_mem s') a = mbyte zsegs (s_mem s0) a /\ (writable_at zsegs (s_mem s0) a <-> writable_at zsegs (s_mem s') a)) ->
     Q (f_at (getr (s_regs s0) 1%bv) s')) ->
  SR zsegs (mkCfg ms md) Q.
Proof.
intros L A md E S ms Q (HS & Hag & HMR & Hout & Hscr & HW & Hfrm & Hfr) Hl Hrv Hra Hret Hcs Hh Hlz K.
pose proof HS as ((HF & _) & _). pose proof (st_okF_regs_ok zsegs E _ ms HF) as R.
assert (G1 : getr (ms_regs ms) 1%bv = getr (s_regs s0) 1%bv) by (rewrite (R 1%bv); exact Hra).
assert (Hret1 : ret_ok (getr (ms_regs ms) 1)) by (rewrite G1; exact Hret).
pose proof (@ret_step_t (fp_of ms) E (bss S) ms HF Hrv Hl Hret1) as Hm.
apply (SR_msteps zsegs _ _ md _ Hh Hlz Hm). apply SR_ret. rewrite G1.
apply (K (FS (fp_of ms) L A (ms_regs ms) (ms_mem ms) md) eq_refl eq_refl eq_refl eq_refl eq_refl).
- split; [split|split].
  + exact Hfrm.
  + intros r. exact (Hfr r).
  + intros r Hr. cbn [s_regs]. rewrite (R (Z_to_bv 5 r)). exact (Hcs r Hr).
  + exact HMR.
- exact Hscr.
- exact HW.
- exact Hout.
Qed.
End c.
End NativeWorldImage.
Print Assumptions FI_ret.
