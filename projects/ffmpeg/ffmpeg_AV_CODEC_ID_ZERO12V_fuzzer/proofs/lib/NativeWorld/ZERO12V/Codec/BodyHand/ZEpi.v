(* SCRATCH, runtime receipt pending. ZERO12V got-state to RET-leaf segment, 176-byte frame. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK1b YP0m YP0e YP09 YP02 YP0l YP0k YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBWin ExtBLoop ExtBBridge ExtBFrame.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import EngBase LibEntry.
Import ListNotations.
Open Scope Z_scope.

From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZBr ZEng ZFrame ZCov.
Definition QE : bx := nth 0 epiLeaves got_inv.
Section ck. Context {fx : FPState}.
Lemma epi_ok : epiLeaves = [QE] /\ bx_fl got_inv = 200%nat /\
 sk_lt 200 (skB got_inv) (xbB got_inv) = true /\ fr_chk got_inv = true /\
 ss_pc (bss QE) = RET_PC /\ ss_resv (bss QE) = None /\ ss_fregs (bss QE) = frs.
Proof. vm_compute. repeat split. Qed.
End ck.
Section s. Context {fx : FPState}.
Variable segs : list Segment.
Hypothesis Htbl : table_ok segs dtbl.
Theorem epi_step : forall E ms, st_okB segs E got_inv ms ->
 exists ms1 E1, msteps segs ms ms1 /\ st_okB segs E1 QE ms1 /\ env_agree 200 E E1 /\
 frE E (ms_mem ms) (ms_mem ms1).
Proof.
intros E ms HS. pose proof epi_ok as (LD & FL & SK & FC & _).
rewrite <- FL in SK.
destruct (exploreB_frame segs dtbl Htbl _ _ _ got_inv _ E ms (epiE_eq segs) HS SK)
 as (L & ms1 & E1 & HL & Hm & HS1 & HA1 & _ & _ & _ & Hf).
rewrite FL in HA1. rewrite LD in HL. destruct HL as [<-|[]].
exists ms1, E1. split; [exact Hm|]. split; [exact HS1|]. split; [exact HA1|].
exact (frame_bound segs E got_inv ms _ _ HS FC Hf).
Qed.
End s.
