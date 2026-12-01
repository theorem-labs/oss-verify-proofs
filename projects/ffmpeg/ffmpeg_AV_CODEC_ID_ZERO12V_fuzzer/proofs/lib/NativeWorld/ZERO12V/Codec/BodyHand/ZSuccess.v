(* SCRATCH, runtime receipt pending. Conditional composition from exact PostGB to the success RET leaf. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Fpu.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP09 YP02 YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import EngBase ExtBDef ExtBSnd ExtBFrame ExtBLoop.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZBr ZEng ZCov ZFrame ZInv ZLoop ZEpi ZBoundary.
Import ListNotations.
Open Scope Z_scope.

Section s. Context {fx : FPState}.
Variable segs : list Segment.
Hypothesis Htbl : table_ok segs dtbl.
Hypothesis body_from_gb : forall E ms, PostGB segs E ms -> got_res segs E ms.
Lemma base_lt200 : forall n, In n base_ps -> (n < 200)%nat.
Proof.
intros n H. assert (forallb (fun n => Nat.ltb n 200) base_ps = true) as C by (vm_compute; reflexivity).
apply Nat.ltb_lt. exact (In_forallb _ _ _ C H).
Qed.
Theorem success_tail : forall E ms, PostGB segs E ms ->
 exists ms' E', msteps segs ms ms' /\ st_okB segs E' QE ms' /\
 agree_on base_ps E E' /\ frE E (ms_mem ms) (ms_mem ms').
Proof.
intros E ms H.
destruct (body_from_gb E ms H) as (ms1 & E1 & M1 & A1 & F1 & S1 & G1).
destruct (epi_step segs Htbl E1 ms1 S1) as (ms2 & E2 & M2 & S2 & A2 & F2).
assert (A12 : agree_on base_ps E1 E2).
{ intros n Hn. exact (proj1 A2 n (base_lt200 n Hn)). }
exists ms2, E2. split; [exact (msteps_trans segs _ _ _ M1 M2)|].
split; [exact S2|]. split; [exact (agree_trans _ _ _ _ A1 A12)|].
eapply frE_trans; [exact F1|].
apply (frE_agree base_ps E1 E _ _ (fun n Hn => eq_sym (A1 n Hn))); [vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|exact F2].
Qed.
End s.
