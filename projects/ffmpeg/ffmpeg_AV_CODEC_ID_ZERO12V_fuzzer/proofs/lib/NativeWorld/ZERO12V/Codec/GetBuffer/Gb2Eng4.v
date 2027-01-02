(* Experiment 10: the state after memset(linesize1 + 3, 0, 8), COMPUTED by post_bx from the call leaf M1 (drop the
   8 bytes at stack offset 104, add a zero chunk), and the engine run to the av_image_fill_plane_sizes call. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP02 YP0l YP0k YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd EngBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import Gb2Eng Gb2Eng2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReEntry.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import Gb2Eng3.
Import ListNotations.
Open Scope Z_scope.

Definition K2 : nat := 264.
Definition cs2 : list (list (Z * Z) * list chunk) :=
  [([(104, 112)], [mkChunk 104 (CVal 8 (SLit 0))]); ([], []); ([], []); ([], []); ([], []); ([], [])].
Definition P2 : bx := post_bx M1 CA_fgb2_p14c K2 cs2 [] [].
Section run. Context {fx : FPState}.
Definition m2 (segs : list Segment) : list bx := Eval vm_compute in match exploreB nsegs ftbl 400 [CA_av_image_fill_plane_sizes; CA_av_buffer_allocz; CA_av_buffer_alloc; FG_RET] 4 P2 with Some l => l | None => [] end.
End run.
Definition M2 : bx := nth 0 (m2 []) P2.
Section eqs. Context {fx : FPState}. Variable segs : list Segment.
Lemma m2_eq : exploreB segs ftbl 400 [CA_av_image_fill_plane_sizes; CA_av_buffer_allocz; CA_av_buffer_alloc; FG_RET] 4 P2 = Some [M2]. Proof. vm_compute. reflexivity. Qed.
End eqs.
Lemma P2_atoms : ss_atoms_ltF K2 (bss M1) = true. Proof. vm_compute. reflexivity. Qed.
Lemma P2_wf : regions_wf (post_mem (ss_mem (bss M1)) cs2 ++ []) = true. Proof. vm_compute. reflexivity. Qed.
