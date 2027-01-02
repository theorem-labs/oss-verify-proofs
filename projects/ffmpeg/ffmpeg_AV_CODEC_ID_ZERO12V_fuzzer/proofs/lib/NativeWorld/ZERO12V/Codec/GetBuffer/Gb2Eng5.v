(* Experiment 11: the state after av_image_fill_plane_sizes (computed by post_bx from the call leaf M2: the sizes
   array at stack offsets 48..80 replaced by sz0 (atom 360), sz12 (361), sz12, 0; a0 = 0), and the run to the first
   av_buffer_allocz call. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP02 YP0l YP0k YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd EngBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import Gb2Eng Gb2Eng2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReEntry.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import Gb2Eng3 Gb2Eng4.
Import ListNotations.
Open Scope Z_scope.

Definition K3 : nat := 328.
Definition cs3 : list (list (Z * Z) * list chunk) :=
  [([(48, 80)], [mkChunk 48 (CVal 8 (SOff 360 0)); mkChunk 56 (CVal 8 (SOff 361 0)); mkChunk 64 (CVal 8 (SOff 361 0));
                 mkChunk 72 (CVal 8 (SLit 0))]); ([], []); ([], []); ([], []); ([], []); ([], [])].
Definition nfa3 : list (nat * afact) := [(338%nat, mkAF 0 0 0); (360%nat, mkAF 1 (2 ^ 28) 0); (361%nat, mkAF 1 (2 ^ 28) 0)].
Definition P3 : bx := post_bx M2 CA_fgb2_p164 K3 cs3 [] nfa3.
Section run. Context {fx : FPState}.
Definition m3 (segs : list Segment) : list bx := Eval vm_compute in match exploreB nsegs ftbl 400 [CA_av_buffer_allocz; CA_av_buffer_alloc; CA_av_frame_unref; FG_RET] 4 P3 with Some l => l | None => [] end.
End run.
Definition M3 : bx := nth 0 (m3 []) P3.
Section eqs. Context {fx : FPState}. Variable segs : list Segment.
Lemma m3_eq : exploreB segs ftbl 400 [CA_av_buffer_allocz; CA_av_buffer_alloc; CA_av_frame_unref; FG_RET] 4 P3 = Some [M3]. Proof. vm_compute. reflexivity. Qed.
End eqs.
Lemma P3_atoms : ss_atoms_ltF K3 (bss M2) = true. Proof. vm_compute. reflexivity. Qed.
Lemma P3_wf : regions_wf (post_mem (ss_mem (bss M2)) cs3 ++ []) = true. Proof. vm_compute. reflexivity. Qed.
