(* Experiment 10: the post-call state after av_image_fill_linesizes COMPUTED by ReEntry.post_bx from the call leaf
   Lcont (no hand-written invariant), and the engine run from it to the memset call. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP02 YP0l YP0k YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd EngBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import Gb2Eng Gb2Eng2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReEntry.
Import ListNotations.
Open Scope Z_scope.

(* fresh atoms: 200 + i = returned register i; 232 = linesize[0], 233 = linesize[1] = linesize[2], 234 = codec_id *)
Definition K1 : nat := 200.
Definition cs1 : list (list (Z * Z) * list chunk) := [([], []); ([], []); ([], [])].
Definition nr1 : smem :=
  [YP09.mkRegion (Some 29%nat) 24 28 24 24 [mkChunk 24 (CVal 4 (SOff 234 0))];
   YP09.mkRegion (Some 28%nat) 0 104 0 104
     [mkChunk 64 (CVal 4 (SOff 232 0)); mkChunk 68 (CVal 4 (SOff 233 0)); mkChunk 72 (CVal 4 (SOff 233 0)); mkChunk 76 (CVal 4 (SLit 0))];
   YP09.mkRegion (Some 28%nat) 184 216 184 216 []].
Definition nfa1 : list (nat * afact) :=
  [(210%nat, mkAF 0 0 0); (28%nat, mkAF 4096 (2^47) 0); (232%nat, mkAF 32 32768 4); (233%nat, mkAF 16 16384 4); (234%nat, mkAF 34 (2^31 - 1) 0)].
Definition P1 : bx := post_bx Lcont CA_fgb2_p0e4 K1 cs1 nr1 nfa1.
Section run. Context {fx : FPState}.
Definition m1 (segs : list Segment) : list bx := Eval vm_compute in match exploreB nsegs ftbl 400 [CA_memset; CA_av_image_fill_plane_sizes; FG_RET] 4 P1 with Some l => l | None => [] end.
End run.
Definition M1 : bx := nth 0 (m1 []) P1.
Section eqs. Context {fx : FPState}. Variable segs : list Segment.
Lemma m1_eq : exploreB segs ftbl 400 [CA_memset; CA_av_image_fill_plane_sizes; FG_RET] 4 P1 = Some [M1]. Proof. vm_compute. reflexivity. Qed.
End eqs.
Lemma P1_atoms : ss_atoms_ltF K1 (bss Lcont) = true. Proof. vm_compute. reflexivity. Qed.
Lemma P1_wf : regions_wf (post_mem (ss_mem (bss Lcont)) cs1 ++ nr1) = true. Proof. vm_compute. reflexivity. Qed.
