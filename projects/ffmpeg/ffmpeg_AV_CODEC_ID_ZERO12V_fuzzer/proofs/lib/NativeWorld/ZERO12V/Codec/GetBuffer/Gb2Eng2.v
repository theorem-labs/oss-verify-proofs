(* Experiment 9: the engine pieces of fuzz_get_buffer2's success path after the budget check.
   s1_inv  at 0x7fb1c (after av_image_fill_linesizes returned 0): frame->linesize[0..3] = ls0 (74), ls12 (75), ls12, 0
           (atoms with 16-byte alignment facts), ctx->codec_id (87, not FFV1), the frame's two writable areas.
           Run (the FFALIGN(linesize, 8) loop) to the call of memset (leaf L1m).
   s2_inv  at 0x7fb84 (after memset(linesize1 + 3, 0, 8)): linesize1[0..3] = ls0, ls12, ls12, 0.
           Run to the call of av_image_fill_plane_sizes (leaf L2f).
   s3_inv  at 0x7fb9c (after it returned 0): size[0..3] = sz0 (76), sz12 (77), sz12, 0.
           Run to the first call of av_buffer_allocz (leaf L3a). *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP02 YP0l YP0k YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd EngBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import Gb2Eng.
Import ListNotations.
Open Scope Z_scope.

Definition stk_base : list chunk :=
  [mkChunk 8 (CVal 4 (SOff 70 0)); mkChunk 12 (CVal 4 (SOff 71 0));
   mkChunk 16 (CVal 4 (SLit 8)); mkChunk 20 (CVal 4 (SLit 8)); mkChunk 24 (CVal 4 (SLit 8)); mkChunk 28 (CVal 4 (SLit 8))] ++
  map (fun j => mkChunk (112 + 8 * Z.of_nat j) (CVal 8 (SOff (61 + j) 0))) (seq 0 8).
Definition gctx3 : YP09.region := YP09.mkRegion (Some 29%nat) 24 140 24 24 [mkChunk 24 (CVal 4 (SOff 87 0)); mkChunk 136 (CVal 4 (SLit 47))].
Definition gfrA (l : list chunk) : YP09.region := YP09.mkRegion (Some 28%nat) 0 104 0 104 l.
Definition gfrB : YP09.region := YP09.mkRegion (Some 28%nat) 184 216 184 216 [].
Definition gglob3 : YP09.region := YP09.mkRegion None CA_alloc_pixels CA_av_cpu_count_printed CA_alloc_pixels CA_max_alloc_pixels
  [mkChunk CA_alloc_pixels (CVal 8 (SOff 72 0)); mkChunk CA_max_alloc_pixels (CVal 8 (SOff 73 0))].
Definition fr_ls : list chunk :=
  [mkChunk 64 (CVal 4 (SOff 74 0)); mkChunk 68 (CVal 4 (SOff 75 0)); mkChunk 72 (CVal 4 (SOff 75 0)); mkChunk 76 (CVal 4 (SLit 0))].
Definition sg_regsXY (x10 x19 : sv) : list sv := map (fun i => match i with 0 => SLit 0 | 10 => x10 | 19 => x19 | _ => SOff (20 + i) 0 end)%nat (seq 0 32).
Definition sg_regsX (x19 : sv) : list sv := sg_regsXY (SLit 0) x19.
Definition sg_regs := sg_regsX (SOff 28 64).
Definition s_facts : facts :=
  mkFacts [(22%nat, mkAF 4096 (2^63) 0); (28%nat, mkAF 4096 (2^47) 0); (29%nat, mkAF 0 (2^47) 0); (70%nat, mkAF 32 16384 0);
           (71%nat, mkAF 16 16384 0); (74%nat, mkAF 32 32768 4); (75%nat, mkAF 16 16384 4); (87%nat, mkAF 34 (2^31 - 1) 0)] [] [].
Definition s1_inv : bx := BX (SX (mkSST CA_fgb2_p0e4 sg_regs frs
  [YP09.mkRegion (Some 22%nat) 8 176 8 112 stk_base; gctx3; gfrA fr_ls; gfrB; gglob3] None s_facts) (XS [] [])) [] [] [] 200.
Definition ls1 : list chunk := [mkChunk 80 (CVal 8 (SOff 74 0)); mkChunk 88 (CVal 8 (SOff 75 0)); mkChunk 96 (CVal 8 (SOff 75 0)); mkChunk 104 (CVal 8 (SLit 0))].
Definition s2_inv : bx := BX (SX (mkSST CA_fgb2_p14c (sg_regsXY (SOff 30 0) (SOff 28 76)) frs
  [YP09.mkRegion (Some 22%nat) 8 176 8 112 (ls1 ++ stk_base); gctx3; gfrA fr_ls; gfrB; gglob3] None s_facts) (XS [] [])) [] [] [] 200.
Definition szs : list chunk := [mkChunk 48 (CVal 8 (SOff 76 0)); mkChunk 56 (CVal 8 (SOff 77 0)); mkChunk 64 (CVal 8 (SOff 77 0)); mkChunk 72 (CVal 8 (SLit 0))].
Definition s3_facts : facts :=
  mkFacts (f_atoms s_facts ++ [(76%nat, mkAF 1 (2^31) 0); (77%nat, mkAF 1 (2^31) 0)]) [] [].
Definition s3_inv : bx := BX (SX (mkSST CA_fgb2_p164 (sg_regsX (SOff 22 48)) frs
  [YP09.mkRegion (Some 22%nat) 8 176 8 112 (szs ++ ls1 ++ stk_base); gctx3; gfrA fr_ls; gfrB; gglob3] None s3_facts) (XS [] [])) [] [] [] 200.

Section run. Context {fx : FPState}.
Definition l1 (segs : list Segment) : list bx := Eval vm_compute in match exploreB nsegs ftbl 400 [CA_memset; CA_av_image_fill_plane_sizes; FG_RET] 4 s1_inv with Some l => l | None => [] end.
Definition l2 (segs : list Segment) : list bx := Eval vm_compute in match exploreB nsegs ftbl 400 [CA_av_image_fill_plane_sizes; CA_av_buffer_allocz; CA_av_buffer_alloc; FG_RET] 4 s2_inv with Some l => l | None => [] end.
Definition l3 (segs : list Segment) : list bx := Eval vm_compute in match exploreB nsegs ftbl 400 [CA_av_buffer_allocz; CA_av_buffer_alloc; CA_av_frame_unref; FG_RET] 4 s3_inv with Some l => l | None => [] end.
End run.
Definition L1m : bx := nth 0 (l1 []) s1_inv.
Definition L2f : bx := nth 0 (l2 []) s2_inv.
Definition L3a : bx := nth 0 (l3 []) s3_inv.
Section eqs. Context {fx : FPState}. Variable segs : list Segment.
Lemma l1_eq : exploreB segs ftbl 400 [CA_memset; CA_av_image_fill_plane_sizes; FG_RET] 4 s1_inv = Some [L1m]. Proof. vm_compute. reflexivity. Qed.
Lemma l2_eq : exploreB segs ftbl 400 [CA_av_image_fill_plane_sizes; CA_av_buffer_allocz; CA_av_buffer_alloc; FG_RET] 4 s2_inv = Some [L2f]. Proof. vm_compute. reflexivity. Qed.
Lemma l3_eq : exploreB segs ftbl 400 [CA_av_buffer_allocz; CA_av_buffer_alloc; CA_av_frame_unref; FG_RET] 4 s3_inv = Some [L3a]. Proof. vm_compute. reflexivity. Qed.
End eqs.
