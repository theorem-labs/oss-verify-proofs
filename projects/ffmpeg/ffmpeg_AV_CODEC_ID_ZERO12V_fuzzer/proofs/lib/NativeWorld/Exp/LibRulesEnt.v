(* SPDX-License-Identifier: MIT *)
(* Engine states and runs for three libavutil functions the harness calls by rule (2026-11-17): the NULL path of
   av_refstruct_unref (0x9c608), av_frame_move_ref (0x9a970) and av_frame_apply_cropping (0x9aab0).  Computation
   only; the contracts and their proofs are in Codec/Link/{RsuNull,MvRef,Crop}.v.  Code: FFmpeg 5ab56a36302c,
   libavutil/{refstruct.c,frame.c}; this binary. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Sites Require Import Zero12vHarness.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP02 YP0l YP0k YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBWin ExtBLoop ExtBFrame EngBase FnBaseH ReEntry.
From LinuxProcessSemantics.LinuxProcessSem Require Import State Run.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Import ListNotations.
Open Scope Z_scope.
Local Notation ztbl := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl (only parsing).

(* ---------- av_refstruct_unref(objp) with *objp = NULL ----------
   0x9c608: 32-byte frame, ra/s0/s1 saved; the 8 bytes at objp read one at a time and or-ed; beq taken at 0x9c670
   to the epilogue at 0x9c6d8; ret at 0x9c6e8. *)
Definition RU_ENTRY : Z := CA_export_av_refstruct_unref.
Definition RU_RET : Z := CA_export_av_refstruct_unref_pe0.
Definition ru_stack : region := mkRegion (Some 2%nat) (-32) 0 (-32) 0 [].
Definition ru_cell : region := mkRegion (Some 10%nat) 0 8 0 0 [mkChunk 0 (CVal 8 (SLit 0))].
Definition ru_inv : bx := BX (SX (mkSST RU_ENTRY h_regs frs [ru_stack; ru_cell] None (mkFacts [] [] [])) (XS [] [])) [] [] [] 210.
Section run. Context {fx : FPState}. Variable segs : list Segment.
Definition ruLeaves : list bx :=
  Eval vm_compute in match exploreB segs ztbl 100 [RU_RET] 4 ru_inv with Some l => l | None => [] end.
End run.
Definition Lru : bx := nth 0 (ruLeaves) ru_inv.
Section eqs. Context {fx : FPState}. Variable segs : list Segment.
Lemma ruE_eq : exploreB segs ztbl 100 [RU_RET] 4 ru_inv = Some [Lru]. Proof. vm_compute. reflexivity. Qed.
End eqs.
Lemma ru_sk_lt : sk_lt 210 (skB ru_inv) (xbB ru_inv) = true. Proof. vm_compute. reflexivity. Qed.
Definition lib_keep : list nat := [1; 2; 3; 4; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%nat.
Lemma Lru_shape :
  ss_pc (bss Lru) = RU_RET /\ ss_resv (bss Lru) = None /\ ss_fregs (bss Lru) = frs /\
  forallb (fun n => sv_eqb (nth n (ss_regs (bss Lru)) (SLit 0)) (SOff n 0)) lib_keep = true /\
  (exists cs, nth_error (ss_mem (bss Lru)) 0 = Some (mkRegion (Some 2%nat) (-32) 0 (-32) 0 cs)).
Proof. vm_compute. repeat split. eexists. reflexivity. Qed.

(* ---------- av_frame_move_ref(dst, src) with src->extended_data == src->data ----------
   0x9a970: 32-byte frame (ra, s0 = src, s1 = dst saved); memcpy(dst, src, 424) called at 0x9a98c (returns to
   0x9a994); ld 96(s0) == s0, so sd s1, 96(s1); memset(src, 0, 424) called at 0x9a9ac (returns to 0x9a9b4); the
   fourteen stores of get_frame_defaults; epilogue; ret at 0x9aa14.
   Three engine segments.  The source's 424 bytes are data stream 0 of the environment (CData chunks), except the
   extended_data cell, which is the pointer atom 11 itself; after memcpy the destination holds the same chunks. *)
Definition MV_ENTRY : Z := CA_export_av_frame_move_ref.
Definition MV_MCPY : Z := CA_export_memcpy.
Definition MV_R1 : Z := CA_export_av_frame_move_ref_p24.
Definition MV_MSET : Z := CA_export_memset.
Definition MV_R2 : Z := CA_export_av_frame_move_ref_p44.
Definition MV_RET : Z := CA_export_av_frame_move_ref_pa4.
Definition mv_copy : list chunk := [mkChunk 0 (CData 0 0 96); mkChunk 96 (CVal 8 (SOff 11 0)); mkChunk 104 (CData 0 104 320)].
Definition mv_stk : region := mkRegion (Some 2%nat) (-32) 0 (-32) 0 [].
Definition mv_dst : region := mkRegion (Some 10%nat) 0 424 0 424 [].
Definition mv_src : region := mkRegion (Some 11%nat) 0 424 0 424 mv_copy.
Definition mv_inv : bx := BX (SX (mkSST MV_ENTRY h_regs frs [mv_stk; mv_dst; mv_src] None (mkFacts [] [] [])) (XS [] [])) [] [] [] 210.
Definition MV_K1 : nat := 210.
Definition MV_K2 : nat := 274.
Definition mv_cs1 : list (list (Z * Z) * list chunk) := [([], []); ([(0, 424)], mv_copy); ([], [])].
Definition mv_cs2 : list (list (Z * Z) * list chunk) := [([], []); ([], []); ([(0, 424)], [mkChunk 0 (CZero 424)])].
Section run. Context {fx : FPState}. Variable segs : list Segment.
Definition mvL1 : list bx := Eval vm_compute in match exploreB segs ztbl 100 [MV_MCPY] 4 mv_inv with Some l => l | None => [] end.
End run.
Definition Mv1 : bx := nth 0 mvL1 mv_inv.
Definition Pv2 : bx := Eval vm_compute in post_bx Mv1 MV_R1 MV_K1 mv_cs1 [] [].
Section run. Context {fx : FPState}. Variable segs : list Segment.
Definition mvL2 : list bx := Eval vm_compute in match exploreB segs ztbl 100 [MV_MSET] 4 Pv2 with Some l => l | None => [] end.
End run.
Definition Mv2 : bx := nth 0 mvL2 mv_inv.
Definition Pv3 : bx := Eval vm_compute in post_bx Mv2 MV_R2 MV_K2 mv_cs2 [] [].
Section run. Context {fx : FPState}. Variable segs : list Segment.
Definition mvL3 : list bx := Eval vm_compute in match exploreB segs ztbl 100 [MV_RET] 4 Pv3 with Some l => l | None => [] end.
End run.
Definition Mv3 : bx := nth 0 mvL3 mv_inv.
Section eqs. Context {fx : FPState}. Variable segs : list Segment.
Lemma mv1_eq : exploreB segs ztbl 100 [MV_MCPY] 4 mv_inv = Some [Mv1]. Proof. vm_compute. reflexivity. Qed.
Lemma mv2_eq : exploreB segs ztbl 100 [MV_MSET] 4 Pv2 = Some [Mv2]. Proof. vm_compute. reflexivity. Qed.
Lemma mv3_eq : exploreB segs ztbl 100 [MV_RET] 4 Pv3 = Some [Mv3]. Proof. vm_compute. reflexivity. Qed.
End eqs.
Lemma Pv2_eq : Pv2 = post_bx Mv1 MV_R1 MV_K1 mv_cs1 [] []. Proof. vm_compute. reflexivity. Qed.
Lemma Pv3_eq : Pv3 = post_bx Mv2 MV_R2 MV_K2 mv_cs2 [] []. Proof. vm_compute. reflexivity. Qed.
