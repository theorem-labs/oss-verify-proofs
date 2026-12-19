(* SPDX-License-Identifier: MIT *)
(* Fg2EngHP: PROVED (phased run lemmas).
   Content: the phased success run of fuzz_get_buffer2 over Fg2EngP.
   Template of the three-plane buffer-path set ffgb3 (ProofKit, FFmpeg/Composition/Ffgb3), rendered into a decoder
   root by stage_canon.py --set ffgb3 as theories/Harness/NativeExecution/Ffgb3/Fg2EngHP.v (logical
   NativeWorld.Exp.Ffgb3.Fg2EngHP); substitutions ZERO12V_fuzzer / ZERO12V only.  Requires the decode-rule set canon rendered
   in the same root (GbFmt, Fg2SpecP, FfgbP, FfgbEP) and the decoder-local NativeWorld.Exp.Canon.Params.
   Descends from CLJR (in-progress-proofs/ffmpeg-cljr-main) theories/Harness/NativeExecution/Fg2EngH411.v;
   generator chain: hand-generalised in runs/x3-generic-chain; byte-identical through runs/ffgb-generic2/scripts/gen_x3c.py (planes_differ01/02 widening).
   Template made by runs/ffgb-template/scripts/mk_templates.py.  Comments below that name format 7 / codec 36 / 411
   are inherited from the CLJR text and describe its format-7 instance.
   Checked: Dune build at format 7 (CLJR) in a private root copy; scratch compiles at formats 75 and 0 on the R210
   image.  No Admitted / Axiom; end theorems assume only the Rocq primitives and Classical_Prop.classic. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP02 YP0l YP0k YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import FStep YAddr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBWin ExtBLoop ExtBFrame FnBaseH ReEntry.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import Params.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import Fg2EngP.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
From OSSVerify.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.images Require Plain.
Import ListNotations.
Open Scope Z_scope.
Local Notation ztbl := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl (only parsing).

Definition set_mem (S : bx) (R : smem) : bx :=
  match S with BX (SX ss x) d w n fl =>
    BX (SX (mkSST (ss_pc ss) (ss_regs ss) (ss_fregs ss) R (ss_resv ss) (ss_facts ss)) x) d w n fl end.

(** ---------- P0 ---------- *)
Definition hctx0 : region := mkRegion (Some 10%nat) 12 140 12 12
  [mkChunk 12 (CVal 4 (SLit 0)); mkChunk 16 (CVal 8 (SOff 200 0)); mkChunk 24 (CVal 4 (SLit CODEC)); mkChunk 136 (CVal 4 (SLit FMT))].
Definition hregs0 : smem := [fstk; hctx0; fcod; ffr].
Definition hs0 : bx := BX (SX (mkSST CA_fgb2 h_regs h_fregs hregs0 None fs_facts) (XS [] [])) [] [] [] 210.
Definition ST0 : list Z := [CA_avcodec_align_dimensions2; CA_fgb2_p234; CA_avcodec_default_get_buffer2; CA_av_buffer_allocz; CA_av_buffer_alloc; CA_av_frame_unref].
Definition l0 : list bx := Eval vm_compute in match exploreB Plain.M.loaded_segments ztbl 2000 ST0 8 hs0 with Some l => l | None => [] end.
Definition Q0 : bx := nth 0 l0 hs0.
Lemma l0_eq : l0 = [Q0]. Proof. vm_compute. reflexivity. Qed.

(** ---------- P1 ---------- *)
Definition hctxB : region := mkRegion (Some 10%nat) 24 140 24 24 [mkChunk 24 (CVal 4 (SLit CODEC)); mkChunk 136 (CVal 4 (SLit FMT))].
Definition hctxL : region := mkRegion (Some 10%nat) 720 724 720 720 [mkChunk 720 (CVal 4 (SLit 0))].
Definition hs1 : bx := set_mem Q0 [nth 0 (ss_mem (bss Q0)) fstk; hctxB; hctxL; fdesc; fjt].
Definition ST1 : list Z := [CA_fgb2_p0a8; CA_fgb2_p234; CA_avcodec_default_get_buffer2; CA_av_buffer_allocz; CA_av_buffer_alloc; CA_av_frame_unref].
Definition l1 : list bx := Eval vm_compute in match exploreB Plain.M.loaded_segments ztbl 2000 ST1 8 hs1 with Some l => l | None => [] end.
Definition Q1 : bx := nth 0 l1 hs1.
Lemma l1_eq : l1 = [Q1]. Proof. vm_compute. reflexivity. Qed.

(** ---------- P2 ---------- *)
Definition hs2 : bx := set_mem Q1 [nth 0 (ss_mem (bss Q1)) fstk; hctxB; ffrA; ffrB; fglob; fdesc; fjt].
Definition l2 : list bx := Eval vm_compute in match exploreB Plain.M.loaded_segments ztbl 2000 SA_STOPS 8 hs2 with Some l => l | None => [] end.
Definition HF : bx := nth 0 l2 hs2.   (* the refusal ret *)
Definition HB1 : bx := nth 1 l2 hs2.  (* the first call of av_buffer_allocz *)
Lemma l2_eq : l2 = [HF; HB1]. Proof. vm_compute. reflexivity. Qed.

(** ---------- the three av_buffer_allocz calls and the ret ---------- *)
Definition hcs_first : list (list (Z * Z) * list chunk) :=
  [([(- FG2_STK0, -176)], []); ([(28, 140)], []); ([], []); ([], []); ([], []);
   ([(PIXDESC, PIXDESC + 112)], []); ([(AL_JT, AL_JT + 4)], [])].
(* after the first call the jump-table entry region (no chunks left) is dropped at every call: it lies in a static
   region of the allocator image, so the allocator contract does not keep its bytes *)
Definition hcs_n (n : nat) : list (list (Z * Z) * list chunk) :=
  [([(- FG2_STK0, -176)], []); ([], []); ([], []); ([], []); ([], []); ([], []); ([(AL_JT, AL_JT + 4)], [])] ++ repeat ([], []) n.
Definition HPB1 : bx := post_bx HB1 CA_fgb2_p194 K1 hcs_first (buf_regs_t (K1 + 10) (K1 + 32) (K1 + 33) (areg HB1)) (nfa K1).
Definition lh1 : list bx := Eval vm_compute in match exploreB Plain.M.loaded_segments ztbl 2000 SB_STOPS 8 HPB1 with Some l => l | None => [] end.
Definition HB2 : bx := nth 0 lh1 HPB1.
Lemma lh1_eq : lh1 = [HB2]. Proof. vm_compute. reflexivity. Qed.
Definition HPB2 : bx := post_bx HB2 CA_fgb2_p194 K2 (hcs_n 2) (buf_regs_t (K2 + 10) (K2 + 32) (K2 + 33) (areg HB2)) (nfa K2).
Definition lh2 : list bx := Eval vm_compute in match exploreB Plain.M.loaded_segments ztbl 2000 SB_STOPS 8 HPB2 with Some l => l | None => [] end.
Definition HB3 : bx := nth 0 lh2 HPB2.
Lemma lh2_eq : lh2 = [HB3]. Proof. vm_compute. reflexivity. Qed.
Definition HPB3 : bx := post_bx HB3 CA_fgb2_p194 K3 (hcs_n 4) (buf_regs_t (K3 + 10) (K3 + 32) (K3 + 33) (areg HB3)) (nfa K3).
Definition lhc : list bx := Eval vm_compute in match exploreB Plain.M.loaded_segments ztbl 2000 SB_STOPS 8 HPB3 with Some l => l | None => [] end.
Definition HC : bx := nth 0 lhc HPB3.
Lemma lhc_eq : lhc = [HC]. Proof. vm_compute. reflexivity. Qed.
