(* SPDX-License-Identifier: MIT *)
(* Fg2EngP: DATA + run equations (lemmas checked by computation per format).
   Content: fuzz_get_buffer2's success-run engine data over the record (codec, format,
   descriptor PIXDESC, switch entry AL_JT, FFALIGN(w, 2^WAK), step, chroma shifts) and its run equations; the per-format
   vm_compute of these equations is the per-instance kernel work.
   Template of the three-plane buffer-path set ffgb3 (ProofKit, FFmpeg/Composition/Ffgb3), rendered into a decoder
   root by stage_canon.py --set ffgb3 as theories/Harness/NativeExecution/Ffgb3/Fg2EngP.v (logical
   NativeWorld.Exp.Ffgb3.Fg2EngP); substitutions ZERO12V_fuzzer / ZERO12V only.  Requires the decode-rule set canon rendered
   in the same root (GbFmt, Fg2SpecP, FfgbP, FfgbEP) and the decoder-local NativeWorld.Exp.Canon.Params.
   Descends from CLJR (in-progress-proofs/ffmpeg-cljr-main) theories/Harness/NativeExecution/Fg2Eng411.v (and Targa's Fg2EngG);
   generator chain: hand-generalised in runs/x3-generic-chain, widened in runs/x3b-wider-record; byte-identical through runs/ffgb-generic2/scripts/gen_x3c.py (planes_differ01/02 widening).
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
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
From OSSVerify.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.images Require Plain.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import Params.
Import ListNotations.
Open Scope Z_scope.
Local Notation ztbl := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl (only parsing).

(** ---------- the terms ---------- *)
Definition aw_t : sv := SAlu ALU_AND (SOff 202 (2 ^ WAK - 1)) (SLit (2 ^ 64 - 2 ^ WAK)).      (* FFALIGN(w, 16) *)
Definition ah_t : sv := SAlu ALU_AND (SOff 203 31) (SLit 18446744073709551584).      (* FFALIGN(h, 32) *)
Definition nws (s : Z) : sv := SAlu ALU_SUB (SLit 0) (SAluw ALU_SRA (SAlu ALU_SUB (SLit 0) (SAlu ALU_ADD aw_t (SLit 0))) (SLit s)).
Definition nh0 : sv := SAlu ALU_SUB (SLit 0) (SAluw ALU_SRA (SAlu ALU_SUB (SLit 0) (SAlu ALU_ADD ah_t (SLit 0))) (SLit 0)).
Definition nhv : sv := SAlu ALU_SUB (SLit 0) (SAluw ALU_SRA (SAlu ALU_SUB (SLit 0) (SAlu ALU_ADD ah_t (SLit 0))) (SLit VS)).   (* AV_CEIL_RSHIFT(h', log2_chroma_h) (X3b) *)
Definition IMX : Z := 18446744071562067967.   (* INT_MAX, sign-extended through the high word *)
Definition mws (k s : Z) : sv := SMdw M_MUL (SLit k) (nws s).
Definition lts (s : Z) : sv :=
  SAlu ALU_AND (SAluw ALU_ADD (SAlu ALU_ADD (SExt true 32 (mws STEP s)) (SLit 8)) (SLit (-1))) (SLit 18446744073709551608).
Definition t_ap : sv := SAlu ALU_ADD (SMd M_MUL ah_t aw_t) (SOff 204 0).
Definition fs_conds : list acond :=
  [mkAC BC_NE (SMd M_MUL (lts CS) nhv) (SLit 0);
   mkAC BC_NE (SMd M_MUL (lts 0) (SAlu ALU_ADD ah_t (SLit 0))) (SLit 0);
   mkAC BC_EQ (SMd M_MULHU nhv (lts CS)) (SLit 0);
   mkAC BC_EQ (SMd M_MULHU (SAlu ALU_ADD ah_t (SLit 0)) (lts 0)) (SLit 0);
   mkAC BC_EQ (SExt true 32 (mws 0 0)) (SLit 0);
   mkAC BC_NE (SExt true 32 (mws STEP CS)) (SLit 0);
   mkAC BC_NE (SExt true 32 (mws STEP 0)) (SLit 0);
   mkAC BC_GE (mws 0 0) (SLit 0);
   mkAC BC_GE (SMdw M_DIV (SLit IMX) (nws 0)) (SLit 0);
   mkAC BC_GE (mws STEP CS) (SLit 0);
   mkAC BC_GE (SMdw M_DIV (SLit IMX) (nws CS)) (SLit STEP);
   mkAC BC_NE (SAluw ALU_SRA (SAlu ALU_SUB (SLit 0) (SAlu ALU_ADD aw_t (SLit 0))) (SLit CS)) (SLit 0);
   mkAC BC_GE (mws STEP 0) (SLit 0);
   mkAC BC_GE (SMdw M_DIV (SLit IMX) (nws 0)) (SLit STEP);
   mkAC BC_NE (SAluw ALU_SRA (SAlu ALU_SUB (SLit 0) (SAlu ALU_ADD aw_t (SLit 0))) (SLit 0)) (SLit 0)].

(** ---------- the entry state ---------- *)
Definition FG2_STK0 : Z := 240.
Definition fstk : region := mkRegion (Some 2%nat) (- FG2_STK0) 0 (- FG2_STK0) 0 [].
Definition fctx : region := mkRegion (Some 10%nat) 12 724 12 12
  [mkChunk 12 (CVal 4 (SLit 0)); mkChunk 16 (CVal 8 (SOff 200 0)); mkChunk 24 (CVal 4 (SLit CODEC)); mkChunk 136 (CVal 4 (SLit FMT));
   mkChunk 720 (CVal 4 (SLit 0))].
Definition fcod : region := mkRegion (Some 200%nat) 24 25 24 24 [mkChunk 24 (CVal 1 (SLit 2))].
Definition ffrA : region := mkRegion (Some 11%nat) 0 104 0 104 [].
Definition ffr : region := mkRegion (Some 11%nat) 104 112 104 104 [mkChunk 104 (CVal 4 (SOff 202 0)); mkChunk 108 (CVal 4 (SOff 203 0))].
Definition ffrB : region := mkRegion (Some 11%nat) 184 208 184 208 [].
Definition fglob : region := mkRegion None CA_alloc_pixels (CA_alloc_pixels + 16) CA_alloc_pixels (CA_alloc_pixels + 8)
  [mkChunk CA_alloc_pixels (CVal 8 (SOff 204 0)); mkChunk CA_max_alloc_pixels (CVal 8 (SOff 205 0))].
Definition fdesc : region := mkRegion None PIXDESC (PIXDESC + 112) PIXDESC PIXDESC
  [mkChunk PIXDESC (CImg 112)].
Definition fjt : region := mkRegion None AL_JT (AL_JT + 4) AL_JT AL_JT [mkChunk AL_JT (CImg 4)].
Definition fregs0 : smem := [fstk; fctx; fcod; ffrA; ffr; ffrB; fglob; fdesc; fjt].
Definition fs_facts : facts :=
  mkFacts [(2%nat, mkAF 8544 (2 ^ 63 - 1) 4); (200%nat, mkAF 4096 (2^47) 0); (202%nat, mkAF 1 (2 ^ 24) 0); (203%nat, mkAF 1 (2 ^ 24) 0)]
    fs_conds [].
Definition fs0 : bx := BX (SX (mkSST CA_fgb2 h_regs h_fregs fregs0 None fs_facts) (XS [] [])) [] [] [] 210.
Definition SKR : list sk_t :=
  [(Some 2%nat, - FG2_STK0, 0, - FG2_STK0, 0); (Some 10%nat, 12, 724, 12, 12); (Some 200%nat, 24, 25, 24, 24); (Some 11%nat, 0, 104, 0, 104);
   (Some 11%nat, 104, 112, 104, 104); (Some 11%nat, 184, 208, 184, 208);
   (None, CA_alloc_pixels, CA_alloc_pixels + 16, CA_alloc_pixels, CA_alloc_pixels + 8);
   (None, PIXDESC, PIXDESC + 112, PIXDESC, PIXDESC);
   (None, AL_JT, AL_JT + 4, AL_JT, AL_JT)].

(** ---------- segment A: entry -> refusal ret / first av_buffer_allocz call ---------- *)
Definition SA_STOPS : list Z := [CA_fgb2_p234; CA_avcodec_default_get_buffer2; CA_av_buffer_allocz; CA_av_buffer_alloc; CA_av_frame_unref].
Definition la : list bx := Eval vm_compute in match exploreB Plain.M.loaded_segments ztbl 2000 SA_STOPS 8 fs0 with Some l => l | None => [] end.
Definition SF : bx := nth 0 la fs0.   (* the refusal ret *)
Definition SB1 : bx := nth 1 la fs0.  (* the first call of av_buffer_allocz *)
Lemma la_eq : la = [SF; SB1]. Proof. vm_compute. reflexivity. Qed.

(** ---------- after av_buffer_allocz ---------- *)
Definition blkF : afact := mkAF 4096 (2 ^ 47) 4.
Definition buf_regs_t (r b d : nat) (sz : sv) : smem :=
  [mkRegion (Some r) 0 24 0 0 [mkChunk 0 (CVal 8 (SOff b 0)); mkChunk 8 (CVal 8 (SOff d 0)); mkChunk 16 (CVal 8 sz)];
   mkRegion (Some b) 0 48 0 0 [mkChunk 0 (CVal 8 (SOff d 0)); mkChunk 8 (CVal 8 sz);
      mkChunk 16 (CVal 4 (SLit 1)); mkChunk 24 (CVal 8 (SLit CA_av_buffer_default_free)); mkChunk 32 (CVal 8 (SLit 0));
      mkChunk 40 (CVal 4 (SLit 0)); mkChunk 44 (CVal 4 (SLit 0)); mkChunk 20 (CVal 4 (SLit 0))]].
Definition cs_first : list (list (Z * Z) * list chunk) :=
  [([(- FG2_STK0, -176)], []); ([(12, 24); (28, 724)], []); ([(24, 25)], []); ([], []); ([], []); ([], []); ([], []);
   ([(PIXDESC, PIXDESC + 112)], []); ([(AL_JT, AL_JT + 4)], [])].
Definition cs_n (n : nat) : list (list (Z * Z) * list chunk) := ([(- FG2_STK0, -176)], []) :: repeat ([], []) n.
Definition areg (S : bx) : sv := sr_get (ss_regs (bss S)) 10%bv.
Definition K1 : nat := 256.
Definition K2 : nat := 320.
Definition K3 : nat := 384.
Definition nfa (k : nat) : list (nat * afact) := [((k + 10)%nat, blkF); ((k + 32)%nat, blkF); ((k + 33)%nat, blkF)].
Definition PB1 : bx := post_bx SB1 CA_fgb2_p194 K1 cs_first (buf_regs_t (K1 + 10) (K1 + 32) (K1 + 33) (areg SB1)) (nfa K1).
Definition SB_STOPS : list Z := [CA_fgb2_p234; CA_av_buffer_allocz; CA_av_buffer_alloc; CA_av_frame_unref].
Definition lb1 : list bx := Eval vm_compute in match exploreB Plain.M.loaded_segments ztbl 2000 SB_STOPS 8 PB1 with Some l => l | None => [] end.
Definition SB2 : bx := nth 0 lb1 PB1.
Lemma lb1_eq : lb1 = [SB2]. Proof. vm_compute. reflexivity. Qed.
Definition PB2 : bx := post_bx SB2 CA_fgb2_p194 K2 (cs_n 10) (buf_regs_t (K2 + 10) (K2 + 32) (K2 + 33) (areg SB2)) (nfa K2).
Definition lb2 : list bx := Eval vm_compute in match exploreB Plain.M.loaded_segments ztbl 2000 SB_STOPS 8 PB2 with Some l => l | None => [] end.
Definition SB3 : bx := nth 0 lb2 PB2.
Lemma lb2_eq : lb2 = [SB3]. Proof. vm_compute. reflexivity. Qed.
Definition PB3 : bx := post_bx SB3 CA_fgb2_p194 K3 (cs_n 12) (buf_regs_t (K3 + 10) (K3 + 32) (K3 + 33) (areg SB3)) (nfa K3).
Definition lc : list bx := Eval vm_compute in match exploreB Plain.M.loaded_segments ztbl 2000 SB_STOPS 8 PB3 with Some l => l | None => [] end.
Definition SC : bx := nth 0 lc PB3.
Lemma lc_eq : lc = [SC]. Proof. vm_compute. reflexivity. Qed.
