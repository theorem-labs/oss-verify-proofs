(* SPDX-License-Identifier: MIT *)
(* FgbSP: DATA + PROVED (engine segment equations).
   Content: ff_get_buffer's success path: engine segments from the entry to the return, with the call states.
   Template of the three-plane buffer-path set ffgb3 (ProofKit, FFmpeg/Composition/Ffgb3), rendered into a decoder
   root by stage_canon.py --set ffgb3 as theories/Harness/NativeExecution/Ffgb3/FgbSP.v (logical
   NativeWorld.Exp.Ffgb3.FgbSP); substitutions ZERO12V_fuzzer / ZERO12V only.  Requires the decode-rule set canon rendered
   in the same root (GbFmt, Fg2SpecP, FfgbP, FfgbEP) and the decoder-local NativeWorld.Exp.Canon.Params.
   Descends from CLJR (in-progress-proofs/ffmpeg-cljr-main) theories/Codec/Gb411/FgbS411.v;
   generator chain: runs/ffgb-generic2/scripts/gen.py (HAND rewrites + SUBS, asserted).
   Template made by runs/ffgb-template/scripts/mk_templates.py.  Comments below that name format 7 / codec 36 / 411
   are inherited from the CLJR text and describe its format-7 instance.
   Checked: Dune build at format 7 (CLJR) in a private root copy; scratch compiles at formats 75 and 0 on the R210
   image.  No Admitted / Axiom; end theorems assume only the Rocq primitives and Classical_Prop.classic. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BigS Require FgbProps2GS.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From LinuxProcessSemantics.Common Require Import PropExec FPSteps Hoare.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep YO05 YO03 YO0j YO0m YO0o YO09 YO04.
From OSSVerify.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.images Require Plain.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBLoop ExtBFrame Y216Nest Y216NestArith.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import FnBaseH ReEntry.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import FfgbRo FfgbSites.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import Gb2Spec FfgbSpec FgbE FgbUnref FgbEinv4.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BigG.Fg2ArG.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require GbFmt.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Params.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import Fg2SpecP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import Fg2CbSpecP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import FfgbP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import FfgbGenP.
Import ListNotations.
Open Scope Z_scope.

Definition sg_fns : list (Z * nat) := [(FG, 232%nat); (FFGB_DESC_GET, 10%nat); (FFGB_COUNT_PLANES, 40%nat)].
Definition sgtbl : ctable := Eval vm_compute in build_tables sg_fns.

Definition sstk : YP09.region := YP09.mkRegion (Some 2%nat) (-96) 0 (-96) 0 [].
Definition sctx_chunks : list chunk :=
  [mkChunk 12 (CVal 4 (SLit 0)); mkChunk 16 (CVal 8 (SLit FFGB_DECODER)); mkChunk 112 (CVal 4 (SOff 200 0));
   mkChunk 116 (CVal 4 (SOff 201 0)); mkChunk 120 (CVal 4 (SOff 200 0)); mkChunk 124 (CVal 4 (SOff 201 0));
   mkChunk 112 (CVal 8 (SOff 203 0)); mkChunk 136 (CVal 4 (SLit Params.FMT)); mkChunk 408 (CVal 8 (SLit FGB2));
   mkChunk 536 (CVal 8 (SLit 0)); mkChunk 720 (CVal 4 (SLit 0)); mkChunk 792 (CVal 8 (SOff 202 0))].
Definition sctx : YP09.region := YP09.mkRegion (Some 10%nat) 12 880 140 144 sctx_chunks.
Definition sfd_chunks : list chunk :=
  fdx_chunks ++ [mkChunk 120 (CVal 4 (SOff 204 0)); mkChunk 276 (CVal 4 (SOff 205 0)); mkChunk 96 (CVal 8 (SOff 11 0))].
Definition sfr : YP09.region := YP09.mkRegion (Some 11%nat) 0 424 0 424 sfd_chunks.
Definition edesc : YP09.region :=
  YP09.mkRegion None FFGB_DESCP (FFGB_DESCP + 112) FFGB_DESCP FFGB_DESCP [mkChunk FFGB_DESCP (CImg 112)].
Definition s_facts : facts :=
  mkFacts [(200%nat, mkAF 1 (2 ^ 24) 0); (201%nat, mkAF 1 (2 ^ 24) 0); (202%nat, mkAF 0 (2^63-1) 0); (203%nat, mkAF 0 (2^64-1) 0);
   (204%nat, mkAF 0 (2^32-1) 0); (205%nat, mkAF 0 (2^31-1) 0)] [] [].
Definition s_inv : bx := BX (SX (mkSST FG h_regs frs [sstk; sctx; sfr; edec; edesc] None s_facts) (XS [] [])) [] [] [] 210.

(* re-entry lists, one entry per region (stack, avctx, frame, decoder, descriptor); at every call the stack bytes
   [-96, -80) lie in the callee's scratch area and are dropped *)
Definition sdrop : list (Z * Z) := [(-96, -80)].
Definition scs0 : list (list (Z * Z) * list chunk) := [(sdrop, []); ([], []); ([], []); ([], []); ([], [])].
(* after ff_decode_frame_props: its write set fp_cells dropped; the frame bytes it does not write put back; its
   values: format 47, SAR 2^32, the padding +132 = 0, pts atom 360, flags 361, colour fields 362..366, duration 367,
   alpha mode 368 *)
Definition fp_add : list chunk :=
  [mkChunk 116 (CVal 4 (SLit Params.FMT)); mkChunk 124 (CVal 8 (SLit (2 ^ 32))); mkChunk 136 (CVal 8 (SOff 360 0));
   mkChunk 276 (CVal 4 (SOff 361 0)); mkChunk 280 (CVal 4 (SOff 362 0)); mkChunk 284 (CVal 4 (SOff 363 0));
   mkChunk 288 (CVal 4 (SOff 364 0)); mkChunk 292 (CVal 4 (SOff 365 0)); mkChunk 296 (CVal 4 (SOff 366 0)); mkChunk 300 (CZero 4);
   mkChunk 312 (CZero 96); mkChunk 408 (CVal 8 (SOff 367 0)); mkChunk 416 (CVal 4 (SOff 368 0)); mkChunk 420 (CZero 4);
   mkChunk 132 (CZero 4)].
Definition fp_drop : list (Z * Z) := [(116, 120); (124, 144); (276, 300); (408, 420)].
Definition scsP : list (list (Z * Z) * list chunk) := [(sdrop, []); ([], []); (fp_drop, fp_add); ([], []); ([], [])].
(* after fuzz_get_buffer2: data[0..2] atoms 424..426, data[3..7] 0, linesize[0..2] atoms 427..429, linesize[3..7] 0,
   extended_data = the frame, buf[0..2] atoms 430..432, buf[3] 0; the bytes [160, 184) and [216, 276) put back *)
Definition fgb2_add : list chunk :=
  [mkChunk 0 (CVal 8 (SOff 424 0)); mkChunk 8 (CVal 8 (SOff 425 0)); mkChunk 16 (CVal 8 (SOff 426 0)); mkChunk 24 (CZero 40);
   mkChunk 64 (CVal 4 (SOff 427 0)); mkChunk 68 (CVal 4 (SOff 428 0)); mkChunk 72 (CVal 4 (SOff 429 0)); mkChunk 76 (CZero 20);
   mkChunk 96 (CVal 8 (SOff 11 0)); mkChunk 160 (CZero 24); mkChunk 216 (CZero 60); mkChunk 184 (CVal 8 (SOff 430 0));
   mkChunk 192 (CVal 8 (SOff 431 0)); mkChunk 200 (CVal 8 (SOff 432 0)); mkChunk 208 (CZero 8)].
Definition fgb2_drop : list (Z * Z) := [(0, 104); (184, 216)].
Definition scsG : list (list (Z * Z) * list chunk) := [(sdrop, []); ([], []); (fgb2_drop, fgb2_add); ([], []); ([], [])].
Definition fgb2_fa : list (nat * afact) :=
  [(424%nat, mkAF 4096 (2^47) 0); (425%nat, mkAF 4096 (2^47) 0); (426%nat, mkAF 4096 (2^47) 0)].
Definition rs_fa : list (nat * afact) := [(594%nat, mkAF 4096 (2^47) 0)].

(* ---------- the segments ---------- *)
Definition m0s : list bx := Eval vm_compute in
  match exploreB Plain.M.loaded_segments sgtbl 300 [FFGB_CHECK_SIZE2] 6 s_inv with Some l => l | None => [] end.
Definition M0 : bx := nth 0 m0s s_inv.
Definition Q1 : bx := post_bx M0 (FG + 140) 264 scs0 [] [].
Definition Q1c : bx := add_condB Q1 (mkAC BC_GE (SOff 274 0) (SLit 0)).
Definition m1s : list bx := Eval vm_compute in
  match exploreB Plain.M.loaded_segments sgtbl 300 [FFGB_FRAME_PROPS] 6 Q1c with Some l => l | None => [] end.
Definition M1a : bx := nth 0 m1s Q1c.
Definition M1b : bx := nth 1 m1s Q1c.
Definition M1c : bx := nth 2 m1s Q1c.
Definition M1 : bx := nth 3 m1s Q1c.
Definition Q2 : bx := post_bx M1 (FG + 404) 328 scsP [] [].
Definition Q2c : bx := add_condB Q2 (mkAC BC_GE (SOff 338 0) (SLit 0)).
Definition m2s : list bx := Eval vm_compute in
  match exploreB Plain.M.loaded_segments sgtbl 300 [FGB2] 6 Q2c with Some l => l | None => [] end.
Definition M2 : bx := nth 0 m2s Q2c.
Definition Q3 : bx := post_bx M2 (FG + 464) 392 scsG [] fgb2_fa.
Definition Q3c : bx := add_condB Q3 (mkAC BC_GE (SOff 402 0) (SLit 0)).
Definition m3s : list bx := Eval vm_compute in
  match exploreB Plain.M.loaded_segments sgtbl 600 [FFGB_RS_UNREF] 8 Q3c with Some l => l | None => [] end.
Definition M3 : bx := nth 0 m3s Q3c.
Definition Q4 : bx := post_bx M3 (FG + 668) 520 scs0 [] [].
Definition m4s : list bx := Eval vm_compute in
  match exploreB Plain.M.loaded_segments sgtbl 600 [FFGB_RS_ALLOC] 8 Q4 with Some l => l | None => [] end.
Definition M4 : bx := nth 0 m4s Q4.
Definition Q5 : bx := post_bx M4 (FG + 692) 584 scs0 [] rs_fa.
Definition m5s : list bx := Eval vm_compute in
  match exploreB Plain.M.loaded_segments sgtbl 600 [FG + 844] 8 Q5 with Some l => l | None => [] end.
Definition M5 : bx := nth 0 m5s Q5.

(* the frame's chunks at the return *)
Definition final_frame : list chunk := Eval vm_compute in r_chunks (nth 2 (ss_mem (bss M5)) sfr).

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation ztbl := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl (only parsing).

Lemma sgtbl_in_z : forallb (fun q => match clookup sgtbl q, clookup ztbl q with
  | Some a, Some b => Z.eqb a b | None, _ => true | _, _ => false end) (table_keys sg_fns) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma sgtbl_ok_z : table_ok zsegs sgtbl.
Proof.
intros q w H. apply OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl_ok.
assert (Hq : In q (table_keys sg_fns)).
{ apply (tables_keys sg_fns q w); [unfold sg_fns, FG, FFGB_DESC_GET, FFGB_COUNT_PLANES;
    repeat (apply Forall_cons; [cbn [fst]; lia|]); apply Forall_nil|]. change (build_tables sg_fns) with sgtbl. exact H. }
pose proof sgtbl_in_z as C. rewrite forallb_forall in C. specialize (C q Hq).
rewrite H in C. destruct (clookup ztbl q) as [b|]; [|discriminate]. apply Z.eqb_eq in C. subst. reflexivity.
Qed.

Lemma m0_eq : exploreB zsegs sgtbl 300 [FFGB_CHECK_SIZE2] 6 s_inv = Some [M0]. Proof. vm_compute. reflexivity. Qed.
Lemma m1_eq : exploreB zsegs sgtbl 300 [FFGB_FRAME_PROPS] 6 Q1c = Some [M1a; M1b; M1c; M1]. Proof. vm_compute. reflexivity. Qed.
Lemma m2_eq : exploreB zsegs sgtbl 300 [FGB2] 6 Q2c = Some [M2]. Proof. vm_compute. reflexivity. Qed.
Lemma m3_eq : exploreB zsegs sgtbl 600 [FFGB_RS_UNREF] 8 Q3c = Some [M3]. Proof. vm_compute. reflexivity. Qed.
Lemma m4_eq : exploreB zsegs sgtbl 600 [FFGB_RS_ALLOC] 8 Q4 = Some [M4]. Proof. vm_compute. reflexivity. Qed.
Lemma m5_eq : exploreB zsegs sgtbl 600 [FG + 844] 8 Q5 = Some [M5]. Proof. vm_compute. reflexivity. Qed.
End NativeWorldImage.

(* ---------- the call states (checked by computation) ---------- *)
Definition rg (S : bx) (r : Z) : sv := sr_get (ss_regs (bss S)) (Z_to_bv 5 r).
Lemma call_states :
  (ss_pc (bss M0), rg M0 1, rg M0 2, rg M0 10, rg M0 11, rg M0 12, rg M0 13, rg M0 14, rg M0 15) =
    (FFGB_CHECK_SIZE2, SLit (FG + 140), SOff 2 (-80), SAlu ALU_AND (SOff 200 7) (SLit 2147483640), SOff 201 0,
     SOff 202 0, SLit (2 ^ 64 - 1), SLit 0, SOff 10 0) /\
  (ss_pc (bss M1), rg M1 1, rg M1 2, rg M1 10, rg M1 11) = (FFGB_FRAME_PROPS, SLit (FG + 404), SOff 2 (-80), SOff 10 0, SOff 11 0) /\
  (ss_pc (bss M2), rg M2 1, rg M2 2, rg M2 10, rg M2 11) = (FGB2, SLit (FG + 464), SOff 2 (-80), SOff 10 0, SOff 11 0) /\
  (ss_pc (bss M3), rg M3 1, rg M3 2, rg M3 10) = (FFGB_RS_UNREF, SLit (FG + 668), SOff 2 (-80), SOff 11 376) /\
  (ss_pc (bss M4), rg M4 1, rg M4 2, rg M4 10, rg M4 11, rg M4 12, rg M4 13) =
    (FFGB_RS_ALLOC, SLit (FG + 692), SOff 2 (-80), SLit 40, SLit 0, SLit 0, SLit CA_decode_data_free) /\
  (ss_pc (bss M5), rg M5 1, rg M5 2, rg M5 10) = (FG + 844, SOff 1 0, SOff 2 0, SLit 0).
Proof. vm_compute. repeat split. Qed.
(* the frame at the return: private_ref (+376) = the refstruct pointer atom 594 (+32 is added by the caller of
   av_refstruct_alloc_ext_c's contract: the atom is the object pointer), width / height (+104, 8 bytes) = atom 203 *)
Lemma final_frame_has :
  In (mkChunk 376 (CVal 8 (SOff 594 0))) final_frame /\ In (mkChunk 104 (CVal 8 (SOff 203 0))) final_frame /\
  In (mkChunk 0 (CVal 8 (SOff 424 0))) final_frame /\ In (mkChunk 184 (CVal 8 (SOff 430 0))) final_frame.
Proof. vm_compute. tauto. Qed.
(* the three FFMAX leaves that are not taken: each carries an LT condition on w (resp. ht) against itself *)
Lemma m1_dead_conds :
  hd (mkAC BC_EQ (SLit 0) (SLit 0)) (f_conds (ss_facts (bss M1a))) =
    mkAC BC_LT (SAlu ALU_SUB (SLit 0) (SAluw ALU_SRA (SAlu ALU_SUB (SLit 0) (SOff 201 0)) (SLit 0))) (SOff 201 0) /\
  hd (mkAC BC_EQ (SLit 0) (SLit 0)) (f_conds (ss_facts (bss M1b))) =
    mkAC BC_GE (SAlu ALU_SUB (SLit 0) (SAluw ALU_SRA (SAlu ALU_SUB (SLit 0) (SOff 201 0)) (SLit 0))) (SOff 201 0) /\
  nth 1 (f_conds (ss_facts (bss M1b))) (mkAC BC_EQ (SLit 0) (SLit 0)) =
    mkAC BC_LT (SAlu ALU_SUB (SLit 0) (SAluw ALU_SRA (SAlu ALU_SUB (SLit 0) (SOff 200 0)) (SLit 0))) (SOff 200 0) /\
  hd (mkAC BC_EQ (SLit 0) (SLit 0)) (f_conds (ss_facts (bss M1c))) =
    mkAC BC_LT (SAlu ALU_SUB (SLit 0) (SAluw ALU_SRA (SAlu ALU_SUB (SLit 0) (SOff 201 0)) (SLit 0))) (SOff 201 0).
Proof. vm_compute. repeat split. Qed.
