(* SPDX-License-Identifier: MIT *)
(* zero12v-pipe3 SCRATCH (B155 link 3; PLAYBOOK rule 9): ported from runs/aura2-walks2-root/theories/Harness/Structure/OpenCK/CkPosData.v by the installed
   retarget_decoder_next.py --add (tag Aura2=ZERO12V; literal decisions runs/zero12v-pipe3/port/a2-z12-decisions2.json) and
   runs/zero12v-pipe3/scripts/fix_names.py (AURA2 rule-table modules -> Codec.Rule.Z12Check / Z12Inst; a2_ -> z12_).  Run
   names 'zero12v-skel*', 'zero12v-walks*', 'zero12v-entry*' in the comments below are AURA2's runs (aura2-...), renamed by
   the tag pass; AURA2 job / certificate names in comments describe AURA2's data, not ZERO12V's. *)
(* CkPosData (runs/zero12v-ck, 2026-11-24): ZERO12V's successful-open class facts as plain engine conditions and the two
   entry start states of the C-open entry walk (data only; no truth lemma here).  CF_POSITIVE etc. copied verbatim from
   tools/ffmpeg-main/certgen/zero12v/ZERO12VPositiveData.v (over the root's ZERO12VClassData, whose definitions are those of
   certgen's copy); frame_entry_conds and the starts from jobs/CPositiveGen_entry_neg64.v. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Sites Require Import Zero12vHarness.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.WalkData Require Import ZERO12VClassData.
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YP0m YP0e YP09 YP0l YP06.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJ2Ent OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VnEnt OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.
Import ListNotations. Open Scope Z_scope.
Definition CF_MAXPIX_PASS : list acond := [mkAC BC_GE (SLit 16777216) PIX].
(* what ff_set_dimensions stores in avctx->width / height: AV_CEIL_RSHIFT(x, lowres) = -((-x) >> 0), 32-bit *)
Definition ceil_rshift0 (x : sv) : sv :=
  SAluw ALU_SUB (SLit 0) (SAluw ALU_SRA (SAluw ALU_SUB (SLit 0) (SAlu ALU_AND x (SLit 18446744073709551615))) (SLit 0)).
Definition QS_WT : sv := Eval cbv [ceil_rshift0] in ceil_rshift0 W0.
Definition QS_HT : sv := Eval cbv [ceil_rshift0] in ceil_rshift0 H0.
(* avcodec_open2 after ff_set_dimensions: coded_width != 0, av_image_check_size2 on the coded and on the display
   dimensions (as loaded back from the context: lw of the 4-byte cells), width > 0 and height > 0.  chk2 w h is
   av_image_check_size2's five branches with max_pixels = 2^24, all passing. *)
Definition stride_of (w : sv) : sv := SAlu ALU_SRL (SAlu ALU_SLL w (SLit 32)) (SLit 29).
Definition chk2 (w h : sv) : list acond :=
  [mkAC (neg_bc BC_GE) (SLit 0) w; mkAC (neg_bc BC_GE) (SLit 0) h; mkAC (neg_bc BC_LT) (SLit 2147482622) (stride_of w);
   mkAC BC_LTU (SMd M_MUL (SAlu ALU_ADD (stride_of w) (SLit 1024)) (SAlu ALU_ADD h (SLit 128))) (SLit 2147483647);
   mkAC BC_GE (SLit 16777216) (SMd M_MUL h (SAlu ALU_SRL (SAlu ALU_SLL w (SLit 32)) (SLit 32)))].
Definition add0 (x : sv) : sv := SAlu ALU_ADD x (SLit 0).
Definition QS_CW : sv := SExt true 32 (SAlu ALU_AND W0 (SLit 18446744073709551615)).
Definition QS_CH : sv := SExt true 32 (SAlu ALU_AND H0 (SLit 18446744073709551615)).
Definition QS_WL : sv := SExt true 32 QS_WT.
Definition QS_HL : sv := SExt true 32 QS_HT.
Definition CF_OPEN2 : list acond :=
  [mkAC BC_NE QS_CW (SLit 0)] ++ chk2 (add0 (add0 QS_CW)) (add0 QS_CH) ++ chk2 (add0 QS_WL) (add0 QS_HL) ++
  [mkAC (neg_bc BC_GE) (SLit 0) QS_WL; mkAC (neg_bc BC_GE) (SLit 0) QS_HL].

Definition CF_POSITIVE :=
  CF_CHECK ++ CF_NZ ++ CF_CHECK2 ++ CF_MAXPIX_PASS ++ CF_OPEN2 ++
  [mkAC BC_GE TBPCS (SLit 0)].

Definition add_conds (s : sstate) (cs : list acond) : sstate := fold_left add_cond cs s.
Definition frame_entry_conds : list acond :=
  let w := QS_WT in let h := QS_HT in
  let cw := SAlu ALU_AND W0 (SLit 18446744073709551615) in
  let ch := SAlu ALU_AND H0 (SLit 18446744073709551615) in
  [mkAC BC_LTU w (SLit (2^31)); mkAC BC_LTU h (SLit (2^31));
   mkAC BC_LTU (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.dimg_prod w h) (SLit (2^28));
   mkAC BC_EQ w cw; mkAC BC_EQ h ch].
(* first call (c = NULL, av_log_level free) and later call (c = &ff_zero12v_decoder, av_log_level = 0) *)
Definition CK_START_FIRST : sstate :=
  add_conds (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJ2Ent.p_entryJ OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VnEnt.V_RELRO 1025 268435449 (SLit 0) (SOff 43 0)) (CF_POSITIVE ++ frame_entry_conds).
Definition CK_START_LATER : sstate :=
  add_conds (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJ2Ent.p_entryJ OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VnEnt.V_RELRO 1025 268435449 (SLit OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafDefs.L_C) (SLit 0)) (CF_POSITIVE ++ frame_entry_conds).
Definition CK_XSE : list Z := [CA_export_LLVMFuzzerTestOneInput_pc9c; CA_export_LLVMFuzzerTestOneInput_p1250; CA_export_target_run_pd8].
