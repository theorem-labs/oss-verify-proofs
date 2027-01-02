(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Trevor Hansen, 2026-11: copied from DrvJ2Ent.v (the contributor's ANULL proof, not in this repository) for VNULL's kit, in VNULL's namespace, with
   the entries pj_first / pj_later on VnEnt.V_RELRO (relro restricted to the contract's HX_hr, as VnEnt.v_first) in place of
   P_IMG_RELRO. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CfgDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJ2Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPEnt.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VnEnt.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.


(* DrvJ2Ent: computation only.  VNULL's >1024 entries in DrvP form: DrvPEnt.p_entryG (the payload outside ss_mem and
   gs: atom 10 = in, atom 11 = n; relro restricted, V_RELRO, as the <=1024 entries) with lo = 1025 and a large hi,
   and the end atom 60 = in + n for the config view (DrvJ2Defs):
   - facts: Exp.DrvPEnt.p_facts lo hi, plus atom 60 in [4096 + lo, CEIL_MAX], the condition in + n = end (end_condP: LinFM and
     LoopCov.alias_cov read conditions, not aliases; DrvJEnt) and the alias in + n |-> SOff 60 0 (aliased2 then
     addresses in + n + c as SOff 60 c, so loads of the config hit the view);
   - pj_first / pj_later: the first and a later call, as p_first / p_later.
   hi = CSMAX (2 ^ 28): the net contract's lib_room gives n < 2 ^ 28 (ZNet.net_shape). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YK14 YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvDefs LeafDefs DrvPEnt CfgDefs DrvJ2Defs VnEnt.
Import ListNotations.
Open Scope Z_scope.

Definition end_condP : acond := mkAC BC_EQ end_keyP (SOff A_END 0).
Definition p_factsJ (lo hi : Z) : facts :=
  mkFacts (f_atoms (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPEnt.p_facts lo hi) ++ [(A_END, mkAF (4096 + lo) CEIL_MAX 0)]) [end_condP] [(end_keyP, SOff A_END 0)].
Definition p_entryJ (rel : list (Z * Z)) (lo hi : Z) (c lvl : sv) : sstate :=
  mkSST L_ENTRY l_regs0 (map (fun r => SOff (100 + r) 0) (seq 0 32)) (l_stack :: p_imem rel c lvl) None (p_factsJ lo hi).
Definition pj_first : sstate := p_entryJ V_RELRO 1025 CSMAX (SLit 0) (SOff 43 0).
Definition pj_later : sstate := p_entryJ V_RELRO 1025 CSMAX (SLit L_C) (SLit 0).
Lemma p_entryJ_eq : forall rel lo hi c lvl, p_entryJ rel lo hi c lvl = set_facts (p_entryG rel lo hi c lvl) (p_factsJ lo hi).
Proof. reflexivity. Qed.

End NativeWorldImage.
