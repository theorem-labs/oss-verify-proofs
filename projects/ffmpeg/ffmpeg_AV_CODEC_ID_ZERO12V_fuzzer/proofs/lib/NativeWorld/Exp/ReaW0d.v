(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YAddr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW06.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW07.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW08.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW09.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0b.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0c.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0e.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0a.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0b.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0d.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation ERRN := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.ERRN native_image_ctx) (only parsing).
Local Notation ERRNO2_val := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW07.ERRNO2_val native_image_ctx) (only parsing).
Local Notation Et_agree := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.Et_agree native_image_ctx) (only parsing).
Local Notation HW := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW06.HW native_image_ctx) (only parsing).
Local Notation Hin := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW09.Hin native_image_ctx) (only parsing).
Local Notation OBL_ok_T := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0c.OBL_ok_T native_image_ctx) (only parsing).
Local Notation RAW := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW09.RAW native_image_ctx) (only parsing).
Local Notation S2 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0e.S2 native_image_ctx) (only parsing).
Local Notation S2_mem := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0e.S2_mem native_image_ctx) (only parsing).
Local Notation S2_run_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0e.S2_run_ok native_image_ctx) (only parsing).
Local Notation S2ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0e.S2ok native_image_ctx) (only parsing).
Local Notation S5 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0e.S5 native_image_ctx) (only parsing).
Local Notation S5_run := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0e.S5_run native_image_ctx) (only parsing).
Local Notation S5_shape := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0e.S5_shape native_image_ctx) (only parsing).
Local Notation SCR := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.SCR native_image_ctx) (only parsing).
Local Notation SCR_scratch := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW08.SCR_scratch native_image_ctx) (only parsing).
Local Notation SR_realloc_ret := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0b.SR_realloc_ret native_image_ctx) (only parsing).
Local Notation XRt := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.XRt native_image_ctx) (only parsing).
Local Notation alias_t := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.alias_t native_image_ctx) (only parsing).
Local Notation at_S2 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0c.at_S2 native_image_ctx) (only parsing).
Local Notation atom_RET := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.atom_RET native_image_ctx) (only parsing).
Local Notation atoms_t := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.atoms_t native_image_ctx) (only parsing).
Local Notation base_val_EV := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.base_val_EV native_image_ctx) (only parsing).
Local Notation conds_t := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.conds_t native_image_ctx) (only parsing).
Local Notation ctx_lin := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.ctx_lin native_image_ctx) (only parsing).
Local Notation den_off0 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.den_off0 native_image_ctx) (only parsing).
Local Notation facts_ok_app := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.facts_ok_app native_image_ctx) (only parsing).
Local Notation final_read := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.final_read native_image_ctx) (only parsing).
Local Notation fixed7_ext := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.fixed7_ext native_image_ctx) (only parsing).
Local Notation free_pre := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.free_pre native_image_ctx) (only parsing).
Local Notation grp_region := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0c.grp_region native_image_ctx) (only parsing).
Local Notation in_img1_img := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0d.in_img1_img native_image_ctx) (only parsing).
Local Notation kept_of_mem_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.kept_of_mem_ok native_image_ctx) (only parsing).
Local Notation lit5 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW09.lit5 native_image_ctx) (only parsing).
Local Notation mem_ok_tail := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.mem_ok_tail native_image_ctx) (only parsing).
Local Notation names_eq := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.names_eq native_image_ctx) (only parsing).
Local Notation rc_63 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW06.rc_63 native_image_ctx) (only parsing).
Local Notation rc_area := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW06.rc_area native_image_ctx) (only parsing).
Local Notation rc_fr := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW06.rc_fr native_image_ctx) (only parsing).
Local Notation rc_in := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW06.rc_in native_image_ctx) (only parsing).
Local Notation rc_n := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW06.rc_n native_image_ctx) (only parsing).
Local Notation rc_pre := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW06.rc_pre native_image_ctx) (only parsing).
Local Notation rc_used := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW06.rc_used native_image_ctx) (only parsing).
Local Notation realloc_ctx := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW06.realloc_ctx native_image_ctx) (only parsing).
Local Notation src0_msyms := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Local Notation src0_scratch_hi := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW08.src0_scratch_hi native_image_ctx) (only parsing).
Local Notation src0segs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.src0segs native_image_ctx) (only parsing).
Local Notation tail_mem_S2 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.tail_mem_S2 native_image_ctx) (only parsing).
Local Notation to_state := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0e.to_state native_image_ctx) (only parsing).
Local Notation vals := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.vals native_image_ctx) (only parsing).
Local Notation wf_tail := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.wf_tail native_image_ctx) (only parsing).
Local Notation wr_tail := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.wr_tail native_image_ctx) (only parsing).
Local Notation xvf4 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW07.xvf4 native_image_ctx) (only parsing).
Local Notation xvf_reg := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.xvf_reg native_image_ctx) (only parsing).
Local Notation xvr_rangeG := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW07.xvr_rangeG native_image_ctx) (only parsing).
(* Rea port: copied from omx-clap-core/fuzz_state/proofs/lib/Reusable/Q/YW0d.v for ANULL, module paths changed. *)



From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Mm Require Import Mremap.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK1b YK15 YK0n YK0v YP0n YM06 YK0s YM02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YP0m YP0e YP09 YP02 YP0l YP0k YP06 YP03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YP04 YP0g.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YO0a YO0b YO0c.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YH03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YO0i YO0f YO0g YO0w YO0s YO0u YO15 YO10 YO0t YO0x.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReaW02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN03 YN02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReaW01 ReaW00.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN2b YN25 YN26 YN27 YN2d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReaW03 ReaW04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YN0b YN07 YN0a.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import ReaW0e ReaW06 ReaW07 ReaW0c ReaW0b ReaW09 ReaW0f ReaW08.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReaDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require YN0d YN07.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Section c. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Lemma src0_in_img x : 0x10000 <= x < AX_page_end -> in_img src0_msyms x.
Proof.
intros Hx. apply OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0d.in_img1_img. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0d.in_img1. lia.
Qed.
Lemma S2_regs_lt r : regs_atoms_lt 106 (ss_regs (S2 r)) = true.
Proof. destruct r; vm_compute; reflexivity. Qed.
Lemma S2_facts_lt r : facts_atoms_lt 106 (ss_facts (S2 r)) = true.
Proof. destruct r; vm_compute; reflexivity. Qed.
Lemma stk2_lt r : region_atoms_lt 106 (stk2 r) = true.
Proof. destruct r; vm_compute; reflexivity. Qed.
Lemma wf9_stk2 r : regions_wf [reg_area; reg_ctx; reg_nl; stk2 r; reg_got; reg_guard; reg_errnoR; reg_metaR; reg_nhdr] = true.
Proof. destruct r; vm_compute; reflexivity. Qed.
Lemma ss_mem_S2ok r t0 : ss_mem (S2ok r t0) = tail_mem (S2 r) t0.
Proof. reflexivity. Qed.
Section d.
Variables (L : layout) (A : astate) (regs : bvmap 5 word) (mem : word -> option byte) (md : Model).
Variables (g : sptr) (am : ameta) (fr : frame) (n : Z) (a : sptr) (ka : Z) (rg : YO0i.region).
Hypothesis HC : realloc_ctx L A regs mem md g am fr n a ka rg.
Variables (gd err : Z) (regs2 : bvmap 5 word) (mem2 : word -> option byte) (RETw : word) (memM : word -> option byte).
Local Notation rcr := (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW06.rcr am fr).
Local Notation VV := (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW06.vv L regs g am fr a rg).
Local Notation E := (Er L regs g am fr n a rg gd err).
Local Notation MEM := (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.MEM L am).
Local Notation NEEDED := (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.NEEDED fr n).
Local Notation OLDLEN := (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.OLDLEN am).
Local Notation OFF := (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.OFF fr).
Local Notation NOLD := (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.NOLD fr).
Local Notation P := (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.P L am fr).
Local Notation G := (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.G L g).
Local Notation SP := (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.SP regs).
Local Notation AREA := (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.AREA L a).
Local Notation RSV' := (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.RSV' fr n).
Local Notation RC' := (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.RC' fr n).
Local Notation t := (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.t fr n).
Hypothesis AT2 : at_S2 L regs mem g am fr n a rg gd err regs2 mem2.
Hypothesis Hne : old_len am <> needed fr n.
Hypothesis PM : mremap_post_mem mem2 memM MEM OLDLEN (bv_unsigned RETw) NEEDED.
Hypothesis CASES :
(RETw = Z_to_bv 64 MEM /\ MEM + NEEDED <= alloc_ceiling /\
(region_free (vm_reserved (m_vmmaps md) ++ map_remove (vm_maps (m_vmmaps md)) (Z_to_bv 64 MEM))
(Z_to_bv 64 MEM) (Z_to_bv 64 NEEDED) = true
\/ NEEDED < OLDLEN))
\/ (OLDLEN < NEEDED /\ mremap_fresh_b md OLDLEN NEEDED (Z_to_bv 64 MEM) (Z_to_bv 64 OLDLEN) RETw (Z_to_bv 64 NEEDED) = true).
Hypothesis Hth : MMAP_THRESHOLD <= n.
Definition RET : Z := bv_unsigned RETw.
Local Notation NP := (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.NP fr RET).
Local Notation NEND := (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.NEND fr n RET).
Local Notation NPN := (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.NPN fr n RET).
Local Notation Et := (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.Et L regs g am fr n a rg gd err RET).
Lemma Hgd : 0 <= gd < 2 ^ 64. Proof. exact (proj1 AT2). Qed.
Lemma Herr : 0 <= err < 2 ^ 32. Proof. exact (proj1 (proj2 AT2)). Qed.
Let FP : free_pre K3b rcr VV mem := FP L A regs mem md g am fr n a ka rg HC.
Let PRE := rc_pre _ _ _ _ _ _ _ _ _ _ _ _ HC.
Let MX : MRx src0_msyms L A mem md := MX L A regs mem md g am fr n a ka rg HC.
Let M : MRc src0_msyms L A mem md := M L A regs mem md g am fr n a ka rg HC.
Let XR : forall k, 0 <= xvr L regs g am fr n a rg gd err k < 2 ^ 64 :=
xvr_rangeG L A regs mem md g am fr n a ka rg HC rcr FP gd err Hgd Herr.
Lemma ERETw : RETw = Z_to_bv 64 RET.
Proof. unfold RET. symmetry. apply Z_to_bv_bv_unsigned. Qed.
Lemma PMr : mremap_post_mem mem2 memM MEM OLDLEN RET NEEDED.
Proof. exact PM. Qed.
Lemma Hmd : m_halted md = None /\ m_vm_lazy md = [] /\ m_vm_materialized md = [].
Proof. exact (mc_md _ _ _ _ _ M). Qed.
Lemma old_entry : exists r, MEM = ly_reg L r /\ region_of A r = Some rg /\ rg_kind rg = RkMap /\ rg_live rg = true /\
rg_len rg = OLDLEN /\ In (Z_to_bv 64 MEM, Z_to_bv 64 OLDLEN) (vm_maps (m_vmmaps md)).
Proof.
destruct (grp_region L A regs mem md g am fr n a ka rg HC) as (r & Hmem & Hr & Hk & Hlv & Hlen & Hml).
assert (EMEM : MEM = ly_reg L r) by (unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.MEM, ptr_addr; rewrite Hmem; cbn [loc_addr]; lia).
assert (ELEN : rg_len rg = OLDLEN) by (rewrite Hlen; reflexivity).
exists r. repeat (split; [assumption|]). rewrite EMEM, <- ELEN.
exact (lg_maps _ _ _ _ (mc_ledger _ _ _ _ _ M) r rg Hr Hlv ltac:(rewrite Hk; discriminate)).
Qed.
Lemma okfacts :
4096 <= RET /\ RET + NEEDED <= alloc_ceiling /\ RET mod 4096 = 0 /\
(forall e, In e (vm_maps (m_vmmaps md)) -> e <> (w64 MEM, w64 OLDLEN) -> ranges_disjoint (RET, NEEDED) (iv_lo e, iv_len e)) /\
(forall x, RET <= x < RET + NEEDED -> ~ in_img src0_msyms x).
Proof.
pose proof (ctx_lin L A regs mem md g am fr n a ka rg HC) as CL.
destruct CL as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13 & C14 & C15 & C16 & C17 & C18 & C19 & C20 & C21 & C22 & C23 & C24 & C25 & C26).
clear C23 C24 C26.
pose proof (placed src0_msyms L A mem md g am fr MX (rc_used _ _ _ _ _ _ _ _ _ _ _ _ HC) (rc_fr _ _ _ _ _ _ _ _ _ _ _ _ HC) (rc_63 _ _ _ _ _ _ _ _ _ _ _ _ HC)) as (_ & _ & _ & Pimg & P5).
pose proof (names_eq L A regs mem md g am fr n a ka rg HC) as (NM & NO & _). rewrite NM, NO in Pimg. rewrite NO in P5.
pose proof YM05.alloc_ceiling_val as HCV. pose proof (lx_disj _ _ _ (MRx_ledger_x _ _ _ _ _ MX)) as LD.
pose proof (lx_maps _ _ _ (MRx_ledger_x _ _ _ _ _ MX)) as LM.
pose proof (lg_reserved _ _ _ _ (mc_ledger _ _ _ _ _ M)) as LR. change (ms_segs src0_msyms) with src0segs in LR.
destruct old_entry as (r & EMEM & Hr & Hk & Hlv & ELEN & OIN).
assert (NPOS : 0 < NEEDED). { clear - C3 C4 C1 C2. lia. }
assert (IMGseg : forall x lo nn, region_free (vm_reserved (m_vmmaps md)) (Z_to_bv 64 lo) (Z_to_bv 64 nn) = true ->
0 <= lo -> 0 < nn -> lo + nn < 2 ^ 64 -> lo <= x < lo + nn -> ~ in_img src0_msyms x).
{ intros x lo nn RF Hlo Hnn Hhi Hx [_ (s & Hs & Hxs)]. change (ms_segs src0_msyms) with src0segs in Hs.
pose proof (in_reserved_of_img src0_msyms L A md s (mc_ledger _ _ _ _ _ M) Hs) as Hsr. clear Hs. rename Hsr into Hs.
destruct s as [b sz]. pose proof (region_free_In _ _ _ _ _ RF Hs) as OV. cbn [fst snd] in Hxs.
unfold iv_overlap in OV. rewrite !lit64_small in OV by lia.
apply Bool.andb_false_iff in OV. destruct OV as [OV|OV]; apply Z.ltb_ge in OV; lia. }
assert (RFapp : forall l1 l2 lo nn, region_free (l1 ++ l2) lo nn = true -> region_free l1 lo nn = true /\ region_free l2 lo nn = true).
{ intros l1 l2 lo nn RF. split; apply region_free_intro; intros b sz Hin; apply (region_free_In _ _ _ _ _ RF); apply in_or_app; [left | right]; exact Hin. }
destruct CASES as [(ER & Hce & SUB) | (Hlt & FR)].
-
assert (ERET : RET = MEM) by (unfold RET; rewrite ER; apply lit64_small; lia). rewrite ERET.
split; [exact C9|]. split; [exact Hce|]. split; [exact C11|].
destruct SUB as [RF | SHR].
+
destruct (RFapp _ _ _ _ RF) as [RF1 RF2]. split.
* intros e He Hneq. destruct e as [elo elen]. destruct (LM _ He) as [Lpos Lhi]. unfold iv_lo, iv_len in *. cbn [fst snd] in *.
assert (Hlo : elo <> Z_to_bv 64 MEM).
{ intros Elo. destruct (LD _ _ He OIN) as [EQ | DJ]; [exact (Hneq EQ)|].
unfold ranges_disjoint, iv_lo, iv_len in DJ. cbn [fst snd] in DJ. rewrite Elo, !lit64_small in DJ by lia. clear - DJ Lpos P5. lia. }
assert (Hin : In (elo, elen) (map_remove (vm_maps (m_vmmaps md)) (Z_to_bv 64 MEM))).
{ unfold map_remove. apply filter_In. split; [exact He|]. cbn [fst]. destruct (bv_eqb elo (Z_to_bv 64 MEM)) eqn:Eb; [|reflexivity].
apply bv_eqb_eq in Eb. exact (False_ind _ (Hlo Eb)). }
pose proof (region_free_In _ _ _ _ _ RF2 Hin) as OV. unfold iv_overlap in OV. rewrite !lit64_small in OV by lia.
unfold ranges_disjoint. cbn [fst snd]. apply Bool.andb_false_iff in OV. destruct OV as [OV|OV]; apply Z.ltb_ge in OV; clear - OV; lia.
* intros x Hx. apply (IMGseg x MEM NEEDED RF1); clear - Hx C9 Hce HCV NPOS; lia.
+
split.
* intros e He Hneq. destruct (LD _ _ He OIN) as [EQ | DJ]; [exact (False_ind _ (Hneq EQ))|].
unfold ranges_disjoint, iv_lo, iv_len in DJ |- *. cbn [fst snd] in DJ |- *. rewrite !lit64_small in DJ by lia. clear - DJ SHR NPOS. lia.
* intros x Hx. apply Pimg. clear - Hx SHR. lia.
-
pose proof (mremap_fresh_facts md (Z_to_bv 64 MEM) (Z_to_bv 64 OLDLEN) RETw (Z_to_bv 64 NEEDED)) as FF.
rewrite !lit64_small in FF by lia. specialize (FF FR). destruct FF as (Hneq & Hal & Hpos & Hce & RF & _).
fold RET in Hal, Hpos, Hce. unfold page_size in Hal.
assert (Hce' : RET + NEEDED <= alloc_ceiling)
by (apply (YM05.grant_below_ceil _ _ (lg_ceil _ _ _ _ (mc_ledger _ _ _ _ _ M))); [rewrite Z.add_mod, Hal, C6 by lia; reflexivity | exact Hce]).
clear Hce. rename Hce' into Hce.
assert (R4096 : 4096 <= RET).
{ clear - Hal Hpos. apply Z.mod_divide in Hal; [|lia]. destruct Hal as [q Hq]. lia. }
rewrite ERETw in RF. destruct (RFapp _ _ _ _ RF) as [RF1 RF2].
split; [exact R4096|]. split; [exact Hce|]. split; [exact Hal|]. split.
+ intros e He _. destruct e as [elo elen]. destruct (LM _ He) as [Lpos Lhi]. unfold iv_lo, iv_len in *. cbn [fst snd] in *.
pose proof (region_free_In _ _ _ _ _ RF2 He) as OV. unfold iv_overlap in OV. rewrite !lit64_small in OV by lia.
unfold ranges_disjoint. cbn [fst snd]. apply Bool.andb_false_iff in OV. destruct OV as [OV|OV]; apply Z.ltb_ge in OV; clear - OV; lia.
+ intros x Hx. apply (IMGseg x RET NEEDED RF1); clear - Hx R4096 Hce HCV NPOS; lia.
Qed.
Let RETlo : 4096 <= RET := proj1 okfacts.
Let REThi : RET + NEEDED <= alloc_ceiling := proj1 (proj2 okfacts).
Let RETpg : RET mod 4096 = 0 := proj1 (proj2 (proj2 okfacts)).
Let DISJ := proj1 (proj2 (proj2 (proj2 okfacts))).
Let NIMG : forall x, RET <= x < RET + NEEDED -> ~ in_img src0_msyms x := proj2 (proj2 (proj2 (proj2 okfacts))).
(* Native vDSO/vvar reservations are part of the allocator ledger. A
   successful grow/move supplies reservation freedom; shrink inherits it from
   the old exact mapping. This is stronger than missing just the ELF image. *)
Lemma RET_reserved_free :
region_free (vm_reserved (m_vmmaps md)) (w64 RET) (w64 NEEDED) = true.
Proof.
pose proof (ctx_lin L A regs mem md g am fr n a ka rg HC) as CL.
destruct CL as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13 & C14 & C15 & C16 & C17 & C18 & C19 & C20 & C21 & C22 & C23 & C24 & C25 & C26).
assert (RFprefix : forall l1 l2 lo nn, region_free (l1 ++ l2) lo nn = true -> region_free l1 lo nn = true).
{ intros l1 l2 lo nn Hrf. apply region_free_intro. intros b sz Hb.
  apply (region_free_In _ _ _ _ _ Hrf). apply in_or_app. left. exact Hb. }
destruct CASES as [(ER & Hce & SUB)|(Hlt & Hfresh)].
- assert (ERET : RET = MEM) by (unfold RET; rewrite ER; apply lit64_small; lia).
  rewrite ERET. destruct SUB as [Hrf|Hshrink].
  + exact (RFprefix _ _ _ _ Hrf).
  + destruct old_entry as (r & Em & Hr & Hk & Hl & El & Hinold).
    pose proof (lg_mapsr _ _ _ _ (mc_ledger _ _ _ _ _ M) _ Hinold) as Hrf.
    cbn [fst snd] in Hrf.
    eapply region_free_sub; [exact Hrf| |].
    * reflexivity.
    * rewrite !lit64_small by lia. lia.
- pose proof (mremap_fresh_facts md (Z_to_bv 64 MEM) (Z_to_bv 64 OLDLEN) RETw (Z_to_bv 64 NEEDED)) as FF.
  rewrite !lit64_small in FF by lia. specialize (FF Hfresh).
  destruct FF as (_ & _ & _ & _ & Hrf & _). rewrite ERETw in Hrf.
  exact (RFprefix _ _ _ _ Hrf).
Qed.
Lemma RETal16 : RET mod 16 = 0.
Proof.
pose proof RETpg as H. pose proof RETlo as H0. clear - H H0. apply Z.mod_divide in H; [|lia]. destruct H as [q Hq]. rewrite Hq.
replace (q * 4096) with ((q * 256) * 16) by lia. apply Z_mod_mult.
Qed.
Let RETal : RET mod 16 = 0 := RETal16.
Lemma RETimg' : RET_img fr n RET.
Proof.
unfold RET_img. pose proof NIMG as NI. pose proof RETlo as R0.
destruct (Z_le_dec (RET + NEEDED) 0x10000) as [Hl|Hl]; [left; exact Hl|].
destruct (Z_le_dec AX_page_end RET) as [Hh|Hh]; [right; exact Hh|]. exfalso.
pose proof (ctx_lin L A regs mem md g am fr n a ka rg HC) as (C1 & C2 & C3 & C4 & _).
apply (NI (Z.max RET 0x10000)); [clear - Hl Hh C1 C2 C3 C4; lia|]. apply src0_in_img. clear - Hl Hh R0. lia.
Qed.
Let RETimg : RET_img fr n RET := RETimg'.
Lemma RETarea' : RET_area L fr n a RET.
Proof.
pose proof (ctx_lin L A regs mem md g am fr n a ka rg HC) as CL.
destruct CL as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13 & C14 & C15 & C16 & C17 & C18 & C19 & C20 & C21 & C22 & C23 & C24 & C25 & C26).
clear C24 C25 C26 C6 C11. pose proof DISJ as DJ. pose proof RETlo as R0.
pose proof (placed src0_msyms L A mem md g am fr MX (rc_used _ _ _ _ _ _ _ _ _ _ _ _ HC) (rc_fr _ _ _ _ _ _ _ _ _ _ _ _ HC) (rc_63 _ _ _ _ _ _ _ _ _ _ _ _ HC)) as (_ & _ & _ & _ & P5).
pose proof (names_eq L A regs mem md g am fr n a ka rg HC) as (NM & NO & _). rewrite NO in P5.
destruct (rc_area _ _ _ _ _ _ _ _ _ _ _ _ HC) as (Hain & Hka & Eg).
destruct (proj1 (proj2 (inv_areas (HW L A regs mem md g am fr n a ka rg HC))) a Hain) as (ra & oa & rga & Ea & Hoa & Hoa2 & Hra & Hral & Hoalen & Hrak).
assert (EAREA : AREA = ly_reg L ra + oa) by (unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.AREA, ptr_addr; rewrite Ea; cbn [loc_addr]; lia).
pose proof (lx_cov _ _ _ (MRx_ledger_x _ _ _ _ _ MX) ra rga) as COV. pose proof (reg_lo_le rga) as RLO.
pose proof YM05.alloc_ceiling_val as HCV.
assert (PT : forall x, AREA <= x < AREA + 4096 -> ~ (RET <= x < RET + NEEDED)).
{ intros x Hx HxR. destruct (COV x Hra Hral ltac:(unfold PGSZ in *; clear - Hx EAREA RLO Hoa2 Hoalen; lia)) as (e & He & Hxe).
assert (Hneq : e <> (w64 MEM, w64 OLDLEN)).
{ intros ->. unfold iv_lo, iv_len, w64 in Hxe. cbn [fst snd] in Hxe. rewrite !lit64_small in Hxe by lia. clear - Hxe Hx C23. lia. }
pose proof (DJ e He Hneq) as D. unfold ranges_disjoint in D. cbn [fst snd] in D. clear - D Hxe HxR. lia. }
unfold RET_area.
destruct (Z_le_dec (RET + NEEDED) AREA) as [Hl|Hl]; [left; exact Hl|].
destruct (Z_le_dec (AREA + 4096) RET) as [Hh|Hh]; [right; exact Hh|]. exfalso.
apply (PT (Z.max RET AREA)); clear - Hl Hh C1 C2 C3 C4; lia.
Qed.
Let RETarea : RET_area L fr n a RET := RETarea'.
Local Notation TL X := (X L A regs mem md g am fr n a ka rg HC gd err Hgd Herr RET RETlo REThi RETal) (only parsing).
Lemma base_SP : base_val E (Some aSP) = SP.
Proof. unfold Er. rewrite (base_val_EV _ XR). unfold xvr, aSP. cbn [Nat.ltb Nat.leb]. rewrite xvf_reg by lia. reflexivity. Qed.
Lemma base_TP : base_val E (Some aTP) = src0_tp.
Proof. unfold Er. rewrite (base_val_EV _ XR). unfold xvr, aTP. cbn [Nat.ltb Nat.leb]. exact (xvf4 L A regs mem md g am fr n a ka rg HC). Qed.
Lemma base_AREA : base_val E (Some aAREA) = AREA.
Proof. unfold Er. rewrite (base_val_EV _ XR). reflexivity. Qed.
Lemma kept2 x : 0 <= x < 2 ^ 64 -> ~ SCR regs x -> mem2 (Z_to_bv 64 x) = mem (Z_to_bv 64 x).
Proof.
intros Hx Hs. destruct AT2 as (_ & _ & _ & _ & _ & HF2). apply HF2. rewrite lit64_small by exact Hx. intros W. apply wr_entry in W.
rewrite base_SP, base_TP in W. apply Hs. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.SCR, STK, OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.ERRN. rewrite ERRNO2_val. clear - W. lia.
Qed.
Lemma keptM x : 0 <= x < 2 ^ 64 -> ~ (MEM <= x < MEM + OLDLEN) -> ~ (RET <= x < RET + NEEDED) -> memM (Z_to_bv 64 x) = mem2 (Z_to_bv 64 x).
Proof. intros Hx N1 N2. destruct PMr as (_ & _ & _ & PM4). exact (PM4 x Hx N1 N2). Qed.
Lemma off_both x :
(AREA <= x < AREA + 4096) \/ (0x10000 <= x < AX_page_end) \/ (alloc_ceiling <= x < 2 ^ 64) ->
0 <= x < 2 ^ 64 /\ ~ (MEM <= x < MEM + OLDLEN) /\ ~ (RET <= x < RET + NEEDED).
Proof.
pose proof (ctx_lin L A regs mem md g am fr n a ka rg HC) as CL.
destruct CL as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13 & C14 & C15 & C16 & C17 & C18 & C19 & C20 & C21 & C22 & C23 & C24 & C25 & C26).
pose proof RETlo as R0. pose proof REThi as R1. pose proof RETimg as RI. pose proof RETarea as RA. unfold RET_img in RI. unfold RET_area in RA.
intros [Hx|[Hx|Hx]].
- clear - Hx C23 RA C16 C19 C12. lia.
- clear - Hx C25 RI C9 R0. lia.
- clear - Hx C10 R1 C12 C9 R0. lia.
Qed.
Definition msM : machine_state := mkst (regupd regs2 10 RETw) (v_addi (Z_to_bv 64 MREMAP_ECALL) 4) memM (seg_rom src0segs).
Lemma mem_ok_M : mem_ok src0segs Et memM (tail_mem (S2 rcr) t).
Proof.
pose proof (ctx_lin L A regs mem md g am fr n a ka rg HC) as CL.
destruct CL as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13 & C14 & C15 & C16 & C17 & C18 & C19 & C20 & C21 & C22 & C23 & C24 & C25 & C26).
clear C6 C11 C26. pose proof RETlo as R0. pose proof REThi as R1.
pose proof (names_eq L A regs mem md g am fr n a ka rg HC) as (NM & NO & NP' & NG & NN & NOF & NNO).
destruct AT2 as (_ & _ & Hregs2 & Hmem2 & HG2 & HF2). rewrite S2_mem in Hmem2.
destruct (kept_of_mem_ok E mem2 (stk2 rcr) (r_mem rcr) Hmem2) as [_ PD].
pose proof YM05.alloc_ceiling_val as HCV.
rewrite tail_mem_S2. apply (TL mem_ok_tail); [| | | exact RETimg | exact RETarea | reflexivity | reflexivity | reflexivity | exact (stk2_lt rcr) | apply (TL wf_tail); exact (wf9_stk2 rcr) | | exact PD].
-   intros i Hi.
destruct (off_both (G + i) ltac:(left; clear - Hi C17 C18; lia)) as (X1 & X2 & X3). rewrite (keptM _ X1 X2 X3).
apply kept2; [exact X1|]. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.SCR, STK, OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.ERRN. rewrite ERRNO2_val. unfold src0_tp. clear - Hi C12 C13 C14 C15 C16 C17 C18 C19 C24. lia.
-   intros i Hi. destruct PMr as (PM1 & _).
unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.NP. replace (RET + 16 + 16 * OFF - 4 + i) with (RET + (12 + 16 * OFF + i)) by lia.
rewrite (PM1 (12 + 16 * OFF + i)) by (clear - Hi C1 C2 C3 C4 C7; lia). replace (MEM + (12 + 16 * OFF + i)) with (P - 4 + i) by (clear - C8; lia).
apply kept2; [clear - Hi C8 C9 C10 C7 C1 C2 C12; lia|].
unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.SCR, STK, OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.ERRN. rewrite ERRNO2_val. unfold src0_tp. clear - Hi C1 C2 C7 C8 C9 C10 C12 C13 C25. lia.
-   intros x Hx. apply present_writable. destruct PMr as (PM1 & PM2 & _).
destruct (Z_lt_le_dec (x - RET) (Z.min OLDLEN NEEDED)) as [Hlt|Hge].
+ replace x with (RET + (x - RET)) by lia. unfold present. rewrite (PM1 (x - RET)) by (clear - Hx Hlt; lia).
change (present mem2 (MEM + (x - RET))). apply (present_same mem).
* apply kept2; [clear - Hx Hlt C9 C10 C12; lia|]. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.SCR, STK, OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.ERRN. rewrite ERRNO2_val. unfold src0_tp. clear - Hx Hlt C9 C10 C12 C13 C25. lia.
* apply (old_present src0_msyms L A mem md g am fr MX (rc_used _ _ _ _ _ _ _ _ _ _ _ _ HC) (rc_fr _ _ _ _ _ _ _ _ _ _ _ _ HC) (rc_63 _ _ _ _ _ _ _ _ _ _ _ _ HC)).
rewrite NM, NO. clear - Hx Hlt. lia.
+ exists (Z_to_bv 8 0). replace x with (RET + (x - RET)) by lia. apply PM2. clear - Hx Hge. lia.
-
apply (fixed7_ext E mem2 memM (stk2 rcr) (r_mem rcr) Hmem2). intros r0 x Hr0 Hx.
assert (OB : (AREA <= x < AREA + 4096) \/ (0x10000 <= x < AX_page_end) \/ (alloc_ceiling <= x < 2 ^ 64)).
{ unfold fixed7 in Hr0. destruct Hr0 as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];
cbn [r_base r_lo r_hi reg_area reg_ctx reg_nl stk2 reg_got reg_guard reg_errnoR] in Hx; rewrite ?base_AREA, ?base_SP, ?base_TP in Hx; cbn [base_val] in Hx;
unfold src0_D_malloc_context, src0_D_libc, src0_D_got_stack_chk_guard, src0_D_stack_chk_guard, src0_tp in Hx.
- left. clear - Hx. lia. - right; left. clear - Hx. lia. - right; left. clear - Hx. lia. - right; right. clear - Hx C12 C13. lia.
- right; left. clear - Hx. lia. - right; left. clear - Hx. lia. - right; left. clear - Hx. lia. }
destruct (off_both x OB) as (X1 & X2 & X3). exact (keptM x X1 X2 X3).
Qed.
Theorem st_ok_M : st_ok src0segs Et (S2ok rcr t) msM.
Proof.
destruct AT2 as (_ & _ & Hregs2 & Hmem2 & HG2 & HF2). destruct (S2_run_ok rcr) as (_ & Hpc2 & Hrv2).
pose proof (TL vals) as (VRET & _).
unfold msM, OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0e.S2ok. rewrite <- Hpc2.
apply (st_ok_resume_mem _ 106 E Et (S2 rcr) regs2 memM (SOff aRET 0) RETw (tail_mem (S2 rcr) t)).
- exact Hregs2.
- exact (TL Et_agree).
- exact (S2_regs_lt rcr).
- rewrite (den_off0 _ (TL XRt)), VRET. symmetry. exact ERETw.
- exact mem_ok_M.
- apply (TL facts_ok_app).
+ exact (facts_ok_agree 106 E Et _ (TL Et_agree) (S2_facts_lt rcr) HG2).
+ cbn [atoms_ok]. split; [exact (TL atom_RET RETpg) | exact (TL atoms_t)].
+ exact (TL conds_t).
+ apply (TL alias_t). exact VRET.
Qed.
Definition md5 : Model := mremap_model_next md (Z_to_bv 64 MEM) (Z_to_bv 64 OLDLEN) RETw (Z_to_bv 64 NEEDED).
Lemma md5_eq : md5 = ReaW04.md' L md am fr n RET /\ m_halted md5 = None /\ m_vm_lazy md5 = [].
Proof.
destruct Hmd as (Hh & Hlz & Hmat). pose proof (names_eq L A regs mem md g am fr n a ka rg HC) as (NM & _).
unfold md5, ReaW04.md', ReaW04.vm'. split; [| split].
- rewrite (mremap_next_with_vmmaps md _ _ _ _ Hlz Hmat). rewrite NM, ERETw. reflexivity.
- rewrite mremap_next_halted. exact Hh.
- apply mremap_next_lazy. exact Hlz.
Qed.
Lemma gctx : realloc_gctx src0_msyms L A mem md g am fr n.
Proof using native_image_ctx Hth MX.
split; [exact MX | exact (rc_used _ _ _ _ _ _ _ _ _ _ _ _ HC) | exact (rc_fr _ _ _ _ _ _ _ _ _ _ _ _ HC) | exact (rc_63 _ _ _ _ _ _ _ _ _ _ _ _ HC)
| exact (conj Hth (proj2 (rc_n _ _ _ _ _ _ _ _ _ _ _ _ HC))) | exact (rc_in _ _ _ _ _ _ _ _ _ _ _ _ HC)].
Qed.
Lemma names_ok :
ReaW04.P' fr RET = NP /\ ReaW04.END' fr n RET = NEND /\
ReaW04.RSV' fr n = RSV' /\ ReaW04.RC' fr n = RC' /\
ReaW04.OFF fr = OFF /\ ReaW04.NOLD fr = NOLD /\ ReaW04.G L g = G /\
ReaW04.NEEDED fr n = NEEDED /\ NPN = NP + n.
Proof. repeat split; reflexivity. Qed.
Lemma at_S5 ms5 :
st_ok src0segs Et (S5 rcr t) ms5 -> frame_of Et (tail_regs fr n (stk2 rcr)) memM (ms_mem ms5) ->
ok_memspec src0_msyms L A mem g am fr n RET (ms_mem ms5) (SCR regs) /\
(forall x, STK regs x \/ ERRN x -> writable_at src0segs (ms_mem ms5) x) /\
regs_preserved regs (ms_regs ms5) /\ getr (ms_regs ms5) 10 = Z_to_bv 64 NP /\ ew Et 1 = getr regs 1.
Proof using native_image_ctx PM PRE RETal RETarea RETimg XR.
intros HS5 HF5.
pose proof (ctx_lin L A regs mem md g am fr n a ka rg HC) as CL.
destruct CL as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13 & C14 & C15 & C16 & C17 & C18 & C19 & C20 & C21 & C22 & C23 & C24 & C25 & C26).
clear C6 C11 C26. pose proof RETlo as R0. pose proof REThi as R1. pose proof YM05.alloc_ceiling_val as HCV.
pose proof (names_eq L A regs mem md g am fr n a ka rg HC) as (NM & NO & NP' & NG & NN & NOF & NNO).
pose proof names_ok as (KP & KEND & KRSV & KRC & KOFF & KNOLD & KG & KNEED & KNPN).
pose proof PRE as (_ & _ & _ & Hret & Hal & Hceil & Hsp63 & _).
pose proof (TL vals) as (VRET & VNP & VNEND & VNPN & VMEM & _).
pose proof RETimg as RI. unfold RET_img in RI. pose proof RETarea as RA. unfold RET_area in RA.
destruct (S5_shape rcr t) as (Hpc5 & Hrv5 & Hcv5 & Ha05 & Hsm5).
pose proof (TL final_read aRET (stk2 rcr) (S5 rcr t) ms5 RETimg HS5 Hsm5 VRET Hcv5 Ha05 eq_refl eq_refl eq_refl) as FR.
lazy zeta in FR. destruct FR as (B4 & B3 & B2 & G16 & G24 & G28 & G32 & BEND & BPN & B45 & WS & PRS & RP & A05 & E1).
split; [| split; [exact WS | split; [exact RP | split; [exact A05 | exact E1]]]].
assert (KEPT5 : forall x, 0 <= x < 2 ^ 64 -> ~ SCR regs x -> ~ (G + 16 <= x < G + 40) -> ~ (NP - 4 <= x < NP) ->
~ ((0 < RSV' /\ x = NPN) \/ (5 <= RSV' /\ NEND - 5 <= x <= NEND) \/ x = NEND) ->
ms_mem ms5 (Z_to_bv 64 x) = memM (Z_to_bv 64 x)).
{ intros x Hx N1 N2 N3 N4. apply HF5. rewrite lit64_small by exact Hx. intros W.
apply (TL wr_tail (stk2 rcr) x eq_refl eq_refl eq_refl) in W. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.SCR in N1. clear - W N1 N2 N3 N4. tauto. }
pose proof (old_bytes src0_msyms L A mem md g am fr MX (rc_used _ _ _ _ _ _ _ _ _ _ _ _ HC) (rc_fr _ _ _ _ _ _ _ _ _ _ _ _ HC) (rc_63 _ _ _ _ _ _ _ _ _ _ _ _ HC))
as (h3 & h16 & _ & _ & _ & _ & _ & _ & OP4 & OP2). rewrite NP' in OP4, OP2. rewrite NOF in OP2.
assert (RAW : forall m x v, mbyte src0segs m x = Some v -> present m x -> m (Z_to_bv 64 x) = Some v).
{ intros m x v Hb [b Hp]. unfold mbyte in Hb. rewrite Hp in Hb. rewrite Hp. exact Hb. }
assert (OLDP : forall x, MEM <= x < MEM + OLDLEN -> present mem x).
{ intros x Hx. apply (old_present src0_msyms L A mem md g am fr MX (rc_used _ _ _ _ _ _ _ _ _ _ _ _ HC) (rc_fr _ _ _ _ _ _ _ _ _ _ _ _ HC) (rc_63 _ _ _ _ _ _ _ _ _ _ _ _ HC)).
  rewrite NM, NO. exact Hx. }
split; rewrite ?NM, ?NO, ?KP, ?KEND, ?KRSV, ?KRC, ?KOFF, ?KNOLD, ?KG, ?KNEED, <- ?KNPN; unfold w64.
- intros x Hx. apply (src0_scratch_hi regs x Hceil). apply SCR_scratch. exact Hx.
-   intros i Hi Hi13. destruct PMr as (PM1 & _).
assert (D : (i = 16 * OFF + 12 \/ i = 16 * OFF + 14 \/ i = 16 * OFF + 15) \/ ~ (16 * OFF + 12 <= i < 16 * OFF + 16)) by (clear - Hi Hi13; lia).
destruct D as [D | D].
+
destruct D as [-> | [-> | ->]].
* replace (RET + (16 * OFF + 12)) with (NP - 4 + Z.of_nat 0) by (unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.NP; lia).
rewrite (RAW _ _ _ (B4 0%nat ltac:(lia))); [| apply PRS; left; lia].
replace (MEM + (16 * OFF + 12)) with (P - 4 + Z.of_nat 0) by (clear - C8; lia).
rewrite (RAW _ _ _ (OP4 0%nat ltac:(lia))); [reflexivity | apply OLDP; clear - C8 C1 C2 C7; lia].
* replace (RET + (16 * OFF + 14)) with (NP - 2 + Z.of_nat 0) by (unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.NP; lia).
rewrite (RAW _ _ _ (B2 0%nat ltac:(lia))); [| apply PRS; left; lia].
replace (MEM + (16 * OFF + 14)) with (P - 2 + Z.of_nat 0) by (clear - C8; lia).
rewrite (RAW _ _ _ (OP2 0%nat ltac:(lia))); [reflexivity | apply OLDP; clear - C8 C1 C2 C7; lia].
* replace (RET + (16 * OFF + 15)) with (NP - 2 + Z.of_nat 1) by (unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.NP; lia).
rewrite (RAW _ _ _ (B2 1%nat ltac:(lia))); [| apply PRS; left; lia].
replace (MEM + (16 * OFF + 15)) with (P - 2 + Z.of_nat 1) by (clear - C8; lia).
rewrite (RAW _ _ _ (OP2 1%nat ltac:(lia))); [reflexivity | apply OLDP; clear - C8 C1 C2 C7; lia].
+ rewrite KEPT5.
* rewrite (PM1 i) by (clear - Hi C1 C2 C3 C4 C7; lia). apply kept2; [clear - Hi C1 C2 C7 C9 C10 C12; lia|].
unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.SCR, STK, OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.ERRN. rewrite ERRNO2_val. unfold src0_tp. clear - Hi C1 C2 C7 C9 C10 C12 C13 C25. lia.
* clear - Hi C1 C2 C3 C4 C7 C9 C10 C12 R0 R1 HCV. lia.
* unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.SCR, STK, OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.ERRN. rewrite ERRNO2_val. unfold src0_tp. clear - Hi C1 C2 C3 C4 R0 R1 C12 C13 RI. lia.
* clear - Hi C1 C2 C3 C4 C17 C18 RA. lia.
* unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.NP. clear - D C1. lia.
* unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.NPN, OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.NEND, OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.NP, OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.RSV'. clear - Hi C1 C2 C3 C4. lia.
- exact B3. - exact G16. - exact G24. - exact G28. - exact G32. - exact BEND. - exact BPN. - exact B45.
-   intros x Hx. destruct PMr as (PM1 & PM2 & _).
assert (D : ((NP - 4 <= x < NP) \/ (0 < RSV' /\ x = NPN) \/ (5 <= RSV' /\ NEND - 5 <= x <= NEND) \/ x = NEND) \/
~ ((NP - 4 <= x < NP) \/ (0 < RSV' /\ x = NPN) \/ (5 <= RSV' /\ NEND - 5 <= x <= NEND) \/ x = NEND)) by (clear; lia).
destruct D as [D|D]; [apply PRS; clear - D; tauto|].
unfold present. rewrite KEPT5; [| clear - Hx R0 R1 HCV; lia | | clear - Hx RA C17 C18; lia | clear - D; tauto | clear - D; tauto].
2:{ unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.SCR, STK, OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.ERRN. rewrite ERRNO2_val. unfold src0_tp. clear - Hx R0 R1 C12 C13 RI. lia. }
destruct (Z_lt_le_dec (x - RET) (Z.min OLDLEN NEEDED)) as [Hlt|Hge].
+ replace x with (RET + (x - RET)) by lia. rewrite (PM1 (x - RET)) by (clear - Hx Hlt; lia).
change (present mem2 (MEM + (x - RET))). apply (present_same mem).
* apply kept2; [clear - Hx Hlt C9 C10 C12; lia|]. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.SCR, STK, OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.ERRN. rewrite ERRNO2_val. unfold src0_tp. clear - Hx Hlt C9 C10 C12 C13 C25. lia.
* apply (old_present src0_msyms L A mem md g am fr MX (rc_used _ _ _ _ _ _ _ _ _ _ _ _ HC) (rc_fr _ _ _ _ _ _ _ _ _ _ _ _ HC) (rc_63 _ _ _ _ _ _ _ _ _ _ _ _ HC)).
rewrite NM, NO. clear - Hx Hlt. lia.
+ exists (Z_to_bv 8 0). replace x with (RET + (x - RET)) by lia. apply PM2. clear - Hx Hge. lia.
-   intros x Hx N1 N2 N3 N4. rewrite KEPT5; [| exact Hx | exact N4 | exact N3 | unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.NP; clear - N1 C1 C2 C3 C4; lia
| unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.NPN, OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.NEND, OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.NP; clear - N1 C1 C3 C4 C2; lia].
rewrite (keptM x Hx N2 N1). apply kept2; [exact Hx | exact N4].
- intros x Hx. apply PRS. right; left. exact Hx.
Qed.
Lemma run5 : SR src0segs (mkCfg msM md5) (to_state Et msM md5 (S5 rcr t) (ss_mem (S2ok rcr t))).
Proof. destruct md5_eq as (Emd5 & Hh5 & Hlz5). exact (S5_run Et msM md5 Hh5 Hlz5 rcr t st_ok_M). Qed.
Lemma leaf5 ms5 :
st_ok src0segs Et (S5 rcr t) ms5 -> frame_of Et (tail_regs fr n (stk2 rcr)) memM (ms_mem ms5) ->
SR src0segs (mkCfg ms5 md5)
(realloc_leaf src0_msyms (MRx src0_msyms) L A regs mem md (pp am fr) (fr_n fr) n (Some (p_ok A am fr n), A_ok A g am fr n)).
Proof using native_image_ctx Hne Hth PM PRE RETal RETarea RETimg XR.
intros HS5 HF5.
pose proof RETlo as R0. destruct md5_eq as (Emd5 & Hh5 & Hlz5).
pose proof (names_eq L A regs mem md g am fr n a ka rg HC) as (NM & NO & NP' & NG & NN & NOF & NNO).
pose proof names_ok as (KP & KEND & KRSV & KRC & KOFF & KNOLD & KG & KNEED & KNPN).
pose proof PRE as (_ & _ & _ & Hret & _).
destruct (S5_shape rcr t) as (Hpc5 & Hrv5 & Hcv5 & Ha05 & Hsm5).
destruct (at_S5 ms5 HS5 HF5) as (OM & WS & RP & A05 & E1).
assert (NEI : ReaW04.OLDLEN am <> ReaW04.NEEDED fr n) by (rewrite NO, NN; exact Hne).
destruct (realloc_ok_leaf src0_msyms L A mem md g am fr n RET (ms_mem ms5) (SCR regs) gctx NEI
ltac:(unfold PGSZ; exact RETpg) ltac:(clear - R0; lia) REThi
ltac:(intros e He Hq; apply (DISJ e He); rewrite <- NM, <- NO; exact Hq) NIMG RET_reserved_free OM)
as (MX5 & WF5 & BND5 & LE5 & ADDR5 & FRM5 & BLK5 & [EPP Pnz] & CNT5 & UB5 & _).
rewrite A'_is in MX5, WF5, BND5, BLK5, UB5. rewrite <- Emd5 in MX5. rewrite KOFF in EPP, Pnz, CNT5. rewrite NP' in CNT5. rewrite KNOLD in CNT5, UB5.
change (frame_ptr am 0 fr) with (pp am fr) in UB5.
pose proof Hcv5 as V1. unfold callee_view, callee_view0, view in V1. cbn [map] in V1.
apply (f_equal (fun l => List.nth 0 l (SLit 0))) in V1. cbn [List.nth] in V1. rewrite lit5 in V1 by lia. cbn [nat_to_reg] in V1.
eapply (SR_realloc_ret Et (S5 rcr t) ms5 md5 _ HS5 Hrv5 Hpc5 V1); [rewrite E1; exact Hret | exact Hh5 | exact Hlz5 |].
unfold realloc_leaf. exists (ReaW04.L' L A RET), (ms_regs ms5), (ms_mem ms5), md5. cbn [fst snd].
split; [rewrite E1; reflexivity|].
split.
-
unfold call_post_k. change (ms_segs src0_msyms) with src0segs.
split; [exact MX5|]. split; [exact WF5|]. split; [exact BND5|]. split; [exact LE5|].
split; [intros q k Hq _; exact (ADDR5 q k Hq)|]. split; [exact RP|].
split; [exists (ReaW04.vm' L md am fr n RET); exact Emd5|].
split; [| split; [exact BLK5|]].
+ intros x Hx _ _ N3 _. apply FRM5; [exact Hx|]. intros Hs. apply N3. apply SCR_scratch. exact Hs.
+ intros x Hs. apply WS. apply SCR_scratch in Hs. exact Hs.
-
split; [rewrite A05, EPP; reflexivity|]. split; [rewrite EPP; exact Pnz|].
split; [exact UB5|].
intros i Hi. rewrite EPP. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.P in CNT5. apply CNT5. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0f.NOLD. exact Hi.
Qed.
Theorem ok_leaf :
SR src0segs (mkCfg msM md5)
(realloc_leaf src0_msyms (MRx src0_msyms) L A regs mem md (pp am fr) (fr_n fr) n (Some (p_ok A am fr n), A_ok A g am fr n)).
Proof.
eapply SR_bind; [exact run5|].
intros c5 (ms5 & -> & HS5 & HF5). cbn [ms_mem msM] in HF5. rewrite ss_mem_S2ok, tail_mem_S2 in HF5.
exact (leaf5 ms5 HS5 HF5).
Qed.
End d.
Theorem src0_realloc_ok : OBL_ok_T.
Proof using native_image_ctx.
intros L A regs mem md g am fr n a ka rg HC Hth gd err regs2 mem2 RET mem' AT2 Hne PM CASES.
exact (ok_leaf L A regs mem md g am fr n a ka rg HC gd err regs2 mem2 RET mem' AT2 Hne PM CASES Hth).
Qed.
End c.

End NativeWorldImage.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Mm Require Import Mremap.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK1b YK15 YK0n YK0v YP0n YM06 YK0s YM02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YP0m YP0e YP09 YP02 YP0l YP0k YP06 YP03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YP04 YP0g.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YO0a YO0b YO0c.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YH03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YO0i YO0f YO0g YO0w YO0s YO0u YO15 YO10 YO0t YO0x.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReaW02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN03 YN02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReaW01 ReaW00.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN2b YN25 YN26 YN27 YN2d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReaW03 ReaW04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YN0b YN07 YN0a.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import ReaW0e ReaW06 ReaW07 ReaW0c ReaW0b ReaW09 ReaW0f ReaW08.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReaDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require YN0d YN07.
Import ListNotations.
Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
