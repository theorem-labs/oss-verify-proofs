(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Trevor Hansen, 2026-11: copied from CfgDefs.v (the contributor's ANULL proof, not in this repository) for VNULL's kit, in VNULL's namespace. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvGen.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.WireEnt.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0g.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.


(* CfgDefs: the large-input entry with a symbolic payload size, and the config view.
   - Entry (c_entry): Big2Loop's b_entry with a1 = size = atom 50 in [1025, CSMAX], the payload the ghost block
     (10, SOff 50 0) and NO region on atom 10; atom 60 = end = in + size (fact [5121, CEIL_MAX], from mr_blocks) with
     the alias in + size |-> SOff 60 0, so aliased2 rewrites every in + size + c (sums of atoms) to SOff 60 c.
   - The config view (rcfg): the payload's last 1024 bytes as the region [-1024, 0) on atom 60, data stream 1.  It is
     inserted when a load at SOff 60 c finds no region (cfg_ins, justified by CfgSnd.cfg_insert_ok from the
     payload-block frame) and dropped before every allocator / memset / memcpy site and the leaves (cfg_drop,
     CfgSnd.cfg_drop_ok), because the site checks accept regions only on ghost blocks or anchored atoms. *)
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YK14 YO0i YO0f YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d FStep YN3v.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL0g.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import PmPre DrvDefs DrvGen WireEnt Drv6Defs.
Import ListNotations.
Open Scope Z_scope.

Definition A_IN : nat := 10.
Definition A_SZ : nat := 50.
Definition A_END : nat := 60.
Definition D_CFG : nat := 1.
Definition CSMAX : Z := 2 ^ 28.

Definition rcfg : YP09.region := YP09.mkRegion (Some A_END) (-1024) 0 0 0 [mkChunk (-1024) (CData D_CFG 0 1024)].
Definition end_key : sv := SAlu ALU_ADD (SOff A_IN 0) (SOff A_SZ 0).
Definition end_fact : afact := mkAF (4096 + 1025) CEIL_MAX 0.

Definition c_regs : list sv := firstn 11 d_regs0 ++ SOff A_SZ 0 :: skipn 12 d_regs0.
Definition c_facts : facts :=
  mkFacts [(0%nat, mkAF (CEIL_MIN + LIB_STACK) (2 ^ 47 - 1) 4); (A_IN, blk_fact); (A_SZ, mkAF 1025 CSMAX 0);
           (A_END, end_fact)] [] [(end_key, SOff A_END 0)].
Definition c_raw : sstate :=
  mkSST HENTRY c_regs d_fregs0 (w_stack :: firstn 3 zimg ++ [w_data (SLit W_C) (SLit 0)]) None c_facts.
Definition c_entry : sstate := with_mem c_raw (map snd (drv_relayout B (ss_mem c_raw))).
Definition CGS0 : list (nat * sv) := [(A_IN, SOff A_SZ 0)].

Definition is_end_rg (r : YP09.region) : bool := obase_eqb (r_base r) (Some A_END).
Definition cfg_drop (ss : sstate) : sstate := with_mem ss (List.filter (fun r => negb (is_end_rg r)) (ss_mem ss)).
Definition gb_wo (a : nat) (gb : list (nat * Z)) : list (nat * Z) := List.filter (fun x => negb (Nat.eqb (fst x) a)) gb.
(* insertion: no view yet, and every region passes block_sep_check against the other ghost blocks (so none lies on the
   payload block, which is what cfg_insert_ok needs) *)
Definition cfg_ins_ok (ss : sstate) (gb : list (nat * Z)) : bool :=
  negb (existsb is_end_rg (ss_mem ss)) && block_sep_check B (ss_facts ss) (gb_wo A_IN gb) (ss_mem ss).
Definition cfg_ins (ss : sstate) : sstate := with_mem ss (rcfg :: ss_mem ss).

End NativeWorldImage.
