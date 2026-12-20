(* reloc-zl14c 5427428c8eba50a94bd752f83540d060 *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.P Require Import InitMem Z_kit Z_dview Zp_drep Zp_dkit Zp_trees_iface Zp_defl_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Zp_slow_model.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.P Require Import Zp_slow_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_defl_model.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.P Require Import Zp_defl_kit Zp_flushpend Zp_defl_arms Z_adler32 Zg_adler32_iface Zgp_defl_iface Zgp_defl_iface2.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Zgp_defl_path2 Zgp_defl_path2 Zgp_defl_path2.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.P Require Import Zgp_defl_blocks.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel RefDeflFast6 RefDeflSlow6 RefDeflSafeS DeflateSafe.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma cfg_cell_fast_at : forall m a, relro_clean m ->
  (a = 0x295d8 \/ a = 0x295e8 \/ a = 0x295f8) ->
  rw_cells psegs m a [C8 (wz Z_DEFLATE_FAST)].
Proof.
  intros m a RC Ha. unfold relro_clean, RELRO_LO, RELRO_HI in RC. unfold Z_DEFLATE_FAST.
  pose (cs := [C8 (wz 0x19414)]).
  destruct Ha as [-> |[-> | ->]];
  (lazymatch goal with |- rw_cells _ _ ?b _ =>
     apply (InitMem.rw_cells_recast psegs m b [CB 8 (cells_bytes cs)] cs);
     [ apply (InitMem.rw_cells_image0 psegs m b (cells_bytes cs));
       [ intros x Hx; apply RC; change (Z.of_nat (length (cells_bytes cs))) with 8 in Hx; lia
       | vm_compute; reflexivity | lia | change (Z.of_nat (length (cells_bytes cs))) with 8; lia ]
     | cbn; repeat split; exact I | vm_compute; reflexivity | reflexivity ] end).
Qed.

Lemma cfg_cell_fast : forall m lv, relro_clean m -> 1 <= lv <= 3 -> rw_cells psegs m (Z_CFG_TABLE + 16 * lv + 8) [C8 (wz Z_DEFLATE_FAST)].
Proof.
  intros m lv RC H. apply cfg_cell_fast_at; [exact RC|]. unfold Z_CFG_TABLE.
  assert (C : lv = 1 \/ lv = 2 \/ lv = 3) by lia.
  destruct C as [-> |[-> | ->]]; cbn; tauto.
Qed.

Section BLOCKSG2.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : defl_ctx L inp rest0 lo r me.
Hypothesis HTFB : tr_flush_bits_stmt.
Hypothesis HFAST : deflate_fast_stmtg.
Hypothesis HSLOW : deflate_slow_stmtg.

End BLOCKSG2.
