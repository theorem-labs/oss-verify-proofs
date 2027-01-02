(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2027-01: files of asan_agrees_alloc_forced_only are loaded in place of their namesakes in
   plain_halts_any_exit; a comment that says nothing about the proof is taken out. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.Tac
  asan_agrees_alloc_forced_only.Lib.Image asan_agrees_alloc_forced_only.Lib.ZBridge
  asan_agrees_alloc_forced_only.Lib.Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.P.InitMem
  asan_agrees_alloc_forced_only.P.Z_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_defl_model.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Zp_drep Zp_dkit Zp_trees_iface Zp_defl_iface Zp_slow_model Zp_slow_kit Zp_defl_kit
     Zp_flushpend Zp_defl_arms Zg_adler32_iface Zgp_defl_iface Zg_fast_fe Zgp_defl_iface2 Zgp_defl_path2 Zgp_defl_path2 Zgp_defl_path2 Zgp_defl_blocks Zp_ukit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel RefDeflFast6 RefDeflSlow6 RefDeflSafeS DeflateSafe RefDeflSafeFB.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma cfg_cell_fast_at : forall m a, relro_clean m ->
  (a = 0x2c648 \/ a = 0x2c658 \/ a = 0x2c668) ->
  rw_cells usegs m a [C8 (wz Z_DEFLATE_FAST)].
Proof.
  intros m a RC Ha. unfold relro_clean, RELRO_LO, RELRO_HI in RC. unfold Z_DEFLATE_FAST.
  pose (cs := [C8 (wz 0x19b44)]).
  destruct Ha as [-> |[-> | ->]];
  (lazymatch goal with |- rw_cells _ _ ?b _ =>
     apply (InitMem.rw_cells_recast usegs m b [CB 8 (cells_bytes cs)] cs);
     [ apply (InitMem.rw_cells_image0 usegs m b (cells_bytes cs));
       [ intros x Hx; apply RC; change (Z.of_nat (length (cells_bytes cs))) with 8 in Hx; lia
       | vm_compute; reflexivity | lia | change (Z.of_nat (length (cells_bytes cs))) with 8; lia ]
     | cbn; repeat split; exact I | vm_compute; reflexivity | reflexivity ] end).
Qed.

Lemma cfg_cell_fast : forall m lv, relro_clean m -> 1 <= lv <= 3 -> rw_cells usegs m (Z_CFG_TABLE + 16 * lv + 8) [C8 (wz Z_DEFLATE_FAST)].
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
