(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: module paths and numbers changed for zlib/example_dict_fuzzer. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2027-01: files of asan_agrees_alloc_forced_only are loaded in place of their namesakes in
   plain_halts_any_exit; a comment that says nothing about the proof is taken out. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.Tac
  asan_agrees_alloc_forced_only.Lib.Image asan_agrees_alloc_forced_only.Lib.ZBridge
  asan_agrees_alloc_forced_only.Lib.Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_ikit Z_infl_defs.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import InflateArms Inflate
  RefInflateSafeD RefInflateSafeTY.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition PC_LENLENS_E : Z := 0x1fd20.
Definition PC_CODELENS_E : Z := 0x1feb8.

Definition lenlens_core_stmt (flush : Z) : Prop := forall X w q ms,
  ix_flush X = flush -> ILOOPh X w PC_LENLENS_E q ms ->
  h17 q = wz (is_have (w_s w)) -> h14 q = wz (il_NI (ix_L X) + ir_next (w_r w)) -> h12 q = wz (ir_have (w_r w)) ->
  h9 q = wz (il_NO (ix_L X) + ir_put (w_r w)) -> h11 q = wz (ix_flush X) -> h13 q = wz (il_S (ix_L X)) ->
  h18 q = wz (ir_bits (w_r w)) -> h22 q = wz (ir_hold (w_r w)) ->
  ix_ok X -> WINV w -> ATY (w_s w) -> PATI X w -> is_mode (w_s w) = LENLENS ->
  evt usegs (fun ms' => IPOST X (arm_LENLENS ivar_ref flush w) ms' /\ PATI X (wof (arm_LENLENS ivar_ref flush w))) ms.

Definition codelens_core_stmt (flush : Z) : Prop := forall X w q ms,
  ix_flush X = flush -> ILOOPh X w PC_CODELENS_E q ms ->
  h9 q = wz (il_NO (ix_L X) + ir_put (w_r w)) -> h10 q = wz (-2) -> h18 q = wz (ir_bits (w_r w)) -> h22 q = wz (ir_hold (w_r w)) ->
  h24 q = wz (ir_have (w_r w)) -> h25 q = wz (il_NI (ix_L X) + ir_next (w_r w)) ->
  ix_ok X -> WINV w -> ATY (w_s w) -> PATI X w -> is_mode (w_s w) = CODELENS ->
  evt usegs (fun ms' => IPOST X (arm_CODELENS ivar_ref flush w) ms' /\ PATI X (wof (arm_CODELENS ivar_ref flush w))) ms.

Definition len__core_stmt : Prop := forall X w x26 x12 ms,
  ILOOP X w PC_LEN_ x26 x12 ms -> ix_ok X -> WINV w -> PATI X w -> is_mode (w_s w) = LEN_ ->
  evt usegs (fun ms' => IPOST X (arm_LEN_ ivar_ref w) ms' /\ PATI X (wof (arm_LEN_ ivar_ref w))) ms.
