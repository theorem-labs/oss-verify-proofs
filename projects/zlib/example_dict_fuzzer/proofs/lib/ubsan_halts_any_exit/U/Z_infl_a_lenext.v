                                                  
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Z_infl_a_lenext.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67 (through its copy projects/zlib/example_large_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/U/Z_infl_a_lenext.v, which carries no licence lines), with its numbers changed for zlib/example_dict_fuzzer. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2027-01: a local tactic that no proof uses is taken out; files of
   asan_agrees_alloc_forced_only are loaded in place of their namesakes in plain_halts_any_exit; 5 lemmas that no
   proof uses are taken out. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.Tac
  asan_agrees_alloc_forced_only.Lib.Image asan_agrees_alloc_forced_only.Lib.ZBridge
  asan_agrees_alloc_forced_only.Lib.Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_ikit Z_ukit Z_infl_pure Z_infl_pure2 Zh_kit Z_infl_c_pure Z_infl_c_tab Z_infl_a_match Z_infl_a_distext Z_infl_a_dist1 Z_infl_a_dist Z_infl_defs.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import InflateArms Inflate
  RefInflateSafeD RefInflateSafeTY RefInflateArmLib RefInflateOkb RefInflateA_LENEXT RefInflateA_DIST RefInflateSafeOK
  RefInflateSafeOK2.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import InffastMem.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Definition PC_LENEXT_NB : Z := 0x1f740.
Definition PC_LENEXT_OFF : Z := 0x212cc.
Definition PC_LENEXT_J : Z := 0x20394.
Definition LXE (X : ictx) (s : inflate_state) (r : iregs) (q : iscrh) : Prop :=
  h9 q = wz (il_NO (ix_L X) + ir_put r) /\ h10 q = wz (-2) /\ h18 q = wz (ir_bits r) /\ h22 q = wz (ir_hold r)
  /\ h11 q = wz (is_extra s) /\ h12 q = wz (ir_have r) /\ h14 q = wz (il_NI (ix_L X) + ir_next r).
Definition LXO (X : ictx) (r : iregs) (q : iscrh) : Prop :=
  h9 q = wz (il_NO (ix_L X) + ir_put r) /\ h10 q = wz (-2) /\ h18 q = wz (ir_bits r) /\ h22 q = wz (ir_hold r)
  /\ h12 q = wz (ir_have r) /\ h14 q = wz (il_NI (ix_L X) + ir_next r).
Definition LXQ (X : ictx) (s : inflate_state) (r : iregs) (r1 : iregs) (q : iscrh) : Prop :=
  h11 q = wz (is_extra s) /\ h13 q = wz (ir_bits r1) /\ h22 q = wz (ir_hold r1) /\ h24 q = wz (ir_have r1)
  /\ h25 q = wz (il_NI (ix_L X) + ir_next r1) /\ h9 q = wz (il_NO (ix_L X) + ir_put r) /\ h10 q = wz (-2).
