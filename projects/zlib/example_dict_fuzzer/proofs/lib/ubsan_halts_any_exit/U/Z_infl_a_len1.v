                                                  
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Z_infl_a_len1.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67 (through its copy projects/zlib/example_large_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/U/Z_infl_a_len1.v, which carries no licence lines), with its numbers changed for zlib/example_dict_fuzzer. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2027-01: files of asan_agrees_alloc_forced_only are loaded in place of their namesakes in
   plain_halts_any_exit; 7 lemmas that no proof uses are taken out. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.Tac
  asan_agrees_alloc_forced_only.Lib.Image asan_agrees_alloc_forced_only.Lib.ZBridge
  asan_agrees_alloc_forced_only.Lib.Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_ikit Z_ukit Z_infl_pure Z_infl_pure2 Zh_kit Z_infl_c_pure Z_infl_c_tab Z_infl_a_match Z_infl_a_distext Z_infl_a_dist1 Z_infl_a_dist Z_infl_defs.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import InflateArms Inflate
  RefInflateSafeD RefInflateSafeTY RefInflateArmLib RefInflateOkb RefInflateA_DIST1 RefInflateA_DIST2 RefInflateA_DIST
  RefInflateA_LEN1 RefInflateA_LEN RefInflateSafeOK RefInflateSafeOK2.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import InffastMem.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Definition PC_LEN_D : Z := 0x21070.
Definition PC_LEN_J1 : Z := 0x21148.
Definition len_Q1 (X : ictx) (s : inflate_state) (r : iregs) (r1 : iregs) (q : iscrh) : Prop :=
  let e := code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1)) in
  h19 q = wz (code_w e) /\ h7 q = wz (code_bits e) /\ h28 q = wz (code_w e ≫ 8)
  /\ h16 q = wz (ir_bits r1) /\ h11 q = wz (ir_bits r1) /\ h22 q = wz (ir_hold r1)
  /\ h12 q = wz (ir_have r1) /\ h17 q = wz (ir_have r1) /\ h5 q = wz (8 * ir_have r1)
  /\ h14 q = wz (il_NI (ix_L X) + ir_next r1) /\ h6 q = wz (il_NI (ix_L X) + ir_next r1)
  /\ h13 q = wz (cp_addr (ix_L X) (is_lencode s)) /\ h15 q = wz 1
  /\ h9 q = wz (il_NO (ix_L X) + ir_put r) /\ h10 q = wz (-2).
Definition PC_LEN_T : Z := 0x21270.
Definition len_QT (X : ictx) (here : Z) (rt : iregs) (Bv : Z) (r0 : iregs) (q : iscrh) : Prop :=
  h19 q = wz (code_w here) /\ h29 q = wz (code_op here) /\ h28 q = wz (code_w here ≫ 8) /\ h7 q = wz Bv
  /\ h11 q = wz (ir_bits rt) /\ h22 q = wz (ir_hold rt) /\ h12 q = wz (ir_have rt) /\ h14 q = wz (il_NI (ix_L X) + ir_next rt)
  /\ h9 q = wz (il_NO (ix_L X) + ir_put r0) /\ h10 q = wz (-2).
Definition PC_LEN_L2 : Z := 0x211bc.
Definition PC_LEN_J2 : Z := 0x21250.
Definition len_Q2 (X : ictx) (s : inflate_state) (last : Z) (r1 r2 : iregs) (q : iscrh) : Prop :=
  let e := code_at s (is_lencode s) (dec_idx2 last (ir_hold r2)) in
  h19 q = wz (code_w e) /\ h21 q = wz (code_w e ≫ 8) /\ h24 q = wz (code_bits e + code_bits last) /\ h20 q = wz (ir_bits r2)
  /\ h22 q = wz (ir_hold r2) /\ h12 q = wz (ir_have r2) /\ h31 q = wz (il_NI (ix_L X) + ir_next r2)
  /\ h11 q = wz (ir_bits r1) /\ h16 q = wz (ir_bits r1) /\ h17 q = wz (ir_have r1) /\ h5 q = wz (8 * ir_have r1) /\ h14 q = wz (il_NI (ix_L X) + ir_next r1)
  /\ h18 q = wz (code_bits last + ir_bits r1 - ir_bits r2)
  /\ h7 q = wz (code_bits last) /\ h29 q = wz (code_val last) /\ h28 q = wz (code_w last ≫ 8)
  /\ h13 q = wz (cp_addr (ix_L X) (is_lencode s)) /\ h15 q = wz 1
  /\ h9 q = wz (il_NO (ix_L X) + ir_put r1) /\ h10 q = wz (-2).
