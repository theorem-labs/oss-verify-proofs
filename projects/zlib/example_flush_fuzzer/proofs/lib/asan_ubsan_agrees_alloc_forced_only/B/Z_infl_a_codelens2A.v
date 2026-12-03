(* reloc-zl14c b182327d950cbf6dc3123c01aa087658 *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
(* reloc_lits: moved to the unpatched link (both) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit Z_infl_pure Z_infl_pure2.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_infl_defs Z_infl_defs2 Z_infl_c_pure Z_infl_a_dist Z_infl_a_lenlens1.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState InflateArms Inflate Inftrees ItableModel RefInflateSafeD RefInflateSafeTY RefInflateArmLib RefInflateOkb RefInflateA_MATCH1 RefInflateA_DISTEXT RefInflateSafeOK2 RefInflateA_DIST1 RefInflateA_DIST2 RefInflateA_DIST RefInflateSafeOK InffastMem RefInflateA_LENEXT RefInflateA_LEN1 RefInflateA_LEN RefInflateA_TABLE RefInflateSafeOK3 RefInflateA_LENLENS1 RefInflateA_LENLENS2 RefInflateA_CODELENS1 RefInflateA_CODELENS11 RefInflateSafeA5.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Z_bkit ZA_kit ZA_ienv Z_dimgA Z_iimgA Z_infl_ifaceA Z_infl_defsA Z_infl_c_kitA Z_infl_c_tabA Z_infl_t_kitA Z_infl_a_tableA Z_infl_a_lenlens1A Z_infl_a_lenlensA Z_infl_a_codelens1A.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Z_infl_c_pure Z_infl_c_tab.
Local Opaque inflate_table.

Local Ltac shpc := lazymatch goal with |- evt _ _ (MS _ _ ?pc _ _ _ _) => idtac pc | |- _ => idtac "no-evt" end.
Local Ltac shregs := lazymatch goal with |- evt _ _ (MS ?R _ ?pc _ _ _ _) => idtac pc R | |- _ => idtac "no-evt" end.

Section A_CL2.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Definition PC_CL_R : Z := 0x9f5dc.
Definition PC_CL_RX : Z := 0x9f630.

Definition CLR (X : ictx) (s : inflate_state) (r : iregs) (i cnt v : Z) (q : iscrh) : Prop :=
  h16 q = wz i /\ h13 q = wz cnt /\ h30 q = wz v /\ h14 q = wz 320 /\ h10 q = wz (il_As (ix_L X) + 156)
  /\ h28 q = wz (il_NI (ix_L X) + ir_next r) /\ h26 q = wz (ir_have r) /\ h23 q = wz (ir_hold r) /\ CLK X s q.

End A_CL2.

Section A_CL2b.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Definition CLBPOST (X : ictx) (Σ : rts RT) (res : ares bool) : machine_state -> Prop :=
  match res with
  | ARun true w1 => fun ms' =>
      (exists q, if is_have (w_s w1) <? is_nlen (w_s w1) + is_ndist (w_s w1)
                 then ILOOPc RT (is_nlen (w_s w1)) (ir_bits (w_r w1)) (ir_next (w_r w1)) X w1 Σ PC_CL_B q ms' /\ CLB X (w_s w1) (w_r w1) (is_have (w_s w1)) q
                 else ILOOPc RT (is_nlen (w_s w1)) (ir_bits (w_r w1)) (ir_next (w_r w1)) X w1 Σ PC_CL_X q ms' /\ CLX X (w_r w1) q)
      /\ PATI X w1
  | ARun false w1 => fun ms' => (exists x10 x11 x12 x26 x29, ILOOP RT X w1 Σ PC_DISPATCH x10 x11 x12 x26 x29 ms') /\ PATI X w1
  | ALeave w' => fun ms' => ILEAVE RT X w' Σ ms' /\ PATI X w'
  | ARet _ _ => fun _ => False
  end.

Definition CLPOST (X : ictx) (Σ : rts RT) (res : ares unit) : machine_state -> Prop :=
  match res with
  | ARun _ w1 => fun ms' =>
      (if is_mode (w_s w1) =? BAD then exists x10 x11 x12 x26 x29, ILOOP RT X w1 Σ PC_DISPATCH x10 x11 x12 x26 x29 ms'
       else exists q, ILOOPc RT (is_nlen (w_s w1)) (ir_bits (w_r w1)) (ir_next (w_r w1)) X w1 Σ PC_CL_X q ms' /\ CLX X (w_r w1) q)
      /\ PATI X w1
  | ALeave w' => fun ms' => ILEAVE RT X w' Σ ms' /\ PATI X w'
  | ARet _ _ => fun _ => False
  end.

End A_CL2b.
