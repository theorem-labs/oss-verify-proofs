(* reloc-zl14c ed65780e1e3809fe1ee9c115b5284a2b *)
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
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState InflateArms Inflate Inftrees ItableModel RefInflateSafeD RefInflateSafeTY RefInflateArmLib RefInflateOkb RefInflateA_MATCH1 RefInflateA_DISTEXT RefInflateSafeOK2 RefInflateA_DIST1 RefInflateA_DIST2 RefInflateA_DIST RefInflateSafeOK InffastMem RefInflateA_LENEXT RefInflateA_LEN1 RefInflateA_LEN RefInflateA_TABLE RefInflateSafeOK3 RefInflateA_LENLENS1 RefInflateA_LENLENS2.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Z_bkit ZA_kit ZA_ienv Z_dimgA Z_iimgA Z_infl_ifaceA Z_infl_defsA Z_infl_c_kitA Z_infl_c_tabA Z_infl_t_kitA Z_infl_a_tableA Z_infl_a_lenlens1A.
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

Definition PC_LL2_B : Z := 0x9eee8.
Definition PC_LL2_O : Z := 0x9ef04.
Definition PC_LL2_X : Z := 0x9ef70.
Definition PC_LL_CALL : Z := 0x9efac.
Definition PC_LL_RET : Z := 0x9f014.

Section A_LENLENS2.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Definition HC (X : ictx) (r : iregs) (q : iscrh) : Prop :=
  h13 q = wz (il_As (ix_L X) + 160) /\ h14 q = wz (il_As (ix_L X) + 136) /\ h6 q = wz (il_As (ix_L X) + 1384)
  /\ h19 q = wz (Z.shiftr (il_As (ix_L X) + 156) 3 + SHB)
  /\ h1 q = wz (ix_Fr X) /\ h5 q = wz (ir_bits r) /\ h20 q = wz (ir_have r) /\ h26 q = wz (il_NI (ix_L X) + ir_next r) /\ h23 q = wz (ir_hold r).

Definition HC2 (X : ictx) (r : iregs) (q : iscrh) : Prop :=
  h13 q = wz (il_As (ix_L X) + 160) /\ h6 q = wz (il_As (ix_L X) + 1384) /\ h19 q = wz (Z.shiftr (il_As (ix_L X) + 156) 3 + SHB)
  /\ h1 q = wz (ix_Fr X) /\ h7 q = wz (ir_bits r) /\ h20 q = wz (ir_have r) /\ h26 q = wz (il_NI (ix_L X) + ir_next r) /\ h23 q = wz (ir_hold r).

Definition L2B (X : ictx) (r : iregs) (i : Z) (q : iscrh) : Prop :=
  h10 q = wz (ZA_ORDER + 2 * i) /\ h14 q = wz (ZA_ORDER + 2 * i) /\ h5 q = wz (2 * i) /\ h16 q = wz (i + 1) /\ h12 q = wz ZA_ORDER
  /\ HC2 X r q.

Definition ll_pre (s : inflate_state) : inflate_state := iset_lenbits (iset_lencode (iset_next s 0) (CDyn 0)) 7.

Definition LLCALL_st (X : ictx) (r : iregs) (x5 x7 x16 x17 x22 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state :=
  MS (mkR (wz PC_LL_RET) (wz (ix_spb X)) (ix_gp X) (ix_tp X) x5 (wz (il_As (ix_L X) + 1384)) x7 (ix_sp X) (wz (ix_spb X))
          (wz 0) (wz (il_As (ix_L X) + 168)) (wz 19) (wz (il_As (ix_L X) + 160)) (wz (il_As (ix_L X) + 136)) (wz (il_As (ix_L X) + 808)) x16 x17
          (wz (il_S (ix_L X))) (wz (ir_have r)) (wz (il_NI (ix_L X) + ir_next r)) (wz SHB)
          x22 (wz (ir_hold r)) (wz (shad (ix_Fr X))) (wz (ir_bits r)) (wz (Z.shiftr (il_As (ix_L X) + 156) 3 + SHB)) (wz (ix_Fr X)) x28 x29 x30 x31)
     F (wz ZA_INFLATE_TABLE) fc None m (seg_rom bsegs).

Definition LLRET_st (X : ictx) (r : iregs) (x22 : word) (v t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state :=
  MS (mkR (wz PC_LL_RET) (wz (ix_spb X)) (ix_gp X) (ix_tp X) t0 t1 t2 (ix_sp X) (wz (ix_spb X))
          v a1 a2 a3 a4 a5 a6 a7
          (wz (il_S (ix_L X))) (wz (ir_have r)) (wz (il_NI (ix_L X) + ir_next r)) (wz SHB)
          x22 (wz (ir_hold r)) (wz (shad (ix_Fr X))) (wz (ir_bits r)) (wz (Z.shiftr (il_As (ix_L X) + 156) 3 + SHB)) (wz (ix_Fr X))
          t3 t4 t5 t6)
     F (wz PC_LL_RET) fc None m (seg_rom bsegs).

Section LLcall.
Variable flush : Z.
Hypothesis CLCORE : codelens_coreA RT flush.
Hypothesis ITAB : inflate_table_cpsA RT.

Local Ltac ul2 := unfold ZA_ITAB_STACK, RT_STACK, STACK_WIN, USTACK_TOP in *; lia.

End LLcall.
End A_LENLENS2.
