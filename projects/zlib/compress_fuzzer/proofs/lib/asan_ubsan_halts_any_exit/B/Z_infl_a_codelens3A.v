(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/X_close.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 52 of its 68 lines of code are new or changed and 245 lines of the source are left out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit Z_infl_pure Z_infl_pure2.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Z_infl_defs Z_infl_defs2 Z_infl_c_pure Z_infl_a_dist Z_infl_a_lenlens1.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg ZIface InflateState InflateArms Inflate Inftrees ItableModel RefInflateSafeD RefInflateSafeTY RefInflateArmLib RefInflateOkb RefInflateA_MATCH1 RefInflateA_DISTEXT RefInflateSafeOK2 RefInflateA_DIST1 RefInflateA_DIST2 RefInflateA_DIST RefInflateSafeOK InffastMem RefInflateA_LENEXT RefInflateA_LEN1 RefInflateA_LEN RefInflateA_TABLE RefInflateSafeOK3 RefInflateA_LENLENS1 RefInflateA_LENLENS2 RefInflateA_CODELENS1 RefInflateA_CODELENS11 RefInflateSafeA5.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Z_bkit ZA_kit ZA_ienv Z_dimgA Z_iimgA Z_infl_ifaceA Z_infl_defsA Z_infl_c_kitA Z_infl_c_tabA Z_infl_t_kitA Z_infl_a_tableA Z_infl_a_lenlens1A Z_infl_a_lenlensA Z_infl_a_codelens1A Z_infl_a_codelens2A.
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
Local Ltac OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Z_infl_c_pure Z_infl_c_tab.
Local Opaque inflate_table.

Local Ltac shpc := lazymatch goal with |- evt _ _ (MS _ _ ?pc _ _ _ _) => idtac pc | |- _ => idtac "no-evt" end.
Local Ltac shregs := lazymatch goal with |- evt _ _ (MS ?R _ ?pc _ _ _ _) => idtac pc R | |- _ => idtac "no-evt" end.
Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.
Local Ltac ul2 := unfold ZA_ITAB_STACK, RT_STACK, STACK_WIN, USTACK_TOP in *; lia.

Section A_CL3a.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Definition PC_CL_RET1 : Z := 0x9fe38.
Definition PC_CL_RET2 : Z := 0xa0b5c.

(* at the two inflate_table calls of 1.4 B CODELENS (0x9fe3c / 0xa0b60) have
   sits in s10 (1.3.1 s5) and s4 is free (1.3.1 s4 was the shad Fr home), so the call states hold have at x26 and
   the free word (still named x26) at x20. *)
Definition cl_pre1 (s : inflate_state) : inflate_state := iset_lenbits (iset_lencode (iset_next s 0) (CDyn 0)) 9.

Definition CL1CALL_st (X : ictx) (s : inflate_state) (r : iregs) (x6 x7 x16 x26 x25 x22 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state :=
  MS (mkR (wz PC_CL_RET1) (wz (ix_spb X)) (ix_gp X) (ix_tp X) (wz (ir_bits r)) x6 x7 (ix_sp X) (wz (ix_spb X))
          (wz 1) (wz (il_As (ix_L X) + 168)) (wz (is_nlen s)) (wz (il_As (ix_L X) + 160)) (wz (il_As (ix_L X) + 136)) (wz (il_As (ix_L X) + 808)) x16 (wz (ir_have r))
          (wz (il_S (ix_L X))) (wz (Z.shiftr (il_As (ix_L X) + 160) 3 + SHB)) x26 (wz SHB)
          x22 (wz (ir_hold r)) (wz (shad (ix_Fr X))) x25 (wz (ir_have r)) (wz (ix_Fr X)) x28 x29 x30 x31)
     F (wz ZA_INFLATE_TABLE) fc None m (seg_rom bsegs).

End A_CL3a.

Section A_CL3b.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Definition CL1RET_st (X : ictx) (r : iregs) (x26 x25 x22 : word) (v t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state :=
  MS (mkR (wz PC_CL_RET1) (wz (ix_spb X)) (ix_gp X) (ix_tp X) t0 t1 t2 (ix_sp X) (wz (ix_spb X))
          v a1 a2 a3 a4 a5 a6 a7
          (wz (il_S (ix_L X))) (wz (Z.shiftr (il_As (ix_L X) + 160) 3 + SHB)) x26 (wz SHB)
          x22 (wz (ir_hold r)) (wz (shad (ix_Fr X))) x25 (wz (ir_have r)) (wz (ix_Fr X))
          t3 t4 t5 t6)
     F (wz PC_CL_RET1) fc None m (seg_rom bsegs).
Section CLcall1.
Hypothesis ITAB : inflate_table_cpsA RT.

End CLcall1.

Definition cl_pre2 (s : inflate_state) : inflate_state := iset_distbits (iset_distcode s (CDyn (is_next s))) 6.

Definition CL2CALL_st (X : ictx) (s : inflate_state) (r : iregs) (x5 x6 x7 x16 x17 x26 x25 x22 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state :=
  MS (mkR (wz PC_CL_RET2) (wz (ix_spb X)) (ix_gp X) (ix_tp X) x5 x6 x7 (ix_sp X) (wz (ix_spb X))
          (wz 2) (wz (il_As (ix_L X) + 168 + 2 * is_nlen s)) (wz (is_ndist s)) (wz (il_As (ix_L X) + 160)) (wz (il_As (ix_L X) + 140)) (wz (il_As (ix_L X) + 808))
          x16 x17
          (wz (il_S (ix_L X))) (wz (Z.shiftr (il_As (ix_L X) + 160) 3 + SHB)) x26 (wz SHB)
          x22 (wz (ir_hold r)) (wz (shad (ix_Fr X))) x25 (wz (ir_have r)) (wz (ix_Fr X)) x28 x29 x30 x31)
     F (wz ZA_INFLATE_TABLE) fc None m (seg_rom bsegs).

End A_CL3b.
