(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-10: relocated by R4Printf.BzPrintfPort (a Theorem Labs lane) onto plugin-hostd/fuzz_reply.asan from proofs/omx-clap-core/fuzz_state/lib/A/Bz/A/I_pcbits.v: module paths and 14 address numerals, rewritten in one pass, each paired by object (the code functions are identical modulo pc-relative fields): 0x107fe->0x107de string "cs[" (code ref printf_common+0x3d8 addi); 0x13a23->0x139f6 string "sS" (code ref printf_common+0x418 addi); 0x140dd->0x140b7 string "cCsS" (code ref printf_common+0x31c addi); 0x1480b->0x147f4 string "%d\n" (code ref emit_printf+0x30 addi); 0x152dc->0x152c4 string "'-+ #0" (code ref printf_common+0xe8 addi); 0x1588f->0x15877 string "usage: %s INPUT\n" (code ref main+0x1ac addi); 0x1638d->0x16314 string "aAeEfFgG" (code ref printf_common+0x2d8 addi); 0x1979b->0x196f6 string "cli: input >= %u bytes, refused\n" (code ref main+0x258 addi); 0x19aaa->0x199fd string "CS" (code ref printf_common+0x330 addi); 0x1b35e->0x1b2aa string "jztLq" (code ref printf_common+0x290 addi); 0x1c45d->0x1c3a5 string "diouxXn" (code ref format_get_value_size+0x24 addi); 0x1d7d3->0x1d72f string "cli: cannot open %s\n" (code ref main+0x2a0 addi); 0x1d7e8->0x1d744 string "cli: read error on %s\n" (code ref main+0x23c addi); 0x481a0->0x48ba8 format_get_value_size+0x0. *)
(* Modified by Theorem Labs, 2026-11: made from proofs/curl/fuzz_bufq/lib/R/A/Bz/A/I_pcbits.v, with its addresses and numbers changed; 13 of its 34 lines of code are new or changed and 76 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: internal commit ids in comments replaced by public commits or removed. *)
(* Modified by Theorem Labs, 2026-11: made from projects/curl/fuzz_bufq/proofs/lib/R/A/Bz/A/I_ikit.v, with its module paths and addresses changed; 1 of its 33 lines of code is new or changed and 2 lines of the source are left out. *)




From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac ImageA SysStep.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.A Require Import Layout Shadow R_small R_thread.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.

Definition try_init_entry : Z := 0x5db98.

Lemma try_init_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem) (lo : Z),
  rw_cells asegs m 0xc4fd8 [C1 (Z_to_bv 8 1)] ->
  stk asegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 16 -> 0x619000 <= lo ->
  mem_inv asegs m ->
  evt asegs (frame_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc 1 [(bv_unsigned sp - 16, bv_unsigned sp)] lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x5db98) fc None m (seg_rom asegs)).
Proof.
  intros until lo. intros AI ST LO LOLO MI.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  carve_frame 16%nat ST.
  do 9 lstep. if_false.
  do 3 lstep.
  release_frame FR ST (bv_unsigned sp).
  lstep.
  unfold frame_post. sys_finish.
Qed.
