(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
(* Modified by Theorem Labs, 2027-01: 6 lemmas that no proof uses are taken out; comments that say nothing about the
   proof are taken out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import MState Mem Frame Cells Step ImageA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Layout RT_iface D_defs D_kit D_libiface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition LIBC_configuration_table : list cell :=
  [C2 (Z_to_bv 64 0); C2 (Z_to_bv 64 0); C2 (Z_to_bv 64 0); C2 (Z_to_bv 64 0); C8 (Z_to_bv 64 0x8b31c);
   C2 (Z_to_bv 64 4); C2 (Z_to_bv 64 4); C2 (Z_to_bv 64 8); C2 (Z_to_bv 64 4); C8 (Z_to_bv 64 0x8ea8c);
   C2 (Z_to_bv 64 4); C2 (Z_to_bv 64 5); C2 (Z_to_bv 64 16); C2 (Z_to_bv 64 8); C8 (Z_to_bv 64 0x8ea8c);
   C2 (Z_to_bv 64 4); C2 (Z_to_bv 64 6); C2 (Z_to_bv 64 32); C2 (Z_to_bv 64 32); C8 (Z_to_bv 64 0x8ea8c);
   C2 (Z_to_bv 64 4); C2 (Z_to_bv 64 4); C2 (Z_to_bv 64 16); C2 (Z_to_bv 64 16); C8 (Z_to_bv 64 0x901f0);
   C2 (Z_to_bv 64 8); C2 (Z_to_bv 64 16); C2 (Z_to_bv 64 32); C2 (Z_to_bv 64 32); C8 (Z_to_bv 64 0x901f0);
   C2 (Z_to_bv 64 8); C2 (Z_to_bv 64 16); C2 (Z_to_bv 64 128); C2 (Z_to_bv 64 128); C8 (Z_to_bv 64 0x901f0);
   C2 (Z_to_bv 64 8); C2 (Z_to_bv 64 32); C2 (Z_to_bv 64 128); C2 (Z_to_bv 64 256); C8 (Z_to_bv 64 0x901f0);
   C2 (Z_to_bv 64 32); C2 (Z_to_bv 64 128); C2 (Z_to_bv 64 258); C2 (Z_to_bv 64 1024); C8 (Z_to_bv 64 0x901f0);
   C2 (Z_to_bv 64 32); C2 (Z_to_bv 64 258); C2 (Z_to_bv 64 258); C2 (Z_to_bv 64 4096); C8 (Z_to_bv 64 0x901f0)].

Definition LIBC_z_errmsg : list cell :=
  [C8 (Z_to_bv 64 0x211a0); C8 (Z_to_bv 64 0x211c0); C8 (Z_to_bv 64 0x211e0); C8 (Z_to_bv 64 0x21200); C8 (Z_to_bv 64 0x21220);
   C8 (Z_to_bv 64 0x21240); C8 (Z_to_bv 64 0x21260); C8 (Z_to_bv 64 0x212a0); C8 (Z_to_bv 64 0x212c0); C8 (Z_to_bv 64 0x211e0)].

Definition LIBC_static_l_desc : list cell :=
  [C8 (Z_to_bv 64 0x23040); C8 (Z_to_bv 64 0x23680); C4 (Z_to_bv 64 257); C4 (Z_to_bv 64 286); C4 (Z_to_bv 64 15);
   CB 4 [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0]].

Definition LIBC_static_d_desc : list cell :=
  [C8 (Z_to_bv 64 0x235e0); C8 (Z_to_bv 64 0x23720); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 30); C4 (Z_to_bv 64 15);
   CB 4 [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0]].

Definition LIBC_static_bl_desc : list cell :=
  [C8 (Z_to_bv 64 0x0); C8 (Z_to_bv 64 0x237c0); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 19); C4 (Z_to_bv 64 7);
   CB 4 [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0]].

Definition LIB_RO_CELLS : list (Z * list cell) :=
  [(0xbb880, LIBC_configuration_table); (0xbb940, LIBC_z_errmsg); (0xbb9c0, LIBC_static_l_desc); (0xbba00, LIBC_static_d_desc); (0xbba40, LIBC_static_bl_desc)].

Definition LIB_A (m : mem) : Prop := Forall (fun p => ro_cells asegs m (fst p) (snd p)) LIB_RO_CELLS.
