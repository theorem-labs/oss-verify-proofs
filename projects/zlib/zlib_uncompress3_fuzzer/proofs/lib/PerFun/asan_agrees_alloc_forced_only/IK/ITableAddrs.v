(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/IK/IDefs.v, SHA-256
   90efc1b781925beb8c696cab35216fbc033b10f3cfdec74166c972e05f437e78; definitions of IDefs.v, by themselves; comments
   added or reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/IK/ITableAddrs.v, SHA-256
   bd7da815246e117d0ba29711e774555305860aff0cd4293f24f9b397326e5344; with the module paths of this target. *)
(* Where inflate's tables stand in the plain and the UBSan program (the same place in both), and the address of a
   code table by its name.  The programs with ASan have them elsewhere, so their walks load IDefs.v alone. *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require Import
  InflateState.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK Require Import IDefs.
Open Scope Z_scope.

Definition ORDER_ADDR : Z := 67132.
Definition LENFIX_ADDR : Z := 67422.
Definition DISTFIX_ADDR : Z := 69470.
Definition LBASE_ADDR : Z := 67170.
Definition LEXT_ADDR : Z := 67232.
Definition DBASE_ADDR : Z := 67294.
Definition DEXT_ADDR : Z := 67358.
Definition JTAB_ADDR : Z := 67008.
Definition MOD31_ADDR : Z := 66928.
Definition cp_addr (cx : ictx) (cp : codeptr) : Z :=
  match cp with
  | CDyn ofs => c_p cx + o_codes + 4 * ofs
  | CLenfix => LENFIX_ADDR
  | CDistfix => DISTFIX_ADDR
  end.
