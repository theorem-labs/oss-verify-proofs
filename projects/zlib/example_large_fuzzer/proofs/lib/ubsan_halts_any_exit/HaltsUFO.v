(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs *)
(* Modified by Theorem Labs, 2027-01: files of ubsan_agrees_alloc_forced_only are loaded in place of their namesakes
   in ubsan_halts_any_exit; comments are brought up to date. *)
(** * HaltsUFO: the UBSan build of example_large_fuzzer halts

    [HaltsFO.halts_core_of_impl] turns a build's program tree into the forced-only core; this file applies it
    to the tree of the UBSan build ([U.Impl_closed.impl_U_of_zlib]). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State Run.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Image.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Stage.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import ModelInv.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import Tgt_example_large_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_halts_any_exit Require Import HaltsFO.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require Zlib_iface Zlib_closed
  Impl_closed.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.FO Require Import FOCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** The UBSan build: halting under memory forced-only, no budget premise. *)
Theorem halts_ubsan_core :
  halts_core alloc_forced_cfg source_alloc_limit AnyExit.codes
    (mkImage Tgt_example_large_fuzzer_ubsan.M.loaded_segments Tgt_example_large_fuzzer_ubsan.M.init_pc
             Tgt_example_large_fuzzer_ubsan.M.phdrs).
Proof.
  exact (halts_core_of_impl usegs ustage _ _ segs_ok_usegs
           (U.Impl_closed.impl_U_of_zlib (fun CE => @U.Zlib_closed.zR CE) U.Zlib_closed.zlib_closed_all)).
Qed.
