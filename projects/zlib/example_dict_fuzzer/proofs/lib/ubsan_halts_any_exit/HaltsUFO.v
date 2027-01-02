(* SPDX-License-Identifier: MIT *)
(** * HaltsUFO: the UBSan build of example_dict_fuzzer halts, over the filtered run

    The program-tree refinement of the UBSan build ([U.Impl_closed]) and the no-refusal fact
    ([Spec.ProgNoEnomem.prog_no_enomem_any] at the source allocation limit) give the forced-only core through
    [HaltsFO.halts_core_of_impl]. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State Run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.Image.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Stage.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit Require Import HaltsFO.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ModelInv.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require ProgNoEnomem Unforced.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Tgt_example_dict_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Zlib_iface Zlib_closed Impl_closed.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.FO Require Import FOCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** The UBSan build: halting under memory forced-only, no budget premise. *)
Theorem halts_ubsan_core :
  halts_core alloc_forced_cfg source_alloc_limit AnyExit.codes
    (mkImage Tgt_example_dict_fuzzer_ubsan.M.loaded_segments Tgt_example_dict_fuzzer_ubsan.M.init_pc
             Tgt_example_dict_fuzzer_ubsan.M.phdrs).
Proof.
  exact (halts_core_of_impl usegs ustage _ _ segs_ok_usegs
           (U.Impl_closed.impl_U_of_zlib (fun CE => @U.Zlib_closed.zR CE) U.Zlib_closed.zlib_closed_all)
           (ProgNoEnomem.prog_no_enomem_any usegs ustage _ _ source_alloc_limit segs_ok_usegs
              ltac:(unfold Unforced.KLIM, Unforced.SMALLREQ, source_alloc_limit; lia))).
Qed.
