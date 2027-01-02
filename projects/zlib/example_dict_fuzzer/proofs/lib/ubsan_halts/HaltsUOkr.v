(* SPDX-License-Identifier: MIT *)
(** * HaltsUOkr — example_dict_fuzzer UBSan halts with status 0 or 2, the core

    [HaltsUFO.halts_ubsan_core] with the exit set [okr_codes]: the same program-tree refinement of the UBSan
    build and the same no-refusal fact, through [HaltsOkr.halts_core_of_impl_okr]. *)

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
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import plain_halts.ExitsIn ubsan_halts.HaltsOkr.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** The UBSan build: halting with status 0 or 2 under memory forced-only, no budget premise. *)
Theorem halts_ubsan_core_okr :
  halts_core alloc_forced_cfg source_alloc_limit okr_codes
    (mkImage Tgt_example_dict_fuzzer_ubsan.M.loaded_segments Tgt_example_dict_fuzzer_ubsan.M.init_pc
             Tgt_example_dict_fuzzer_ubsan.M.phdrs).
Proof.
  exact (halts_core_of_impl_okr usegs ustage _ _ segs_ok_usegs
           (U.Impl_closed.impl_U_of_zlib (fun CE => @U.Zlib_closed.zR CE) U.Zlib_closed.zlib_closed_all)
           (ProgNoEnomem.prog_no_enomem_any usegs ustage _ _ source_alloc_limit segs_ok_usegs
              ltac:(unfold Unforced.KLIM, Unforced.SMALLREQ, source_alloc_limit; lia))).
Qed.
