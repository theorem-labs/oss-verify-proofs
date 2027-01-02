(* SPDX-License-Identifier: MIT *)
(** * HaltsPOkr — example_dict_fuzzer plain halts with status 0 or 2, the core

    [HaltsFO.halts_plain_core] with the exit set [okr_codes]: the same program-tree refinement of the plain
    build and the same no-refusal fact, through [HaltsOkr.halts_core_of_impl_okr]. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState
  Frame Exec ITree Nodes RegsEquiv Image.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Lib Require Import MustExitTree.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only Require Import TopLevel Obligations.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prog ModelInv
  ProgDet.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require ProgDetIface ProgNoEnomem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Src_zlib_example_dict_fuzzer_repro.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Rnd Zlib_iface Zlib_closed
  Impl_closed.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit Require Import HaltsFO.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts Require Import ExitsIn HaltsOkr.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** The plain build: halting with status 0 or 2 under memory forced-only, no budget premise. *)
Theorem halts_plain_core_okr :
  halts_core alloc_forced_cfg source_alloc_limit okr_codes
    (mkImage Src_zlib_example_dict_fuzzer_repro.M.loaded_segments Src_zlib_example_dict_fuzzer_repro.M.init_pc
             Src_zlib_example_dict_fuzzer_repro.M.phdrs).
Proof.
  exact (halts_core_of_impl_okr psegs pstage _ _ segs_ok_psegs
           (P.Impl_closed.impl_P_of_zlib (fun CE => @P.Zlib_closed.zR CE) P.Zlib_closed.zlib_closed_all)
           ProgNoEnomem.prog_no_enomem_P).
Qed.
