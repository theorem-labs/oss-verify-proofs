(* SPDX-License-Identifier: MIT *)
(** * ubsan_agrees_alloc_forced_only.FO.Thm_equiv_ubsan_fo — example_dict_fuzzer plain/UBSan equivalence, forced-only

    [Obligations.base_ubsan_from_obligations] (in the folder [asan_agrees_alloc_forced_only]) states the tree route over
    the filtered run: from the three [base_obligations] it concludes [strong_universal_error_free_T_scfg] at
    [FOCore.alloc_forced_cfg].  The three obligations come from the same facts the halting walks use: the closed
    program refinements of the plain and UBSan builds ([P.Impl_closed.impl_P_of_zlib], [U.Impl_closed.impl_U_of_zlib]),
    the tree facts of [Spec.ProgDet.prog_model_ok_run] under the no-refusal facts of [Spec.ProgNoEnomem], and the trace
    equivalence of the two trees ([Spec.ProgDet.trees_equiv_of_no_enomem]).  The release [budget] cell then follows by
    the spec's own bridge [strong_universal_error_free_T_scfg_budgets_of_scfg].  The facts about the UBSan build stand
    in the folder [ubsan_halts_any_exit], the other ones in [asan_agrees_alloc_forced_only]. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.PropExec
  asan_agrees_alloc_forced_only.Lib.MState asan_agrees_alloc_forced_only.Lib.Frame
  asan_agrees_alloc_forced_only.Lib.Exec asan_agrees_alloc_forced_only.Lib.ITree asan_agrees_alloc_forced_only.Lib.Nodes
  asan_agrees_alloc_forced_only.Lib.RegsEquiv asan_agrees_alloc_forced_only.Lib.Image.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Stage.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.TopLevel
  asan_agrees_alloc_forced_only.Obligations.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prog ModelInv
  ProgDetIface ProgDet ProgNoEnomem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Src_zlib_example_dict_fuzzer_repro.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Tgt_example_dict_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require asan_agrees_alloc_forced_only.P.Rnd
  asan_agrees_alloc_forced_only.P.Zlib_iface asan_agrees_alloc_forced_only.P.Zlib_closed
  asan_agrees_alloc_forced_only.P.Impl_closed.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Zlib_iface Zlib_closed Impl_closed.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.FO Require Import FOCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Theorem equiv_ubsan_scfg :
  strong_universal_error_free_T_scfg alloc_forced_cfg
    (mkImage Src_zlib_example_dict_fuzzer_repro.M.loaded_segments Src_zlib_example_dict_fuzzer_repro.M.init_pc
       Src_zlib_example_dict_fuzzer_repro.M.phdrs)
    (mkImage Tgt_example_dict_fuzzer_ubsan.M.loaded_segments Tgt_example_dict_fuzzer_ubsan.M.init_pc
       Tgt_example_dict_fuzzer_ubsan.M.phdrs).
Proof.
  apply base_ubsan_from_obligations. constructor.
  - intros en inp He Hi. split.
    + exact (OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P.Impl_closed.impl_P_of_zlib
               (fun CE => @OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P.Zlib_closed.zR CE)
               OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P.Zlib_closed.zlib_closed_all
               en inp He Hi).
    + exact (prog_model_ok_run psegs pstage _ _ source_alloc_limit en inp segs_ok_psegs prog_no_enomem_P He
               (valid_input_either_of_valid_input _ Hi)).
  - intros en inp He Hi. split.
    + exact (OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U.Impl_closed.impl_U_of_zlib
               (fun CE => @OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U.Zlib_closed.zR CE)
               OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U.Zlib_closed.zlib_closed_all
               en inp He Hi).
    + exact (prog_model_ok_run usegs ustage _ _ target_alloc_limit en inp segs_ok_usegs prog_no_enomem_U He
               (valid_input_either_of_valid_input _ Hi)).
  - intros enP enU inp HeP HeU Hi.
    exact (trees_equiv_of_no_enomem prog_no_enomem_P prog_no_enomem_U enP enU inp HeP HeU
             (valid_input_either_of_valid_input _ Hi)).
Qed.

Theorem equiv_ubsan_alloc_forced :
  strong_universal_error_free_T_scfg_budgets alloc_forced_cfg ShippedBudgets.lim_source ShippedBudgets.lim_target
    (mkImage Src_zlib_example_dict_fuzzer_repro.M.loaded_segments Src_zlib_example_dict_fuzzer_repro.M.init_pc
       Src_zlib_example_dict_fuzzer_repro.M.phdrs)
    (mkImage Tgt_example_dict_fuzzer_ubsan.M.loaded_segments Tgt_example_dict_fuzzer_ubsan.M.init_pc
       Tgt_example_dict_fuzzer_ubsan.M.phdrs).
Proof.
  cbv delta [ShippedBudgets.lim_source ShippedBudgets.lim_target].
  apply strong_universal_error_free_T_scfg_budgets_of_scfg.
  exact equiv_ubsan_scfg.
Qed.
