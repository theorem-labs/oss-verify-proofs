(* SPDX-License-Identifier: MIT *)
(** * FO.Thm_eq_ubsan_fo: the plain and the UBSan build of compress_fuzzer agree, from the UBSan side's refinement

    The statement is about the filtered runs: [FOCore.alloc_forced_cfg] is the configuration in which no allocation is
    refused.  The premise [TargetSafeR.NoCkFail] says that the fuzz target's own check never fails; the models have no
    exit for that case.  The two sides:
    - the plain program: its runs have the trace set [Once.Trace.run_T] and no error ([Once.PlainRun.plain_run_src]);
    - the UBSan build: its program refinement [impl_U_stmt] is a premise here and is proved in [FO.Thm_eq_ubsan_U];
      [ProgDet.prog_model_ok_run] gives the facts about its model and [ProgDet.prog_det_gen] its trace set
      [Canon.canonT], which is the same set ([Once.SameTrace.canonT_same]).
    Then the [budget] cell of the release. *)

From OSSVerify.Proofs.zlib.compress_fuzzer.lib Require Once.PlainRun.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Frame Exec ITree Nodes RegsEquiv Image Stage.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require Import TopLevel Obligations ProofBase.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prog ModelInv Unforced ProgDetIface ProgDet ProgNoEnomem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec Require TargetSafeR.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.World Require Import Src_zlib_compress_fuzzer_repro.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_compress_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Once Require SameTrace.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.FO Require Import FOCore CfUbsanU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Theorem eq_ubsan_scfg_of : TargetSafeR.NoCkFail -> impl_U_stmt ->
  strong_universal_error_free_T_scfg alloc_forced_cfg
    (mkImage Src_zlib_compress_fuzzer_repro.M.loaded_segments Src_zlib_compress_fuzzer_repro.M.init_pc
       Src_zlib_compress_fuzzer_repro.M.phdrs)
    (mkImage Tgt_compress_fuzzer_ubsan.M.loaded_segments Tgt_compress_fuzzer_ubsan.M.init_pc
       Tgt_compress_fuzzer_ubsan.M.phdrs).
Proof.
  intros NOCK HU.
  intros enP enU inp HeP HeU Hi.
  destruct (Once.PlainRun.plain_run_src enP inp HeP Hi) as [HtrP HerrP].
  pose proof (valid_input_either_of_valid_input _ Hi) as Hie.
  destruct (prog_model_ok_run NOCK usegs ustage Tgt_compress_fuzzer_ubsan.M.init_pc Tgt_compress_fuzzer_ubsan.M.phdrs
              target_alloc_limit enU inp segs_ok_usegs prog_no_enomem_U HeU Hie) as [Hl Hs].
  destruct (run_of_tree usegs Tgt_compress_fuzzer_ubsan.M.init_pc Tgt_compress_fuzzer_ubsan.M.phdrs target_alloc_limit
              (the_prog usegs ustage inp enU) (epost the_post) enU inp
              (valid_input_either_channel_reader _ Hie) (HU enU inp HeU Hi) Hl Hs) as (HtrT & HerrT & _).
  split; [exact HerrP|]. split; [exact HerrT|].
  intros tr. rewrite (HtrP tr), (HtrT tr). rewrite <- (SameTrace.canonT_same NOCK (in_argv inp) (in_fs inp) tr).
  symmetry. exact (prog_det_gen NOCK usegs ustage Tgt_compress_fuzzer_ubsan.M.init_pc Tgt_compress_fuzzer_ubsan.M.phdrs
                     target_alloc_limit segs_ok_usegs prog_no_enomem_U enU inp HeU Hie tr).
Qed.

Theorem eq_ubsan_budgets_of : TargetSafeR.NoCkFail -> impl_U_stmt ->
  strong_universal_error_free_T_scfg_budgets alloc_forced_cfg ShippedBudgets.lim_source ShippedBudgets.lim_target
    (mkImage Src_zlib_compress_fuzzer_repro.M.loaded_segments Src_zlib_compress_fuzzer_repro.M.init_pc
       Src_zlib_compress_fuzzer_repro.M.phdrs)
    (mkImage Tgt_compress_fuzzer_ubsan.M.loaded_segments Tgt_compress_fuzzer_ubsan.M.init_pc
       Tgt_compress_fuzzer_ubsan.M.phdrs).
Proof.
  intros NOCK HU.
  cbv delta [ShippedBudgets.lim_source ShippedBudgets.lim_target].
  apply strong_universal_error_free_T_scfg_budgets_of_scfg. exact (eq_ubsan_scfg_of NOCK HU).
Qed.
