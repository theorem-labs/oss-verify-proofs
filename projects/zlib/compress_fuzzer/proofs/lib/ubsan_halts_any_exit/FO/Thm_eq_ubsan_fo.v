(* SPDX-License-Identifier: MIT *)
(** * FO.Thm_eq_ubsan_fo — compress_fuzzer plain/UBSan equivalence, forced-only, from the U side's refinement

    The tree route over the
    filtered run: [Obligations.base_ubsan_from_obligations] concludes [strong_universal_error_free_T_scfg] at
    [FOCore.alloc_forced_cfg].  Its three obligations are discharged
    below (the fields of [Obligations.base_obligations]), with the issued builds' one extra premise [TargetSafeR.NoCkFail]
    (their failed check aborts, so the models' check leaf is unreachable only under it):
    - each side's closed program refinement ([impl_P_stmt], the P side's; [impl_U_stmt], the U side's,
      is a premise here and is discharged by [FO.Thm_eq_ubsan_U]);
    - each side's model facts, [ProgDet.prog_model_ok_run];
    - both sides' trace sets equal to [canonT], [ProgDet.prog_det_gen].
    Then the release [budget] cell.  [alloc_forced_cfg] is the entry's forced-allocation
    configuration. *)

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
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.P Require Rnd Zlib_iface Zlib_closed Impl_closed.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.FO Require Import FOCore CfUbsanU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma prog_no_enomem_P_src :
  prog_no_enomem_stmt psegs pstage Src_zlib_compress_fuzzer_repro.M.init_pc Src_zlib_compress_fuzzer_repro.M.phdrs
    source_alloc_limit.
Proof. apply prog_no_enomem_P_lim. unfold KLIM, SMALLREQ, source_alloc_limit. lia. Qed.

Definition IMPLP : impl_P_stmt :=
  P.Impl_closed.impl_P_of_zlib (fun CE => @P.Zlib_closed.zR CE) P.Zlib_closed.zlib_closed_all.

Theorem eq_ubsan_scfg_of : TargetSafeR.NoCkFail -> impl_U_stmt ->
  strong_universal_error_free_T_scfg alloc_forced_cfg
    (mkImage Src_zlib_compress_fuzzer_repro.M.loaded_segments Src_zlib_compress_fuzzer_repro.M.init_pc
       Src_zlib_compress_fuzzer_repro.M.phdrs)
    (mkImage Tgt_compress_fuzzer_ubsan.M.loaded_segments Tgt_compress_fuzzer_ubsan.M.init_pc
       Tgt_compress_fuzzer_ubsan.M.phdrs).
Proof.
  intros NOCK HU.
  apply base_ubsan_from_obligations. constructor.
  - intros en inp He Hi. split; [exact (IMPLP en inp He Hi)|].
    exact (prog_model_ok_run NOCK psegs pstage Src_zlib_compress_fuzzer_repro.M.init_pc
             Src_zlib_compress_fuzzer_repro.M.phdrs source_alloc_limit en inp segs_ok_psegs prog_no_enomem_P_src He
             (valid_input_either_of_valid_input _ Hi)).
  - intros en inp He Hi. split; [exact (HU en inp He Hi)|].
    exact (prog_model_ok_run NOCK usegs ustage Tgt_compress_fuzzer_ubsan.M.init_pc Tgt_compress_fuzzer_ubsan.M.phdrs
             target_alloc_limit en inp segs_ok_usegs prog_no_enomem_U He (valid_input_either_of_valid_input _ Hi)).
  - intros enP enU inp HeP HeU Hi tr.
    rewrite (prog_det_gen NOCK psegs pstage Src_zlib_compress_fuzzer_repro.M.init_pc
               Src_zlib_compress_fuzzer_repro.M.phdrs source_alloc_limit segs_ok_psegs prog_no_enomem_P_src enP inp HeP
               (valid_input_either_of_valid_input _ Hi) tr).
    rewrite (prog_det_gen NOCK usegs ustage Tgt_compress_fuzzer_ubsan.M.init_pc Tgt_compress_fuzzer_ubsan.M.phdrs
               target_alloc_limit segs_ok_usegs prog_no_enomem_U enU inp HeU (valid_input_either_of_valid_input _ Hi) tr).
    reflexivity.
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
