(* SPDX-License-Identifier: MIT *)
(** * FO.Thm_eq_ubsan_U — compress_fuzzer plain/UBSan equivalence, forced-only: the row

    [FO.Thm_eq_ubsan_fo.eq_ubsan_budgets_of] applied to the U side's closed program refinement
    (over the issued UBSan link, where a failed check is an unreachable leaf).
    The one remaining premise is [TargetSafeR.NoCkFail], which the row discharges with
    [FO.NoCkStandIn.no_ckfail]. *)

From OSSVerify.Proofs.zlib.compress_fuzzer.lib Require Once.PlainRun.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require Import ProofBase.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec Require TargetSafeR.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.World Require Import Src_zlib_compress_fuzzer_repro.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_compress_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.U Require Zlib_iface Zlib_closed Impl_closed.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.FO Require Import FOCore Thm_eq_ubsan_fo.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Definition IMPLU : impl_U_stmt :=
  U.Impl_closed.impl_U_of_zlib (fun CE => @U.Zlib_closed.zR CE) U.Zlib_closed.zlib_closed_all.

Theorem eq_ubsan_budgets : TargetSafeR.NoCkFail ->
  strong_universal_error_free_T_scfg_budgets alloc_forced_cfg ShippedBudgets.lim_source ShippedBudgets.lim_target
    (mkImage Src_zlib_compress_fuzzer_repro.M.loaded_segments Src_zlib_compress_fuzzer_repro.M.init_pc
       Src_zlib_compress_fuzzer_repro.M.phdrs)
    (mkImage Tgt_compress_fuzzer_ubsan.M.loaded_segments Tgt_compress_fuzzer_ubsan.M.init_pc
       Tgt_compress_fuzzer_ubsan.M.phdrs).
Proof. intros NOCK. exact (eq_ubsan_budgets_of NOCK IMPLU). Qed.
