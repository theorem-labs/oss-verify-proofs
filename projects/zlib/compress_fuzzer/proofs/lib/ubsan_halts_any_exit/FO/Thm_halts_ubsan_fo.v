(* SPDX-License-Identifier: MIT *)
(** * FO.Thm_halts_ubsan_fo — compress_fuzzer UBSan halts, forced-only, for the ISSUED UBSan binary

    This file is about the issued, unpatched UBSan binary.  As [HaltsFO.halts_plain_core] does for
    the plain build, the U side moved to the
    issued UBSan link (with the U side's failed-check edits)
    gives the program-tree refinement [U.Impl_closed.impl_U_of_zlib];
    [HaltsFO.halts_core_of_impl] turns it, with the no-refusal fact on [usegs] ([FO.CfUbsanU]) and
    [NoCkFail] (proved in [FO.NoCkStandIn]), into the forced-only core.  The release shells are the
    [budget] cells at that configuration and, by monotonicity, at the release generator's [forced_only_cfg]. *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_compress_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Image Stage.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec Require Unforced ProgDetIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require HaltsFO.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require FO.NoCkStandIn FO.CfUbsanU.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.U Require Impl_closed Zlib_closed.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.FO Require Import FOCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Definition img_ubsan : Image :=
  mkImage Tgt_compress_fuzzer_ubsan.M.loaded_segments Tgt_compress_fuzzer_ubsan.M.init_pc
          Tgt_compress_fuzzer_ubsan.M.phdrs.

Lemma prog_no_enomem_U_src :
  ProgDetIface.prog_no_enomem_stmt usegs ustage Tgt_compress_fuzzer_ubsan.M.init_pc
    Tgt_compress_fuzzer_ubsan.M.phdrs source_alloc_limit.
Proof.
  apply FO.CfUbsanU.prog_no_enomem_U_lim. unfold Unforced.KLIM, Unforced.SMALLREQ, source_alloc_limit. lia.
Qed.

(** The issued UBSan build: halting under memory forced-only, no budget premise. *)
Theorem halts_ubsan_core_af : halts_core alloc_forced_cfg source_alloc_limit AnyExit.codes img_ubsan.
Proof.
  exact (HaltsFO.halts_core_of_impl FO.NoCkStandIn.no_ckfail usegs ustage _ _ FO.CfUbsanU.segs_ok_usegs
           (U.Impl_closed.impl_U_of_zlib (fun CE => @U.Zlib_closed.zR CE) U.Zlib_closed.zlib_closed_all)
           prog_no_enomem_U_src).
Qed.

Theorem halts_ubsan_alloc_forced :
  halts_allowed_T_scfg_budgets alloc_forced_cfg ShippedBudgets.lim_source AnyExit.codes img_ubsan.
Proof. apply halts_allowed_T_scfg_budgets_of_core, halts_ubsan_core_af. Qed.

Theorem halts_ubsan_forced_only :
  halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source AnyExit.codes img_ubsan.
Proof.
  apply halts_allowed_T_scfg_budgets_of_core.
  exact (halts_core_mono forced_only_cfg alloc_forced_cfg _ _ _ (forced_only_cfg_least _) halts_ubsan_core_af).
Qed.
