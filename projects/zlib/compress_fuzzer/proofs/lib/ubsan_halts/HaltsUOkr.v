(* SPDX-License-Identifier: MIT *)
(** * OKR.HaltsUOkr — compress_fuzzer UBSan halts with status 0 or 2, the core

    [FO.Thm_halts_ubsan_fo.halts_ubsan_core_af] with the exit set [okr_codes]: the same program-tree refinement
    of the UBSan build, the same no-refusal fact and the same [NoCkFail] (proved in [FO.NoCkStandIn]), through
    [HaltsOkr.halts_core_of_impl_okr]. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Image Stage.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_compress_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.U Require Zlib_closed Impl_closed.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require FO.NoCkStandIn FO.CfUbsanU FO.Thm_halts_ubsan_fo.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts Require Import ExitsIn HaltsOkr.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** The UBSan build: halting with status 0 or 2 under memory forced-only, no budget premise. *)
Theorem halts_ubsan_core_okr :
  halts_core alloc_forced_cfg source_alloc_limit okr_codes
    (mkImage Tgt_compress_fuzzer_ubsan.M.loaded_segments Tgt_compress_fuzzer_ubsan.M.init_pc
             Tgt_compress_fuzzer_ubsan.M.phdrs).
Proof.
  exact (halts_core_of_impl_okr FO.NoCkStandIn.no_ckfail usegs ustage _ _ FO.CfUbsanU.segs_ok_usegs
           (U.Impl_closed.impl_U_of_zlib (fun CE => @U.Zlib_closed.zR CE) U.Zlib_closed.zlib_closed_all)
           FO.Thm_halts_ubsan_fo.prog_no_enomem_U_src).
Qed.
